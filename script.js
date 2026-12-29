'use strict';

/* ============================================================
   MURMUR — Firebase client (Spark-plan optimised)
   Firestore: profiles, requests, conversations, messages, media
   Realtime Database: online presence, typing indicators
   Features: read receipts (and "seen by" in groups), groups with
             editable name/image, blocking, reporting, replies,
             double-tap likes, request notes, voice messages,
             images/files, profile photos, per-chat customization

   Usage optimisations in this version:
   - messages are sent with one writeBatch (no reads, no transaction retries)
   - one live listener each for conversations / requests / open chat
     (no duplicate getDocs on top of listeners)
   - read receipts are batched, deduplicated and backed off
   - profiles are cached, deduplicated and negatively cached
   - quota exhaustion pauses background work and informs the user
   ============================================================ */

import { initializeApp } from
    'https://www.gstatic.com/firebasejs/13.4.0/firebase-app.js';

import {
    getAuth, createUserWithEmailAndPassword,
    signInWithEmailAndPassword, onAuthStateChanged,
    signOut, deleteUser
} from 'https://www.gstatic.com/firebasejs/13.4.0/firebase-auth.js';

import {
    getFirestore, doc, getDoc, setDoc, updateDoc, deleteDoc,
    addDoc, collection, query, where, orderBy, limit,
    getDocs, onSnapshot, runTransaction, serverTimestamp,
    writeBatch, deleteField, arrayUnion, arrayRemove, startAfter, increment
} from 'https://www.gstatic.com/firebasejs/13.4.0/firebase-firestore.js';

import {
    getDatabase, ref, set, onValue, onDisconnect,
    serverTimestamp as rtdbServerTimestamp
} from 'https://www.gstatic.com/firebasejs/13.4.0/firebase-database.js';

/* -------------------- Configuration -------------------- */

const firebaseConfig = {
    apiKey: "AIzaSyA4vCDJDZxHzadF35Qid4vTtW_8DOdbaMA",
    authDomain: "murmur-chat-d5b28.firebaseapp.com",
    projectId: "murmur-chat-d5b28",
    /* Realtime Database URL. If your database was created outside the US,
       replace this with the exact URL shown in Firebase Console > Realtime Database. */
    databaseURL: "https://murmur-chat-d5b28-default-rtdb.firebaseio.com",
    storageBucket: "murmur-chat-d5b28.firebasestorage.app",
    messagingSenderId: "372332234739",
    appId: "1:372332234739:web:6043e008a638755860b486",
    measurementId: "G-YXR5Q07PND"
};

const app = initializeApp(firebaseConfig);
const auth = getAuth(app);
const db = getFirestore(app);
const rtdb = getDatabase(app);

/* Every chat open costs up to PAGE_SIZE reads, so keep it modest. */
const PAGE_SIZE = 30;
const MAX_MESSAGE_LEN = 2000;
const MAX_BIO_LEN = 160;
const MAX_NOTE_LEN = 500;
const USERNAME_RE = /^[A-Za-z0-9_]{3,20}$/;
const TYPING_TIMEOUT = 1800;

/* Media is stored inside Firestore (no Firebase Storage needed).
   A Firestore document is capped at 1 MiB, and base64 adds ~33 %,
   so the raw limit is 650 KB (~887 000 base64 characters). */
const MAX_MEDIA_BYTES = 650 * 1024;
const MAX_MEDIA_CHARS = 900000;
const MAX_VOICE_SECONDS = 60;
const MAX_PHOTO_CHARS = 50000;

/* Usage-control tuning */
const PROFILE_TTL = 5 * 60 * 1000;        /* reuse a cached profile for profile views */
const PROFILE_MISS_TTL = 10 * 60 * 1000;  /* remember profiles that do not exist */
const PROFILE_FAIL_TTL = 60 * 1000;       /* back off after a failed lookup */
const SEARCH_LIMIT = 20;
const SEARCH_TTL = 2 * 60 * 1000;
const SEARCH_DEBOUNCE = 450;
const SEND_TIMEOUT = 15000;
const QUOTA_BASE_COOLDOWN = 60 * 1000;
const QUOTA_MAX_COOLDOWN = 15 * 60 * 1000;
const MEDIA_FAIL_TTL = 60 * 1000;
/* Receipts triggered by incoming messages wait briefly so a burst becomes ONE write. */
const READ_FLUSH_DELAY = 700;

const DEFAULT_ACCENT = '#24262b';
const REACTIONS = ['❤️', '👍', '👎', '😂', '😮', '😢', '😡', '🔥', '🎉', '🙏', '👀', '💯'];
const drafts = new Map(); /* conversation id -> unsent text */
let giftMode = false;
let reactTarget = null;

const ACCENTS = [
    { id: '#24262b', label: 'Charcoal' },
    { id: '#2563eb', label: 'Blue' },
    { id: '#0f766e', label: 'Teal' },
    { id: '#15803d', label: 'Green' },
    { id: '#7c3aed', label: 'Purple' },
    { id: '#be123c', label: 'Rose' },
    { id: '#c2410c', label: 'Orange' }
];

const WALLPAPERS = [
    { id: 'none', label: 'Plain' },
    { id: 'paper', label: 'Paper' },
    { id: 'mist', label: 'Mist' },
    { id: 'sand', label: 'Sand' },
    { id: 'dots', label: 'Dots' },
    { id: 'night', label: 'Night' }
];

/* -------------------- State -------------------- */

const state = {
    me: null,
    starting: false,
    profiles: new Map(),
    conversations: [],
    msgs: new Map(),
    seen: new Set(),
    blocked: new Set(),
    incoming: [],
    outgoing: [],
    online: new Set(),
    chatSettings: new Map(),

    activeConvId: null,
    activeProfileId: null,
    profileView: null,

    groupMembers: [],
    tab: 'chats',

    unsubscribers: [],
    presenceUnsub: null,
    messageUnsub: null,
    typingUnsubs: [],

    typingTimer: null,
    typingUsers: new Set(),
    typingActive: false,

    replyTo: null,
    pending: null,

    reportTarget: null,
    searchSeq: 0,
    sending: false
};

const pendingReads = new Set();
const unreadToClear = new Set();   /* conversation ids whose unreadCounts.<me> must be reset */
const likeBusy = new Set();
const respondBusy = new Set();
const requestNotes = new Map();    /* requestId -> [note, ...] (notes I received) */
const noteStamps = new Map();      /* requestId -> updatedAt stamp the notes were fetched for */
const noteLoading = new Set();
const noteDrafts = new Map();      /* userId -> unsent request note */
const usernameHints = new Map();   /* uid -> username, taken from conversation.memberUsernames */

const profileFetchedAt = new Map();
const profilePromises = new Map();
const profileMisses = new Map();   /* uid -> retry-after timestamp */

const searchCache = new Map();

/* Read-usage meter (diagnostics only, no Firebase calls).
   In the browser console run murmurUsage() for a per-source table and
   murmurUsageReset() to start a fresh measurement. Figures are ESTIMATES of
   documents delivered by this client; reads caused by security-rule get()/exists()
   calls and by the Firebase console are not visible here. */
const usage = new Map();

function countReads(source, n = 1) {
    usage.set(source, (usage.get(source) || 0) + n);
}

function countSnapshot(source, snapshot) {
    if (snapshot.metadata.hasPendingWrites) return; /* local echo of our own write */

    countReads(source, snapshot.docChanges().length || (snapshot.empty ? 1 : 0));
}

window.murmurUsage = () => {
    const rows = [...usage.entries()]
        .map(([source, reads]) => ({ source, reads }))
        .sort((a, b) => b.reads - a.reads);

    rows.push({
        source: 'TOTAL (estimate)',
        reads: rows.reduce((n, row) => n + row.reads, 0)
    });

    console.table(rows);
    return rows;
};

window.murmurUsageReset = () => usage.clear();

let incomingDocs = [];
let outgoingDocs = [];
let requestBusy = false;
let searchTimer = null;
let presenceTimer = null;
let pendingOpenId = null;
let pendingOpenTimer = null;
let shownProfileOnline = null;
let olderLoading = false;

/* read-receipt flushing */
let readFlushTimer = null;
let readFlushBusy = false;
let readFlushAgain = false;
let readBackoffUntil = 0;
let readFailures = 0;

/* media caches (object URLs live only in this session) */
const mediaPromises = new Map();
const mediaUrls = new Map();
const mediaFailures = new Map();
const audioEls = new Map();
const lazyLoaders = new Map();
let mediaObserver = null;
let attachThumbUrl = null;

/* Error to show on the login screen after a failed startup (teardown clears the form). */
let startupError = '';

const $ = (s, root = document) => root.querySelector(s);
const $$ = (s, root = document) => [...root.querySelectorAll(s)];

function el(tag, props = {}, ...children) {
    const node = document.createElement(tag);

    for (const [key, value] of Object.entries(props)) {
        if (value == null || value === false) continue;

        if (key === 'class') node.className = value;
        else if (key === 'text') node.textContent = value;
        else if (key.startsWith('on') && typeof value === 'function') {
            node.addEventListener(key.slice(2), value);
        } else {
            node.setAttribute(key, value === true ? '' : value);
        }
    }

    for (const child of children.flat()) {
        if (child != null && child !== false) node.append(child);
    }

    return node;
}

function svgIcon(d) {
    const ns = 'http://www.w3.org/2000/svg';
    const svg = document.createElementNS(ns, 'svg');
    svg.setAttribute('viewBox', '0 0 24 24');
    svg.setAttribute('aria-hidden', 'true');

    const path = document.createElementNS(ns, 'path');
    path.setAttribute('d', d);
    svg.append(path);

    return svg;
}

const ICON_REPLY = 'M9 14 4 9l5-5M4 9h11a5 5 0 0 1 5 5v2';
const ICON_PLAY = 'M8 5v14l11-7z';
const ICON_FILE = 'M14 3H7a2 2 0 0 0-2 2v14a2 2 0 0 0 2 2h10a2 2 0 0 0 2-2V8zM14 3v5h5';

/* Keeps line breaks (\n) but strips other control and invisible characters. */
function cleanText(value, max) {
    return String(value ?? '')
        .replace(/[\u0000-\u0009\u000B-\u001F\u007F\u200B-\u200F\u202A-\u202E\u2066-\u2069\uFEFF]/g, '')
        .normalize('NFC')
        .trim()
        .slice(0, max);
}

function usernameOf(uid) {
    return usernameHints.get(uid) || state.profiles.get(uid)?.username || 'unknown';
}

function getConv(id) {
    return state.conversations.find(c => c.id === id);
}

function findDM(uid) {
    return state.conversations.find(c =>
        c.type === 'dm' && c.memberIds?.includes(uid)
    );
}

function otherMember(conv) {
    return conv?.memberIds?.find(id => id !== state.me?.id);
}

function convTitle(conv) {
    if (!conv) return '';
    if (conv.type === 'group') return conv.name || 'Group';
    return conv.other_username || usernameOf(otherMember(conv));
}

function stampOf(value) {
    return value && typeof value.toMillis === 'function' ? value.toMillis() : 0;
}

function cacheProfile(profile) {
    if (!profile?.id) return;

    state.profiles.set(profile.id, {
        ...(state.profiles.get(profile.id) || {}),
        ...profile
    });

    profileFetchedAt.set(profile.id, Date.now());
    profileMisses.delete(profile.id);
}

/* One in-flight read per profile; failures and missing profiles are remembered. */
function fetchProfile(id) {
    if (profilePromises.has(id)) return profilePromises.get(id);

    const promise = (async () => {
        try {
            const snap = await getDoc(doc(db, 'users', id));
            countReads('getDoc: profile lookup');

            if (snap.exists()) {
                cacheProfile({ id, ...snap.data() });
            } else {
                profileMisses.set(id, Date.now() + PROFILE_MISS_TTL);
            }
        } catch (error) {
            profileMisses.set(id, Date.now() + PROFILE_FAIL_TTL);

            if (!noteQuotaError(error)) console.error('Profile lookup:', error);
        } finally {
            profilePromises.delete(id);
        }
    })();

    profilePromises.set(id, promise);
    return promise;
}

async function ensureProfiles(ids) {
    const now = Date.now();

    const missing = [...new Set(ids)].filter(id =>
        id &&
        !state.profiles.has(id) &&
        !((profileMisses.get(id) || 0) > now)
    );

    if (!missing.length || quotaBlocked()) return;

    await Promise.all(missing.map(fetchProfile));
}

function dateValue(value) {
    if (!value) return new Date();
    if (typeof value.toDate === 'function') return value.toDate();
    return new Date(value);
}

function fmtClock(value) {
    return dateValue(value).toLocaleTimeString([], {
        hour: '2-digit',
        minute: '2-digit'
    });
}

function fmtDay(value) {
    const d = dateValue(value);
    const today = new Date();
    const yesterday = new Date();
    yesterday.setDate(today.getDate() - 1);

    if (d.toDateString() === today.toDateString()) return 'Today';
    if (d.toDateString() === yesterday.toDateString()) return 'Yesterday';

    return d.toLocaleDateString([], {
        weekday: 'short',
        month: 'short',
        day: 'numeric'
    });
}

function fmtListTime(value) {
    if (!value) return '';

    const d = dateValue(value);
    const now = new Date();

    if (d.toDateString() === now.toDateString()) return fmtClock(d);

    if ((now - d) / 86400000 < 7) {
        return d.toLocaleDateString([], { weekday: 'short' });
    }

    return d.toLocaleDateString([], {
        month: 'short',
        day: 'numeric'
    });
}

function fmtSize(bytes) {
    const n = Number(bytes) || 0;
    if (n < 1024) return `${n} B`;
    if (n < 1024 * 1024) return `${Math.round(n / 1024)} KB`;
    return `${(n / 1024 / 1024).toFixed(1)} MB`;
}

function fmtDuration(seconds) {
    const total = Math.max(0, Math.floor(Number(seconds) || 0));
    return `${Math.floor(total / 60)}:${String(total % 60).padStart(2, '0')}`;
}

function toast(message, type = 'info') {
    const target = $('#toasts');
    if (!target) return;

    const item = el('div', {
        class: `toast${type === 'error' ? ' error' : ''}`,
        text: message
    });

    target.append(item);
    setTimeout(() => item.remove(), 3800);
}

/* Only inline data: images are ever rendered as photos (blocks remote URLs). */
function avatar(name, opts = {}) {
    const photo = opts.photo ??
        (opts.uid ? state.profiles.get(opts.uid)?.photo : '');

    const node = el('span', {
        class: `avatar${opts.size === 'lg' ? ' lg' : ''}`,
        'aria-hidden': 'true'
    });

    if (typeof photo === 'string' && photo.startsWith('data:image/')) {
        node.append(el('img', { src: photo, alt: '' }));
    } else {
        node.append(opts.group ? '#' : (name || '?').charAt(0).toUpperCase());
    }

    if (opts.online !== undefined && opts.online !== null) {
        node.append(el('i', {
            class: `dot ${opts.online ? 'on' : 'off'}`
        }));
    }

    return node;
}

function btn(label, cls, onclick, disabled = false) {
    return el('button', {
        class: `btn ${cls || ''}`.trim(),
        type: 'button',
        onclick,
        disabled,
        text: label
    });
}

function confirmDialog({
    title,
    text,
    okLabel = 'Confirm',
    danger = false
}) {
    return new Promise(resolve => {
        const dlg = $('#dlg-confirm');

        $('#confirm-title').textContent = title;
        $('#confirm-text').textContent = text;

        const ok = $('#confirm-ok');
        ok.textContent = okLabel;
        ok.className = `btn ${danger ? 'danger' : 'primary'}`;

        dlg.returnValue = '';

        dlg.addEventListener('close', () => {
            resolve(dlg.returnValue === 'ok');
        }, { once: true });

        dlg.showModal();
    });
}

/* -------------------- Quota handling -------------------- */

const quota = {
    until: 0,
    level: 0,
    timer: null,
    banner: null
};

function isQuotaError(error) {
    const code = String(error?.code || '');
    const message = String(error?.message || '');

    return code.includes('resource-exhausted') ||
        /quota exceeded|resource.exhausted/i.test(message);
}

function quotaBlocked() {
    return Date.now() < quota.until;
}

function showQuotaBanner() {
    if (!quota.banner) {
        quota.banner = el('div', {
            id: 'quota-banner',
            class: 'composer-note',
            role: 'alert'
        });

        Object.assign(quota.banner.style, {
            position: 'fixed',
            top: 'calc(10px + env(safe-area-inset-top))',
            left: '50%',
            transform: 'translateX(-50%)',
            zIndex: '60',
            maxWidth: 'min(460px, 92vw)',
            margin: '0',
            textAlign: 'center',
            boxShadow: '0 6px 20px rgba(0,0,0,.18)'
        });

        document.body.append(quota.banner);
    }

    quota.banner.textContent =
        'Murmur has reached its free daily Firebase limit. Sending and loading may fail or be delayed until the limit resets (daily). Background updates are paused.';

    quota.banner.hidden = false;
}

function hideQuotaBanner() {
    if (quota.banner) quota.banner.hidden = true;
}

/* Returns true when the error was a quota error (and has been handled). */
function noteQuotaError(error) {
    if (!isQuotaError(error)) return false;

    const wasBlocked = quotaBlocked();
    const cooldown = Math.min(
        QUOTA_MAX_COOLDOWN,
        QUOTA_BASE_COOLDOWN * 2 ** quota.level
    );

    quota.level = Math.min(quota.level + 1, 6);
    quota.until = Date.now() + cooldown;

    showQuotaBanner();

    if (!wasBlocked) {
        toast('Firebase free limit reached. Some features are paused.', 'error');
    }

    clearTimeout(quota.timer);
    quota.timer = setTimeout(onQuotaCooldownEnd, cooldown);

    return true;
}

function quotaRecovered() {
    if (quotaBlocked()) return;

    quota.level = 0;
    hideQuotaBanner();
}

function onQuotaCooldownEnd() {
    quota.timer = null;
    hideQuotaBanner();

    if (!state.me) return;

    scheduleReadFlush(500);

    if (state.tab === 'requests') loadMissingNotes().catch(console.error);
    if (state.tab === 'people') schedulePresenceRender();
}

/* Toast for a failed user action; quota errors get their own message. */
function failToast(error, fallback) {
    console.error(error);

    if (noteQuotaError(error)) {
        toast('Firebase daily limit reached. Please try again later.', 'error');
        return;
    }

    toast(fallback, 'error');
}

/* -------------------- Binary helpers -------------------- */

function blobToBase64(blob) {
    return new Promise((resolve, reject) => {
        const reader = new FileReader();

        reader.onload = () => {
            const result = String(reader.result);
            resolve(result.slice(result.indexOf(',') + 1));
        };

        reader.onerror = () => reject(reader.error || new Error('Read failed'));
        reader.readAsDataURL(blob);
    });
}

function base64ToBlob(base64, mime) {
    const binary = atob(base64);
    const bytes = new Uint8Array(binary.length);

    for (let i = 0; i < binary.length; i++) {
        bytes[i] = binary.charCodeAt(i);
    }

    return new Blob([bytes], { type: mime || 'application/octet-stream' });
}

function loadImageFromFile(file) {
    return new Promise((resolve, reject) => {
        const url = URL.createObjectURL(file);
        const img = new Image();

        img.onload = () => {
            URL.revokeObjectURL(url);
            resolve(img);
        };

        img.onerror = () => {
            URL.revokeObjectURL(url);
            reject(new Error('Unsupported image'));
        };

        img.src = url;
    });
}

function canvasToBlob(canvas, type, quality) {
    return new Promise(resolve => canvas.toBlob(resolve, type, quality));
}

async function compressImage(file) {
    const img = await loadImageFromFile(file);

    let maxDim = 1280;
    let quality = 0.82;

    for (let attempt = 0; attempt < 7; attempt++) {
        const scale = Math.min(
            1,
            maxDim / Math.max(img.naturalWidth, img.naturalHeight)
        );

        const canvas = document.createElement('canvas');
        canvas.width = Math.max(1, Math.round(img.naturalWidth * scale));
        canvas.height = Math.max(1, Math.round(img.naturalHeight * scale));

        const ctx = canvas.getContext('2d');
        ctx.fillStyle = '#ffffff';
        ctx.fillRect(0, 0, canvas.width, canvas.height);
        ctx.drawImage(img, 0, 0, canvas.width, canvas.height);

        const blob = await canvasToBlob(canvas, 'image/jpeg', quality);

        if (blob && blob.size <= MAX_MEDIA_BYTES) return blob;

        maxDim = Math.round(maxDim * 0.8);
        quality = Math.max(0.5, quality - 0.07);
    }

    throw new Error('TOO_BIG');
}

async function makeAvatarData(file) {
    const img = await loadImageFromFile(file);

    const size = 160;
    const side = Math.min(img.naturalWidth, img.naturalHeight);
    const sx = (img.naturalWidth - side) / 2;
    const sy = (img.naturalHeight - side) / 2;

    const canvas = document.createElement('canvas');
    canvas.width = size;
    canvas.height = size;

    const ctx = canvas.getContext('2d');
    ctx.fillStyle = '#ffffff';
    ctx.fillRect(0, 0, size, size);
    ctx.drawImage(img, sx, sy, side, side, 0, 0, size, size);

    let quality = 0.85;
    let url = canvas.toDataURL('image/jpeg', quality);

    while (url.length > MAX_PHOTO_CHARS && quality > 0.3) {
        quality -= 0.1;
        url = canvas.toDataURL('image/jpeg', quality);
    }

    if (url.length > MAX_PHOTO_CHARS) throw new Error('TOO_BIG');

    return url;
}

/* -------------------- Media loading / caching -------------------- */

function attachMedia(convId, msgId, mime) {
    const key = `${convId}/${msgId}`;

    if (!mediaPromises.has(key)) {
        mediaPromises.set(key, (async () => {
            const snap = await getDoc(
                doc(db, 'conversations', convId, 'media', msgId)
            );

            countReads('getDoc: media');

            if (!snap.exists()) throw new Error('Media missing');

            const blob = base64ToBlob(snap.data().data, mime);
            const url = URL.createObjectURL(blob);

            mediaUrls.set(key, url);
            return url;
        })().catch(error => {
            mediaPromises.delete(key);
            throw error;
        }));
    }

    return mediaPromises.get(key);
}

function primeMedia(key, blob) {
    /* Already cached (or being fetched) by the live listener: keep that one. */
    if (mediaPromises.has(key) || mediaUrls.has(key)) return;

    const url = URL.createObjectURL(blob);
    mediaUrls.set(key, url);
    mediaPromises.set(key, Promise.resolve(url));
}

function clearMediaCaches() {
    audioEls.forEach(audio => {
        try { audio.pause(); } catch { /* ignore */ }
    });

    audioEls.clear();

    mediaObserver?.disconnect();
    lazyLoaders.clear();

    mediaUrls.forEach(url => URL.revokeObjectURL(url));
    mediaUrls.clear();
    mediaPromises.clear();
    mediaFailures.clear();
}

/* Loads media only when its placeholder scrolls near the viewport. */
function observeLazy(node, load) {
    if (!('IntersectionObserver' in window)) {
        load();
        return;
    }

    if (!mediaObserver) {
        mediaObserver = new IntersectionObserver(entries => {
            for (const entry of entries) {
                if (!entry.isIntersecting) continue;

                mediaObserver.unobserve(entry.target);

                const fn = lazyLoaders.get(entry.target);
                lazyLoaders.delete(entry.target);

                if (fn) fn();
            }
        }, { root: $('#message-list'), rootMargin: '300px' });
    }

    lazyLoaders.set(node, load);
    mediaObserver.observe(node);
}

/* -------------------- Screens -------------------- */

function showAuth() {
    $('#app').hidden = true;
    $('#auth-screen').hidden = false;
}

function showApp() {
    $('#auth-screen').hidden = true;
    $('#app').hidden = false;
}

function stopMessageListener() {
    const wasTyping = state.typingActive || Boolean(state.typingTimer);
    const convId = state.activeConvId;

    if (state.messageUnsub) {
        state.messageUnsub();
        state.messageUnsub = null;
    }

    stopTypingListeners();

    if (wasTyping) clearTypingStatus(convId);
}

function showView(name) {
    $('#empty-state').hidden = name !== 'empty';
    $('#chat-view').hidden = name !== 'chat';
    $('#profile-view').hidden = name !== 'profile';
    $('#app').classList.toggle('show-main', name !== 'empty');
}

function showEmpty() {
    stopMessageListener();
    resetComposerState();

    state.activeConvId = null;
    state.activeProfileId = null;
    state.profileView = null;

    showView('empty');
    renderConversations();
}

const TAB_TITLES = {
    chats: 'Chats',
    people: 'People',
    requests: 'Requests',
    me: 'Profile'
};

function switchTab(tab) {
    state.tab = tab;

    $$('.panel').forEach(panel => {
        panel.hidden = panel.id !== `panel-${tab}`;
    });

    $$('.tab').forEach(button => {
        const active = button.dataset.tab === tab;
        button.classList.toggle('active', active);
        button.setAttribute('aria-selected', String(active));
    });

    $('#side-title').textContent = TAB_TITLES[tab] || 'Murmur';
    $('#btn-new-group').hidden = tab !== 'chats';

    if (state.me) {
        if (tab === 'people') schedulePresenceRender();
        if (tab === 'requests') loadMissingNotes().catch(console.error);
    }
}

/* -------------------- Authentication -------------------- */

let authMode = 'login';
let authActionInProgress = false;

function setAuthMode(mode) {
    authMode = mode;

    const registering = mode === 'register';

    $('#tab-login').classList.toggle('active', !registering);
    $('#tab-register').classList.toggle('active', registering);

    $('#tab-login').setAttribute('aria-selected', String(!registering));
    $('#tab-register').setAttribute('aria-selected', String(registering));

    $('#username-row').hidden = !registering;
    $('#confirm-row').hidden = !registering;

    $('#auth-submit').textContent = registering
        ? 'Create account'
        : 'Log in';

    $('#auth-password').autocomplete = registering
        ? 'new-password'
        : 'current-password';

    $('#auth-hint').textContent = registering
        ? 'Username: 3–20 letters, numbers or underscores. Password: at least 8 characters.'
        : '';

    setAuthError('');
}

function setAuthError(message) {
    $('#auth-error').textContent = message;
}

function friendlyAuthError(error) {
    const code = error?.code || '';

    if (code.includes('email-already-in-use')) {
        return 'That email address already has an account.';
    }

    if (
        code.includes('invalid-credential') ||
        code.includes('wrong-password') ||
        code.includes('user-not-found')
    ) {
        return 'Incorrect email or password.';
    }

    if (code.includes('weak-password')) {
        return 'Choose a stronger password (at least 8 characters).';
    }

    if (code.includes('invalid-email')) {
        return 'Enter a valid email address.';
    }

    if (code.includes('too-many-requests')) {
        return 'Too many attempts. Wait a little and try again.';
    }

    if (code.includes('network-request-failed')) {
        return 'Network error. Check your internet connection.';
    }

    if (isQuotaError(error)) {
        return 'The free Firebase daily limit has been reached. Please try again later.';
    }

    console.error('Authentication error:', error);
    return 'Something went wrong. Please try again.';
}

async function submitAuth(event) {
    event.preventDefault();
    setAuthError('');

    const email = cleanText($('#auth-email').value, 254).toLowerCase();
    const password = $('#auth-password').value;
    const username = cleanText($('#auth-username').value, 20);

    if (!email || !/^[^\s@]+@[^\s@]+\.[^\s@]+$/.test(email)) {
        return setAuthError('Enter a valid email address.');
    }

    if (password.length < 8) {
        return setAuthError('Password must be at least 8 characters.');
    }

    if (new TextEncoder().encode(password).length > 72) {
        return setAuthError('Password is too long.');
    }

    if (authMode === 'register') {
        if (!USERNAME_RE.test(username)) {
            return setAuthError(
                'Username must be 3–20 characters: letters, numbers or underscores.'
            );
        }

        if (password !== $('#auth-confirm').value) {
            return setAuthError('Passwords do not match.');
        }
    }

    const submit = $('#auth-submit');
    submit.disabled = true;
    authActionInProgress = true;

    let success = false;

    try {
        if (authMode === 'login') {
            await signInWithEmailAndPassword(auth, email, password);
        } else {
            const credential = await createUserWithEmailAndPassword(
                auth,
                email,
                password
            );

            const uid = credential.user.uid;
            const usernameLower = username.toLowerCase();

            try {
                await runTransaction(db, async transaction => {
                    const usernameRef = doc(db, 'usernames', usernameLower);
                    const userRef = doc(db, 'users', uid);

                    const usernameSnap = await transaction.get(usernameRef);
                    countReads('transaction: register');

                    if (usernameSnap.exists()) {
                        throw new Error('USERNAME_TAKEN');
                    }

                    transaction.set(usernameRef, {
                        uid,
                        username,
                        createdAt: serverTimestamp()
                    });

                    transaction.set(userRef, {
                        username,
                        usernameLower,
                        bio: '',
                        createdAt: serverTimestamp()
                    });
                }, { maxAttempts: 3 });
            } catch (error) {
                await deleteUser(credential.user).catch(console.error);
                throw error;
            }
        }

        success = true;

    } catch (error) {
        setAuthError(
            error.message === 'USERNAME_TAKEN'
                ? 'That username is already taken.'
                : friendlyAuthError(error)
        );

    } finally {
        authActionInProgress = false;
        submit.disabled = false;
    }

    if (success && auth.currentUser) {
        await startApp(auth.currentUser);
    } else if (auth.currentUser) {
        await signOut(auth).catch(console.error);
    }
}

/* Write the offline status BEFORE signing out, while still authenticated. */
async function logout() {
    const uid = state.me?.id;

    try {
        if (state.activeConvId && uid && state.typingActive) {
            await set(ref(rtdb, `typing/${state.activeConvId}/${uid}`), {
                isTyping: false,
                lastChanged: Date.now()
            });
        }

        if (uid) {
            await set(ref(rtdb, `status/${uid}`), {
                state: 'offline',
                lastChanged: rtdbServerTimestamp()
            });
        }
    } catch (error) {
        console.error('Logout presence:', error);
    }

    await signOut(auth);
}

/* -------------------- App lifecycle -------------------- */

async function startApp(user) {
    if (state.starting || state.me?.id === user.uid) return;

    state.starting = true;

    try {
        const snap = await getDoc(doc(db, 'users', user.uid));
        countReads('getDoc: own profile at login');

        if (!snap.exists()) {
            throw new Error('Profile not found.');
        }

        state.me = {
            id: user.uid,
            ...snap.data()
        };

        cacheProfile(state.me);
        renderMe();

        /* Blocks must be known before the request listeners deliver their first data. */
        await Promise.all([loadBlocks(), loadChatSettings()]);

        /* Conversations and requests are loaded ONLY by their live listeners.
           The returned promise resolves after the first conversations snapshot. */
        await subscribeRealtime();
        startPresence();

        $('#auth-password').value = '';
        $('#auth-confirm').value = '';

        showApp();
        switchTab('chats');
        showEmpty();

    } catch (error) {
        console.error('App startup:', error);

        /* teardown() resets the login form, so remember the message for it. */
        startupError = isQuotaError(error)
            ? 'The free Firebase daily limit has been reached. Please try again later.'
            : 'Could not load your account. Check your database rules.';

        await signOut(auth).catch(console.error);

        /* If sign-out did not trigger teardown (already signed out), show it now. */
        if (startupError) {
            teardown();
        }

    } finally {
        state.starting = false;
    }
}

function clearListeners() {
    state.unsubscribers.forEach(unsubscribe => {
        try {
            unsubscribe();
        } catch (error) {
            console.error('Listener cleanup:', error);
        }
    });

    state.unsubscribers = [];

    if (state.presenceUnsub) {
        state.presenceUnsub();
        state.presenceUnsub = null;
    }

    stopMessageListener();
}

function teardown() {
    /* Clear the user first so no typing/presence writes are attempted while signed out. */
    state.me = null;

    clearListeners();
    resetComposerState();
    clearMediaCaches();

    clearTimeout(searchTimer);
    clearTimeout(presenceTimer);
    clearTimeout(readFlushTimer);
    clearTimeout(pendingOpenTimer);

    pendingReads.clear();
    unreadToClear.clear();
    likeBusy.clear();
    respondBusy.clear();
    requestNotes.clear();
    noteStamps.clear();
    noteLoading.clear();
    noteDrafts.clear();
    drafts.clear();
    $('#composer-input').value = '';
    usernameHints.clear();
    profileFetchedAt.clear();
    profilePromises.clear();
    profileMisses.clear();
    searchCache.clear();

    incomingDocs = [];
    outgoingDocs = [];
    requestBusy = false;
    pendingOpenId = null;
    shownProfileOnline = null;
    olderLoading = false;
    readFlushBusy = false;
    readFlushAgain = false;
    readBackoffUntil = 0;
    readFailures = 0;

    Object.assign(state, {
        me: null,
        starting: false,
        profiles: new Map(),
        conversations: [],
        msgs: new Map(),
        seen: new Set(),
        blocked: new Set(),
        incoming: [],
        outgoing: [],
        online: new Set(),
        chatSettings: new Map(),
        activeConvId: null,
        activeProfileId: null,
        profileView: null,
        groupMembers: [],
        typingUnsubs: [],
        typingUsers: new Set(),
        typingTimer: null,
        typingActive: false,
        replyTo: null,
        pending: null,
        reportTarget: null,
        sending: false
    });

    $$('#chat-list, #search-results, #online-list, #incoming-list, #outgoing-list, #message-list')
        .forEach(node => node.replaceChildren());

    $$('dialog[open]').forEach(dialog => dialog.close());

    $('#search-input').value = '';
    $('#search-results-wrap').hidden = true;
    document.title = 'Murmur';

    setAuthMode('login');
    showAuth();

    if (startupError) {
        setAuthError(startupError);
        startupError = '';
    }
}

/* -------------------- Blocks, settings and requests -------------------- */

async function loadBlocks() {
    const snap = await getDocs(
        collection(db, 'users', state.me.id, 'blocked')
    );

    countReads('getDocs: blocked list', Math.max(1, snap.size));

    state.blocked = new Set(snap.docs.map(d => d.id));
}

/* Non-fatal: the app still works if the new rules are not published yet. */
async function loadChatSettings() {
    try {
        const snap = await getDocs(
            collection(db, 'users', state.me.id, 'chatSettings')
        );

        countReads('getDocs: chat settings', Math.max(1, snap.size));

        state.chatSettings = new Map(snap.docs.map(d => [d.id, d.data()]));
    } catch (error) {
        console.error('Chat settings:', error);
        state.chatSettings = new Map();
    }
}

/* Requests are built from the live listener snapshots; no extra queries. */
function rebuildRequests() {
    state.incoming = incomingDocs.filter(r => !state.blocked.has(r.fromUid));
    state.outgoing = outgoingDocs.filter(r => r.status !== 'accepted');

    renderRequests();
    updateBadges();
    refreshProfileView();
}

async function afterRequestsChanged() {
    const me = state.me?.id;
    if (!me) return;

    rebuildRequests();

    const ids = [
        ...state.incoming.map(r => r.fromUid),
        ...state.outgoing.map(r => r.toUid)
    ];

    const needProfiles = ids.some(id =>
        id && !state.profiles.has(id) &&
        !((profileMisses.get(id) || 0) > Date.now())
    );

    if (needProfiles) {
        await ensureProfiles(ids);

        if (state.me?.id !== me) return;

        rebuildRequests();
    }

    loadMissingNotes().catch(console.error);
}

/* Notes are only fetched while the Requests tab is open, once per request version. */
async function loadMissingNotes() {
    if (!state.me || state.tab !== 'requests' || quotaBlocked()) return;

    const me = state.me.id;

    const todo = state.incoming.filter(r =>
        noteStamps.get(r.id) !== stampOf(r.updatedAt) &&
        !noteLoading.has(r.id)
    );

    if (!todo.length) return;

    await Promise.all(todo.map(async r => {
        const stamp = stampOf(r.updatedAt);

        noteLoading.add(r.id);

        try {
            const s = await getDocs(query(
                collection(db, 'dmRequests', r.id, 'messages'),
                orderBy('createdAt'),
                limit(3)
            ));

            if (state.me?.id !== me) return;

            countReads('getDocs: request notes', Math.max(1, s.size));

            requestNotes.set(r.id, s.docs.map(d => String(d.data().body || '')));
            noteStamps.set(r.id, stamp);

        } catch (error) {
            /* Non-fatal. Do not retry until the request changes (quota errors retry later). */
            if (!noteQuotaError(error)) {
                console.error('Request notes:', error);
                noteStamps.set(r.id, stamp);
            }

        } finally {
            noteLoading.delete(r.id);
        }
    }));

    if (state.me?.id === me) renderRequests();
}

function normalizeConversation(d, me) {
    const data = d.data({ serverTimestamps: 'estimate' });

    if (data.memberUsernames && typeof data.memberUsernames === 'object') {
        for (const [uid, name] of Object.entries(data.memberUsernames)) {
            if (typeof name === 'string' && name) usernameHints.set(uid, name);
        }
    }

    const otherUid = data.type === 'dm'
        ? data.memberIds.find(id => id !== me)
        : null;

    return {
        id: d.id,
        ...data,
        other_user_id: otherUid,
        other_username: data.type === 'dm'
            ? data.memberUsernames?.[otherUid] || 'Unknown'
            : null,
        unread: Number(data.unreadCounts?.[me] || 0),
        last_body: data.lastMessage || '',
        last_at: data.lastMessageAt || data.createdAt,
        last_sender_id: data.lastSenderId || ''
    };
}

function sortConversations() {
    state.conversations.sort((a, b) =>
        dateValue(b.last_at) - dateValue(a.last_at)
    );
}

/* -------------------- Messages and pagination -------------------- */

function mapMessage(id, data, convId) {
    return {
        id,
        conversation_id: convId,
        sender_id: data.senderId,
        body: data.body || '',
        created_at: data.createdAt,
        readBy: Array.isArray(data.readBy) ? data.readBy : [],
        likes: Array.isArray(data.likes)
            ? data.likes.filter(x => typeof x === 'string')
            : [],
        replyTo: data.replyTo && typeof data.replyTo === 'object'
            ? data.replyTo
            : null,
        attachment: data.attachment && typeof data.attachment === 'object'
            ? data.attachment
            : null,
        gift: data.gift === true,
        openedBy: Array.isArray(data.openedBy) ? data.openedBy : [],
        reactions: { ...(data.reactions || {}) }
    };
}

/* Used only for "Load earlier messages"; the newest page comes from the live listener. */
async function fetchMessages(convId, cursor = null) {
    const messagesRef = collection(
        db,
        'conversations',
        convId,
        'messages'
    );

    const constraints = [orderBy('createdAt', 'desc')];

    if (cursor) constraints.push(startAfter(cursor));

    constraints.push(limit(PAGE_SIZE + 1));

    const snap = await getDocs(query(messagesRef, ...constraints));

    countReads('getDocs: older messages', Math.max(1, snap.size));

    const hasMore = snap.docs.length > PAGE_SIZE;
    const pageDocs = snap.docs.slice(0, PAGE_SIZE);

    const nextCursor = pageDocs.length
        ? pageDocs[pageDocs.length - 1]
        : null;

    const rows = pageDocs
        .map(d => mapMessage(d.id, d.data({ serverTimestamps: 'estimate' }), convId))
        .reverse();

    return {
        rows,
        hasMore,
        cursor: nextCursor
    };
}

async function loadGroupMembers(convId) {
    const conv = getConv(convId);
    if (!conv) return [];

    await ensureProfiles(conv.memberIds || []);

    const members = (conv.memberIds || []).map(uid => ({
        user_id: uid,
        role: uid === conv.adminUid ? 'admin' : 'member'
    }));

    if (state.activeConvId === convId) {
        state.groupMembers = members;
    }

    return members;
}

/* -------------------- Sidebar rendering -------------------- */

function renderMe() {
    $('#me-username').textContent = state.me.username;
    $('#me-rename').value = state.me.username;

    $('#me-avatar').replaceChildren(
        avatar(state.me.username, {
            size: 'lg',
            online: true,
            photo: state.me.photo
        })
    );

    $('#btn-remove-photo').hidden = !state.me.photo;

    $('#me-bio').value = state.me.bio || '';
    $('#bio-count').textContent =
        `${(state.me.bio || '').length}/${MAX_BIO_LEN}`;
}

function renderConversations() {
    const ul = $('#chat-list');
    ul.replaceChildren();

    $('#chat-empty').hidden = state.conversations.length > 0;

    for (const conv of state.conversations) {
        const isDM = conv.type === 'dm';
        const title = convTitle(conv);

        const preview = conv.last_body
            ? `${conv.last_sender_id === state.me.id
                ? 'You: '
                : (!isDM
                    ? `${usernameOf(conv.last_sender_id)}: `
                    : '')}${conv.last_body.replace(/\s+/g, ' ')}`
            : (isDM ? 'No messages yet' : 'Group created');

        ul.append(el('li', {},
            el('button', {
                class: `row${conv.id === state.activeConvId ? ' active' : ''}`,
                type: 'button',
                onclick: () => openConversation(conv.id)
            },
                avatar(title, {
                    group: !isDM,
                    uid: isDM ? conv.other_user_id : null,
                    photo: isDM ? undefined : (conv.photo || ''),
                    online: isDM
                        ? state.online.has(conv.other_user_id)
                        : null
                }),
                el('span', { class: 'row-main' },
                    el('span', { class: 'row-top' },
                        el('span', { class: 'row-title', text: title }),
                        el('time', {
                            class: 'row-time',
                            text: conv.last_at
                                ? fmtListTime(conv.last_at)
                                : ''
                        })
                    ),
                    el('span', { class: 'row-bottom' },
                        el('span', { class: 'row-sub', text: preview }),
                        conv.unread > 0
                            ? el('span', {
                                class: 'badge',
                                text: conv.unread > 99
                                    ? '99+'
                                    : String(conv.unread)
                            })
                            : null
                    )
                )
            )
        ));
    }
}

function userRow(id, name, subtitle, online) {
    return el('li', {},
        el('button', {
            class: 'row',
            type: 'button',
            onclick: () => openProfile(id)
        },
            avatar(name, { online, uid: id }),
            el('span', { class: 'row-main' },
                el('span', { class: 'row-title', text: name }),
                el('span', { class: 'row-sub', text: subtitle || '' })
            )
        )
    );
}

function renderOnlineList() {
    const ul = $('#online-list');
    ul.replaceChildren();

    const ids = [...state.online]
        .filter(id => id !== state.me.id && state.profiles.has(id))
        .sort((a, b) => usernameOf(a).localeCompare(usernameOf(b)));

    $('#online-count').textContent = ids.length ? `(${ids.length})` : '';
    $('#online-empty').hidden = ids.length > 0;

    ids.slice(0, 100).forEach(id => {
        ul.append(userRow(id, usernameOf(id), 'Online', true));
    });
}

function renderRequests() {
    const incoming = $('#incoming-list');
    incoming.replaceChildren();

    $('#incoming-empty').hidden = state.incoming.length > 0;

    for (const request of state.incoming) {
        const name = usernameOf(request.fromUid);
        const notes = requestNotes.get(request.id) || [];

        incoming.append(el('li', { class: 'row' },
            avatar(name, { uid: request.fromUid }),
            el('span', { class: 'row-main' },
                el('button', {
                    class: 'link',
                    type: 'button',
                    text: name,
                    onclick: () => openProfile(request.fromUid)
                }),
                el('span', {
                    class: 'row-sub',
                    title: notes.join('\n'),
                    text: notes.length
                        ? notes.join(' · ')
                        : 'wants to message you'
                })
            ),
            el('span', { class: 'row-actions' },
                btn('Accept', 'small primary',
                    () => respondRequest(request.id, true),
                    respondBusy.has(request.id)),
                btn('Decline', 'small',
                    () => respondRequest(request.id, false),
                    respondBusy.has(request.id))
            )
        ));
    }

    const outgoing = $('#outgoing-list');
    outgoing.replaceChildren();

    $('#outgoing-empty').hidden = state.outgoing.length > 0;

    for (const request of state.outgoing) {
        const name = usernameOf(request.toUid);

        outgoing.append(el('li', { class: 'row' },
            avatar(name, { uid: request.toUid }),
            el('span', { class: 'row-main' },
                el('button', {
                    class: 'link',
                    type: 'button',
                    text: name,
                    onclick: () => openProfile(request.toUid)
                }),
                el('span', {
                    class: 'row-sub',
                    text: request.status === 'declined'
                        ? 'Declined'
                        : 'Pending'
                })
            )
        ));
    }
}

function updateBadges() {
    const unread = state.conversations.reduce((n, c) => n + c.unread, 0);
    const requests = state.incoming.length;

    $('#badge-chats').hidden = unread === 0;
    $('#badge-chats').textContent = unread > 99 ? '99+' : String(unread);

    $('#badge-requests').hidden = requests === 0;
    $('#badge-requests').textContent = requests > 99 ? '99+' : String(requests);

    document.title = unread > 0 ? `(${unread}) Murmur` : 'Murmur';
}

/* -------------------- User search -------------------- */

function onSearchInput() {
    clearTimeout(searchTimer);
    searchTimer = setTimeout(runSearch, SEARCH_DEBOUNCE);
}

/* Serve from cache, or narrow a complete shorter-prefix result locally. */
function cachedSearch(term) {
    const now = Date.now();
    const hit = searchCache.get(term);

    if (hit && now - hit.at < SEARCH_TTL) return hit.results;

    for (let len = term.length - 1; len >= 1; len--) {
        const prefix = searchCache.get(term.slice(0, len));

        if (prefix && prefix.complete && now - prefix.at < SEARCH_TTL) {
            const results = prefix.results.filter(p =>
                String(p.usernameLower || '').startsWith(term)
            );

            searchCache.set(term, { at: prefix.at, results, complete: true });
            return results;
        }
    }

    return null;
}

async function runSearch() {
    if (!state.me) return;

    const term = $('#search-input').value
        .replace(/[^A-Za-z0-9_]/g, '')
        .slice(0, 20)
        .toLowerCase();

    const wrap = $('#search-results-wrap');
    const seq = ++state.searchSeq;

    if (!term) {
        wrap.hidden = true;
        return;
    }

    let found = cachedSearch(term);

    if (!found) {
        if (quotaBlocked()) {
            toast('Search is paused: the free Firebase limit was reached.', 'error');
            return;
        }

        try {
            const snap = await getDocs(query(
                collection(db, 'users'),
                where('usernameLower', '>=', term),
                where('usernameLower', '<=', term + '\uf8ff'),
                orderBy('usernameLower'),
                limit(SEARCH_LIMIT)
            ));

            countReads('getDocs: user search', Math.max(1, snap.size));

            found = snap.docs.map(d => ({ id: d.id, ...d.data() }));

            searchCache.set(term, {
                at: Date.now(),
                results: found,
                complete: snap.size < SEARCH_LIMIT
            });

        } catch (error) {
            console.error(error);

            if (state.me && !noteQuotaError(error)) {
                toast('Search failed. Check Firestore rules.', 'error');
            }

            return;
        }
    }

    if (seq !== state.searchSeq || !state.me) return;

    const results = found.filter(p => p.id !== state.me.id);

    const ul = $('#search-results');
    ul.replaceChildren();

    wrap.hidden = false;
    $('#search-empty').hidden = results.length > 0;

    results.forEach(profile => {
        cacheProfile(profile);

        ul.append(userRow(
            profile.id,
            profile.username,
            profile.bio,
            state.online.has(profile.id)
        ));
    });
}

/* -------------------- Chat customization -------------------- */

function settingsFor(convId) {
    const s = state.chatSettings.get(convId) || {};

    return {
        accent: ACCENTS.some(a => a.id === s.accent) ? s.accent : DEFAULT_ACCENT,
        wallpaper: WALLPAPERS.some(w => w.id === s.wallpaper) ? s.wallpaper : 'none'
    };
}

function applyChatSettings() {
    const view = $('#chat-view');
    const list = $('#message-list');

    if (!state.activeConvId) {
        view.style.removeProperty('--mine');
        list.removeAttribute('data-wallpaper');
        return;
    }

    const s = settingsFor(state.activeConvId);

    view.style.setProperty('--mine', s.accent);

    if (s.wallpaper === 'none') list.removeAttribute('data-wallpaper');
    else list.setAttribute('data-wallpaper', s.wallpaper);
}

function renderStyleDialog() {
    if (!state.activeConvId) return;

    const s = settingsFor(state.activeConvId);

    $('#style-accents').replaceChildren(...ACCENTS.map(a =>
        el('button', {
            class: 'swatch',
            type: 'button',
            style: `--c:${a.id}`,
            title: a.label,
            'aria-label': a.label,
            'aria-pressed': String(s.accent === a.id),
            onclick: () => saveChatSettings({ accent: a.id })
        })
    ));

    $('#style-wallpapers').replaceChildren(...WALLPAPERS.map(w => {
        const tile = el('button', {
            class: 'wp',
            type: 'button',
            text: w.label,
            'aria-pressed': String(s.wallpaper === w.id),
            onclick: () => saveChatSettings({ wallpaper: w.id })
        });

        if (w.id !== 'none') tile.setAttribute('data-wallpaper', w.id);

        return tile;
    }));
}

function openStyleDialog() {
    if (!state.activeConvId) return;

    renderStyleDialog();
    $('#dlg-style').showModal();
}

async function saveChatSettings(patch) {
    const id = state.activeConvId;
    if (!id || !state.me) return;

    const next = { ...settingsFor(id), ...patch };

    /* Nothing changed: skip the write. */
    const current = settingsFor(id);
    if (next.accent === current.accent && next.wallpaper === current.wallpaper) return;

    state.chatSettings.set(id, next);

    applyChatSettings();
    renderStyleDialog();

    try {
        await setDoc(doc(db, 'users', state.me.id, 'chatSettings', id), {
            accent: next.accent,
            wallpaper: next.wallpaper,
            updatedAt: serverTimestamp()
        });
    } catch (error) {
        failToast(error, 'Could not save chat style.');
    }
}

async function resetChatSettings() {
    const id = state.activeConvId;
    if (!id || !state.me) return;

    if (!state.chatSettings.has(id)) return;

    state.chatSettings.delete(id);

    applyChatSettings();
    renderStyleDialog();

    try {
        await deleteDoc(doc(db, 'users', state.me.id, 'chatSettings', id));
    } catch (error) {
        failToast(error, 'Could not reset chat style.');
    }
}

/* -------------------- Conversation view -------------------- */

async function openConversation(id) {
    const conv = getConv(id);
    if (!conv) return;

    /* Already open and live: do not resubscribe (that would re-read the whole page). */
    if (state.activeConvId === id && state.messageUnsub) {
        showView('chat');
        return;
    }

    stopMessageListener();
    resetComposerState();

    state.activeConvId = id;
    state.activeProfileId = null;
    state.profileView = null;
    state.groupMembers = [];
    state.typingUsers.clear();

    /* A fresh bucket is built from the listener's first snapshot. */
    state.msgs.delete(id);

    showView('chat');
    $('#composer-input').value = drafts.get(id) || '';
    autosize($('#composer-input'));
    renderConversations();
    applyChatSettings();
    updateChatHeader();
    updateComposer();

    $('#message-list').replaceChildren(
        el('p', { class: 'empty-note', text: 'Loading…' })
    );

    subscribeMessages(id);
    subscribeTyping(id);

    markRead(id);

    if (conv.type === 'group') {
        loadGroupMembers(id).then(() => {
            if (state.activeConvId === id) {
                updateChatHeader();
                renderGroupInfo();
            }
        }).catch(console.error);
    }

    if (!window.matchMedia('(pointer: coarse)').matches) {
        $('#composer-input').focus();
    }
}

function updateChatHeader() {
    const conv = getConv(state.activeConvId);
    if (!conv) return;

    const isDM = conv.type === 'dm';
    const title = convTitle(conv);

    $('#chat-title').textContent = title;

    $('#chat-avatar').replaceChildren(
        avatar(title, {
            group: !isDM,
            uid: isDM ? conv.other_user_id : null,
            photo: isDM ? undefined : (conv.photo || ''),
            online: isDM
                ? state.online.has(conv.other_user_id)
                : null
        })
    );

    const typingNames = [...state.typingUsers].map(uid => usernameOf(uid));

    if (typingNames.length === 1) {
        $('#chat-sub').textContent = isDM
            ? 'Typing…'
            : `${typingNames[0]} is typing…`;
    } else if (typingNames.length > 1) {
        $('#chat-sub').textContent =
            `${typingNames.length} people are typing…`;
    } else {
        $('#chat-sub').textContent = isDM
            ? (state.online.has(conv.other_user_id) ? 'Online' : 'Offline')
            : `${conv.memberIds?.length || 0} members`;
    }

    $('#btn-chat-info').textContent = isDM ? 'Profile' : 'Info';
}

function updateComposer() {
    const conv = getConv(state.activeConvId);

    if (!conv) {
        $('#btn-send').disabled = false;
        return;
    }

    const blocked = conv.type === 'dm' &&
        state.blocked.has(conv.other_user_id);

    $('#composer-note').hidden = !blocked;

    if (blocked) {
        $('#composer-note').textContent =
            `You blocked ${convTitle(conv)}. Unblock them from their profile to send messages.`;
    }

    $('#composer-input').disabled = blocked;
    $('#btn-send').disabled = blocked;
    $('#btn-attach').disabled = blocked;
    $('#btn-mic').disabled = blocked;
    $('#btn-gift').disabled = blocked;
}

/* ----- message helpers ----- */

function attachmentLabel(att) {
    if (att.kind === 'voice') return 'Voice message';
    if (att.kind === 'image') return 'Photo';
    return String(att.name || 'File');
}

function previewOf(message) {
    if (message.gift) return '🎁 Gift';

    const text = (message.body || '').replace(/\s+/g, ' ').trim();

    if (text) return text.slice(0, 100);
    if (message.attachment) return attachmentLabel(message.attachment).slice(0, 100);

    return 'Message';
}

function renderQuote(reply) {
    const who = reply.senderId === state.me.id
        ? 'You'
        : usernameOf(reply.senderId);

    return el('button', {
        class: 'quote',
        type: 'button',
        onclick: () => jumpToMessage(reply.id)
    },
        el('span', { class: 'quote-name', text: who }),
        el('span', { class: 'quote-text', text: String(reply.preview || '') })
    );
}

function jumpToMessage(id) {
    const node = $(`#message-list [data-id="${CSS.escape(String(id))}"]`);

    if (!node) {
        toast('The original message is not loaded.');
        return;
    }

    node.scrollIntoView({ block: 'center', behavior: 'smooth' });
    node.classList.add('flash');
    setTimeout(() => node.classList.remove('flash'), 1400);
}

function openViewer(url, name) {
    $('#viewer-img').src = url;
    $('#viewer-img').alt = name || 'Image';

    const link = $('#viewer-dl');
    link.href = url;
    link.setAttribute('download', name || 'image.jpg');

    $('#dlg-image').showModal();
}

function renderAttachment(convId, message) {
    const att = message.attachment;
    const key = `${convId}/${message.id}`;
    const mime = typeof att.mime === 'string' ? att.mime : '';

    if (att.kind === 'image') {
        const img = el('img', { alt: String(att.name || 'Image') });
        const holder = el('button', {
            class: 'att-image',
            type: 'button',
            'aria-label': 'Open image'
        }, img);

        const show = url => {
            img.src = url;
            holder.classList.add('loaded');
            holder.onclick = () => openViewer(url, String(att.name || 'image.jpg'));
        };

        img.addEventListener('load', () => {
            const box = $('#message-list');

            if (box.scrollHeight - box.scrollTop - box.clientHeight < 420) {
                scrollToBottom();
            }
        });

        const imageMime = mime.startsWith('image/') ? mime : 'image/jpeg';

        const showFail = () => {
            holder.classList.remove('loaded');

            holder.replaceChildren(
                el('span', { class: 'att-fail', text: 'Image unavailable. Tap to retry.' })
            );

            holder.onclick = () => {
                mediaFailures.delete(key);
                holder.onclick = null;
                holder.replaceChildren(img);
                start();
            };
        };

        const start = () => {
            if ((mediaFailures.get(key) || 0) > Date.now()) {
                showFail();
                return;
            }

            attachMedia(convId, message.id, imageMime)
                .then(show)
                .catch(error => {
                    noteQuotaError(error);
                    mediaFailures.set(key, Date.now() + MEDIA_FAIL_TTL);
                    showFail();
                });
        };

        if (mediaUrls.has(key)) {
            show(mediaUrls.get(key));
        } else {
            observeLazy(holder, start);
        }

        return holder;
    }

    if (att.kind === 'voice') {
        const wrap = el('div', { class: 'att-voice' });

        if (audioEls.has(key)) {
            wrap.append(audioEls.get(key));
            return wrap;
        }

        const label = `Voice message · ${fmtDuration(att.duration)}`;

        const play = el('button', {
            class: 'att-voice-btn',
            type: 'button'
        }, svgIcon(ICON_PLAY), el('span', { text: label }));

        play.addEventListener('click', async () => {
            play.disabled = true;

            try {
                const url = await attachMedia(convId, message.id, mime || 'audio/webm');

                const audio = el('audio', {
                    controls: true,
                    preload: 'auto',
                    src: url
                });

                audioEls.set(key, audio);
                wrap.replaceChildren(audio);

                audio.play().catch(() => { /* user can press play */ });

            } catch (error) {
                play.disabled = false;
                failToast(error, 'Could not load the voice message.');
            }
        });

        wrap.append(play);
        return wrap;
    }

    /* generic file */
    const fileBtn = el('button', {
        class: 'att-file',
        type: 'button'
    },
        svgIcon(ICON_FILE),
        el('span', { class: 'att-file-text' },
            el('span', { class: 'att-file-name', text: String(att.name || 'File') }),
            el('span', { class: 'att-file-size', text: fmtSize(att.size) })
        )
    );

    fileBtn.addEventListener('click', async () => {
        fileBtn.disabled = true;

        try {
            const url = await attachMedia(
                convId,
                message.id,
                mime || 'application/octet-stream'
            );

            const link = el('a', {
                href: url,
                download: String(att.name || 'file')
            });

            document.body.append(link);
            link.click();
            link.remove();

        } catch (error) {
            failToast(error, 'Could not download the file.');

        } finally {
            fileBtn.disabled = false;
        }
    });

    return fileBtn;
}

/* ----- likes ----- */

/* Older "likes" are shown as hearts; new reactions are one emoji per person. */
function reactionsOf(message) {
    const all = Object.fromEntries(message.likes.map(uid => [uid, '❤️']));
    return { ...all, ...message.reactions };
}

function messageRefOf(message) {
    return doc(db, 'conversations', message.conversation_id, 'messages', message.id);
}

/* Choosing your current emoji again removes it. */
async function react(message, emoji) {
    const me = state.me?.id;
    if (!me || likeBusy.has(message.id)) return;

    const conv = getConv(message.conversation_id);
    if (conv?.type === 'dm' && state.blocked.has(conv.other_user_id)) return;

    window.getSelection()?.removeAllRanges();

    const remove = reactionsOf(message)[me] === emoji;
    const changes = { [`reactions.${me}`]: remove ? deleteField() : emoji };
    if (message.likes.includes(me)) changes.likes = arrayRemove(me);

    likeBusy.add(message.id);

    try {
        await updateDoc(messageRefOf(message), changes);

        /* Older pages have no live listener, so update them here too. */
        const item = state.msgs.get(message.conversation_id)?.items
            .find(m => m.id === message.id);

        if (item) {
            item.likes = item.likes.filter(uid => uid !== me);
            if (remove) delete item.reactions[me];
            else item.reactions[me] = emoji;
            renderMessages();
        }
    } catch (error) {
        failToast(error, 'Could not update your reaction.');
    } finally {
        likeBusy.delete(message.id);
    }
}

function openReactions(message, wrapped) {
    reactTarget = message;

    $('#react-grid').replaceChildren(...REACTIONS.map(emoji =>
        btn(emoji, '', () => {
            $('#dlg-react').close();
            react(reactTarget, emoji);
        })
    ));

    $('#btn-copy').hidden = wrapped || !message.body;
    $('#dlg-react').showModal();
}

async function copyMessage() {
    try {
        await navigator.clipboard.writeText(reactTarget.body);
        toast('Copied');
        $('#dlg-react').close();
    } catch {
        toast('Could not copy.', 'error');
    }
}

async function openGift(message) {
    const me = state.me.id;

    try {
        await updateDoc(messageRefOf(message), { openedBy: arrayUnion(me) });

        const item = state.msgs.get(message.conversation_id)?.items
            .find(m => m.id === message.id);

        if (item && !item.openedBy.includes(me)) item.openedBy.push(me);
        renderMessages();
    } catch (error) {
        failToast(error, 'Could not open the gift.');
    }
}

function setGiftMode(on) {
    giftMode = on;
    $('#btn-gift').setAttribute('aria-pressed', String(on));
    $('#composer-input').placeholder = on ? 'Write your surprise' : 'Write a message';
}

/* -------------------- Change username -------------------- */

async function changeUsername() {
    const name = cleanText($('#me-rename').value, 20);
    const old = state.me.username;

    if (name === old) return;

    if (!USERNAME_RE.test(name)) {
        toast('Use 3–20 letters, numbers or underscores.', 'error');
        return;
    }

    const me = state.me.id;
    const lower = name.toLowerCase();
    const oldLower = old.toLowerCase();
    const button = $('#btn-rename');
    button.disabled = true;

    try {
        await runTransaction(db, async transaction => {
            const newRef = doc(db, 'usernames', lower);
            const snap = await transaction.get(newRef);

            if (snap.exists() && snap.data().uid !== me) {
                throw new Error('USERNAME_TAKEN');
            }

            transaction.set(newRef, { uid: me, username: name, createdAt: serverTimestamp() });
            if (lower !== oldLower) transaction.delete(doc(db, 'usernames', oldLower));
            transaction.update(doc(db, 'users', me), { username: name, usernameLower: lower });
        });

        state.me.username = name;
        usernameHints.set(me, name);
        cacheProfile(state.me);
        searchCache.clear();
        refreshAvatars();

        /* Update the name stored in each chat. One failure must not block the rest. */
        const results = await Promise.allSettled(state.conversations.map(conv =>
            updateDoc(doc(db, 'conversations', conv.id), { [`memberUsernames.${me}`]: name })
        ));

        toast(results.some(r => r.status === 'rejected')
            ? 'Username changed, but some chats still show the old name.'
            : 'Username changed');
    } catch (error) {
        if (error.message === 'USERNAME_TAKEN') toast('That username is already taken.', 'error');
        else failToast(error, 'Could not change your username.');
    } finally {
        button.disabled = false;
    }
}

/* ----- seen by (groups) ----- */

function openSeenDialog(message) {
    const conv = getConv(state.activeConvId);
    if (!conv || conv.type !== 'group') return;

    const readers = new Set(
        (message.readBy || []).filter(u => u !== message.sender_id)
    );

    const members = (conv.memberIds || []).filter(u => u !== message.sender_id);

    const row = uid => el('li', { class: 'row' },
        avatar(usernameOf(uid), { uid }),
        el('span', { class: 'row-main' },
            el('span', { class: 'row-title', text: usernameOf(uid) })
        )
    );

    const seen = members.filter(u => readers.has(u));
    const unseen = members.filter(u => !readers.has(u));

    $('#seen-list').replaceChildren(...seen.map(row));
    $('#unseen-list').replaceChildren(...unseen.map(row));

    $('#seen-empty').hidden = seen.length > 0;
    $('#unseen-empty').hidden = unseen.length > 0;

    $('#dlg-seen').showModal();
}

function renderMessages() {
    const box = $('#message-list');
    const conv = getConv(state.activeConvId);
    const bucket = state.msgs.get(state.activeConvId);

    /* Rebuilding the list resets scroll and pauses audio, so remember both. */
    const prevTop = box.scrollTop;
    const playing = [...audioEls.values()].filter(a => !a.paused && !a.ended);

    /* Old placeholders are about to be discarded. */
    mediaObserver?.disconnect();
    lazyLoaders.clear();

    box.replaceChildren();

    if (!conv || !bucket) return;

    if (bucket.hasMore) {
        box.append(el('button', {
            class: 'btn small ghost load-more',
            type: 'button',
            text: 'Load earlier messages',
            onclick: loadOlder
        }));
    }

    if (!bucket.items.length) {
        box.append(el('p', {
            class: 'empty-note',
            text: 'No messages yet. Say hello.'
        }));
    }

    /* Only show the Sent/Seen receipt on my most recent message. */
    const lastMineId = [...bucket.items]
        .reverse()
        .find(m => m.sender_id === state.me.id)?.id;

    let lastDay = '';
    let lastSender = null;
    let lastTime = 0;

    for (const message of bucket.items) {
        const date = dateValue(message.created_at);
        const day = date.toDateString();

        if (day !== lastDay) {
            box.append(el('div', { class: 'day-sep' },
                el('span', { text: fmtDay(date) })
            ));

            lastDay = day;
            lastSender = null;
        }

        const mine = message.sender_id === state.me.id;

        const grouped =
            lastSender === message.sender_id &&
            date.getTime() - lastTime < 300000;

        const row = el('div', {
            class: `msg ${mine ? 'mine' : 'theirs'}${grouped ? ' grouped' : ''}`,
            'data-id': message.id
        });

        if (!mine && conv.type === 'group' && !grouped) {
            row.append(el('div', {
                class: 'msg-author',
                text: usernameOf(message.sender_id)
            }));
        }

        const bubble = el('div', {
            class: `bubble${message.attachment ? ' has-attachment' : ''}`,
            ondblclick: () => react(message, '❤️')
        });

        if (message.replyTo) bubble.append(renderQuote(message.replyTo));

        const wrapped = message.gift && !mine &&
            !message.openedBy.includes(state.me.id);

        if (wrapped) {
            bubble.append(el('button', {
                class: 'gift',
                type: 'button',
                onclick: () => openGift(message)
            }, el('span', { class: 'gift-box', text: '🎁' }), 'Tap to unwrap'));
        } else if (message.gift) {
            bubble.classList.add('unwrapped');
            bubble.append(el('span', { class: 'gift-tag', text: '🎁 Gift' }));
        }

        if (message.attachment && !wrapped) {
            bubble.append(renderAttachment(conv.id, message));
        }

        if (message.body && !wrapped) {
            bubble.append(el('span', { class: 'msg-text', text: message.body }));
        }

        bubble.append(el('time', { class: 'msg-time', text: fmtClock(date) }));

        const replyBtn = el('button', {
            class: 'reply-btn',
            type: 'button',
            title: 'Reply',
            'aria-label': 'Reply',
            onclick: () => setReply(message)
        }, svgIcon(ICON_REPLY));

        const reactBtn = el('button', {
            class: 'reply-btn',
            type: 'button',
            title: 'React',
            'aria-label': 'React',
            text: '☺',
            onclick: () => openReactions(message, wrapped)
        });

        row.append(el('div', { class: 'bubble-line' },
            ...(mine ? [reactBtn, replyBtn, bubble] : [bubble, replyBtn, reactBtn])
        ));

        const all = reactionsOf(message);
        const chips = el('div', { class: 'chips' });

        for (const emoji of new Set(Object.values(all))) {
            const who = Object.keys(all).filter(uid => all[uid] === emoji);

            chips.append(el('button', {
                class: `like-chip${who.includes(state.me.id) ? ' mine' : ''}`,
                type: 'button',
                title: who.map(usernameOf).join(', '),
                text: `${emoji} ${who.length}`,
                onclick: () => react(message, emoji)
            }));
        }

        if (chips.childElementCount) row.append(chips);

        if (mine && message.id === lastMineId) {
            let receipt = 'Sent';

            if (conv.type === 'dm') {
                const recipientId = otherMember(conv);

                if (message.readBy?.includes(recipientId)) {
                    receipt = 'Seen';
                }
            } else {
                const readers = (message.readBy || [])
                    .filter(uid => uid !== message.sender_id);

                if (readers.length > 0) {
                    receipt = `Seen by ${readers.length}`;
                }
            }

            if (message.gift && message.openedBy.some(uid => uid !== state.me.id)) {
                receipt += ' · Gift opened';
            }

            const canList = conv.type === 'group';

            row.append(el(canList ? 'button' : 'span', {
                class: `msg-receipt${canList ? ' clickable' : ''}`,
                type: canList ? 'button' : null,
                title: canList ? 'See who has read this' : null,
                text: receipt,
                onclick: canList ? () => openSeenDialog(message) : null
            }));
        }

        box.append(row);

        lastSender = message.sender_id;
        lastTime = date.getTime();
    }

    /* Callers that need a different position (bottom, load-older) set it afterwards. */
    box.scrollTop = prevTop;

    playing.forEach(audio => {
        if (audio.paused) audio.play().catch(() => { /* ignore */ });
    });
}

function scrollToBottom() {
    const box = $('#message-list');
    box.scrollTop = box.scrollHeight;
}

async function loadOlder() {
    const id = state.activeConvId;
    const bucket = state.msgs.get(id);

    if (olderLoading) return;
    if (!bucket?.items.length || !bucket.hasMore || !bucket.cursor) return;

    if (quotaBlocked()) {
        toast('Loading older messages is paused: the free Firebase limit was reached.', 'error');
        return;
    }

    const box = $('#message-list');
    const oldHeight = box.scrollHeight;

    olderLoading = true;

    try {
        const result = await fetchMessages(id, bucket.cursor);

        if (state.activeConvId !== id) return;

        const current = state.msgs.get(id) || bucket;
        const existingIds = new Set(current.items.map(m => m.id));
        const olderRows = result.rows.filter(m => !existingIds.has(m.id));

        olderRows.forEach(m => state.seen.add(m.id));

        current.items = [...olderRows, ...current.items];
        current.hasMore = result.hasMore;
        current.cursor = result.cursor;

        renderMessages();

        box.scrollTop = box.scrollHeight - oldHeight;

        scheduleReadFlush();

    } catch (error) {
        failToast(error, 'Could not load earlier messages.');

    } finally {
        olderLoading = false;
    }
}

/* -------------------- Read receipts -------------------- */

function scheduleReadFlush(delay = 250) {
    clearTimeout(readFlushTimer);

    readFlushTimer = setTimeout(() => {
        flushReads().catch(console.error);
    }, delay);
}

/* One batched write per flush: every unread message from others plus the
   conversation's unread counter. Already-recorded receipts are never rewritten,
   writes in flight are never duplicated, and failures back off exponentially. */
async function flushReads() {
    const convId = state.activeConvId;

    if (!convId || !state.me) return;
    if (document.visibilityState !== 'visible') return;

    if (quotaBlocked()) return; /* resumed by onQuotaCooldownEnd */

    const wait = readBackoffUntil - Date.now();

    if (wait > 0) {
        scheduleReadFlush(wait + 50);
        return;
    }

    if (readFlushBusy) {
        readFlushAgain = true;
        return;
    }

    const me = state.me.id;
    const bucket = state.msgs.get(convId);

    const unreadMessages = (bucket?.items || []).filter(message =>
        message.sender_id !== me &&
        !message.readBy?.includes(me) &&
        !pendingReads.has(message.id)
    );

    const clearCount = unreadToClear.has(convId);

    if (!unreadMessages.length && !clearCount) return;

    readFlushBusy = true;

    unreadMessages.forEach(message => pendingReads.add(message.id));
    unreadToClear.delete(convId);

    try {
        let batch = writeBatch(db);
        let ops = 0;

        for (const message of unreadMessages) {
            batch.update(
                doc(db, 'conversations', convId, 'messages', message.id),
                { readBy: arrayUnion(me) }
            );

            ops++;

            if (ops >= 400) {
                await batch.commit();
                batch = writeBatch(db);
                ops = 0;
            }
        }

        if (clearCount) {
            batch.update(doc(db, 'conversations', convId), {
                [`unreadCounts.${me}`]: 0
            });

            ops++;
        }

        if (ops) await batch.commit();

        readFailures = 0;
        quotaRecovered();

    } catch (error) {
        unreadMessages.forEach(message => pendingReads.delete(message.id));
        if (clearCount) unreadToClear.add(convId);

        readFailures++;

        readBackoffUntil = Date.now() +
            Math.min(10 * 60 * 1000, 30000 * 2 ** Math.min(readFailures - 1, 5));

        if (!noteQuotaError(error)) {
            console.error('Read receipt update:', error);
            scheduleReadFlush(readBackoffUntil - Date.now() + 50);
        }

    } finally {
        readFlushBusy = false;

        if (readFlushAgain) {
            readFlushAgain = false;
            scheduleReadFlush(300);
        }
    }
}

/* Clears the unread badge locally and queues one batched write (only if needed). */
function markRead(convId) {
    const conv = getConv(convId);
    if (!conv || !state.me) return;

    if (conv.unread > 0) {
        unreadToClear.add(convId);
        conv.unread = 0;

        renderConversations();
        updateBadges();
    }

    scheduleReadFlush(0);
}

/* -------------------- Reply, attachments, voice -------------------- */

function setReply(message) {
    if (!getConv(state.activeConvId)) return;

    state.replyTo = {
        id: message.id,
        senderId: message.sender_id,
        preview: previewOf(message)
    };

    const mine = message.sender_id === state.me.id;

    $('#reply-bar-name').textContent =
        `Replying to ${mine ? 'yourself' : usernameOf(message.sender_id)}`;
    $('#reply-bar-preview').textContent = state.replyTo.preview;
    $('#reply-bar').hidden = false;

    $('#composer-input').focus();
}

function clearReply() {
    state.replyTo = null;
    $('#reply-bar').hidden = true;
}

function setPending(att) {
    clearPending();

    state.pending = att;

    $('#attach-name').textContent = att.name;
    $('#attach-size').textContent = fmtSize(att.size);

    const thumb = $('#attach-thumb');

    if (att.kind === 'image') {
        attachThumbUrl = URL.createObjectURL(att.blob);
        thumb.src = attachThumbUrl;
        thumb.hidden = false;
    } else {
        thumb.hidden = true;
    }

    $('#attach-preview').hidden = false;
}

function clearPending() {
    state.pending = null;

    if (attachThumbUrl) {
        URL.revokeObjectURL(attachThumbUrl);
        attachThumbUrl = null;
    }

    $('#attach-thumb').removeAttribute('src');
    $('#attach-preview').hidden = true;
}

async function onFilePicked(event) {
    const file = event.target.files?.[0];
    event.target.value = '';

    if (!file || !getConv(state.activeConvId) || rec.recorder) return;

    const fileName = cleanText(file.name || 'file', 100) || 'file';

    try {
        let att = null;

        if (file.type.startsWith('image/')) {
            try {
                const blob = await compressImage(file);

                const imgName = cleanText(
                    `${fileName.replace(/\.[^.]+$/, '') || 'photo'}.jpg`,
                    100
                );

                att = {
                    kind: 'image',
                    blob,
                    name: imgName,
                    mime: 'image/jpeg',
                    size: blob.size,
                    duration: 0
                };

            } catch (error) {
                console.warn('Image compression failed:', error);

                if (file.size > MAX_MEDIA_BYTES) throw new Error('TOO_BIG');
            }
        }

        if (!att) {
            if (file.size > MAX_MEDIA_BYTES) throw new Error('TOO_BIG');

            att = {
                kind: 'file',
                blob: file,
                name: fileName,
                mime: cleanText(file.type || 'application/octet-stream', 100),
                size: file.size,
                duration: 0
            };
        }

        setPending(att);

    } catch (error) {
        toast(
            error.message === 'TOO_BIG'
                ? `File is too large (max ${fmtSize(MAX_MEDIA_BYTES)}).`
                : 'Could not read that file.',
            'error'
        );
    }
}

/* ----- voice recording ----- */

const rec = {
    recorder: null,
    stream: null,
    chunks: [],
    startedAt: 0,
    timer: null,
    action: 'send',
    mime: '',
    starting: false
};

function updateRecUI(active) {
    $('#rec-bar').hidden = !active;
    $('#composer-row').hidden = active;
}

function cleanupRecording() {
    clearInterval(rec.timer);
    rec.timer = null;

    rec.stream?.getTracks().forEach(track => track.stop());

    rec.recorder = null;
    rec.stream = null;
    rec.chunks = [];

    updateRecUI(false);
}

function stopRecording(action) {
    const recorder = rec.recorder;
    if (!recorder) return;

    rec.action = action;

    clearInterval(rec.timer);
    rec.timer = null;

    if (recorder.state !== 'inactive') {
        recorder.stop();
    } else {
        cleanupRecording();
    }
}

async function startRecording() {
    if (rec.recorder || rec.starting) return;

    if (!getConv(state.activeConvId)) return;

    if (!navigator.mediaDevices?.getUserMedia || typeof MediaRecorder === 'undefined') {
        toast('Voice recording is not supported in this browser.', 'error');
        return;
    }

    if (state.pending) {
        toast('Remove the attachment before recording.', 'error');
        return;
    }

    rec.starting = true;

    let stream;

    try {
        stream = await navigator.mediaDevices.getUserMedia({ audio: true });
    } catch (error) {
        console.error(error);
        toast('Microphone access was denied.', 'error');
        rec.starting = false;
        return;
    }

    try {
        const preferred = [
            'audio/webm;codecs=opus',
            'audio/webm',
            'audio/mp4',
            'audio/ogg;codecs=opus'
        ].find(type => MediaRecorder.isTypeSupported?.(type));

        const options = { audioBitsPerSecond: 24000 };
        if (preferred) options.mimeType = preferred;

        const recorder = new MediaRecorder(stream, options);

        rec.stream = stream;
        rec.recorder = recorder;
        rec.chunks = [];
        rec.action = 'send';
        rec.mime = (recorder.mimeType || preferred || 'audio/webm').split(';')[0];
        rec.startedAt = Date.now();

        recorder.ondataavailable = event => {
            if (event.data && event.data.size) rec.chunks.push(event.data);
        };

        recorder.onerror = () => {
            toast('Recording failed.', 'error');
            cleanupRecording();
        };

        recorder.onstop = async () => {
            const action = rec.action;
            const chunks = rec.chunks;
            const type = rec.mime;
            const duration = Math.max(
                1,
                Math.round((Date.now() - rec.startedAt) / 1000)
            );

            cleanupRecording();

            if (action !== 'send' || !chunks.length) return;

            const blob = new Blob(chunks, { type });

            if (blob.size > MAX_MEDIA_BYTES) {
                toast('Voice message is too large. Try a shorter one.', 'error');
                return;
            }

            await deliver('', {
                kind: 'voice',
                blob,
                name: 'Voice message',
                mime: type,
                size: blob.size,
                duration
            });
        };

        $('#rec-time').textContent = '0:00';
        updateRecUI(true);

        recorder.start();

        rec.timer = setInterval(() => {
            const seconds = (Date.now() - rec.startedAt) / 1000;

            $('#rec-time').textContent = fmtDuration(seconds);

            if (seconds >= MAX_VOICE_SECONDS) {
                toast('Reached the 1 minute limit. Sending…');
                stopRecording('send');
            }
        }, 250);

    } catch (error) {
        console.error(error);
        stream.getTracks().forEach(track => track.stop());
        rec.recorder = null;
        rec.stream = null;
        updateRecUI(false);
        toast('Could not start recording.', 'error');

    } finally {
        rec.starting = false;
    }
}

function resetComposerState() {
    stopRecording('cancel');
    clearPending();
    clearReply();
    setGiftMode(false);
}

/* -------------------- Send messages -------------------- */

/* One atomic batch, no reads and no SDK transaction retries:
   - the message (and media) document ids are generated up front, so a
     commit can never create a duplicate;
   - unread counters use increment(), so concurrent senders cannot lose counts;
   - the sender's own counter is reset to 0 in the same write. */
async function deliver(body, att) {
    const conv = getConv(state.activeConvId);

    if (!conv || state.sending) return false;

    if (conv.type === 'dm' && state.blocked.has(conv.other_user_id)) {
        toast('You cannot message this user.', 'error');
        return false;
    }

    const me = state.me.id;

    if (!conv.memberIds?.includes(me)) {
        toast('You are no longer a member of this chat.', 'error');
        return false;
    }

    state.sending = true;
    $('#btn-send').disabled = true;

    const reply = state.replyTo;

    try {
        let mediaData = null;

        if (att) {
            mediaData = await blobToBase64(att.blob);

            if (mediaData.length > MAX_MEDIA_CHARS) {
                throw new Error('TOO_BIG');
            }
        }

        const convRef = doc(db, 'conversations', conv.id);

        const messageRef = doc(collection(
            db,
            'conversations',
            conv.id,
            'messages'
        ));

        const gift = giftMode;
        const lastMessage = gift
            ? '🎁 A wrapped gift'
            : body || (att ? attachmentLabel(att) : '');

        const payload = {
            senderId: me,
            body,
            createdAt: serverTimestamp(),
            readBy: [me]
        };

        if (gift) payload.gift = true;

        if (reply) {
            payload.replyTo = {
                id: reply.id,
                senderId: reply.senderId,
                preview: reply.preview
            };
        }

        const batch = writeBatch(db);

        if (att) {
            payload.attachment = {
                kind: att.kind,
                name: att.name,
                mime: att.mime,
                size: att.size,
                duration: att.duration || 0
            };

            batch.set(doc(db, 'conversations', conv.id, 'media', messageRef.id), {
                senderId: me,
                data: mediaData,
                createdAt: serverTimestamp()
            });

            /* Cache BEFORE committing: the local snapshot renders the message
               immediately and must not fetch our own media back from the server. */
            primeMedia(`${conv.id}/${messageRef.id}`, att.blob);
        }

        batch.set(messageRef, payload);

        const convUpdate = {
            lastMessage,
            lastMessageAt: serverTimestamp(),
            lastSenderId: me,
            [`unreadCounts.${me}`]: 0
        };

        for (const uid of conv.memberIds) {
            if (uid !== me) convUpdate[`unreadCounts.${uid}`] = increment(1);
        }

        batch.update(convRef, convUpdate);

        const commit = batch.commit();
        commit.catch(() => { /* handled below */ });

        const outcome = await Promise.race([
            commit.then(() => 'ok'),
            new Promise(resolve => setTimeout(() => resolve('timeout'), SEND_TIMEOUT))
        ]);

        if (outcome === 'timeout') {
            /* The SDK keeps the write queued. Treat it as sent so the user does not
               resend it (which would create a duplicate), and report a late failure. */
            commit.then(
                () => quotaRecovered(),
                error => {
                    if (!noteQuotaError(error)) {
                        console.error(error);
                        toast('A queued message could not be sent.', 'error');
                    }
                }
            );

            toast('Still sending… it will be delivered when Firebase responds. Please do not resend.');
        } else {
            quotaRecovered();
        }

        clearReply();
        setGiftMode(false);

        return true;

    } catch (error) {
        console.error(error);

        if (error.message === 'TOO_BIG') {
            toast('That file is too large to send.', 'error');
        } else if (noteQuotaError(error)) {
            toast('Message not sent: the free Firebase daily limit was reached.', 'error');
        } else {
            toast('Message could not be sent.', 'error');
        }

        return false;

    } finally {
        state.sending = false;
        $('#btn-send').disabled = false;
        updateComposer();
    }
}

async function sendMessage(event) {
    event.preventDefault();

    if (rec.recorder) return;

    const input = $('#composer-input');
    const body = cleanText(input.value, MAX_MESSAGE_LEN);
    const att = state.pending;

    if (!body && !att) return;

    const convId = state.activeConvId;
    const ok = await deliver(body, att);
    if (!ok) return;

    drafts.delete(convId);
    if (state.activeConvId !== convId) return;

    input.value = '';
    autosize(input);
    clearPending();

    await setTypingStatus(false);
}

function autosize(textarea) {
    textarea.style.height = 'auto';
    textarea.style.height = `${Math.min(textarea.scrollHeight, 140)}px`;
}

/* -------------------- Live subscriptions -------------------- */

/* Creates the conversation and request listeners (once per session).
   Resolves after the first conversations snapshot; rejects if it fails. */
function subscribeRealtime() {
    const me = state.me.id;

    return new Promise((resolve, reject) => {
        let first = true;

        const finishFirst = error => {
            if (!first) return;
            first = false;

            if (error) reject(error);
            else resolve();
        };

        const conversationsUnsub = onSnapshot(
            query(
                collection(db, 'conversations'),
                where('memberIds', 'array-contains', me),
                limit(100)
            ),

            async snapshot => {
                try {
                    countSnapshot('listener: conversations', snapshot);

                    const activeId = state.activeConvId;

                    state.conversations = snapshot.docs.map(d =>
                        normalizeConversation(d, me)
                    );

                    sortConversations();

                    /* Only DM partners need a profile (for the photo). Group names come
                       from memberUsernames; group members load when the group is opened. */
                    await ensureProfiles(
                        state.conversations
                            .filter(c => c.type === 'dm')
                            .map(c => c.other_user_id)
                    );

                    if (state.me?.id !== me) return;

                    /* Keep the open chat's unread counter at zero while it is visible. */
                    const open = getConv(state.activeConvId);

                    if (open && open.unread > 0 && document.visibilityState === 'visible') {
                        unreadToClear.add(open.id);
                        open.unread = 0;
                        scheduleReadFlush(READ_FLUSH_DELAY);
                    }

                    renderConversations();
                    updateBadges();

                    if (pendingOpenId && getConv(pendingOpenId)) {
                        const id = pendingOpenId;

                        pendingOpenId = null;
                        clearTimeout(pendingOpenTimer);

                        switchTab('chats');
                        openConversation(id);
                    }

                    if (activeId && !getConv(activeId)) {
                        $('#dlg-group-info').close();
                        showEmpty();
                        return;
                    }

                    if (state.activeConvId) {
                        updateChatHeader();
                        updateComposer();

                        const current = getConv(state.activeConvId);

                        if (current?.type === 'group') {
                            await loadGroupMembers(current.id);

                            if (state.me?.id !== me) return;

                            if ($('#dlg-group-info').open) renderGroupInfo();
                        }
                    }

                } finally {
                    finishFirst();
                }
            },

            error => {
                if (!noteQuotaError(error)) console.error('Conversation listener:', error);
                finishFirst(error);
            }
        );

        state.unsubscribers.push(conversationsUnsub);

        const incomingUnsub = onSnapshot(
            query(
                collection(db, 'dmRequests'),
                where('toUid', '==', me),
                where('status', '==', 'pending'),
                limit(100)
            ),
            snapshot => {
                if (state.me?.id !== me) return;

                countSnapshot('listener: incoming requests', snapshot);

                incomingDocs = snapshot.docs.map(d => ({
                    id: d.id,
                    ...d.data({ serverTimestamps: 'estimate' })
                }));

                afterRequestsChanged().catch(console.error);
            },
            error => {
                if (!noteQuotaError(error)) console.error('Incoming requests listener:', error);
            }
        );

        const outgoingUnsub = onSnapshot(
            query(
                collection(db, 'dmRequests'),
                where('fromUid', '==', me),
                limit(100)
            ),
            snapshot => {
                if (state.me?.id !== me) return;

                countSnapshot('listener: outgoing requests', snapshot);

                outgoingDocs = snapshot.docs.map(d => ({
                    id: d.id,
                    ...d.data({ serverTimestamps: 'estimate' })
                }));

                afterRequestsChanged().catch(console.error);
            },
            error => {
                if (!noteQuotaError(error)) console.error('Outgoing requests listener:', error);
            }
        );

        state.unsubscribers.push(incomingUnsub, outgoingUnsub);
    });
}

/* The single source for the open chat: its first snapshot builds the view,
   later snapshots merge into it. There is no separate initial getDocs. */
function subscribeMessages(convId) {
    const messagesQuery = query(
        collection(db, 'conversations', convId, 'messages'),
        orderBy('createdAt', 'desc'),
        limit(PAGE_SIZE)
    );

    state.messageUnsub = onSnapshot(
        messagesQuery,

        snapshot => {
            if (state.activeConvId !== convId) return;

            const rows = snapshot.docs
                .map(d => mapMessage(d.id, d.data({ serverTimestamps: 'estimate' }), convId))
                .reverse();

            countSnapshot('listener: open chat messages', snapshot);

            const bucket = state.msgs.get(convId);
            const firstLoad = !bucket;

            const previousIds = new Set(bucket?.items.map(m => m.id) || []);

            const box = $('#message-list');

            const nearBottom =
                box.scrollHeight - box.scrollTop - box.clientHeight < 140;

            const latestIds = new Set(rows.map(m => m.id));

            const olderMessages = (bucket?.items || [])
                .filter(m => !latestIds.has(m.id));

            rows.forEach(m => state.seen.add(m.id));

            const merged = [...olderMessages, ...rows];

            merged.sort((a, b) =>
                dateValue(a.created_at) - dateValue(b.created_at)
            );

            state.msgs.set(convId, {
                items: merged,
                hasMore: bucket ? bucket.hasMore : snapshot.size >= PAGE_SIZE,
                cursor: bucket
                    ? bucket.cursor
                    : (snapshot.docs.length
                        ? snapshot.docs[snapshot.docs.length - 1]
                        : null)
            });

            renderMessages();

            const newOwnMessage = rows.some(m =>
                !previousIds.has(m.id) && m.sender_id === state.me.id
            );

            if (firstLoad || nearBottom || newOwnMessage) {
                scrollToBottom();
            }

            quotaRecovered();
            scheduleReadFlush(READ_FLUSH_DELAY);
        },

        error => {
            if (noteQuotaError(error)) return;

            console.error('Message listener:', error);
            toast('Could not sync messages.', 'error');
        }
    );
}

/* -------------------- Typing indicators -------------------- */

function stopTypingListeners() {
    state.typingUnsubs.forEach(unsub => {
        try {
            unsub();
        } catch (error) {
            console.error('Typing listener cleanup:', error);
        }
    });

    state.typingUnsubs = [];
    state.typingUsers.clear();

    if (state.typingTimer) {
        clearTimeout(state.typingTimer);
        state.typingTimer = null;
    }

    state.typingActive = false;
}

function clearTypingStatus(convId = state.activeConvId) {
    if (!state.me || !convId) return;

    const typingRef = ref(
        rtdb,
        `typing/${convId}/${state.me.id}`
    );

    set(typingRef, {
        isTyping: false,
        lastChanged: Date.now()
    }).catch(error => {
        console.error('Clear typing status:', error);
    });
}

async function setTypingStatus(isTyping) {
    const convId = state.activeConvId;
    const uid = state.me?.id;

    if (!convId || !uid) return;

    const typingRef = ref(rtdb, `typing/${convId}/${uid}`);

    if (!isTyping) {
        /* Nothing to clear: avoids a database write on every empty keystroke. */
        if (!state.typingActive && !state.typingTimer) return;

        if (state.typingTimer) {
            clearTimeout(state.typingTimer);
            state.typingTimer = null;
        }

        state.typingActive = false;

        try {
            await set(typingRef, {
                isTyping: false,
                lastChanged: Date.now()
            });
        } catch (error) {
            console.error('Clear typing status:', error);
        }

        return;
    }

    if (!state.typingActive) {
        state.typingActive = true;

        try {
            await onDisconnect(typingRef).set({
                isTyping: false,
                lastChanged: rtdbServerTimestamp()
            });

            if (state.activeConvId !== convId || state.me?.id !== uid) return;

            await set(typingRef, {
                isTyping: true,
                lastChanged: Date.now()
            });

        } catch (error) {
            console.error('Typing update:', error);
            state.typingActive = false;
        }
    }

    if (state.typingTimer) {
        clearTimeout(state.typingTimer);
    }

    state.typingTimer = setTimeout(() => {
        if (state.activeConvId === convId) {
            setTypingStatus(false);
        }
    }, TYPING_TIMEOUT);
}

function subscribeTyping(convId) {
    stopTypingListeners();

    const conv = getConv(convId);
    if (!conv) return;

    const otherIds = (conv.memberIds || []).filter(uid => uid !== state.me.id);

    otherIds.forEach(uid => {
        const typingRef = ref(rtdb, `typing/${convId}/${uid}`);

        const unsub = onValue(
            typingRef,
            snapshot => {
                if (state.activeConvId !== convId) return;

                const data = snapshot.val();

                if (data?.isTyping === true) {
                    state.typingUsers.add(uid);
                } else {
                    state.typingUsers.delete(uid);
                }

                updateChatHeader();
            },
            error => console.error('Typing listener:', error)
        );

        state.typingUnsubs.push(unsub);
    });
}

/* -------------------- Presence -------------------- */

/* Coalesces bursts of presence changes into one render. Profiles of online users
   are fetched only while the People tab is open (the only place that lists them). */
function schedulePresenceRender() {
    clearTimeout(presenceTimer);

    presenceTimer = setTimeout(async () => {
        const uid = state.me?.id;
        if (!uid) return;

        if (state.tab === 'people') {
            await ensureProfiles(
                [...state.online].filter(id => id !== uid).slice(0, 100)
            );

            if (state.me?.id !== uid) return;
        }

        renderOnlineList();
        renderConversations();
        updateChatHeader();

        /* Re-render the profile page only if the viewed person's status changed,
           so a note being typed there is not wiped by unrelated presence events. */
        if (state.activeProfileId) {
            const nowOnline = state.online.has(state.activeProfileId);

            if (nowOnline !== shownProfileOnline) refreshProfileView();
        }
    }, 300);
}

function startPresence() {
    const uid = state.me.id;

    const connectedRef = ref(rtdb, '.info/connected');
    const myStatusRef = ref(rtdb, `status/${uid}`);

    const connectedUnsub = onValue(
        connectedRef,
        async snapshot => {
            if (snapshot.val() !== true) return;
            if (state.me?.id !== uid) return;

            try {
                await onDisconnect(myStatusRef).set({
                    state: 'offline',
                    lastChanged: rtdbServerTimestamp()
                });

                if (state.me?.id !== uid) return;

                await set(myStatusRef, {
                    state: 'online',
                    lastChanged: rtdbServerTimestamp()
                });

            } catch (error) {
                console.error('Presence update:', error);
            }
        }
    );

    state.unsubscribers.push(connectedUnsub);

    state.presenceUnsub = onValue(
        ref(rtdb, 'status'),

        snapshot => {
            if (state.me?.id !== uid) return;

            const data = snapshot.val() || {};

            state.online = new Set(
                Object.entries(data)
                    .filter(([, value]) => value?.state === 'online')
                    .map(([id]) => id)
            );

            schedulePresenceRender();
        },

        error => console.error('Presence listener:', error)
    );
}

/* -------------------- DM requests -------------------- */

/* The optional note is stored in up to 3 fixed slots (m1-m3) under the request.
   The recipient can read it before accepting; nothing records whether they did,
   so the sender never learns if it was viewed. */
async function sendRequest(userId, text = '') {
    if (!userId || userId === state.me.id || requestBusy) return;

    if (state.blocked.has(userId)) {
        return toast('Unblock this user before sending a request.', 'error');
    }

    const note = cleanText(text, MAX_NOTE_LEN);
    const id = `${state.me.id}_${userId}`;

    requestBusy = true;

    try {
        const requestRef = doc(db, 'dmRequests', id);
        const reverseRef = doc(db, 'dmRequests', `${userId}_${state.me.id}`);

        const slots = ['m1', 'm2', 'm3'].map(slot =>
            doc(db, 'dmRequests', id, 'messages', slot)
        );

        await runTransaction(db, async transaction => {
            /* Slot documents are only read when there is a note to store. */
            const reads = [
                transaction.get(requestRef),
                transaction.get(reverseRef)
            ];

            if (note) slots.forEach(slotRef => reads.push(transaction.get(slotRef)));

            const [existing, reverse, ...slotSnaps] = await Promise.all(reads);
            countReads('transaction: send request', reads.length);

            if (reverse.exists() && reverse.data().status === 'pending') {
                throw new Error(
                    'This person has already requested to message you.'
                );
            }

            if (existing.exists()) {
                const status = existing.data().status;

                if (status === 'pending') {
                    throw new Error('You already sent a request.');
                }

                if (status === 'accepted') {
                    throw new Error('You are already connected.');
                }

                /* A declined request can be re-sent: it is an update, not a create. */
                transaction.update(requestRef, {
                    status: 'pending',
                    updatedAt: serverTimestamp()
                });
            } else {
                transaction.set(requestRef, {
                    fromUid: state.me.id,
                    toUid: userId,
                    status: 'pending',
                    createdAt: serverTimestamp(),
                    updatedAt: serverTimestamp()
                });
            }

            if (note) {
                const free = slotSnaps.findIndex(snap => !snap.exists());

                if (free !== -1) {
                    transaction.set(slots[free], {
                        senderId: state.me.id,
                        body: note,
                        createdAt: serverTimestamp()
                    });
                }
            }
        }, { maxAttempts: 2 });

        noteDrafts.delete(userId);

        toast('Request sent');

        /* No reload: the outgoing-requests listener delivers the new request. */

    } catch (error) {
        console.error(error);

        if (noteQuotaError(error)) {
            toast('Firebase daily limit reached. Please try again later.', 'error');
        } else {
            toast(error.message || 'Could not send request.', 'error');
        }

    } finally {
        requestBusy = false;
    }
}

async function respondRequest(requestId, accept) {
    if (respondBusy.has(requestId)) return;

    respondBusy.add(requestId);
    renderRequests();

    const requestRef = doc(db, 'dmRequests', requestId);

    try {
        /* Usernames come from the cache (already loaded for the requests list),
           so the transaction does not need to read two extra profile documents. */
        const local = incomingDocs.find(r => r.id === requestId);

        if (accept && local) await ensureProfiles([local.fromUid]);

        let conversationId = null;

        await runTransaction(db, async transaction => {
            const requestSnap = await transaction.get(requestRef);
            countReads('transaction: respond request');

            if (!requestSnap.exists()) {
                throw new Error('Request not found.');
            }

            const request = requestSnap.data();

            if (request.toUid !== state.me.id || request.status !== 'pending') {
                throw new Error('This request is no longer available.');
            }

            let conversationRef = null;
            let conversationData = null;

            if (accept) {
                const members = [request.fromUid, request.toUid].sort();

                conversationId = `dm_${members[0]}_${members[1]}`;

                conversationRef = doc(db, 'conversations', conversationId);

                const existing = await transaction.get(conversationRef);
                countReads('transaction: respond request');

                if (!existing.exists()) {
                    const nameOf = uid =>
                        state.profiles.get(uid)?.username ||
                        usernameHints.get(uid) ||
                        'Unknown';

                    conversationData = {
                        type: 'dm',
                        memberIds: members,

                        memberUsernames: {
                            [request.fromUid]: nameOf(request.fromUid),
                            [request.toUid]: nameOf(request.toUid)
                        },

                        unreadCounts: {
                            [request.fromUid]: 0,
                            [request.toUid]: 0
                        },

                        createdAt: serverTimestamp(),
                        lastMessage: '',
                        lastSenderId: ''
                    };
                }
            }

            transaction.update(requestRef, {
                status: accept ? 'accepted' : 'declined',
                updatedAt: serverTimestamp()
            });

            if (conversationData) {
                transaction.set(conversationRef, conversationData);
            }
        }, { maxAttempts: 2 });

        /* Listeners deliver the updated requests and the new conversation. */
        if (accept && conversationId) {
            if (getConv(conversationId)) {
                switchTab('chats');
                await openConversation(conversationId);
            } else {
                setPendingOpen(conversationId);
            }
        }

    } catch (error) {
        console.error(error);

        if (noteQuotaError(error)) {
            toast('Firebase daily limit reached. Please try again later.', 'error');
        } else {
            toast(error.message || 'Could not update request.', 'error');
        }

    } finally {
        respondBusy.delete(requestId);
        renderRequests();
    }
}

/* Opens a conversation as soon as the conversations listener delivers it. */
function setPendingOpen(id) {
    pendingOpenId = id;

    clearTimeout(pendingOpenTimer);

    pendingOpenTimer = setTimeout(() => {
        if (pendingOpenId === id) pendingOpenId = null;
    }, 15000);
}

/* -------------------- Profiles, blocking, reporting -------------------- */

async function openProfile(userId) {
    stopMessageListener();
    resetComposerState();

    state.activeConvId = null;
    state.activeProfileId = userId;
    state.profileView = null;

    showView('profile');
    renderConversations();

    $('#profile-body').replaceChildren(
        el('p', { class: 'empty-note', text: 'Loading…' })
    );

    try {
        const cached = userId === state.me.id
            ? state.me
            : state.profiles.get(userId);

        const fresh = cached &&
            (userId === state.me.id ||
                Date.now() - (profileFetchedAt.get(userId) || 0) < PROFILE_TTL);

        let profile = null;

        if (fresh) {
            profile = { ...cached, id: userId };
        } else {
            try {
                const snap = await getDoc(doc(db, 'users', userId));
                countReads('getDoc: profile view');

                if (state.activeProfileId !== userId) return;

                if (!snap.exists()) {
                    $('#profile-body').replaceChildren(
                        el('p', { class: 'empty-note', text: 'User not found.' })
                    );
                    return;
                }

                profile = { id: userId, ...snap.data() };

            } catch (error) {
                /* Fall back to a (possibly stale) cached copy instead of failing. */
                if (!cached) throw error;

                noteQuotaError(error);
                profile = { ...cached, id: userId };
            }
        }

        if (state.activeProfileId !== userId) return;

        cacheProfile(profile);
        state.profileView = profile;

        renderProfile(profile);

    } catch (error) {
        failToast(error, 'Could not load profile.');
    }
}

function refreshProfileView() {
    if (state.me && state.activeProfileId && state.profileView) {
        renderProfile(state.profileView);
    }
}

function renderProfile(profile) {
    const body = $('#profile-body');
    body.replaceChildren();

    const isMe = profile.id === state.me.id;
    const online = isMe || state.online.has(profile.id);

    shownProfileOnline = state.online.has(profile.id);

    body.append(
        avatar(profile.username, {
            size: 'lg',
            online,
            photo: isMe ? state.me.photo : profile.photo
        }),

        el('h2', { class: 'profile-name', text: profile.username }),

        el('p', {
            class: 'profile-status',
            text: online ? 'Online' : 'Offline'
        }),

        el('p', {
            class: `profile-bio${profile.bio ? '' : ' muted'}`,
            text: profile.bio || 'No bio yet.'
        })
    );

    const actions = el('div', { class: 'profile-actions' });

    if (isMe) {
        actions.append(btn('Edit profile', 'primary', () => {
            switchTab('me');
            showEmpty();
        }));

    } else {
        const dm = findDM(profile.id);

        const incoming = state.incoming.find(r => r.fromUid === profile.id);

        const outgoing = state.outgoing.find(
            r => r.toUid === profile.id && r.status === 'pending'
        );

        const blocked = state.blocked.has(profile.id);

        if (dm) {
            actions.append(btn('Open chat', 'primary', () => {
                switchTab('chats');
                openConversation(dm.id);
            }));

        } else if (!blocked && incoming) {
            actions.append(
                btn('Accept request', 'primary',
                    () => respondRequest(incoming.id, true)),
                btn('Decline', '',
                    () => respondRequest(incoming.id, false))
            );

        } else if (!blocked && outgoing) {
            actions.append(btn('Request sent', '', null, true));

        } else if (!blocked) {
            /* The draft survives re-renders (presence updates redraw this view). */
            const note = el('textarea', {
                class: 'request-note',
                rows: '3',
                maxlength: String(MAX_NOTE_LEN),
                placeholder:
                    "Add a message (optional). They can read it now, but you won't see if they did until they accept.",
                'aria-label': 'Message request note'
            });

            note.value = noteDrafts.get(profile.id) || '';

            note.addEventListener('input', () => {
                noteDrafts.set(profile.id, note.value);
            });

            body.append(note);

            actions.append(btn('Send message request', 'primary',
                () => sendRequest(profile.id, note.value)));
        }

        actions.append(
            blocked
                ? btn('Unblock', '', () => unblockUser(profile.id))
                : btn('Block', '',
                    () => blockUser(profile.id, profile.username))
        );

        actions.append(btn('Report', '',
            () => openReport(profile.id, profile.username)));
    }

    body.append(actions);
}

async function blockUser(userId, username) {
    const ok = await confirmDialog({
        title: `Block ${username}?`,
        text: "They won't be able to message you or send you requests.",
        okLabel: 'Block',
        danger: true
    });

    if (!ok) return;

    try {
        await setDoc(
            doc(db, 'users', state.me.id, 'blocked', userId),
            { createdAt: serverTimestamp() }
        );

        state.blocked.add(userId);

        toast(`${username} blocked`);

        /* Local filter of the request snapshots: no extra queries. */
        rebuildRequests();
        updateComposer();

    } catch (error) {
        failToast(error, 'Could not block this user.');
    }
}

async function unblockUser(userId) {
    try {
        await deleteDoc(doc(db, 'users', state.me.id, 'blocked', userId));

        state.blocked.delete(userId);

        toast('User unblocked');

        rebuildRequests();
        updateComposer();

    } catch (error) {
        failToast(error, 'Could not unblock this user.');
    }
}

function openReport(userId, username) {
    state.reportTarget = userId;

    $('#report-target').textContent = username;
    $('#report-reason').value = 'spam';
    $('#report-details').value = '';
    $('#report-error').textContent = '';

    $('#dlg-report').showModal();
}

async function submitReport(event) {
    event.preventDefault();

    const reason = $('#report-reason').value;
    const details = cleanText($('#report-details').value, 500);

    const submit = $('#btn-report-submit');
    submit.disabled = true;

    try {
        await addDoc(collection(db, 'reports'), {
            reporterUid: state.me.id,
            reportedUid: state.reportTarget,
            reason,
            details,
            createdAt: serverTimestamp()
        });

        $('#dlg-report').close();
        toast('Report submitted. Thank you.');

    } catch (error) {
        console.error(error);

        $('#report-error').textContent = noteQuotaError(error)
            ? 'The free Firebase daily limit was reached. Please try again later.'
            : 'Could not submit the report. Please try again.';

    } finally {
        submit.disabled = false;
    }
}

async function saveBio() {
    const bio = cleanText($('#me-bio').value, MAX_BIO_LEN);

    const button = $('#btn-save-bio');
    button.disabled = true;

    try {
        if (bio !== (state.me.bio || '')) {
            await updateDoc(doc(db, 'users', state.me.id), { bio });

            state.me.bio = bio;
            cacheProfile(state.me);
        }

        $('#me-bio').value = bio;
        $('#bio-count').textContent = `${bio.length}/${MAX_BIO_LEN}`;

        toast('Profile saved');

    } catch (error) {
        failToast(error, 'Could not save your bio.');

    } finally {
        button.disabled = false;
    }
}

/* ----- profile photo ----- */

function refreshAvatars() {
    renderMe();
    renderConversations();
    renderOnlineList();

    if (state.activeConvId) updateChatHeader();

    refreshProfileView();
}

async function onPhotoPicked(event) {
    const file = event.target.files?.[0];
    event.target.value = '';

    if (!file || !state.me) return;

    if (!file.type.startsWith('image/')) {
        toast('Choose an image file.', 'error');
        return;
    }

    const button = $('#btn-change-photo');
    button.disabled = true;

    try {
        const photo = await makeAvatarData(file);

        await updateDoc(doc(db, 'users', state.me.id), { photo });

        state.me.photo = photo;
        cacheProfile(state.me);

        refreshAvatars();
        toast('Profile photo updated');

    } catch (error) {
        failToast(error, 'Could not update your photo.');

    } finally {
        button.disabled = false;
    }
}

async function removePhoto() {
    if (!state.me?.photo) return;

    try {
        await updateDoc(doc(db, 'users', state.me.id), { photo: '' });

        state.me.photo = '';
        cacheProfile(state.me);

        refreshAvatars();
        toast('Profile photo removed');

    } catch (error) {
        failToast(error, 'Could not remove your photo.');
    }
}

/* -------------------- Groups -------------------- */

function getContacts() {
    return state.conversations
        .filter(c =>
            c.type === 'dm' &&
            c.other_user_id &&
            !state.blocked.has(c.other_user_id)
        )
        .map(c => ({
            id: c.other_user_id,
            username: c.other_username
        }))
        .sort((a, b) => a.username.localeCompare(b.username));
}

function openGroupDialog() {
    const box = $('#group-contacts');
    box.replaceChildren();

    const contacts = getContacts();

    if (!contacts.length) {
        box.append(el('p', {
            class: 'muted small',
            text: 'No contacts yet. Create the group now and add people later.'
        }));
    }

    contacts.forEach(contact => {
        box.append(el('label', { class: 'check' },
            el('input', { type: 'checkbox', value: contact.id }),
            el('span', { text: contact.username })
        ));
    });

    $('#group-name').value = '';
    $('#group-error').textContent = '';

    $('#dlg-group').showModal();
    $('#group-name').focus();
}

async function submitGroup(event) {
    event.preventDefault();

    const name = cleanText($('#group-name').value, 50);

    if (!name) {
        $('#group-error').textContent = 'Please enter a group name.';
        return;
    }

    const selected = $$('#group-contacts input:checked')
        .map(input => input.value);

    const memberIds = [...new Set([state.me.id, ...selected])];

    const button = $('#btn-group-create');
    button.disabled = true;

    try {
        const groupRef = doc(collection(db, 'conversations'));

        const memberUsernames = {};

        /* Cached for everyone in the contact list; no reads in the normal case. */
        await ensureProfiles(memberIds);

        memberIds.forEach(uid => {
            memberUsernames[uid] = usernameOf(uid);
        });

        /* The conversations listener delivers the new group; open it when it arrives. */
        setPendingOpen(groupRef.id);

        try {
            await setDoc(groupRef, {
                type: 'group',
                name,
                memberIds,
                memberUsernames,
                adminUid: state.me.id,

                unreadCounts: Object.fromEntries(memberIds.map(id => [id, 0])),

                createdAt: serverTimestamp(),
                lastMessage: '',
                lastSenderId: ''
            });
        } catch (error) {
            pendingOpenId = null;
            throw error;
        }

        $('#dlg-group').close();

    } catch (error) {
        console.error(error);

        $('#group-error').textContent = noteQuotaError(error)
            ? 'The free Firebase daily limit was reached. Please try again later.'
            : 'Could not create the group. Check your database rules.';

    } finally {
        button.disabled = false;
    }
}

async function openGroupInfo() {
    const conv = getConv(state.activeConvId);
    if (!conv) return;

    if (conv.type === 'dm') {
        openProfile(conv.other_user_id);
        return;
    }

    $('#info-error').textContent = '';

    await loadGroupMembers(conv.id);

    renderGroupInfo();
    $('#dlg-group-info').showModal();
}

function renderGroupInfo() {
    const conv = getConv(state.activeConvId);

    if (!conv || conv.type !== 'group') return;

    $('#info-title').textContent = conv.name;

    const ul = $('#info-members');
    ul.replaceChildren();

    const isAdmin = conv.adminUid === state.me.id;

    /* Name and image editor: admin only (enforced by the Firestore rules as well). */
    $('#info-edit-wrap').hidden = !isAdmin;

    if (isAdmin) {
        $('#info-avatar').replaceChildren(
            avatar(conv.name, { group: true, photo: conv.photo || '' })
        );

        if (document.activeElement !== $('#info-name')) {
            $('#info-name').value = conv.name || '';
        }

        $('#btn-info-photo-remove').hidden = !conv.photo;
    }

    for (const member of state.groupMembers) {
        const name = usernameOf(member.user_id);
        const isMe = member.user_id === state.me.id;

        ul.append(el('li', { class: 'row' },
            avatar(name, {
                uid: member.user_id,
                online: isMe ? true : state.online.has(member.user_id)
            }),

            el('span', { class: 'row-main' },
                el('span', {
                    class: 'row-title',
                    text: isMe ? `${name} (you)` : name
                })
            ),

            member.role === 'admin'
                ? el('span', { class: 'tag', text: 'admin' })
                : null
        ));
    }

    const memberIds = new Set(conv.memberIds || []);

    const candidates = getContacts().filter(c => !memberIds.has(c.id));

    $('#info-add-wrap').hidden = !(isAdmin && candidates.length);

    const select = $('#info-add-select');

    select.replaceChildren(
        ...candidates.map(c =>
            el('option', { value: c.id, text: c.username })
        )
    );
}

async function saveGroupName() {
    const conv = getConv(state.activeConvId);
    if (!conv || conv.type !== 'group' || conv.adminUid !== state.me.id) return;

    const name = cleanText($('#info-name').value, 50).replace(/\s+/g, ' ');

    if (!name) {
        $('#info-error').textContent = 'Group name cannot be empty.';
        return;
    }

    if (name === conv.name) return;

    const button = $('#btn-info-rename');
    button.disabled = true;

    try {
        await updateDoc(doc(db, 'conversations', conv.id), { name });

        $('#info-error').textContent = '';
        toast('Group name updated');

    } catch (error) {
        console.error(error);

        $('#info-error').textContent = noteQuotaError(error)
            ? 'The free Firebase daily limit was reached. Try again later.'
            : 'Could not rename the group.';

    } finally {
        button.disabled = false;
    }
}

async function setGroupPhoto(photo) {
    const conv = getConv(state.activeConvId);
    if (!conv || conv.type !== 'group' || conv.adminUid !== state.me.id) return;

    try {
        await updateDoc(doc(db, 'conversations', conv.id), { photo });

        $('#info-error').textContent = '';
        toast(photo ? 'Group image updated' : 'Group image removed');

    } catch (error) {
        console.error(error);

        $('#info-error').textContent = noteQuotaError(error)
            ? 'The free Firebase daily limit was reached. Try again later.'
            : 'Could not update the group image.';
    }
}

async function onGroupPhotoPicked(event) {
    const file = event.target.files?.[0];
    event.target.value = '';

    if (!file) return;

    if (!file.type.startsWith('image/')) {
        $('#info-error').textContent = 'Choose an image file.';
        return;
    }

    try {
        await setGroupPhoto(await makeAvatarData(file));
    } catch (error) {
        console.error(error);
        $('#info-error').textContent = 'That image is too large or unreadable.';
    }
}

async function addGroupMember() {
    const conv = getConv(state.activeConvId);
    const userId = $('#info-add-select').value;

    if (!conv || !userId || conv.adminUid !== state.me.id) return;

    try {
        await ensureProfiles([userId]);

        await updateDoc(doc(db, 'conversations', conv.id), {
            memberIds: arrayUnion(userId),
            [`memberUsernames.${userId}`]: usernameOf(userId),
            [`unreadCounts.${userId}`]: 0
        });

        /* The conversations listener refreshes the member list and header. */
        toast('Member added');

    } catch (error) {
        console.error(error);

        $('#info-error').textContent = noteQuotaError(error)
            ? 'The free Firebase daily limit was reached. Try again later.'
            : 'Could not add this member.';
    }
}

async function leaveGroup() {
    const conv = getConv(state.activeConvId);
    if (!conv) return;

    if (conv.adminUid === state.me.id) {
        $('#info-error').textContent =
            'The group admin cannot leave yet. Transfer admin ownership first.';
        return;
    }

    const ok = await confirmDialog({
        title: `Leave ${conv.name}?`,
        text: "You'll stop receiving messages from this group.",
        okLabel: 'Leave',
        danger: true
    });

    if (!ok) return;

    try {
        /* Stop listening to the group's messages before losing access to them. */
        stopMessageListener();

        await updateDoc(doc(db, 'conversations', conv.id), {
            memberIds: arrayRemove(state.me.id)
        });

        $('#dlg-group-info').close();

        state.msgs.delete(conv.id);

        showEmpty();

        /* The conversations listener drops the group from the list. */
        toast('You left the group');

    } catch (error) {
        console.error(error);

        $('#info-error').textContent = noteQuotaError(error)
            ? 'The free Firebase daily limit was reached. Try again later.'
            : 'Could not leave the group.';

        /* Re-attach the listeners if we are still in the chat. */
        if (state.activeConvId === conv.id && !state.messageUnsub) {
            subscribeMessages(conv.id);
            subscribeTyping(conv.id);
        }
    }
}

/* -------------------- Event wiring -------------------- */

function bindUI() {
    $('#tab-login').addEventListener('click', () => setAuthMode('login'));
    $('#tab-register').addEventListener('click', () => setAuthMode('register'));

    $('#auth-form').addEventListener('submit', submitAuth);

    $$('.tab').forEach(button => {
        button.addEventListener('click', () => switchTab(button.dataset.tab));
    });

    $('#btn-new-group').addEventListener('click', openGroupDialog);

    $('#search-input').addEventListener('input', onSearchInput);

    $('#me-bio').addEventListener('input', event => {
        $('#bio-count').textContent =
            `${event.target.value.length}/${MAX_BIO_LEN}`;
    });

    $('#btn-save-bio').addEventListener('click', saveBio);
    $('#btn-logout').addEventListener('click', logout);
    $('#btn-rename').addEventListener('click', changeUsername);
    $('#btn-gift').addEventListener('click', () => setGiftMode(!giftMode));
    $('#btn-copy').addEventListener('click', copyMessage);

    $('#btn-change-photo').addEventListener('click', () => $('#pfp-input').click());
    $('#pfp-input').addEventListener('change', onPhotoPicked);
    $('#btn-remove-photo').addEventListener('click', removePhoto);

    $('#btn-back-chat').addEventListener('click', showEmpty);
    $('#btn-back-profile').addEventListener('click', showEmpty);

    $('#btn-chat-info').addEventListener('click', openGroupInfo);
    $('#btn-chat-style').addEventListener('click', openStyleDialog);
    $('#btn-style-reset').addEventListener('click', resetChatSettings);

    $('#composer-form').addEventListener('submit', sendMessage);

    /* attachments, replies, voice */
    $('#btn-attach').addEventListener('click', () => $('#file-input').click());
    $('#file-input').addEventListener('change', onFilePicked);
    $('#btn-attach-remove').addEventListener('click', clearPending);
    $('#btn-reply-cancel').addEventListener('click', clearReply);

    $('#btn-mic').addEventListener('click', startRecording);
    $('#btn-rec-cancel').addEventListener('click', () => stopRecording('cancel'));
    $('#btn-rec-send').addEventListener('click', () => stopRecording('send'));

    if (!navigator.mediaDevices?.getUserMedia || typeof MediaRecorder === 'undefined') {
        $('#btn-mic').hidden = true;
    }

    const input = $('#composer-input');

    input.addEventListener('input', () => {
        drafts.set(state.activeConvId, input.value);
        autosize(input);
        setTypingStatus(input.value.trim().length > 0);
    });

    input.addEventListener('keydown', event => {
        if (event.key === 'Escape' && state.replyTo) {
            clearReply();
            return;
        }

        if (
            event.key === 'Enter' &&
            !event.shiftKey &&
            !event.isComposing &&
            !window.matchMedia('(pointer: coarse)').matches
        ) {
            event.preventDefault();
            $('#composer-form').requestSubmit();
        }
    });

    $('#group-form').addEventListener('submit', submitGroup);
    $('#btn-info-add').addEventListener('click', addGroupMember);
    $('#btn-leave-group').addEventListener('click', leaveGroup);
    $('#report-form').addEventListener('submit', submitReport);

    /* group name + image (admin) */
    $('#btn-info-rename').addEventListener('click', saveGroupName);
    $('#info-name').addEventListener('keydown', event => {
        if (event.key === 'Enter') {
            event.preventDefault();
            saveGroupName();
        }
    });
    $('#btn-info-photo').addEventListener('click', () => $('#info-photo-input').click());
    $('#btn-info-photo-remove').addEventListener('click', () => setGroupPhoto(''));
    $('#info-photo-input').addEventListener('change', onGroupPhotoPicked);

    $$('dialog').forEach(dialog => {
        dialog.addEventListener('click', event => {
            if (event.target === dialog) dialog.close();
        });
    });

    $$('[data-close]').forEach(button => {
        button.addEventListener('click', () => {
            button.closest('dialog').close();
        });
    });

    document.addEventListener('visibilitychange', () => {
        if (document.visibilityState === 'visible') {
            if (state.me && state.activeConvId) {
                markRead(state.activeConvId);
            }
        } else {
            setTypingStatus(false);
        }
    });

    window.addEventListener('pagehide', () => {
        if (state.me && state.activeConvId && state.typingActive) {
            clearTypingStatus();
        }
    });
}

/* -------------------- Init -------------------- */

function init() {
    bindUI();
    setAuthMode('login');

    onAuthStateChanged(auth, async user => {
        if (authActionInProgress) return;

        if (user) {
            await startApp(user);
        } else {
            teardown();
        }
    });
}

init();
