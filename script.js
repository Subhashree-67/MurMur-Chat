
'use strict';

/* ============================================================
   MURMUR — Firebase client
   Firestore: profiles, requests, conversations, messages
   Realtime Database: online presence, typing indicators
   Features: read receipts, groups, blocking, reporting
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
    writeBatch, arrayUnion, arrayRemove, startAfter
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
    storageBucket: "murmur-chat-d5b28.firebasestorage.app",
    messagingSenderId: "372332234739",
    appId: "1:372332234739:web:6043e008a638755860b486",
    measurementId: "G-YXR5Q07PND"
};

const app = initializeApp(firebaseConfig);
const auth = getAuth(app);
const db = getFirestore(app);
const rtdb = getDatabase(app);

const PAGE_SIZE = 50;
const MAX_MESSAGE_LEN = 2000;
const MAX_BIO_LEN = 160;
const USERNAME_RE = /^[A-Za-z0-9_]{3,20}$/;
const TYPING_TIMEOUT = 1800;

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

    reportTarget: null,
    searchSeq: 0,
    sending: false
};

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

function cleanText(value, max) {
    return String(value ?? '')
        .replace(/[\u0000-\u001F\u007F\u200B-\u200F\u202A-\u202E\u2066-\u2069\uFEFF]/g, '')
        .normalize('NFC')
        .trim()
        .slice(0, max);
}

function usernameOf(uid) {
    return state.profiles.get(uid)?.username || 'unknown';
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

function cacheProfile(profile) {
    if (!profile?.id) return;

    state.profiles.set(profile.id, {
        ...(state.profiles.get(profile.id) || {}),
        ...profile
    });
}

async function ensureProfiles(ids) {
    const missing = [...new Set(ids)].filter(
        id => id && !state.profiles.has(id)
    );

    await Promise.all(missing.map(async id => {
        try {
            const snap = await getDoc(doc(db, 'users', id));
            if (snap.exists()) cacheProfile({ id, ...snap.data() });
        } catch (error) {
            console.error('Profile lookup:', error);
        }
    }));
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

function avatar(name, opts = {}) {
    const node = el('span', {
        class: `avatar${opts.size === 'lg' ? ' lg' : ''}`,
        'aria-hidden': 'true'
    }, opts.group ? '#' : (name || '?').charAt(0).toUpperCase());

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
    if (state.messageUnsub) {
        state.messageUnsub();
        state.messageUnsub = null;
    }

    stopTypingListeners();
    clearTypingStatus();
}

function showView(name) {
    $('#empty-state').hidden = name !== 'empty';
    $('#chat-view').hidden = name !== 'chat';
    $('#profile-view').hidden = name !== 'profile';
    $('#app').classList.toggle('show-main', name !== 'empty');
}

function showEmpty() {
    stopMessageListener();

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
                });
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

async function logout() {
    await signOut(auth);
}

/* -------------------- App lifecycle -------------------- */

async function startApp(user) {
    if (state.starting || state.me?.id === user.uid) return;

    state.starting = true;

    try {
        const snap = await getDoc(doc(db, 'users', user.uid));

        if (!snap.exists()) {
            throw new Error('Profile not found.');
        }

        state.me = {
            id: user.uid,
            ...snap.data()
        };

        cacheProfile(state.me);
        renderMe();

        await loadBlocks();
        await loadRequests();
        await loadConversations();

        subscribeRealtime();
        startPresence();

        $('#auth-password').value = '';
        $('#auth-confirm').value = '';

        showApp();
        switchTab('chats');
        showEmpty();

    } catch (error) {
        console.error('App startup:', error);

        setAuthError(
            'Could not load your account. Check your database rules.'
        );

        await signOut(auth);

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
    const oldUid = state.me?.id;

    clearListeners();

    if (oldUid) {
        set(ref(rtdb, `status/${oldUid}`), {
            state: 'offline',
            lastChanged: rtdbServerTimestamp()
        }).catch(() => { });
    }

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
        activeConvId: null,
        activeProfileId: null,
        profileView: null,
        groupMembers: [],
        typingUnsubs: [],
        typingUsers: new Set(),
        typingTimer: null,
        typingActive: false,
        reportTarget: null,
        sending: false
    });

    $$('#chat-list, #search-results, #online-list, #incoming-list, #outgoing-list, #message-list')
        .forEach(node => node.replaceChildren());

    $('#search-input').value = '';
    document.title = 'Murmur';

    setAuthMode('login');
    showAuth();
}

/* -------------------- Blocks and requests -------------------- */

async function loadBlocks() {
    const snap = await getDocs(
        collection(db, 'users', state.me.id, 'blocked')
    );

    state.blocked = new Set(snap.docs.map(d => d.id));
}

async function loadRequests() {
    const me = state.me.id;

    const [incomingSnap, outgoingSnap] = await Promise.all([
        getDocs(query(
            collection(db, 'dmRequests'),
            where('toUid', '==', me),
            where('status', '==', 'pending'),
            limit(100)
        )),
        getDocs(query(
            collection(db, 'dmRequests'),
            where('fromUid', '==', me),
            limit(100)
        ))
    ]);

    state.incoming = incomingSnap.docs
        .map(d => ({ id: d.id, ...d.data() }))
        .filter(r => !state.blocked.has(r.fromUid));

    state.outgoing = outgoingSnap.docs
        .map(d => ({ id: d.id, ...d.data() }))
        .filter(r => r.status !== 'accepted');

    await ensureProfiles([
        ...state.incoming.map(r => r.fromUid),
        ...state.outgoing.map(r => r.toUid)
    ]);

    renderRequests();
    updateBadges();
}

function normalizeConversation(d, me) {
    const data = d.data();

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

async function loadConversations() {
    const snap = await getDocs(query(
        collection(db, 'conversations'),
        where('memberIds', 'array-contains', state.me.id),
        limit(100)
    ));

    state.conversations = snap.docs.map(d =>
        normalizeConversation(d, state.me.id)
    );

    sortConversations();

    const ids = state.conversations.flatMap(c => c.memberIds || []);
    await ensureProfiles(ids);

    renderConversations();
    updateBadges();
}

/* -------------------- Messages and pagination -------------------- */

async function fetchMessages(convId, cursor = null) {
    const messagesRef = collection(
        db,
        'conversations',
        convId,
        'messages'
    );

    const constraints = [
        orderBy('createdAt', 'desc')
    ];

    if (cursor) {
        constraints.push(startAfter(cursor));
    }

    constraints.push(limit(PAGE_SIZE + 1));

    const snap = await getDocs(query(messagesRef, ...constraints));

    const hasMore = snap.docs.length > PAGE_SIZE;
    const pageDocs = snap.docs.slice(0, PAGE_SIZE);

    const nextCursor = pageDocs.length
        ? pageDocs[pageDocs.length - 1]
        : null;

    const rows = pageDocs
        .map(d => ({ id: d.id, ...d.data() }))
        .reverse();

    await ensureProfiles(rows.map(m => m.senderId));

    return {
        rows: rows.map(m => ({
            id: m.id,
            conversation_id: convId,
            sender_id: m.senderId,
            body: m.body,
            created_at: m.createdAt,
            readBy: Array.isArray(m.readBy) ? m.readBy : []
        })),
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

    $('#me-avatar').replaceChildren(
        avatar(state.me.username, {
            size: 'lg',
            online: true
        })
    );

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
                    online: isDM
                        ? state.online.has(conv.other_user_id)
                        : null
                }),
                el('span', { class: 'row-main' },
                    el('span', { class: 'row-top' },
                        el('span', {
                            class: 'row-title',
                            text: title
                        }),
                        el('time', {
                            class: 'row-time',
                            text: conv.last_at
                                ? fmtListTime(conv.last_at)
                                : ''
                        })
                    ),
                    el('span', { class: 'row-bottom' },
                        el('span', {
                            class: 'row-sub',
                            text: preview
                        }),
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
            avatar(name, { online }),
            el('span', { class: 'row-main' },
                el('span', {
                    class: 'row-title',
                    text: name
                }),
                el('span', {
                    class: 'row-sub',
                    text: subtitle || ''
                })
            )
        )
    );
}

function renderOnlineList() {
    const ul = $('#online-list');
    ul.replaceChildren();

    const ids = [...state.online]
        .filter(id => id !== state.me.id)
        .sort((a, b) =>
            usernameOf(a).localeCompare(usernameOf(b))
        );

    $('#online-count').textContent = ids.length
        ? `(${ids.length})`
        : '';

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

        incoming.append(el('li', { class: 'row' },
            avatar(name),
            el('span', { class: 'row-main' },
                el('button', {
                    class: 'link',
                    type: 'button',
                    text: name,
                    onclick: () => openProfile(request.fromUid)
                }),
                el('span', {
                    class: 'row-sub',
                    text: 'wants to message you'
                })
            ),
            el('span', { class: 'row-actions' },
                btn('Accept', 'small primary',
                    () => respondRequest(request.id, true)),
                btn('Decline', 'small',
                    () => respondRequest(request.id, false))
            )
        ));
    }

    const outgoing = $('#outgoing-list');
    outgoing.replaceChildren();

    $('#outgoing-empty').hidden = state.outgoing.length > 0;

    for (const request of state.outgoing) {
        const name = usernameOf(request.toUid);

        outgoing.append(el('li', { class: 'row' },
            avatar(name),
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
    const unread = state.conversations.reduce(
        (n, c) => n + c.unread,
        0
    );

    const requests = state.incoming.length;

    $('#badge-chats').hidden = unread === 0;
    $('#badge-chats').textContent =
        unread > 99 ? '99+' : String(unread);

    $('#badge-requests').hidden = requests === 0;
    $('#badge-requests').textContent =
        requests > 99 ? '99+' : String(requests);

    document.title = unread > 0
        ? `(${unread}) Murmur`
        : 'Murmur';
}

/* -------------------- User search -------------------- */

let searchTimer = null;

function onSearchInput() {
    clearTimeout(searchTimer);
    searchTimer = setTimeout(runSearch, 300);
}

async function runSearch() {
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

    try {
        const snap = await getDocs(query(
            collection(db, 'users'),
            where('usernameLower', '>=', term),
            where('usernameLower', '<=', term + '\uf8ff'),
            orderBy('usernameLower'),
            limit(20)
        ));

        if (seq !== state.searchSeq) return;

        const results = snap.docs
            .map(d => ({ id: d.id, ...d.data() }))
            .filter(p => p.id !== state.me.id);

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

    } catch (error) {
        console.error(error);
        toast('Search failed. Check Firestore rules.', 'error');
    }
}

/* -------------------- Conversation view -------------------- */

async function openConversation(id) {
    const conv = getConv(id);
    if (!conv) return;

    stopMessageListener();

    state.activeConvId = id;
    state.activeProfileId = null;
    state.profileView = null;
    state.groupMembers = [];
    state.typingUsers.clear();

    showView('chat');
    renderConversations();
    updateChatHeader();
    updateComposer();

    $('#message-list').replaceChildren(
        el('p', {
            class: 'empty-note',
            text: 'Loading…'
        })
    );

    try {
        const result = await fetchMessages(id);

        if (state.activeConvId !== id) return;

        result.rows.forEach(m => state.seen.add(m.id));

        state.msgs.set(id, {
            items: result.rows,
            hasMore: result.hasMore,
            cursor: result.cursor
        });

        renderMessages();
        scrollToBottom();

        subscribeMessages(id);
        subscribeTyping(id);

        await markRead(id);

        if (conv.type === 'group') {
            await loadGroupMembers(id);

            if (state.activeConvId === id) {
                updateChatHeader();
                renderGroupInfo();
            }
        }

    } catch (error) {
        console.error(error);
        toast('Could not load messages.', 'error');
        return;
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
            online: isDM
                ? state.online.has(conv.other_user_id)
                : null
        })
    );

    const typingNames = [...state.typingUsers]
        .map(uid => usernameOf(uid));

    if (typingNames.length === 1) {
        $('#chat-sub').textContent = isDM
            ? 'Typing…'
            : `${typingNames[0]} is typing…`;
    } else if (typingNames.length > 1) {
        $('#chat-sub').textContent =
            `${typingNames.length} people are typing…`;
    } else {
        $('#chat-sub').textContent = isDM
            ? (state.online.has(conv.other_user_id)
                ? 'Online'
                : 'Offline')
            : `${conv.memberIds?.length || 0} members`;
    }

    $('#btn-chat-info').textContent = isDM
        ? 'Profile'
        : 'Info';
}

function updateComposer() {
    const conv = getConv(state.activeConvId);
    if (!conv) return;

    const blocked = conv.type === 'dm' &&
        state.blocked.has(conv.other_user_id);

    $('#composer-note').hidden = !blocked;

    if (blocked) {
        $('#composer-note').textContent =
            `You blocked ${convTitle(conv)}. Unblock them from their profile to send messages.`;
    }

    $('#composer-input').disabled = blocked;
    $('#btn-send').disabled = blocked;
}

function renderMessages() {
    const box = $('#message-list');
    const conv = getConv(state.activeConvId);
    const bucket = state.msgs.get(state.activeConvId);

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
            class: `msg ${mine ? 'mine' : 'theirs'}${grouped ? ' grouped' : ''}`
        });

        if (!mine && conv.type === 'group' && !grouped) {
            row.append(el('div', {
                class: 'msg-author',
                text: usernameOf(message.sender_id)
            }));
        }

        row.append(el('div', { class: 'bubble' },
            el('span', {
                class: 'msg-text',
                text: message.body
            }),
            el('time', {
                class: 'msg-time',
                text: fmtClock(date)
            })
        ));

        box.append(row);

        if (mine) {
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

            row.append(el('span', {
                class: 'msg-receipt',
                text: receipt
            }));
        }

        lastSender = message.sender_id;
        lastTime = date.getTime();
    }
}

function scrollToBottom() {
    const box = $('#message-list');
    box.scrollTop = box.scrollHeight;
}

async function loadOlder() {
    const id = state.activeConvId;
    const bucket = state.msgs.get(id);

    if (!bucket?.items.length || !bucket.hasMore || !bucket.cursor) {
        return;
    }

    const box = $('#message-list');
    const oldHeight = box.scrollHeight;

    try {
        const result = await fetchMessages(id, bucket.cursor);

        if (state.activeConvId !== id) return;

        const existingIds = new Set(
            bucket.items.map(m => m.id)
        );

        const olderRows = result.rows.filter(
            m => !existingIds.has(m.id)
        );

        olderRows.forEach(m => state.seen.add(m.id));

        bucket.items = [...olderRows, ...bucket.items];
        bucket.hasMore = result.hasMore;
        bucket.cursor = result.cursor;

        renderMessages();

        box.scrollTop = box.scrollHeight - oldHeight;

        await markMessagesRead(id);

    } catch (error) {
        console.error(error);
        toast('Could not load earlier messages.', 'error');
    }
}

/* -------------------- Read receipts -------------------- */

async function markMessagesRead(convId) {
    const bucket = state.msgs.get(convId);

    if (!bucket || state.activeConvId !== convId) return;

    if (document.visibilityState !== 'visible') return;

    const unreadMessages = bucket.items.filter(message =>
        message.sender_id !== state.me.id &&
        !message.readBy?.includes(state.me.id)
    );

    await Promise.all(unreadMessages.map(async message => {
        try {
            await updateDoc(
                doc(
                    db,
                    'conversations',
                    convId,
                    'messages',
                    message.id
                ),
                {
                    readBy: arrayUnion(state.me.id)
                }
            );

        } catch (error) {
            console.error('Read receipt update:', error);
        }
    }));
}

async function markRead(convId) {
    const conv = getConv(convId);
    if (!conv) return;

    conv.unread = 0;

    renderConversations();
    updateBadges();

    try {
        await updateDoc(doc(db, 'conversations', convId), {
            [`unreadCounts.${state.me.id}`]: 0
        });

        await markMessagesRead(convId);

    } catch (error) {
        console.error('Mark read:', error);
    }
}

/* -------------------- Send messages -------------------- */

async function sendMessage(event) {
    event.preventDefault();

    const conv = getConv(state.activeConvId);
    const input = $('#composer-input');

    if (!conv || state.sending) return;

    const body = cleanText(input.value, MAX_MESSAGE_LEN);
    if (!body) return;

    if (
        conv.type === 'dm' &&
        state.blocked.has(conv.other_user_id)
    ) {
        return toast('You cannot message this user.', 'error');
    }

    state.sending = true;
    $('#btn-send').disabled = true;

    try {
        const convRef = doc(db, 'conversations', conv.id);

        const messageRef = doc(collection(
            db,
            'conversations',
            conv.id,
            'messages'
        ));

        await runTransaction(db, async transaction => {
            const snap = await transaction.get(convRef);

            if (!snap.exists()) {
                throw new Error('Conversation not found.');
            }

            const data = snap.data();

            if (!data.memberIds?.includes(state.me.id)) {
                throw new Error(
                    'You are no longer a member of this chat.'
                );
            }

            const unreadCounts = {
                ...(data.unreadCounts || {})
            };

            for (const uid of data.memberIds) {
                if (uid !== state.me.id) {
                    unreadCounts[uid] =
                        (unreadCounts[uid] || 0) + 1;
                }
            }

            unreadCounts[state.me.id] = 0;

            transaction.set(messageRef, {
                senderId: state.me.id,
                body,
                createdAt: serverTimestamp(),
                readBy: [state.me.id]
            });

            transaction.update(convRef, {
                lastMessage: body,
                lastMessageAt: serverTimestamp(),
                lastSenderId: state.me.id,
                unreadCounts
            });
        });

        input.value = '';
        autosize(input);

        await setTypingStatus(false);

    } catch (error) {
        console.error(error);
        toast('Message could not be sent.', 'error');

    } finally {
        state.sending = false;
        updateComposer();
    }
}

function autosize(textarea) {
    textarea.style.height = 'auto';
    textarea.style.height =
        `${Math.min(textarea.scrollHeight, 140)}px`;
}

/* -------------------- Live subscriptions -------------------- */

function subscribeRealtime() {
    const me = state.me.id;

    const conversationsUnsub = onSnapshot(
        query(
            collection(db, 'conversations'),
            where('memberIds', 'array-contains', me),
            limit(100)
        ),

        async snapshot => {
            const activeId = state.activeConvId;

            state.conversations = snapshot.docs.map(d =>
                normalizeConversation(d, me)
            );

            sortConversations();

            await ensureProfiles(
                state.conversations.flatMap(c => c.memberIds || [])
            );

            if (state.me?.id !== me) return;

            renderConversations();
            updateBadges();

            if (activeId && !getConv(activeId)) {
                showEmpty();
                return;
            }

            if (state.activeConvId) {
                updateChatHeader();
                updateComposer();
            }
        },

        error => console.error('Conversation listener:', error)
    );

    state.unsubscribers.push(conversationsUnsub);

    const incomingUnsub = onSnapshot(
        query(
            collection(db, 'dmRequests'),
            where('toUid', '==', me),
            where('status', '==', 'pending'),
            limit(100)
        ),
        () => loadRequests().catch(console.error)
    );

    const outgoingUnsub = onSnapshot(
        query(
            collection(db, 'dmRequests'),
            where('fromUid', '==', me),
            limit(100)
        ),
        () => loadRequests().catch(console.error)
    );

    state.unsubscribers.push(incomingUnsub, outgoingUnsub);
}

function subscribeMessages(convId) {
    stopMessageListener();

    const messagesQuery = query(
        collection(db, 'conversations', convId, 'messages'),
        orderBy('createdAt', 'desc'),
        limit(PAGE_SIZE)
    );

    state.messageUnsub = onSnapshot(
        messagesQuery,

        snapshot => {
            if (state.activeConvId !== convId) return;

            const rows = snapshot.docs.map(d => ({
                id: d.id,
                conversation_id: convId,
                sender_id: d.data().senderId,
                body: d.data().body,
                created_at: d.data().createdAt,
                readBy: Array.isArray(d.data().readBy)
                    ? d.data().readBy
                    : []
            })).reverse();

            const bucket = state.msgs.get(convId);

            const previousIds = new Set(
                bucket?.items.map(m => m.id) || []
            );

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
                hasMore: bucket?.hasMore ?? snapshot.size === PAGE_SIZE,
                cursor: bucket?.cursor ?? null
            });

            renderMessages();

            const newOwnMessage = rows.some(m =>
                !previousIds.has(m.id) &&
                m.sender_id === state.me.id
            );

            if (nearBottom || newOwnMessage) {
                scrollToBottom();
            }

            markMessagesRead(convId).catch(console.error);
        },

        error => {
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

function clearTypingStatus() {
    if (!state.me || !state.activeConvId) return;

    const typingRef = ref(
        rtdb,
        `typing/${state.activeConvId}/${state.me.id}`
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

    const typingRef = ref(
        rtdb,
        `typing/${convId}/${uid}`
    );

    if (!isTyping) {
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

            if (
                state.activeConvId !== convId ||
                state.me?.id !== uid
            ) return;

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

    const otherIds = (conv.memberIds || [])
        .filter(uid => uid !== state.me.id);

    otherIds.forEach(uid => {
        const typingRef = ref(
            rtdb,
            `typing/${convId}/${uid}`
        );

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

        async snapshot => {
            const data = snapshot.val() || {};

            state.online = new Set(
                Object.entries(data)
                    .filter(([, value]) =>
                        value?.state === 'online'
                    )
                    .map(([id]) => id)
            );

            await ensureProfiles([...state.online]);

            if (state.me?.id !== uid) return;

            renderOnlineList();
            renderConversations();
            updateChatHeader();
            refreshProfileView();
        },

        error => console.error('Presence listener:', error)
    );
}

/* -------------------- DM requests -------------------- */

async function sendRequest(userId) {
    if (!userId || userId === state.me.id) return;

    if (state.blocked.has(userId)) {
        return toast(
            'Unblock this user before sending a request.',
            'error'
        );
    }

    const id = `${state.me.id}_${userId}`;

    try {
        const requestRef = doc(db, 'dmRequests', id);
        const reverseRef = doc(
            db,
            'dmRequests',
            `${userId}_${state.me.id}`
        );

        await runTransaction(db, async transaction => {
            const [existing, reverse] = await Promise.all([
                transaction.get(requestRef),
                transaction.get(reverseRef)
            ]);

            if (
                existing.exists() &&
                existing.data().status === 'pending'
            ) {
                throw new Error('You already sent a request.');
            }

            if (
                reverse.exists() &&
                reverse.data().status === 'pending'
            ) {
                throw new Error(
                    'This person has already requested to message you.'
                );
            }

            transaction.set(requestRef, {
                fromUid: state.me.id,
                toUid: userId,
                status: 'pending',
                createdAt: serverTimestamp(),
                updatedAt: serverTimestamp()
            });
        });

        toast('Request sent');

        await loadRequests();
        refreshProfileView();

    } catch (error) {
        console.error(error);
        toast(error.message || 'Could not send request.', 'error');
    }
}

async function respondRequest(requestId, accept) {
    const requestRef = doc(db, 'dmRequests', requestId);

    try {
        let conversationId = null;

        await runTransaction(db, async transaction => {
            const requestSnap = await transaction.get(requestRef);

            if (!requestSnap.exists()) {
                throw new Error('Request not found.');
            }

            const request = requestSnap.data();

            if (
                request.toUid !== state.me.id ||
                request.status !== 'pending'
            ) {
                throw new Error(
                    'This request is no longer available.'
                );
            }

            let conversationRef = null;
            let conversationData = null;

            if (accept) {
                const members = [
                    request.fromUid,
                    request.toUid
                ].sort();

                conversationId =
                    `dm_${members[0]}_${members[1]}`;

                conversationRef = doc(
                    db,
                    'conversations',
                    conversationId
                );

                const existing = await transaction.get(conversationRef);

                if (!existing.exists()) {
                    const [fromProfile, toProfile] = await Promise.all([
                        transaction.get(
                            doc(db, 'users', request.fromUid)
                        ),
                        transaction.get(
                            doc(db, 'users', request.toUid)
                        )
                    ]);

                    conversationData = {
                        type: 'dm',
                        memberIds: members,

                        memberUsernames: {
                            [request.fromUid]:
                                fromProfile.data()?.username || 'Unknown',
                            [request.toUid]:
                                toProfile.data()?.username || 'Unknown'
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
                transaction.set(
                    conversationRef,
                    conversationData
                );
            }
        });

        await Promise.all([
            loadRequests(),
            loadConversations()
        ]);

        if (accept && conversationId) {
            switchTab('chats');
            await openConversation(conversationId);
        } else {
            refreshProfileView();
        }

    } catch (error) {
        console.error(error);
        toast(
            error.message || 'Could not update request.',
            'error'
        );
    }
}

/* -------------------- Profiles, blocking, reporting -------------------- */

async function openProfile(userId) {
    stopMessageListener();

    state.activeConvId = null;
    state.activeProfileId = userId;
    state.profileView = null;

    showView('profile');
    renderConversations();

    $('#profile-body').replaceChildren(
        el('p', {
            class: 'empty-note',
            text: 'Loading…'
        })
    );

    try {
        const snap = await getDoc(doc(db, 'users', userId));

        if (state.activeProfileId !== userId) return;

        if (!snap.exists()) {
            $('#profile-body').replaceChildren(
                el('p', {
                    class: 'empty-note',
                    text: 'User not found.'
                })
            );
            return;
        }

        const profile = {
            id: userId,
            ...snap.data()
        };

        cacheProfile(profile);
        state.profileView = profile;

        renderProfile(profile);

    } catch (error) {
        console.error(error);
        toast('Could not load profile.', 'error');
    }
}

function refreshProfileView() {
    if (state.activeProfileId && state.profileView) {
        renderProfile(state.profileView);
    }
}

function renderProfile(profile) {
    const body = $('#profile-body');
    body.replaceChildren();

    const isMe = profile.id === state.me.id;
    const online = isMe || state.online.has(profile.id);

    body.append(
        avatar(profile.username, {
            size: 'lg',
            online
        }),

        el('h2', {
            class: 'profile-name',
            text: profile.username
        }),

        el('p', {
            class: 'profile-status',
            text: online ? 'Online' : 'Offline'
        }),

        el('p', {
            class: `profile-bio${profile.bio ? '' : ' muted'}`,
            text: profile.bio || 'No bio yet.'
        })
    );

    const actions = el('div', {
        class: 'profile-actions'
    });

    if (isMe) {
        actions.append(btn(
            'Edit profile',
            'primary',
            () => {
                switchTab('me');
                showEmpty();
            }
        ));

    } else {
        const dm = findDM(profile.id);

        const incoming = state.incoming.find(
            r => r.fromUid === profile.id
        );

        const outgoing = state.outgoing.find(
            r => r.toUid === profile.id &&
                r.status === 'pending'
        );

        const blocked = state.blocked.has(profile.id);

        if (dm) {
            actions.append(btn(
                'Open chat',
                'primary',
                () => openConversation(dm.id)
            ));

        } else if (!blocked && incoming) {
            actions.append(
                btn(
                    'Accept request',
                    'primary',
                    () => respondRequest(incoming.id, true)
                ),
                btn(
                    'Decline',
                    '',
                    () => respondRequest(incoming.id, false)
                )
            );

        } else if (!blocked && outgoing) {
            actions.append(btn(
                'Request sent',
                '',
                null,
                true
            ));

        } else if (!blocked) {
            actions.append(btn(
                'Send message request',
                'primary',
                () => sendRequest(profile.id)
            ));
        }

        actions.append(
            blocked
                ? btn(
                    'Unblock',
                    '',
                    () => unblockUser(profile.id)
                )
                : btn(
                    'Block',
                    '',
                    () => blockUser(profile.id, profile.username)
                )
        );

        actions.append(btn(
            'Report',
            '',
            () => openReport(profile.id, profile.username)
        ));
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
            {
                createdAt: serverTimestamp()
            }
        );

        state.blocked.add(userId);

        toast(`${username} blocked`);

        await loadRequests();

        updateComposer();
        refreshProfileView();

    } catch (error) {
        console.error(error);
        toast('Could not block this user.', 'error');
    }
}

async function unblockUser(userId) {
    try {
        await deleteDoc(
            doc(db, 'users', state.me.id, 'blocked', userId)
        );

        state.blocked.delete(userId);

        toast('User unblocked');

        updateComposer();
        refreshProfileView();

    } catch (error) {
        console.error(error);
        toast('Could not unblock this user.', 'error');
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
    const details = cleanText(
        $('#report-details').value,
        500
    );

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

        $('#report-error').textContent =
            'Could not submit the report. Please try again.';

    } finally {
        submit.disabled = false;
    }
}

async function saveBio() {
    const bio = cleanText(
        $('#me-bio').value,
        MAX_BIO_LEN
    );

    const button = $('#btn-save-bio');
    button.disabled = true;

    try {
        await updateDoc(
            doc(db, 'users', state.me.id),
            { bio }
        );

        state.me.bio = bio;
        cacheProfile(state.me);

        $('#me-bio').value = bio;
        $('#bio-count').textContent =
            `${bio.length}/${MAX_BIO_LEN}`;

        toast('Profile saved');

    } catch (error) {
        console.error(error);
        toast('Could not save your bio.', 'error');

    } finally {
        button.disabled = false;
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
        .sort((a, b) =>
            a.username.localeCompare(b.username)
        );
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
            el('input', {
                type: 'checkbox',
                value: contact.id
            }),
            el('span', {
                text: contact.username
            })
        ));
    });

    $('#group-name').value = '';
    $('#group-error').textContent = '';

    $('#dlg-group').showModal();
    $('#group-name').focus();
}

async function submitGroup(event) {
    event.preventDefault();

    const name = cleanText(
        $('#group-name').value,
        50
    );

    if (!name) {
        $('#group-error').textContent =
            'Please enter a group name.';
        return;
    }

    const selected = $$('#group-contacts input:checked')
        .map(input => input.value);

    const memberIds = [
        ...new Set([state.me.id, ...selected])
    ];

    const button = $('#btn-group-create');
    button.disabled = true;

    try {
        const batch = writeBatch(db);
        const groupRef = doc(
            collection(db, 'conversations')
        );

        const memberUsernames = {};

        await ensureProfiles(memberIds);

        memberIds.forEach(uid => {
            memberUsernames[uid] = usernameOf(uid);
        });

        batch.set(groupRef, {
            type: 'group',
            name,
            memberIds,
            memberUsernames,
            adminUid: state.me.id,

            unreadCounts: Object.fromEntries(
                memberIds.map(id => [id, 0])
            ),

            createdAt: serverTimestamp(),
            lastMessage: '',
            lastSenderId: ''
        });

        await batch.commit();

        $('#dlg-group').close();

        await loadConversations();

        switchTab('chats');
        await openConversation(groupRef.id);

    } catch (error) {
        console.error(error);

        $('#group-error').textContent =
            'Could not create the group. Check your database rules.';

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

    for (const member of state.groupMembers) {
        const name = usernameOf(member.user_id);
        const isMe = member.user_id === state.me.id;

        ul.append(el('li', { class: 'row' },
            avatar(name, {
                online: isMe
                    ? true
                    : state.online.has(member.user_id)
            }),

            el('span', { class: 'row-main' },
                el('span', {
                    class: 'row-title',
                    text: isMe ? `${name} (you)` : name
                })
            ),

            member.role === 'admin'
                ? el('span', {
                    class: 'tag',
                    text: 'admin'
                })
                : null
        ));
    }

    const memberIds = new Set(conv.memberIds || []);

    const candidates = getContacts().filter(
        c => !memberIds.has(c.id)
    );

    $('#info-add-wrap').hidden =
        !(isAdmin && candidates.length);

    const select = $('#info-add-select');

    select.replaceChildren(
        ...candidates.map(c =>
            el('option', {
                value: c.id,
                text: c.username
            })
        )
    );
}

async function addGroupMember() {
    const conv = getConv(state.activeConvId);
    const userId = $('#info-add-select').value;

    if (
        !conv ||
        !userId ||
        conv.adminUid !== state.me.id
    ) {
        return;
    }

    try {
        await ensureProfiles([userId]);

        await updateDoc(
            doc(db, 'conversations', conv.id),
            {
                memberIds: arrayUnion(userId),
                [`memberUsernames.${userId}`]: usernameOf(userId),
                [`unreadCounts.${userId}`]: 0
            }
        );

        await loadConversations();
        await loadGroupMembers(conv.id);

        updateChatHeader();
        renderGroupInfo();

        toast('Member added');

    } catch (error) {
        console.error(error);
        $('#info-error').textContent =
            'Could not add this member.';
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
        await updateDoc(
            doc(db, 'conversations', conv.id),
            {
                memberIds: arrayRemove(state.me.id)
            }
        );

        $('#dlg-group-info').close();

        state.msgs.delete(conv.id);

        showEmpty();
        await loadConversations();

        toast('You left the group');

    } catch (error) {
        console.error(error);
        $('#info-error').textContent =
            'Could not leave the group.';
    }
}

/* -------------------- Event wiring -------------------- */

function bindUI() {
    $('#tab-login').addEventListener(
        'click',
        () => setAuthMode('login')
    );

    $('#tab-register').addEventListener(
        'click',
        () => setAuthMode('register')
    );

    $('#auth-form').addEventListener(
        'submit',
        submitAuth
    );

    $$('.tab').forEach(button => {
        button.addEventListener('click', () => {
            switchTab(button.dataset.tab);
        });
    });

    $('#btn-new-group').addEventListener(
        'click',
        openGroupDialog
    );

    $('#search-input').addEventListener(
        'input',
        onSearchInput
    );

    $('#me-bio').addEventListener('input', event => {
        $('#bio-count').textContent =
            `${event.target.value.length}/${MAX_BIO_LEN}`;
    });

    $('#btn-save-bio').addEventListener(
        'click',
        saveBio
    );

    $('#btn-logout').addEventListener(
        'click',
        logout
    );

    $('#btn-back-chat').addEventListener(
        'click',
        showEmpty
    );

    $('#btn-back-profile').addEventListener(
        'click',
        showEmpty
    );

    $('#btn-chat-info').addEventListener(
        'click',
        openGroupInfo
    );

    $('#composer-form').addEventListener(
        'submit',
        sendMessage
    );

    const input = $('#composer-input');

    input.addEventListener('input', () => {
        autosize(input);

        const hasText = input.value.trim().length > 0;
        setTypingStatus(hasText);
    });

    input.addEventListener('keydown', event => {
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

    $('#group-form').addEventListener(
        'submit',
        submitGroup
    );

    $('#btn-info-add').addEventListener(
        'click',
        addGroupMember
    );

    $('#btn-leave-group').addEventListener(
        'click',
        leaveGroup
    );

    $('#report-form').addEventListener(
        'submit',
        submitReport
    );

    $$('dialog').forEach(dialog => {
        dialog.addEventListener('click', event => {
            if (event.target === dialog) {
                dialog.close();
            }
        });
    });

    $$('[data-close]').forEach(button => {
        button.addEventListener('click', () => {
            button.closest('dialog').close();
        });
    });

    document.addEventListener('visibilitychange', () => {
        if (document.visibilityState === 'visible') {
            if (state.activeConvId) {
                markRead(state.activeConvId);
            }
        } else {
            setTypingStatus(false);
        }
    });

    window.addEventListener('pagehide', () => {
        if (state.me && state.activeConvId) {
            clearTypingStatus();
        }
    });
}

/* -------------------- Init -------------------- */

async function init() {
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
