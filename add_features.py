# Run inside your Murmur folder:  python add_features.py
import shutil
N = ('index.html', 'script.js', 'style.css')
h, j, c = (open(n, encoding='utf-8-sig').read() for n in N)
def rep(s,a,b):
    if s.count(a)!=1: raise SystemExit('Nothing was changed. Could not match: '+a)
    return s.replace(a,b)
def after(s,a,b): return rep(s,a,a+b)
def before(s,a,b): return rep(s,a,b+a)

h=rep(h,'<div class="muted small">Your username can\'t be changed.</div>\n','')
h=before(h,'                    <label class="field">\n                        <span>\n                            Bio','''                    <label class="field">
                        <span>Username</span>
                        <div class="inline">
                            <input id="me-rename" type="text" maxlength="20" autocomplete="off" autocapitalize="none" spellcheck="false">
                            <button id="btn-rename" class="btn small" type="button">Change</button>
                        </div>
                    </label>

''')
h=before(h,'                        <textarea id="composer-input"','''                        <button id="btn-gift" class="icon-btn" type="button" aria-label="Wrap as a gift" title="Wrap as a gift" aria-pressed="false">🎁</button>
''')
h=before(h,'    <dialog id="dlg-image">','''    <dialog id="dlg-react">
        <div class="dlg-body">
            <h3>React</h3>
            <div id="react-grid" class="react-grid"></div>
            <div class="dlg-actions spread">
                <button id="btn-copy" class="btn" type="button">Copy text</button>
                <button class="btn" type="button" data-close>Close</button>
            </div>
        </div>
    </dialog>

''')

j=rep(j,'writeBatch, arrayUnion,','writeBatch, deleteField, arrayUnion,')
j=after(j,"const DEFAULT_ACCENT = '#24262b';\n","const REACTIONS = ['❤️', '👍', '👎', '😂', '😮', '😢', '😡', '🔥', '🎉', '🙏', '👀', '💯'];\nconst drafts = new Map(); /* conversation id -> unsent text */\nlet giftMode = false;\nlet reactTarget = null;\n")
j=rep(j,"return state.profiles.get(uid)?.username || usernameHints.get(uid) || 'unknown';","return usernameHints.get(uid) || state.profiles.get(uid)?.username || 'unknown';")
j=after(j,"    noteDrafts.clear();\n","    drafts.clear();\n    $('#composer-input').value = '';\n")
j=after(j,"            : null,\n        attachment: data.attachment && typeof data.attachment === 'object'\n            ? data.attachment\n            : null",",\n        gift: data.gift === true,\n        openedBy: Array.isArray(data.openedBy) ? data.openedBy : [],\n        reactions: { ...(data.reactions || {}) }")
j=after(j,"    $('#me-username').textContent = state.me.username;\n","    $('#me-rename').value = state.me.username;\n")
j=after(j,"    state.msgs.delete(id);\n\n    showView('chat');\n","    $('#composer-input').value = drafts.get(id) || '';\n    autosize($('#composer-input'));\n")
j=after(j,"    $('#btn-mic').disabled = blocked;\n","    $('#btn-gift').disabled = blocked;\n")
j=after(j,"function previewOf(message) {\n","    if (message.gift) return '🎁 Gift';\n\n")

# gift rendering
j=rep(j,'''        if (message.attachment) {
            bubble.append(renderAttachment(conv.id, message));
        }

        if (message.body) {''','''        const wrapped = message.gift && !mine &&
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

        if (message.body && !wrapped) {''')

j=rep(j,"        row.append(el('div', { class: 'bubble-line' },\n            ...(mine ? [replyBtn, bubble] : [bubble, replyBtn])",'''        const reactBtn = el('button', {
            class: 'reply-btn',
            type: 'button',
            title: 'React',
            'aria-label': 'React',
            text: '☺',
            onclick: () => openReactions(message, wrapped)
        });

        row.append(el('div', { class: 'bubble-line' },
            ...(mine ? [reactBtn, replyBtn, bubble] : [bubble, replyBtn, reactBtn])''')

a=j.index('        if (message.likes.length) {'); b=j.index('        if (mine && message.id === lastMineId) {')
j=j[:a]+'''        const all = reactionsOf(message);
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

'''+j[b:]
j=before(j,"            const canList = conv.type === 'group';\n","            if (message.gift && message.openedBy.some(uid => uid !== state.me.id)) {\n                receipt += ' · Gift opened';\n            }\n\n")

a=j.index('async function toggleLike(message) {'); b=j.index('/* ----- seen by (groups) ----- */')
j=j[:a]+'''/* Older "likes" are shown as hearts; new reactions are one emoji per person. */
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

'''+j[b:]
j=j.replace('ondblclick: () => toggleLike(message)',"ondblclick: () => react(message, '❤️')")
j=after(j,"    clearPending();\n    clearReply();\n","    setGiftMode(false);\n") 

j=rep(j,"const lastMessage = body || (att ? attachmentLabel(att) : '');","const gift = giftMode;\n        const lastMessage = gift\n            ? '🎁 A wrapped gift'\n            : body || (att ? attachmentLabel(att) : '');")
j=before(j,"        if (reply) {\n            payload.replyTo","        if (gift) payload.gift = true;\n\n")
j=rep(j,"        clearReply();\n\n        return true;","        clearReply();\n        setGiftMode(false);\n\n        return true;")
j=rep(j,'''    const ok = await deliver(body, att);
    if (!ok) return;

    input.value = '';''','''    const convId = state.activeConvId;
    const ok = await deliver(body, att);
    if (!ok) return;

    drafts.delete(convId);
    if (state.activeConvId !== convId) return;

    input.value = '';''')
j=after(j,"    input.addEventListener('input', () => {\n","        drafts.set(state.activeConvId, input.value);\n")
j=after(j,"    $('#btn-logout').addEventListener('click', logout);\n","""    $('#btn-rename').addEventListener('click', changeUsername);
    $('#btn-gift').addEventListener('click', () => setGiftMode(!giftMode));
    $('#btn-copy').addEventListener('click', copyMessage);
""")
assert 'setGiftMode(false);\n}' in j and 'toggleLike' not in j

c=before(c,'/* ---------- Animations','''/* ---------- Reactions and gifts ---------- */
.chips { display: flex; flex-wrap: wrap; }
.chips .like-chip { margin: -6px 0 0 4px; }
.react-grid { display: grid; grid-template-columns: repeat(4, 1fr); gap: 8px; margin-bottom: 12px; }
.react-grid .btn { font-size: 22px; padding: 8px 0; }
#btn-gift[aria-pressed="true"] { background: var(--butter-soft); outline: 3px solid var(--butter); }
.gift {
    display: flex; flex-direction: column; align-items: center; gap: 4px;
    min-width: 150px; margin-bottom: 4px; padding: 16px; cursor: pointer;
    border: 0; border-radius: 16px; color: #3a3350; font-weight: 800;
    background: linear-gradient(90deg, transparent 44%, #ffd36e 44% 56%, transparent 56%), #ffe0ee;
}
.gift-box { font-size: 42px; }
.gift:hover .gift-box { animation: wiggle .5s ease-in-out; }
.gift-tag { display: block; font-size: 11px; font-weight: 800; opacity: .75; }
.bubble.unwrapped { animation: pop-in .4s var(--bounce); }
@keyframes wiggle { 25% { transform: rotate(-12deg); } 75% { transform: rotate(12deg); } }

''')
for n, t in zip(N, (h, j, c)):
    shutil.copy(n, n + '.bak')
    open(n, 'w', encoding='utf-8').write(t)
print('Done. Originals saved as .bak files.')
