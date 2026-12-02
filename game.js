// ================================================================
//  YUKON SOLITAIRE — PewPlay
//  @bg #1b3d5c
//  @accent #f2c14e
//  @files art.js cards.js
//  Solitario Yukon: niente mazzo, tutte le carte sono in sette
//  colonne. Qualsiasi carta scoperta si può spostare insieme a tutte
//  quelle sopra di lei, anche se non sono in ordine. Variante Russian:
//  si costruisce per seme invece che a colori alterni.
// ================================================================
(function () {
  'use strict';
  const { clamp, sfx, store, lerp } = PP;
  const A = PP.art, C = window.Cards;
  const GAME_ID = 'yukon';
  const FELT = '#1f4e74', BACK = '#2a6a3a';

  let variant = 0, frozen = false;
  let G = null, geo = {}, drag = null, anims = [], fly = [];

  const red = c => c.s === 1 || c.s === 2;
  function newGame() {
    const d = []; for (let s = 0; s < 4; s++) for (let r = 1; r <= 13; r++) d.push({ r, s, up: false }); PP.shuffle(d);
    const tab = [[], [], [], [], [], [], []];
    tab[0].push({ ...d.pop(), up: true });
    for (let i = 1; i < 7; i++) { for (let k = 0; k < i; k++) tab[i].push(d.pop()); for (let k = 0; k < 5; k++) tab[i].push({ ...d.pop(), up: true }); }
    G = { tab, found: [[], [], [], []], moves: 0, time: 0, hist: [], won: false, score: 0, autoT: 0 };
  }
  function prep() { newGame(); }
  function start() { prep(); store.set('played', store.get('played', 0) + 1); }
  const snap = () => JSON.stringify({ tab: G.tab, found: G.found, score: G.score });
  function save() { G.hist.push(snap()); if (G.hist.length > 300) G.hist.shift(); }
  function undo() { if (!G.hist.length || G.won) return; Object.assign(G, JSON.parse(G.hist.pop())); G.moves++; sfx.tone(300, 0.05, 'triangle', 0.05); }

  function canTab(card, col) {
    const t = G.tab[col], top = t[t.length - 1];
    if (!top) return card.r === 13;
    if (!top.up || top.r !== card.r + 1) return false;
    return variant ? top.s === card.s : red(top) !== red(card);
  }
  function canFound(card, f) { const p = G.found[f], top = p[p.length - 1]; return top ? top.s === card.s && top.r === card.r - 1 : card.r === 1; }
  function foundFor(card) { for (let f = 0; f < 4; f++) if (canFound(card, f)) return f; return -1; }
  const cardsFrom = src => (src.kind === 'tab' ? G.tab[src.i].slice(src.idx) : G.found[src.i].slice(-1));
  function tryMove(src, dst) {
    const cards = cardsFrom(src); if (!cards.length) return false;
    if (dst.kind === 'found') { if (cards.length !== 1 || !canFound(cards[0], dst.i)) return false; }
    else { if (src.kind === 'tab' && src.i === dst.i) return false; if (!canTab(cards[0], dst.i)) return false; }
    save();
    const from = cards.map((c, k) => posOf(src, k));
    if (src.kind === 'tab') { const t = G.tab[src.i]; t.splice(src.idx); if (t.length && !t[t.length - 1].up) { t[t.length - 1].up = true; G.score += 5; } }
    else G.found[src.i].pop();
    if (dst.kind === 'found') { G.found[dst.i].push(cards[0]); G.score += 10; sfx.tone(520 + G.found[dst.i].length * 30, 0.06, 'triangle', 0.08); }
    else { G.tab[dst.i].push(...cards); sfx.noise(0.05, 0.05, 2200); if (src.kind === 'found') G.score = Math.max(0, G.score - 15); }
    cards.forEach((c, k) => anims.push({ card: c, from: from[k], t: 0 }));
    G.moves++; checkWin(); return true;
  }
  function autoMove(src) {
    const cards = cardsFrom(src);
    if (cards.length === 1) { const f = foundFor(cards[0]); if (f >= 0 && tryMove(src, { kind: 'found', i: f })) return; }
    const order = [0, 1, 2, 3, 4, 5, 6].sort((a, b) => (G.tab[a].length ? 0 : 1) - (G.tab[b].length ? 0 : 1));
    for (const i of order) if (tryMove(src, { kind: 'tab', i })) return;
    sfx.tone(160, 0.08, 'square', 0.04);
  }
  function checkWin() {
    if (!G.found.every(f => f.length === 13)) return;
    G.won = true; sfx.win();
    const t = Math.round(G.time), total = G.score + (t > 30 ? Math.round(500000 / t) : 0);
    const k = `best${variant}`, best = store.get(k, 0), rec = total > best; if (rec) store.set(k, total);
    store.set('wins', store.get('wins', 0) + 1);
    fly = []; G.found.forEach((p, f) => p.forEach((c, k2) => fly.push({ c, x: geo.found[f].x, y: geo.found[f].y, vx: -150 - Math.random() * 300 + f * 90, vy: -Math.random() * 300, d: k2 * 0.05 + f * 0.6 })));
    PP.game.overDelay = 2600;
    PP.result({ title: 'Yukon solved!', score: total, label: 'points', record: rec && best > 0, best: Math.max(best, total), stats: [{ label: 'Time', value: `${Math.floor(t / 60)}:${String(t % 60).padStart(2, '0')}` }, { label: 'Moves', value: G.moves }] });
  }
  const allUp = () => G.tab.every(t => t.every(c => c.up));
  // chiusura automatica: tutte scoperte e ogni colonna in ordine decrescente
  const sorted = () => allUp() && G.tab.every(t => t.every((c, i) => i === 0 || t[i - 1].r === c.r + 1));

  function update(dt) {
    if (!G) return;
    for (const a of anims) a.t += dt * 6; anims = anims.filter(a => a.t < 1);
    if (G.won) { for (const c of fly) { c.d -= dt; if (c.d > 0) continue; c.vy += 900 * dt; c.x += c.vx * dt; c.y += c.vy * dt; if (c.y > geo.H - geo.ch) { c.y = geo.H - geo.ch; c.vy *= -0.75; } } return; }
    if (frozen) return;
    G.time += dt;
    if (sorted() && !drag) { G.autoT -= dt; if (G.autoT <= 0) { G.autoT = 0.08; for (let i = 0; i < 7; i++) { const t = G.tab[i]; if (t.length && foundFor(t[t.length - 1]) >= 0) { tryMove({ kind: 'tab', i, idx: t.length - 1 }, { kind: 'found', i: foundFor(t[t.length - 1]) }); break; } } } }
  }

  // ── DISEGNO ─────────────────────────────────────
  function layout() {
    const W = PP.W, H = PP.H, land = W > H * 1.2, top = 58;
    // in orizzontale le fondazioni stanno a destra in colonna, così le pile hanno più spazio
    const cols = land ? 8.4 : 7.35, cw = Math.min((W - 24) / cols, land ? (H - top) / 2.4 : (H - top) / 5.4, 110), ch = cw * 1.42, gap = land ? (W - cw * 8) / 10 : (W - cw * 7) / 8;
    const x = i => gap + i * (cw + gap);
    geo = { W, H, land, cw, ch, gap, top, x, rowY: land ? top : top + ch + gap + 10 };
    geo.found = [0, 1, 2, 3].map(i => (land ? { x: W - cw - gap * 2, y: top + i * (Math.min(ch + 8, (H - top - 10) / 4)) } : { x: x(3 + i), y: top }));
  }
  function fanStep(t) {
    const avail = geo.H - geo.rowY - geo.ch - 10, down = t.filter(c => !c.up).length, up = t.length - down;
    let sd = geo.ch * 0.1, su = geo.ch * 0.26; const need = down * sd + Math.max(0, up - 1) * su;
    if (need > avail && need > 0) { const k = avail / need; sd *= k; su *= k; }
    return [sd, su];
  }
  function tabPos(i, idx) { const t = G.tab[i], [sd, su] = fanStep(t); let y = geo.rowY; for (let k = 0; k < idx; k++) y += t[k].up ? su : sd; return { x: geo.x(i), y }; }
  const posOf = (src, k) => (src.kind === 'tab' ? tabPos(src.i, src.idx + k) : geo.found[src.i]);
  function cardAt(c, p) { const a = anims.find(a => a.card === c); if (!a) return p; const e = PP.easeOut(a.t); return { x: lerp(a.from.x, p.x, e), y: lerp(a.from.y, p.y, e) }; }
  const drawCard = (ctx, c, x, y, hl) => (c.up ? C.face(ctx, x, y, geo.cw, geo.ch, c, hl) : C.back(ctx, x, y, geo.cw, geo.ch, BACK));
  function draw(ctx, W, H) {
    if (!G) prep();
    layout();
    A.table(ctx, W, H, FELT, { material: 'felt' });
    const { cw, ch } = geo;
    for (let f = 0; f < 4; f++) { const p = geo.found[f], pile = G.found[f]; C.slot(ctx, p.x, p.y, cw, ch, 'A'); if (pile.length > 1) drawCard(ctx, pile[pile.length - 2], p.x, p.y); if (pile.length && !(drag && drag.src.kind === 'found' && drag.src.i === f)) { const c = pile[pile.length - 1], q = cardAt(c, p); drawCard(ctx, c, q.x, q.y); } }
    for (let i = 0; i < 7; i++) {
      C.slot(ctx, geo.x(i), geo.rowY, cw, ch, 'K');
      G.tab[i].forEach((c, k) => { if (drag && drag.src.kind === 'tab' && drag.src.i === i && k >= drag.src.idx) return; const p = tabPos(i, k), q = cardAt(c, p); drawCard(ctx, c, q.x, q.y); });
    }
    if (drag && drag.moved) drag.cards.forEach((c, k) => { ctx.save(); ctx.shadowColor = 'rgba(0,0,0,.45)'; ctx.shadowBlur = 16; ctx.shadowOffsetY = 8; drawCard(ctx, c, drag.x - drag.ox, drag.y - drag.oy + k * ch * 0.26); ctx.restore(); });
    else if (drag) drag.cards.forEach((c, k) => { const p = posOf(drag.src, k); drawCard(ctx, c, p.x, p.y, true); });
    if (G.won) for (const c of fly) if (c.d <= 0) drawCard(ctx, c.c, c.x, c.y);
    const t = Math.floor(G.time);
    PP.text(`${G.score} pts`, 12, 26, 15, '#fff', 'left', 850);
    PP.text(`${Math.floor(t / 60)}:${String(t % 60).padStart(2, '0')} · ${G.moves} moves`, 12, 44, 11, 'rgba(255,255,255,.65)', 'left', 750);
    G.undoBtn = A.button(ctx, W / 2 - 54, 10, 108, 36, '↶ Undo', { disabled: !G.hist.length || G.won, size: 13 });
    if (variant) PP.text('Russian: build by suit', W / 2 + 70, 28, 11, 'rgba(255,255,255,.55)', 'left', 750);
  }

  // ── INPUT ───────────────────────────────────────
  const inside = (p, x, y, w, h) => p.x >= x && p.x <= x + w && p.y >= y && p.y <= y + h;
  function pick(p) {
    const { cw, ch } = geo;
    for (let f = 0; f < 4; f++) if (G.found[f].length && inside(p, geo.found[f].x, geo.found[f].y, cw, ch)) return { kind: 'found', i: f };
    for (let i = 0; i < 7; i++) { const t = G.tab[i]; for (let k = t.length - 1; k >= 0; k--) { const q = tabPos(i, k), h = k === t.length - 1 ? ch : tabPos(i, k + 1).y - q.y; if (t[k].up && inside(p, q.x, q.y, cw, h)) return { kind: 'tab', i, idx: k }; } }
    return null;
  }
  function pointerDown(p) {
    if (!G || G.won || frozen) return;
    if (G.undoBtn && A.hit(p, G.undoBtn)) return undo();
    const src = pick(p); if (!src) return;
    const q = posOf(src, 0);
    drag = { src, cards: cardsFrom(src), x: p.x, y: p.y, ox: p.x - q.x, oy: p.y - q.y, sx: p.x, sy: p.y, moved: false };
  }
  function pointerMove(p) { if (!drag) return; drag.x = p.x; drag.y = p.y; if (Math.hypot(p.x - drag.sx, p.y - drag.sy) > 8) drag.moved = true; }
  function pointerUp(p) {
    if (!drag) return;
    const d = drag; drag = null;
    if (!d.moved) return autoMove(d.src);
    const cx = p.x - d.ox + geo.cw / 2, cy = p.y - d.oy + geo.ch / 2;
    let best = null, bd = 1e9;
    for (let f = 0; f < 4; f++) { const q = geo.found[f], dd = Math.hypot(cx - q.x - geo.cw / 2, cy - q.y - geo.ch / 2); if (dd < bd) { bd = dd; best = { kind: 'found', i: f }; } }
    for (let i = 0; i < 7; i++) { const q = tabPos(i, Math.max(0, G.tab[i].length - 1)), dd = Math.hypot(cx - q.x - geo.cw / 2, cy - q.y - geo.ch / 2); if (dd < bd) { bd = dd; best = { kind: 'tab', i }; } }
    if (!(best && bd < geo.cw * 1.3 && tryMove(d.src, best))) sfx.tone(180, 0.05, 'square', 0.03);
  }
  function keyDown(code) {
    if (!G || G.won) return;
    if (code === 'KeyZ' || code === 'Backspace') undo();
    if (code === 'KeyA') { let moved = true; while (moved) { moved = false; for (let i = 0; i < 7 && !moved; i++) { const t = G.tab[i]; if (t.length && foundFor(t[t.length - 1]) >= 0) moved = tryMove({ kind: 'tab', i, idx: t.length - 1 }, { kind: 'found', i: foundFor(t[t.length - 1]) }); } } }
  }

  function demo(n) {
    variant = n === 2 ? 1 : 0; start(); frozen = true; layout();
    if (n === 1) { G.moves = 0; }
    else if (n === 2) { G.time = 95; G.moves = 21; G.score = 60; const t = G.tab[3]; drag = null; }
    else {
      const pull = (r, s) => { for (const t of G.tab) { const i = t.findIndex(c => c.r === r && c.s === s); if (i >= 0) return t.splice(i, 1)[0]; } };
      for (let s = 0; s < 4; s++) for (let r = 1; r <= 4 - (s % 2); r++) { const c = pull(r, s); c.up = true; G.found[s].push(c); }
      G.tab.forEach(t => { const k = Math.max(0, t.length - 6); t.forEach((c, i) => { if (i >= k) c.up = true; }); });
      G.time = 248; G.moves = 63; G.score = 210;
    }
  }
  function icon(c, S) {
    A.table(c, S, S, FELT, { vignette: 0.6 });
    const w = S * 0.36, h = w * 1.42;
    [[13, 3], [9, 1], [4, 0], [11, 2]].forEach(([r, s], i) => C.face(c, S * 0.32, S * 0.06 + i * S * 0.15, w, h, { r, s }));
    C.back(c, S * 0.04, S * 0.06, w * 0.7, h * 0.7, BACK);
  }

  PP.run({
    id: GAME_ID,
    title: 'Yukon Solitaire',
    intro: 'A solitaire with no stock: every card is already on the table.\nMove any face-up card together with everything on top of it, even if it is not in order.',
    stats: () => [{ label: 'Wins', value: store.get('wins', 0), hi: true }, { label: 'Best', value: store.get(`best${variant}`, 0) }, { label: 'Games', value: store.get('played', 0) }],
    choices: () => [{ label: 'Rules', style: 'cards', value: variant, onChange: i => { variant = i; PP.showMain(); }, options: [{ label: 'Yukon', desc: 'Build down in alternating colours' }, { label: 'Russian', desc: 'Build down in the same suit: much harder' }] }],
    playLabel: 'Deal',
    pauseText: () => `${G.score} points · ${G.moves} moves`,
    init() { variant = store.get('variant', 0); },
    start() { frozen = false; store.set('variant', variant); start(); },
    update, draw, pointerDown, pointerMove, pointerUp, keyDown, demo, icon,
  });
})();
