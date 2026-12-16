// ================================================================
//  YUKON SOLITAIRE — PewPlay (originale PewPlay, revisionato 15/12/2026)
//  Mantenuti: niente mazzo, 52 carte in 7 colonne (1 scoperta, poi
//  i coperte + 5 scoperte), qualsiasi carta scoperta si sposta con
//  tutte quelle sopra anche fuori sequenza, Yukon a colori alterni
//  e Russian a seme, solo Re in colonna vuota, punteggi originali
//  (+5 scoperta, +10 fondazione, -15 ritorno, bonus tempo a vittoria),
//  carte disegnate da codice (cards.js), chiavi vecchie
//  variant/played/wins/best0/best1/muted con gli stessi formati.
//  Rifacimento: rifugio del Nord (legno scuro, coperta a quadri
//  rossa/nera, ottone, crema, pini innevati), zero barre: regole in
//  alto a sinistra, carte a casa grandi in alto al centro, fullscreen
//  rosso in alto a destra anche nel menu. Single-player: niente ping.
//  Nuovi: guscio pp-start/pp-panel, tema chiaro/scuro, Continue con
//  salvataggio automatico, hint spiegato, rilevamento "nessuna
//  mossa", tastiera completa, barra azioni DOM, mosse invalide
//  spiegate, colonne compresse sopra la barra.
// ================================================================
(function () {
  'use strict';
  var C = window.Cards;
  var $ = function (id) { return document.getElementById(id); };
  var canvas = $('game'), ctx = canvas.getContext('2d');
  var startEl = $('start'), overlayEl = $('overlay'), hudEl = $('hud-mode'),
      scoreEl = $('scoreboard'), pauseEl = $('btn-pause'), fsEl = $('btn-fullscreen'),
      barEl = $('bar'), msgEl = $('msg'), srEl = $('sr-status');
  var reduced = window.matchMedia && window.matchMedia('(prefers-reduced-motion: reduce)').matches;

  // ── salvataggi (prefisso gioco; vecchie chiavi intatte) ──
  var store = {
    get: function (k, fb) {
      try { var v = localStorage.getItem('yukon:' + k); return v === null ? fb : JSON.parse(v); }
      catch (e) { return fb; }
    },
    set: function (k, v) { try { localStorage.setItem('yukon:' + k, JSON.stringify(v)); } catch (e) { /* pieno */ } },
    del: function (k) { try { localStorage.removeItem('yukon:' + k); } catch (e) { /* ok */ } }
  };
  var muted = !!store.get('muted', false);

  // ── audio da codice ──
  var ac = null;
  function tone(freq, dur, type, vol, slideTo) {
    if (muted) return;
    try {
      if (!ac) ac = new (window.AudioContext || window.webkitAudioContext)();
      if (ac.state === 'suspended') ac.resume();
      var o = ac.createOscillator(), g = ac.createGain(), t = ac.currentTime;
      o.type = type || 'sine'; o.frequency.setValueAtTime(freq, t);
      if (slideTo) o.frequency.exponentialRampToValueAtTime(slideTo, t + dur);
      g.gain.setValueAtTime(vol || 0.08, t);
      g.gain.exponentialRampToValueAtTime(0.0001, t + dur);
      o.connect(g); g.connect(ac.destination); o.start(t); o.stop(t + dur);
    } catch (e) { /* niente audio */ }
  }
  function noise(dur, vol) {
    if (muted) return;
    try {
      if (!ac) ac = new (window.AudioContext || window.webkitAudioContext)();
      var n = Math.floor(ac.sampleRate * dur), buf = ac.createBuffer(1, n, ac.sampleRate), d = buf.getChannelData(0);
      for (var i = 0; i < n; i++) d[i] = (Math.random() * 2 - 1) * (1 - i / n);
      var src = ac.createBufferSource(), g = ac.createGain(), f = ac.createBiquadFilter();
      src.buffer = buf; f.type = 'highpass'; f.frequency.value = 2200; g.gain.value = vol || 0.06;
      src.connect(f); f.connect(g); g.connect(ac.destination); src.start();
    } catch (e) { /* niente audio */ }
  }
  function winSound() { [523, 659, 784, 1047].forEach(function (f, i) { setTimeout(function () { tone(f, 0.22, 'triangle', 0.1); }, i * 120); }); }

  // ── stato ──
  var SUIT_NAMES = ['spades', 'hearts', 'diamonds', 'clubs'];
  var RANK_NAMES = ['', 'Ace', '2', '3', '4', '5', '6', '7', '8', '9', '10', 'Jack', 'Queen', 'King'];
  var variant = 0; // 0 Yukon, 1 Russian (chiave vecchia "variant")
  var tab, found, score, moves, time, hist, won;
  var state = 'menu'; // menu | playing | paused | over | stuck
  var geo = { cw: 70, ch: 99, gap: 8, rowY: 180, found: [] };
  var W = 0, H = 0;
  var drag = null, anims = [], fly = [], particles = [];
  var hintMark = null, msgTimer = 0, stuckTimer = 0, winTimer = 0;
  var cursor = { zone: 'tab', i: 0, idx: 0 }, selection = null, kbActive = false;
  var suppressSave = false, autoFreeze = false, autoT = 0, lastTotal = 0, lastRecord = false;

  var red = function (c) { return c.s === 1 || c.s === 2; };
  var cardName = function (c) { return RANK_NAMES[c.r] + ' of ' + SUIT_NAMES[c.s]; };
  var fmt = function (s) { return Math.floor(s / 60) + ':' + String(Math.floor(s % 60)).padStart(2, '0'); };
  var clamp = function (v, a, b) { return Math.max(a, Math.min(b, v)); };
  var bestKey = function () { return 'best' + variant; }; // vecchie chiavi best0/best1

  function rng(seed) { var s = seed >>> 0; return function () { s = (s * 1103515245 + 12345) >>> 0; return ((s >>> 16) & 0x7fff) / 0x8000; }; }

  // ── distribuzione originale: 1 scoperta; poi i coperte + 5 scoperte ──
  function deal(seed) {
    var deck = [], s, r, i, j, tmp;
    for (s = 0; s < 4; s++) for (r = 1; r <= 13; r++) deck.push({ r: r, s: s, up: false });
    var rand = seed ? rng(seed) : Math.random;
    for (i = deck.length - 1; i > 0; i--) { j = Math.floor(rand() * (i + 1)); tmp = deck[i]; deck[i] = deck[j]; deck[j] = tmp; }
    tab = [[], [], [], [], [], [], []];
    var first = deck.pop(); first.up = true; tab[0].push(first);
    for (i = 1; i < 7; i++) {
      for (j = 0; j < i; j++) tab[i].push(deck.pop());
      for (j = 0; j < 5; j++) { var c = deck.pop(); c.up = true; tab[i].push(c); }
    }
    found = [[], [], [], []];
  }

  function freshStart(v, countPlayed) {
    variant = v; store.set('variant', v);
    deal();
    score = 0; moves = 0; time = 0; hist = []; won = false;
    drag = null; anims = []; fly = []; particles = []; hintMark = null; selection = null;
    suppressSave = false; autoFreeze = false;
    if (countPlayed) store.set('played', (store.get('played', 0) || 0) + 1);
    enterGame(); save();
    announce((v ? 'Russian' : 'Yukon') + ' game dealt. All 52 cards are on the table, no stock.');
  }

  function enterGame() {
    state = 'playing';
    startEl.classList.add('hidden'); overlayEl.classList.add('hidden');
    hudEl.classList.remove('hidden'); scoreEl.classList.remove('hidden'); pauseEl.classList.remove('hidden'); barEl.classList.remove('hidden');
    cursor = { zone: 'tab', i: 0, idx: 0 };
    layout(); updateHud();
  }

  // ── Continue: salvataggio automatico (con gli ultimi 30 undo) ──
  function pack(tabIn, foundIn, sc, mv) {
    var p = function (x) { return [x.r, x.s, x.up ? 1 : 0]; };
    return { tab: tabIn.map(function (c) { return c.map(p); }), found: foundIn.map(function (c) { return c.map(p); }), score: sc, moves: mv };
  }
  function save() {
    if (suppressSave || !tab || won) return;
    var cur = pack(tab, found, score, moves);
    cur.variant = variant; cur.time = Math.floor(time);
    cur.hist = hist.slice(-30).map(function (h) { return pack(h.tab, h.found, h.score, h.moves); });
    store.set('save', cur);
  }
  function unpack(p) {
    var un = function (a) { return { r: a[0], s: a[1], up: !!a[2] }; };
    return { tab: p.tab.map(function (c) { return c.map(un); }), found: p.found.map(function (c) { return c.map(un); }), score: p.score, moves: p.moves };
  }
  function loadSave() {
    var sv = store.get('save', null);
    if (!sv || !sv.tab || sv.tab.length !== 7 || !sv.found || sv.found.length !== 4) return null;
    var total = sv.tab.reduce(function (a, c) { return a + c.length; }, 0) +
                sv.found.reduce(function (a, c) { return a + c.length; }, 0);
    return total === 52 ? sv : null;
  }
  function continueGame() {
    var sv = loadSave(); if (!sv) return;
    variant = sv.variant ? 1 : 0;
    var cur = unpack(sv);
    tab = cur.tab; found = cur.found; score = cur.score; moves = cur.moves;
    time = sv.time || 0; won = false;
    hist = (sv.hist || []).map(unpack);
    drag = null; anims = []; fly = []; particles = []; hintMark = null; selection = null;
    suppressSave = false; autoFreeze = false;
    enterGame();
    announce('Continued your ' + (variant ? 'Russian' : 'Yukon') + ' game: ' + score + ' points, ' + moves + ' moves.');
  }

  // ── regole originali ──
  function canTab(card, col) {
    var t = tab[col], top = t[t.length - 1];
    if (!top) return card.r === 13;
    if (!top.up || top.r !== card.r + 1) return false;
    return variant ? top.s === card.s : red(top) !== red(card);
  }
  function canFound(card, f) {
    var p = found[f], top = p[p.length - 1];
    return top ? (top.s === card.s && top.r === card.r - 1) : card.r === 1;
  }
  function foundFor(card) { for (var f = 0; f < 4; f++) if (canFound(card, f)) return f; return -1; }
  var cardsFrom = function (src) { return src.kind === 'tab' ? tab[src.i].slice(src.idx) : found[src.i].slice(-1); };
  var allUp = function () { return tab.every(function (t) { return t.every(function (c) { return c.up; }); }); };
  var sorted = function () {
    return allUp() && tab.every(function (t) {
      return t.every(function (c, i) { return i === 0 || t[i - 1].r === c.r + 1; });
    });
  };

  function snapshot() {
    return {
      tab: tab.map(function (c) { return c.map(function (x) { return { r: x.r, s: x.s, up: x.up }; }); }),
      found: found.map(function (c) { return c.map(function (x) { return { r: x.r, s: x.s, up: x.up }; }); }),
      score: score, moves: moves
    };
  }

  function tryMove(src, dst, quiet) {
    var cards = cardsFrom(src);
    if (!cards.length) return false;
    if (dst.kind === 'found') { if (cards.length !== 1 || !canFound(cards[0], dst.i)) return false; }
    else {
      if (src.kind === 'tab' && src.i === dst.i) return false;
      if (!canTab(cards[0], dst.i)) return false;
    }
    hist.push(snapshot()); if (hist.length > 300) hist.shift();
    var from = cards.map(function (c, k) { return posOf(src, k); });
    var flipped = null;
    if (src.kind === 'tab') {
      var t = tab[src.i]; t.splice(src.idx);
      if (t.length && !t[t.length - 1].up) { t[t.length - 1].up = true; flipped = t[t.length - 1]; score += 5; }
    } else found[src.i].pop();
    if (dst.kind === 'found') {
      found[dst.i].push(cards[0]); score += 10;
      tone(520 + found[dst.i].length * 30, 0.06, 'triangle', 0.08);
    } else {
      tab[dst.i].push.apply(tab[dst.i], cards);
      noise(0.05, 0.05);
      if (src.kind === 'found') score = Math.max(0, score - 15);
    }
    if (flipped) tone(700, 0.06, 'sine', 0.07, 880);
    if (!reduced) cards.forEach(function (c, k) { anims.push({ card: c, from: from[k], t: 0 }); });
    moves++; hintMark = null; selection = null; autoFreeze = false;
    updateHud(); save();
    if (!quiet) {
      announce(cardName(cards[0]) + (cards.length > 1 ? ' and ' + (cards.length - 1) + ' cards on top' : '') +
        (dst.kind === 'found' ? ' to the foundation' : ' to column ' + (dst.i + 1)) +
        (flipped ? ', turning over the ' + cardName(flipped) : '') + '.');
    }
    if (!checkWin()) scheduleStuckCheck();
    return true;
  }

  function undo() {
    if (state !== 'playing' && state !== 'stuck') return;
    if (!hist.length || won) { showMsg('Nothing to undo yet.'); return; }
    var s = hist.pop();
    tab = s.tab; found = s.found; score = s.score;
    moves++; // come l'originale: l'undo conta come mossa
    hintMark = null; selection = null; drag = null;
    if (state === 'stuck') { state = 'playing'; overlayEl.classList.add('hidden'); }
    tone(300, 0.05, 'triangle', 0.05);
    updateHud(); save();
    announce('Move taken back. ' + score + ' points, ' + moves + ' moves.');
    scheduleStuckCheck();
  }

  function checkWin() {
    if (!found.every(function (f) { return f.length === 13; })) return false;
    won = true; winSound();
    var t = Math.round(time);
    lastTotal = score + (t > 30 ? Math.round(500000 / t) : 0); // bonus tempo originale
    var best = store.get(bestKey(), 0) || 0;
    lastRecord = lastTotal > best && best > 0;
    if (lastTotal > best) store.set(bestKey(), lastTotal);
    if (!suppressSave) {
      store.set('wins', (store.get('wins', 0) || 0) + 1);
      store.del('save');
    }
    layout();
    fly = [];
    if (!reduced) found.forEach(function (p, f) {
      p.forEach(function (c, k) {
        fly.push({ c: c, x: geo.found[f].x, y: geo.found[f].y, vx: -150 - Math.random() * 300 + f * 90, vy: -Math.random() * 300, d: k * 0.05 + f * 0.6 });
      });
    });
    announce('Yukon solved! ' + lastTotal + ' points in ' + fmt(t) + ' and ' + moves + ' moves.');
    clearTimeout(winTimer);
    winTimer = setTimeout(showWin, reduced ? 350 : 1800);
    return true;
  }

  // ── mosse legali valutate (hint, tap, stallo) ──
  function legalMoves() {
    var out = [];
    function value(src, dst, cards) {
      var v = 0, card = cards[0];
      var flips = src.kind === 'tab' && src.idx > 0 && !tab[src.i][src.idx - 1].up;
      if (flips) v += 100;
      if (dst.kind === 'found') v += 60 + (card.r === 1 ? 20 : 0);
      else {
        var dest = tab[dst.i], top = dest[dest.length - 1];
        if (!top) v += flips ? 40 : 4; // Re in colonna vuota
        else if (top.s === card.s) v += 18; // sequenza di seme
        else v += 8;
        // rompere una sequenza già giusta costa, se non scopre niente
        if (src.kind === 'tab' && src.idx > 0) {
          var below = tab[src.i][src.idx - 1];
          if (below.up && below.r === card.r + 1 &&
              (variant ? below.s === card.s : red(below) !== red(card)) && !flips) v -= 34;
        }
        if (src.kind === 'found') v -= 45; // riportare giù una carta: ultima spiaggia
      }
      v += Math.min(cards.length, 6);
      return v;
    }
    for (var i = 0; i < 7; i++) {
      for (var idx = 0; idx < tab[i].length; idx++) {
        if (!tab[i][idx].up) continue;
        var src = { kind: 'tab', i: i, idx: idx }, cards = cardsFrom(src);
        if (cards.length === 1) {
          var f = foundFor(cards[0]);
          if (f >= 0) out.push({ src: src, dst: { kind: 'found', i: f }, v: value(src, { kind: 'found', i: f }, cards) });
        }
        for (var j = 0; j < 7; j++) {
          if (j === i || !canTab(cards[0], j)) continue;
          if (!tab[j].length && idx === 0) continue; // Re con tutta la colonna in colonna vuota: inutile
          out.push({ src: src, dst: { kind: 'tab', i: j }, v: value(src, { kind: 'tab', i: j }, cards) });
        }
      }
    }
    for (var f2 = 0; f2 < 4; f2++) {
      if (!found[f2].length) continue;
      var fsrc = { kind: 'found', i: f2 }, fcard = cardsFrom(fsrc);
      for (var j2 = 0; j2 < 7; j2++) {
        if (!canTab(fcard[0], j2)) continue;
        out.push({ src: fsrc, dst: { kind: 'tab', i: j2 }, v: value(fsrc, { kind: 'tab', i: j2 }, fcard) });
      }
    }
    return out.sort(function (a, b) { return b.v - a.v; });
  }

  function explainMove(m) {
    var cards = cardsFrom(m.src), card = cards[0];
    var flips = m.src.kind === 'tab' && m.src.idx > 0 && !tab[m.src.i][m.src.idx - 1].up;
    var txt = 'Move the ' + cardName(card);
    if (cards.length > 1) txt += ' with the ' + (cards.length - 1) + ' cards on top';
    if (m.dst.kind === 'found') txt += ' to its foundation';
    else {
      var dest = tab[m.dst.i], top = dest[dest.length - 1];
      txt += top ? ' onto the ' + cardName(top) : ' into the empty column';
    }
    if (flips) txt += ' and turn over a face-down card';
    else if (m.dst.kind === 'tab' && tab[m.dst.i].length && tab[m.dst.i][tab[m.dst.i].length - 1].s === card.s) txt += ' to build a same-suit run';
    return txt + '.';
  }

  function hint() {
    if (state !== 'playing' || won) return;
    var ms = legalMoves();
    if (!ms.length) { showMsg('No moves left: undo or start a new game.'); tone(170, 0.08, 'square', 0.05); return; }
    var m = ms[0];
    hintMark = { src: m.src, dst: m.dst };
    showMsg(explainMove(m));
    announce('Hint: ' + explainMove(m));
    tone(880, 0.06, 'sine', 0.05);
  }

  function scheduleStuckCheck() {
    clearTimeout(stuckTimer);
    if (suppressSave || autoFreeze) return;
    stuckTimer = setTimeout(function () {
      if (state !== 'playing' || won || drag) return;
      if (sorted()) return; // la chiusura automatica sta arrivando
      if (!legalMoves().length) showStuck();
    }, 650);
  }

  function autoFoundations() {
    if (state !== 'playing' || won) return;
    var moved = 0, again = true;
    while (again) {
      again = false;
      for (var i = 0; i < 7 && !again; i++) {
        var t = tab[i];
        if (t.length && t[t.length - 1].up) {
          var f = foundFor(t[t.length - 1]);
          if (f >= 0) { again = tryMove({ kind: 'tab', i: i, idx: t.length - 1 }, { kind: 'found', i: f }, true); if (again) moved++; }
        }
      }
    }
    if (moved) { showMsg(moved + (moved === 1 ? ' card' : ' cards') + ' sent to the foundations.'); announce(moved + ' cards sent to the foundations.'); }
    else { showMsg('No card can go to a foundation yet: foundations start with Aces and build up by suit.'); tone(170, 0.08, 'square', 0.05); }
  }

  function explainInvalid(src, dst) {
    var cards = cardsFrom(src), card = cards[0];
    if (!cards.length) return 'Nothing to move there.';
    if (dst.kind === 'found') {
      if (cards.length > 1) return 'Only the top card of a column can go to a foundation: move the ' + cardName(card) + ' group onto a column first.';
      var p = found[dst.i], top = p[p.length - 1];
      if (!top) return 'Foundations start with an Ace: the ' + cardName(card) + ' cannot start one.';
      return 'That foundation needs the ' + RANK_NAMES[top.r + 1] + ' of ' + SUIT_NAMES[top.s] + ' next.';
    }
    var dest = tab[dst.i], dtop = dest[dest.length - 1];
    if (!dtop) return 'Only a King can start an empty column: the ' + cardName(card) + ' cannot.';
    if (dtop.r !== card.r + 1) return 'The ' + cardName(card) + ' needs a ' + RANK_NAMES[card.r + 1] + ' to land on, not the ' + cardName(dtop) + '.';
    if (variant) return 'Russian rules build in the same suit: the ' + cardName(card) + ' needs the ' + RANK_NAMES[card.r + 1] + ' of ' + SUIT_NAMES[card.s] + '.';
    return 'Colours must alternate: the ' + cardName(card) + ' needs a ' + (red(card) ? 'black' : 'red') + ' ' + RANK_NAMES[card.r + 1] + '.';
  }

  function autoMove(src) {
    var ms = legalMoves().filter(function (m) {
      return m.src.kind === src.kind && m.src.i === src.i && (src.kind === 'found' || m.src.idx === src.idx);
    });
    if (ms.length) { tryMove(ms[0].src, ms[0].dst); return true; }
    var cards = cardsFrom(src);
    showMsg(cards.length && cards[0].r === 13
      ? 'That King needs an empty column, and there is none free for it.'
      : 'The ' + cardName(cards[0]) + ' has nowhere to go right now: it needs ' +
        (variant ? 'the ' + RANK_NAMES[cards[0].r + 1] + ' of ' + SUIT_NAMES[cards[0].s]
                 : 'a ' + (red(cards[0]) ? 'black' : 'red') + ' ' + RANK_NAMES[cards[0].r + 1]) +
        (cards.length === 1 ? ' or its foundation.' : '.'));
    tone(160, 0.08, 'square', 0.04);
    return false;
  }

  // ── geometria ──
  function layout() {
    var land = W > H * 1.15, short = H <= 520;
    var barH = short ? 62 : 88;
    var margin = W < 560 ? 10 : 24;
    var cw, ch, gap, rowY, foundY;
    if (land) {
      rowY = (short ? 66 : 104) + 14;
      var availH = H - rowY - barH;
      cw = Math.min((W - margin * 2) / 8.55, availH / 3.55, 112);
      ch = cw * 1.42;
      var fw = cw * 0.8, fh = fw * 1.42;
      gap = Math.max(6, (W - margin * 2 - cw * 7 - fw) / 7);
      geo = { cw: cw, ch: ch, gap: gap, rowY: rowY, land: land, barH: barH, margin: margin, found: [] };
      geo.x = function (i) { return margin + i * (cw + gap); };
      var step = availH > fh ? (availH - fh) / 3 : fh * 0.5;
      for (var f = 0; f < 4; f++) geo.found.push({ x: W - margin - fw, y: rowY + f * step, w: fw, h: fh });
    } else {
      foundY = 146;
      gap = 6;
      cw = Math.min((W - margin * 2 - gap * 6) / 7, 110);
      ch = cw * 1.42;
      rowY = foundY + ch + 14;
      geo = { cw: cw, ch: ch, gap: gap, rowY: rowY, land: land, barH: barH, margin: margin, foundY: foundY, found: [] };
      geo.x = function (i) { return margin + i * (cw + gap); };
      for (var f2 = 0; f2 < 4; f2++) geo.found.push({ x: geo.x(3 + f2), y: foundY, w: cw, h: ch });
    }
  }
  function fanStep(t) {
    var avail = H - geo.barH - geo.rowY - geo.ch - 6;
    var down = t.filter(function (c) { return !c.up; }).length, up = t.length - down;
    var sd = geo.ch * 0.16;
    // ventaglio ampio fino a riempire lo spazio: le colonne Yukon sono corte
    var su = up > 1 ? clamp((avail - down * sd) / (up - 1), geo.ch * 0.26, geo.ch * (geo.land ? 0.92 : 0.88)) : geo.ch * 0.52;
    var need = down * sd + Math.max(0, up - 1) * su;
    if (need > avail && need > 0) { var k = Math.max(avail, 10) / need; sd *= k; su *= k; }
    return [sd, su];
  }
  function tabPos(i, idx) {
    var t = tab[i], steps = fanStep(t), y = geo.rowY;
    for (var k = 0; k < idx; k++) y += t[k].up ? steps[1] : steps[0];
    return { x: geo.x(i), y: y };
  }
  var posOf = function (src, k) {
    if (src.kind === 'tab') return tabPos(src.i, src.idx + k);
    var p = geo.found[src.i]; return { x: p.x, y: p.y };
  };
  function cardAt(c, p) {
    var a = null;
    for (var i = 0; i < anims.length; i++) if (anims[i].card === c) { a = anims[i]; break; }
    if (!a) return p;
    var e = 1 - Math.pow(1 - Math.min(a.t, 1), 3);
    return { x: a.from.x + (p.x - a.from.x) * e, y: a.from.y + (p.y - a.from.y) * e };
  }

  // ── disegno ──
  function isDark() { return document.documentElement.getAttribute('data-theme') !== 'light'; }
  function draw() {
    if (!tab) return;
    layout();
    var dark = isDark();
    // tavola del rifugio: assi di legno scuro con venature
    var g = ctx.createLinearGradient(0, 0, 0, H);
    if (dark) { g.addColorStop(0, '#3c2410'); g.addColorStop(0.55, '#2e1a0d'); g.addColorStop(1, '#211106'); }
    else { g.addColorStop(0, '#5d3a1e'); g.addColorStop(0.55, '#4a2c17'); g.addColorStop(1, '#38200f'); }
    ctx.fillStyle = g; ctx.fillRect(0, 0, W, H);
    var plank = Math.max(54, H / 9);
    ctx.save();
    for (var py = plank; py < H; py += plank) {
      ctx.fillStyle = 'rgba(0,0,0,.38)'; ctx.fillRect(0, py, W, 2);
      ctx.fillStyle = 'rgba(255,220,170,.10)'; ctx.fillRect(0, py + 2, W, 1);
    }
    ctx.strokeStyle = 'rgba(0,0,0,.16)'; ctx.lineWidth = 1;
    for (var gi = 0; gi < 26; gi++) {
      var gy = ((gi * 137) % Math.max(H, 1)) + Math.sin(gi * 2.3) * 6;
      ctx.beginPath(); ctx.moveTo(0, gy);
      for (var gx = 0; gx <= W; gx += 90) ctx.lineTo(gx, gy + Math.sin(gx / 160 + gi) * 3);
      ctx.stroke();
    }
    // neve leggera sui bordi di legno
    ctx.fillStyle = 'rgba(246,239,224,.5)';
    for (var sn = 0; sn < 40; sn++) {
      var sx = (sn * 173) % Math.max(W, 1), sy = (sn * 61) % Math.max(Math.floor(H * 0.16), 1);
      ctx.beginPath(); ctx.arc(sx, sy, sn % 3 === 0 ? 2 : 1.3, 0, Math.PI * 2); ctx.fill();
    }
    ctx.restore();
    // coperta di lana a quadri rossa/nera sotto le carte
    var bx = Math.max(4, geo.margin - 12);
    var by = (geo.land ? geo.rowY : geo.foundY) - 14;
    var bw = W - bx * 2, bh = H - geo.barH + 12 - by;
    ctx.save();
    ctx.shadowColor = 'rgba(0,0,0,.5)'; ctx.shadowBlur = 22; ctx.shadowOffsetY = 8;
    ctx.beginPath(); ctx.roundRect(bx, by, bw, bh, 14);
    ctx.fillStyle = dark ? '#6b1d1d' : '#7c2222'; ctx.fill();
    ctx.restore();
    ctx.save();
    ctx.beginPath(); ctx.roundRect(bx, by, bw, bh, 14); ctx.clip();
    var cell = Math.max(44, Math.min(76, W / 13));
    ctx.fillStyle = 'rgba(24,12,8,.52)';
    for (var vx = bx; vx < bx + bw; vx += cell * 2) ctx.fillRect(vx, by, cell, bh);
    for (var hy = by; hy < by + bh; hy += cell * 2) ctx.fillRect(bx, hy, bw, cell);
    ctx.fillStyle = 'rgba(243,229,200,.34)';
    for (var lx = bx + cell; lx < bx + bw; lx += cell * 2) ctx.fillRect(lx, by, 2, bh);
    for (var ly = by + cell; ly < by + bh; ly += cell * 2) ctx.fillRect(bx, ly, bw, 2);
    // pini ricamati negli angoli della coperta + neve
    function pine(px2, py2, ph) {
      ctx.fillStyle = 'rgba(28,52,38,.85)';
      for (var t = 0; t < 3; t++) {
        var tw = ph * (0.62 - t * 0.15), ty = py2 - ph * t * 0.26;
        ctx.beginPath();
        ctx.moveTo(px2 - tw / 2, ty); ctx.lineTo(px2 + tw / 2, ty); ctx.lineTo(px2, ty - ph * 0.42);
        ctx.closePath(); ctx.fill();
      }
      ctx.fillStyle = 'rgba(246,239,224,.75)';
      ctx.beginPath(); ctx.ellipse(px2, py2 + 3, ph * 0.42, 4, 0, 0, Math.PI * 2); ctx.fill();
    }
    var ph2 = Math.min(64, Math.max(34, H * 0.09));
    pine(bx + 26, by + bh - 8, ph2); pine(bx + bw - 26, by + bh - 8, ph2);
    if (!geo.land) { pine(bx + 34, geo.foundY + geo.ch - 4, ph2 * 1.15); pine(bx + 92, geo.foundY + geo.ch - 4, ph2 * 0.85); }
    ctx.restore();
    ctx.save();
    ctx.strokeStyle = 'rgba(243,229,200,.55)'; ctx.lineWidth = 2; ctx.setLineDash([9, 7]);
    ctx.beginPath(); ctx.roundRect(bx + 7, by + 7, bw - 14, bh - 14, 10); ctx.stroke();
    ctx.restore();
    var v = ctx.createRadialGradient(W / 2, H / 2, Math.min(W, H) * 0.4, W / 2, H / 2, Math.max(W, H) * 0.78);
    v.addColorStop(0, 'rgba(0,0,0,0)'); v.addColorStop(1, 'rgba(0,0,0,.26)');
    ctx.fillStyle = v; ctx.fillRect(0, 0, W, H);

    var cw = geo.cw, ch = geo.ch, f, i, k;
    function mark(x, y, w, h, color, dashed) {
      ctx.save();
      ctx.strokeStyle = color; ctx.lineWidth = 3;
      if (dashed) ctx.setLineDash([8, 6]);
      ctx.beginPath(); ctx.roundRect(x - 3, y - 3, w + 6, h + 6, w * 0.1); ctx.stroke();
      ctx.restore();
    }
    function slotDraw(x, y, w, h, label) {
      ctx.save();
      ctx.beginPath(); ctx.roundRect(x, y, w, h, w * 0.09);
      ctx.fillStyle = 'rgba(24,10,5,.38)'; ctx.fill();
      ctx.strokeStyle = 'rgba(243,229,200,.62)'; ctx.lineWidth = 1.8;
      ctx.setLineDash([6, 5]); ctx.stroke(); ctx.setLineDash([]);
      ctx.fillStyle = 'rgba(243,229,200,.72)';
      ctx.font = '800 ' + Math.round(w * 0.24) + 'px system-ui, sans-serif';
      ctx.textAlign = 'center'; ctx.textBaseline = 'middle';
      ctx.fillText(label, x + w / 2, y + h / 2);
      ctx.restore();
    }
    // fondazioni
    for (f = 0; f < 4; f++) {
      var p = geo.found[f], pile = found[f];
      slotDraw(p.x, p.y, p.w, p.h, 'A');
      if (pile.length > 1) C.face(ctx, p.x, p.y, p.w, p.h, pile[pile.length - 2]);
      if (pile.length && !(drag && drag.moved && drag.src.kind === 'found' && drag.src.i === f)) {
        var top = pile[pile.length - 1], q = cardAt(top, p);
        C.face(ctx, q.x, q.y, p.w, p.h, top,
          hintMark && hintMark.src.kind === 'found' && hintMark.src.i === f ? 'hint' : null);
      }
      if (hintMark && hintMark.dst.kind === 'found' && hintMark.dst.i === f) mark(p.x, p.y, p.w, p.h, '#e3aa4a', true);
      if (kbActive && cursor.zone === 'found' && cursor.i === f) mark(p.x, p.y, p.w, p.h, '#ffffff', true);
      if (selection && selection.kind === 'found' && selection.i === f) mark(p.x, p.y, p.w, p.h, '#e3aa4a', false);
    }
    // colonne
    for (i = 0; i < 7; i++) {
      slotDraw(geo.x(i), geo.rowY, cw, ch, 'K');
      if (hintMark && hintMark.dst.kind === 'tab' && hintMark.dst.i === i) {
        var dp = tab[i].length ? tabPos(i, tab[i].length - 1) : { x: geo.x(i), y: geo.rowY };
        mark(dp.x, dp.y, cw, ch, '#e3aa4a', true);
      }
      for (k = 0; k < tab[i].length; k++) {
        if (drag && drag.moved && drag.src.kind === 'tab' && drag.src.i === i && k >= drag.src.idx) continue;
        var c = tab[i][k], pos = tabPos(i, k), at = cardAt(c, pos);
        var hl = null;
        if (hintMark && hintMark.src.kind === 'tab' && hintMark.src.i === i && k === hintMark.src.idx) hl = 'hint';
        if (c.up) C.face(ctx, at.x, at.y, cw, ch, c, hl);
        else C.back(ctx, at.x, at.y, cw, ch, '#8e2323');
        if (kbActive && cursor.zone === 'tab' && cursor.i === i && cursor.idx === k) mark(pos.x, pos.y, cw, ch, '#ffffff', true);
        if (selection && selection.kind === 'tab' && selection.i === i && k === selection.idx) mark(pos.x, pos.y, cw, ch, '#e3aa4a', false);
      }
      if (kbActive && cursor.zone === 'tab' && cursor.i === i && !tab[i].length) mark(geo.x(i), geo.rowY, cw, ch, '#ffffff', true);
    }
    // trascinamento / selezione al tocco
    if (drag && drag.moved) {
      drag.cards.forEach(function (c, kk) {
        ctx.save();
        ctx.shadowColor = 'rgba(0,0,0,.45)'; ctx.shadowBlur = 16; ctx.shadowOffsetY = 8;
        C.face(ctx, drag.x - drag.ox, drag.y - drag.oy + kk * ch * 0.26, cw, ch, c);
        ctx.restore();
      });
    } else if (drag) {
      drag.cards.forEach(function (c, kk) {
        var pos = posOf(drag.src, kk);
        var w2 = drag.src.kind === 'found' ? geo.found[drag.src.i].w : cw;
        var h2 = drag.src.kind === 'found' ? geo.found[drag.src.i].h : ch;
        C.face(ctx, pos.x, pos.y, w2, h2, c, 'sel');
      });
    }
    if (won) for (var fi = 0; fi < fly.length; fi++) {
      var fc = fly[fi];
      if (fc.d <= 0) C.face(ctx, fc.x, fc.y, cw, ch, fc.c);
    }
    for (var pi = 0; pi < particles.length; pi++) {
      var pt = particles[pi];
      ctx.globalAlpha = Math.max(0, pt.life);
      ctx.fillStyle = pt.col;
      ctx.fillRect(pt.x, pt.y, 4, 4);
    }
    ctx.globalAlpha = 1;
  }

  function burst(x, y, n) {
    if (reduced) return;
    for (var i = 0; i < n; i++) particles.push({
      x: x, y: y, vx: (Math.random() - 0.5) * 380, vy: -Math.random() * 300 - 40,
      life: 0.8 + Math.random() * 0.5, col: ['#e3aa4a', '#fff6e3', '#c22735', '#7fae8a'][i % 4]
    });
  }

  // ── HUD / messaggi ──
  function updateHud() {
    $('hud-variant').textContent = variant ? 'Russian' : 'Yukon';
    $('hud-moves').textContent = moves + ' moves · ' + fmt(time);
    var home = found ? found.reduce(function (a, f) { return a + f.length; }, 0) : 0;
    $('hud-found').textContent = home + '/52';
    $('hud-bar').style.width = (home / 52 * 100) + '%';
    $('hud-score').textContent = score + ' pts';
    $('btn-undo').disabled = !hist || !hist.length || won;
  }
  function showMsg(txt) {
    msgEl.textContent = txt;
    msgEl.classList.remove('hidden');
    clearTimeout(msgTimer);
    msgTimer = setTimeout(function () { msgEl.classList.add('hidden'); }, 3200);
  }
  function announce(txt) { srEl.textContent = txt; }

  // ── input puntatore ──
  var inside = function (p, x, y, w, h) { return p.x >= x && p.x <= x + w && p.y >= y && p.y <= y + h; };
  function pick(p) {
    var f, i, k;
    for (f = 3; f >= 0; f--) {
      var fp = geo.found[f];
      if (found[f].length && inside(p, fp.x, fp.y, fp.w, fp.h)) return { kind: 'found', i: f };
    }
    for (i = 0; i < 7; i++) {
      var t = tab[i];
      for (k = t.length - 1; k >= 0; k--) {
        var q = tabPos(i, k);
        var h = k === t.length - 1 ? geo.ch : tabPos(i, k + 1).y - q.y;
        if (inside(p, q.x, q.y, geo.cw, Math.max(h, 14))) {
          if (!t[k].up) return { kind: 'down', i: i, idx: k };
          return { kind: 'tab', i: i, idx: k };
        }
      }
    }
    return null;
  }
  function evtPos(e) {
    var r = canvas.getBoundingClientRect();
    return { x: e.clientX - r.left, y: e.clientY - r.top };
  }
  canvas.addEventListener('pointerdown', function (e) {
    if (state !== 'playing' || won) return;
    kbActive = false;
    var p = evtPos(e), src = pick(p);
    if (!src) return;
    if (src.kind === 'down') {
      showMsg('That card is face down: move the cards on top of its column to turn it over.');
      tone(170, 0.08, 'square', 0.04);
      return;
    }
    var q = posOf(src, 0);
    drag = { src: src, cards: cardsFrom(src), x: p.x, y: p.y, ox: p.x - q.x, oy: p.y - q.y, sx: p.x, sy: p.y, moved: false };
    try { canvas.setPointerCapture(e.pointerId); } catch (err) { /* ok */ }
    e.preventDefault();
  });
  canvas.addEventListener('pointermove', function (e) {
    if (!drag) return;
    var p = evtPos(e);
    drag.x = p.x; drag.y = p.y;
    if (Math.hypot(p.x - drag.sx, p.y - drag.sy) > 8) drag.moved = true;
  });
  function pointerUp(e) {
    if (!drag) return;
    var d = drag; drag = null;
    if (state !== 'playing' || won) return;
    if (!d.moved) { autoMove(d.src); return; }
    var p = evtPos(e);
    var cx = p.x - d.ox + geo.cw / 2, cy = p.y - d.oy + geo.ch / 2;
    var best = null, bd = 1e9, f, i;
    for (f = 0; f < 4; f++) {
      var fp = geo.found[f];
      var dd = Math.hypot(cx - fp.x - fp.w / 2, cy - fp.y - fp.h / 2);
      if (dd < bd) { bd = dd; best = { kind: 'found', i: f }; }
    }
    for (i = 0; i < 7; i++) {
      var q = tab[i].length ? tabPos(i, tab[i].length - 1) : { x: geo.x(i), y: geo.rowY };
      var dd2 = Math.hypot(cx - q.x - geo.cw / 2, cy - q.y - geo.ch / 2);
      if (dd2 < bd) { bd = dd2; best = { kind: 'tab', i: i }; }
    }
    if (best && bd < geo.cw * 1.35) {
      if (!tryMove(d.src, best)) { showMsg(explainInvalid(d.src, best)); tone(180, 0.05, 'square', 0.03); }
    } else tone(180, 0.05, 'square', 0.03);
  }
  canvas.addEventListener('pointerup', pointerUp);
  canvas.addEventListener('pointercancel', function () { drag = null; });

  // ── tastiera ──
  function firstUp(i) {
    for (var k = 0; k < tab[i].length; k++) if (tab[i][k].up) return k;
    return Math.max(0, tab[i].length - 1);
  }
  function clampCursor() {
    if (cursor.zone === 'found') { cursor.i = clamp(cursor.i, 0, 3); return; }
    cursor.i = clamp(cursor.i, 0, 6);
    if (!tab[cursor.i].length) { cursor.idx = 0; return; }
    cursor.idx = clamp(cursor.idx, firstUp(cursor.i), tab[cursor.i].length - 1);
  }
  function cursorSrc() {
    if (cursor.zone === 'found') return found[cursor.i].length ? { kind: 'found', i: cursor.i } : null;
    var t = tab[cursor.i];
    return t.length && t[cursor.idx] && t[cursor.idx].up ? { kind: 'tab', i: cursor.i, idx: cursor.idx } : null;
  }
  function describeCursor() {
    if (cursor.zone === 'found') {
      var p = found[cursor.i];
      announce('Foundation ' + (cursor.i + 1) + (p.length ? ': ' + cardName(p[p.length - 1]) : ': empty, waiting for an Ace') + '.');
    } else {
      var t = tab[cursor.i];
      announce(t.length ? 'Column ' + (cursor.i + 1) + ': ' + cardName(t[cursor.idx]) +
        (cursor.idx < t.length - 1 ? ' with ' + (t.length - 1 - cursor.idx) + ' cards on top' : '') + '.'
        : 'Column ' + (cursor.i + 1) + ': empty, only a King can go here.');
    }
  }
  document.addEventListener('keydown', function (e) {
    var code = e.code;
    if (code === 'Escape' && fsElement()) return; // Esc exits fullscreen, no pause
    if (code === 'KeyM') { toggleSound(); return; }
    if (state === 'paused') {
      if (code === 'Escape' || code === 'KeyP') resume();
      return;
    }
    if (state !== 'playing') return;
    if (code === 'Escape' || code === 'KeyP') {
      if (selection) { selection = null; announce('Selection cancelled.'); }
      else pause();
      return;
    }
    if (won) return;
    if (code === 'KeyZ' || code === 'Backspace') { undo(); e.preventDefault(); return; }
    if (code === 'KeyH') { hint(); return; }
    if (code === 'KeyA') { autoFoundations(); return; }
    if (code.indexOf('Arrow') === 0) {
      kbActive = true;
      if (code === 'ArrowLeft') {
        if (cursor.zone === 'found') cursor.i--;
        else cursor.i--;
      } else if (code === 'ArrowRight') cursor.i++;
      else if (code === 'ArrowUp') {
        if (cursor.zone === 'tab') {
          if (cursor.idx > firstUp(cursor.i)) cursor.idx--;
          else { cursor.zone = 'found'; cursor.i = Math.min(cursor.i, 3); }
        }
      } else if (code === 'ArrowDown') {
        if (cursor.zone === 'found') { cursor.zone = 'tab'; cursor.idx = tab[cursor.i].length ? tab[cursor.i].length - 1 : 0; }
        else if (cursor.idx < tab[cursor.i].length - 1) cursor.idx++;
      }
      clampCursor(); describeCursor();
      e.preventDefault();
      return;
    }
    if (code === 'Enter' || code === 'Space') {
      kbActive = true;
      if (!selection) {
        var src = cursorSrc();
        if (src) {
          selection = src;
          var cards = cardsFrom(src);
          announce('Picked up the ' + cardName(cards[0]) + (cards.length > 1 ? ' with ' + (cards.length - 1) + ' cards on top' : '') + '. Move to a column or foundation and press Enter.');
          tone(660, 0.05, 'sine', 0.05);
        } else showMsg(cursor.zone === 'found' ? 'That foundation is empty.' : 'That column is empty: only a King can go here.');
      } else {
        var dst = cursor.zone === 'found' ? { kind: 'found', i: cursor.i } : { kind: 'tab', i: cursor.i };
        var same = selection.kind === dst.kind && selection.i === dst.i;
        var sel = selection; selection = null;
        if (same && sel.kind === 'tab' && cursor.idx === sel.idx) autoMove(sel);
        else if (!tryMove(sel, dst)) { showMsg(explainInvalid(sel, dst)); tone(180, 0.05, 'square', 0.03); }
      }
      e.preventDefault();
    }
  });

  // ── guscio: start / pausa / fine / stallo ──
  function refreshStart() {
    var sv = loadSave();
    var wins = store.get('wins', 0) || 0, played = store.get('played', 0) || 0;
    var best0 = store.get('best0', 0) || 0, best1 = store.get('best1', 0) || 0;
    $('card0-text').textContent = 'Build down in alternating colours. Dig deep to free buried Aces.' +
      (best0 ? ' Best: ' + best0 + '.' : '');
    $('card1-text').textContent = 'Build down in the same suit. Much harder: plan each suit separately.' +
      (best1 ? ' Best: ' + best1 + '.' : '');
    var play = $('btn-play'), alt = $('btn-play-alt');
    if (sv) {
      var home = sv.found.reduce(function (a, f) { return a + f.length; }, 0);
      play.textContent = 'Continue ' + (sv.variant ? 'Russian' : 'Yukon');
      play.dataset.action = 'continue';
      alt.textContent = 'New ' + (sv.variant ? 'Russian' : 'Yukon') + ' game instead';
      alt.dataset.variant = sv.variant ? '1' : '0';
      alt.classList.remove('hidden');
      $('record').textContent = 'Saved game: ' + sv.score + ' points · ' + sv.moves + ' moves · ' + home + '/52 home' +
        (wins ? ' · ' + wins + (wins === 1 ? ' win' : ' wins') : '') + (played ? ' · ' + played + ' games' : '');
    } else {
      play.textContent = 'Play Yukon';
      play.dataset.action = 'new0';
      alt.classList.add('hidden');
      $('record').textContent = played
        ? wins + (wins === 1 ? ' win' : ' wins') + ' · ' + played + ' games' +
          (best0 ? ' · Yukon best ' + best0 : '') + (best1 ? ' · Russian best ' + best1 : '')
        : 'Drag or tap cards, H for a hint, Z to undo. Your game saves itself.';
    }
  }
  function toMenu() {
    state = 'menu';
    overlayEl.classList.add('hidden');
    hudEl.classList.add('hidden'); scoreEl.classList.add('hidden'); pauseEl.classList.add('hidden'); barEl.classList.add('hidden');
    msgEl.classList.add('hidden');
    refreshStart();
    startEl.classList.remove('hidden');
  }
  function showPanel(eyebrow, title, text, primary, secondary) {
    $('ov-title').textContent = eyebrow;
    $('ov-name').textContent = title;
    $('ov-text').textContent = text;
    $('ov-primary').textContent = primary;
    $('ov-secondary').textContent = secondary;
    overlayEl.classList.remove('hidden');
    $('ov-primary').focus();
  }
  function pause() {
    if (state !== 'playing') return;
    state = 'paused'; drag = null;
    showPanel('Paused', 'Yukon Solitaire',
      (variant ? 'Russian' : 'Yukon') + ' · ' + score + ' points · ' + moves + ' moves · ' + fmt(time) + '. Your game is saved on this device.',
      'Resume', 'New game');
  }
  function resume() {
    if (state !== 'paused') return;
    state = 'playing';
    overlayEl.classList.add('hidden');
  }
  function showWin() {
    if (!won) return;
    state = 'over';
    showPanel(lastRecord ? 'New record' : 'Solved', 'Yukon solved!',
      lastTotal + ' points (' + score + ' + time bonus) · ' + fmt(time) + ' · ' + moves + ' moves' +
      (lastRecord ? ' · new ' + (variant ? 'Russian' : 'Yukon') + ' best!' : ' · best ' + (store.get(bestKey(), 0) || 0) + '.'),
      'Play again', 'Switch rules');
    burst(W / 2, H / 3, 60);
  }
  function showStuck() {
    state = 'stuck';
    showPanel('No moves left', 'Stuck in the snow',
      'No legal move remains in this ' + (variant ? 'Russian' : 'Yukon') + ' game (' + score + ' points, ' + moves + ' moves). Undo a few moves or deal a fresh table.',
      'Undo a move', 'New game');
    announce('No moves left. Undo a move or start a new game.');
  }

  $('btn-play').addEventListener('click', function () {
    if (this.dataset.action === 'continue') continueGame();
    else freshStart(0, true);
  });
  $('btn-play-alt').addEventListener('click', function () { freshStart(this.dataset.variant === '1' ? 1 : 0, true); });
  $('btn-mode1').addEventListener('click', function () { freshStart(1, true); });
  // dopo un click il focus non deve restare sul pulsante: Enter/Spazio sono del gioco
  document.addEventListener('click', function (e) {
    var b = e.target.closest && e.target.closest('.bar-btn, .pp-iconbtn');
    if (b) b.blur();
  });
  $('btn-pause').addEventListener('click', pause);
  $('btn-undo').addEventListener('click', undo);
  $('btn-hint').addEventListener('click', hint);
  $('btn-auto').addEventListener('click', autoFoundations);
  $('btn-new').addEventListener('click', function () { freshStart(variant, true); });
  $('ov-primary').addEventListener('click', function () {
    if (state === 'paused') resume();
    else if (state === 'stuck') undo();
    else if (state === 'over') freshStart(variant, true);
  });
  $('ov-secondary').addEventListener('click', function () {
    if (state === 'over') freshStart(variant ? 0 : 1, true);
    else freshStart(variant, true);
  });
  $('ov-menu').addEventListener('click', toMenu);

  // fullscreen: red button inside the game, also in the menu.
  // iPhone Safari has no element fullscreen: button hidden.
  // If the request is refused (iframe without allowfullscreen) it hides.
  var fsChangedAt = 0;
  function fsElement() { return document.fullscreenElement || document.webkitFullscreenElement || null; }
  function fsSupported() {
    var el = document.documentElement;
    return !!((document.fullscreenEnabled || document.webkitFullscreenEnabled) &&
              (el.requestFullscreen || el.webkitRequestFullscreen));
  }
  function syncFs() {
    fsChangedAt = Date.now();
    fsEl.setAttribute('aria-label', fsElement() ? 'Exit fullscreen' : 'Enter fullscreen');
  }
  if (!fsSupported()) fsEl.classList.add('hidden');
  document.addEventListener('fullscreenchange', syncFs);
  document.addEventListener('webkitfullscreenchange', syncFs);
  fsEl.addEventListener('click', function (e) {
    e.currentTarget.blur();
    try {
      var pr;
      if (fsElement()) pr = document.exitFullscreen ? document.exitFullscreen() : document.webkitExitFullscreen();
      else {
        var el = document.documentElement;
        pr = el.requestFullscreen ? el.requestFullscreen() : el.webkitRequestFullscreen();
      }
      if (pr && pr.catch) pr.catch(function () { fsEl.classList.add('hidden'); });
    } catch (err) { fsEl.classList.add('hidden'); }
  });

  function paintSound() {
    var b = $('btn-sound');
    b.setAttribute('aria-pressed', muted ? 'false' : 'true');
    b.setAttribute('aria-label', muted ? 'Sound off' : 'Sound on');
  }
  function toggleSound() {
    muted = !muted;
    store.set('muted', muted);
    paintSound();
    if (!muted) tone(660, 0.06, 'sine', 0.06);
  }
  $('btn-sound').addEventListener('click', toggleSound);

  document.addEventListener('visibilitychange', function () {
    if (document.hidden && state === 'playing' && !won) pause();
  });
  window.addEventListener('blur', function () {
    if (Date.now() - fsChangedAt < 600) return; // entering/leaving fullscreen
    if (state === 'playing' && !won && !autoFreeze) pause();
  });

  // ── ciclo ──
  function resize() {
    var dpr = Math.min(window.devicePixelRatio || 1, 2);
    W = window.innerWidth; H = window.innerHeight;
    canvas.width = Math.round(W * dpr);
    canvas.height = Math.round(H * dpr);
    ctx.setTransform(dpr, 0, 0, dpr, 0, 0);
    layout();
  }
  window.addEventListener('resize', resize);
  window.addEventListener('pewplay-theme', function () { /* il disegno segue il tema a ogni frame */ });

  var last = 0, hudSecond = -1;
  function loop(ts) {
    requestAnimationFrame(loop);
    var dt = Math.min((ts - last) / 1000 || 0, 0.05);
    last = ts;
    anims.forEach(function (a) { a.t += dt * 6; });
    anims = anims.filter(function (a) { return a.t < 1; });
    particles.forEach(function (p) { p.x += p.vx * dt; p.y += p.vy * dt; p.vy += 700 * dt; p.life -= dt; });
    particles = particles.filter(function (p) { return p.life > 0; });
    if (won) {
      fly.forEach(function (c) {
        c.d -= dt;
        if (c.d > 0) return;
        c.vy += 900 * dt; c.x += c.vx * dt; c.y += c.vy * dt;
        if (c.y > H - geo.ch) { c.y = H - geo.ch; c.vy *= -0.75; }
      });
    } else if (state === 'playing' && !autoFreeze) {
      time += dt;
      if (Math.floor(time) !== hudSecond) { hudSecond = Math.floor(time); updateHud(); }
      // chiusura automatica originale: tutto scoperto e in ordine decrescente
      if (sorted() && !drag) {
        autoT -= dt;
        if (autoT <= 0) {
          autoT = 0.08;
          for (var i = 0; i < 7; i++) {
            var t = tab[i];
            if (t.length) {
              var f = foundFor(t[t.length - 1]);
              if (f >= 0) { tryMove({ kind: 'tab', i: i, idx: t.length - 1 }, { kind: 'found', i: f }, true); break; }
            }
          }
        }
      }
    }
    draw();
  }

  // ── disposizioni per screenshot/prove (non toccano salvataggi né contatori) ──
  function arrange(n) {
    suppressSave = true; autoFreeze = true;
    if (n === 1) {
      variant = 0; deal(20261215);
      score = 0; moves = 0; time = 0;
    } else if (n === 2) {
      variant = 1; deal(777);
      // alcune carte basse già in fondazione, tavolo a metà partita
      var pull = function (r, s) {
        for (var i = 0; i < 7; i++) {
          var idx = tab[i].findIndex(function (c) { return c.r === r && c.s === s; });
          if (idx >= 0) return tab[i].splice(idx, 1)[0];
        }
        return null;
      };
      [[1, 0], [2, 0], [3, 0], [1, 1], [2, 1], [1, 2], [1, 3], [2, 3]].forEach(function (rs) {
        var c = pull(rs[0], rs[1]);
        if (c) { c.up = true; found[rs[1]].push(c); }
      });
      tab.forEach(function (t) { if (t.length && !t[t.length - 1].up) t[t.length - 1].up = true; });
      score = 85; moves = 21; time = 95;
    } else {
      variant = 0;
      found = [0, 1, 2, 3].map(function (s) {
        var pile = [];
        for (var r = 1; r <= 9; r++) pile.push({ r: r, s: s, up: true });
        return pile;
      });
      var mk = function (r, s) { return { r: r, s: s, up: true }; };
      tab = [
        [mk(13, 0), mk(12, 1), mk(11, 3), mk(10, 2)],
        [mk(13, 1), mk(12, 3), mk(11, 2), mk(10, 0)],
        [mk(13, 2), mk(12, 0), mk(11, 1), mk(10, 3)],
        [mk(13, 3), mk(12, 2), mk(11, 0), mk(10, 1)],
        [], [], []
      ];
      score = 410; moves = 63; time = 248;
    }
    hist = []; won = false; drag = null; anims = []; fly = []; hintMark = null; selection = null;
    enterGame(); updateHud();
    if (n === 2) hint();
  }

  window.__yukon = {
    arrange: arrange,
    state: function () {
      var ms = tab ? legalMoves() : [];
      return {
        state: state, variant: variant, score: score, moves: moves, time: Math.floor(time), won: won,
        hist: hist.length, legal: ms.length,
        hint: ms.length ? { src: ms[0].src, dst: ms[0].dst, v: ms[0].v } : null,
        tab: tab.map(function (c) { return c.map(function (x) { return [x.r, x.s, x.up ? 1 : 0]; }); }),
        found: found.map(function (c) { return c.map(function (x) { return [x.r, x.s, x.up ? 1 : 0]; }); })
      };
    },
    geo: function () { return { cw: geo.cw, ch: geo.ch, rowY: geo.rowY, gap: geo.gap, land: geo.land }; },
    cardXY: function (i, k) {
      var p = tabPos(i, k);
      var h = k === tab[i].length - 1 ? geo.ch : tabPos(i, k + 1).y - p.y;
      return { x: p.x + geo.cw / 2, y: p.y + Math.min(geo.ch / 2, Math.max(h, 14) / 2 + 2) };
    },
    colXY: function (i) {
      var p = tab[i].length ? tabPos(i, tab[i].length - 1) : { x: geo.x(i), y: geo.rowY };
      return { x: p.x + geo.cw / 2, y: p.y + geo.ch / 2 };
    },
    foundXY: function (f) { var p = geo.found[f]; return { x: p.x + p.w / 2, y: p.y + p.h / 2 }; }
  };

  // ── avvio ──
  variant = store.get('variant', 0) ? 1 : 0;
  deal(1234);
  score = 0; moves = 0; time = 0; hist = []; won = false;
  resize(); paintSound(); refreshStart(); updateHud();
  requestAnimationFrame(loop);
})();
