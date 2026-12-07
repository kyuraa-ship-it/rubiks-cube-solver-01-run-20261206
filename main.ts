// Rubik's Cube solver for make.fun bounty rubiks-cube-solver-01-run-20261206.
//
// Method: Kociemba's two-phase search. Phase 1 runs iterative deepening
// on the phase-1 length over lean coordinates (twist, flip, slice,
// cornerPerm), pruned by the twist/slice and flip/slice projection
// distances and a corner lower bound; children are ordered by phase-1
// distance. At subgroup states the edge permutation is reconstructed by
// replaying the path and phase 2 finishes optimally inside the subgroup
// with a branch-and-bound search pruned by corner/slicePerm and
// edge/slicePerm pattern databases. Six views (three subgroup axes, each
// also inverted) are tried per cube. Work is budgeted by node count only,
// never by wall clock, so two runs produce byte-identical output.
import { readFileSync, readdirSync, mkdirSync, writeFileSync } from 'node:fs';

// ---------------------------------------------------------------------------
// Cubie model (Kociemba facelet order: U R F D L B).
// A cube is {cp, co, ep, eo}: cp[i] = corner cubie at position i, co[i] its
// twist, ep[i] = edge cubie at position i, eo[i] its flip.
// BASIC[f] is the clockwise quarter turn of face f as a cubie permutation:
// applying move m to cube c gives out.cp[to] = c.cp[m.cp[to]] etc.
// ---------------------------------------------------------------------------
const BASIC = [
  { cp: [3, 0, 1, 2, 4, 5, 6, 7], co: [0, 0, 0, 0, 0, 0, 0, 0], ep: [3, 0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] },
  { cp: [4, 1, 2, 0, 7, 5, 6, 3], co: [2, 0, 0, 1, 1, 0, 0, 2], ep: [8, 1, 2, 3, 11, 5, 6, 7, 4, 9, 10, 0], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] },
  { cp: [1, 5, 2, 3, 0, 4, 6, 7], co: [1, 2, 0, 0, 2, 1, 0, 0], ep: [0, 9, 2, 3, 4, 8, 6, 7, 1, 5, 10, 11], eo: [0, 1, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0] },
  { cp: [0, 1, 2, 3, 5, 6, 7, 4], co: [0, 0, 0, 0, 0, 0, 0, 0], ep: [0, 1, 2, 3, 5, 6, 7, 4, 8, 9, 10, 11], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] },
  { cp: [0, 2, 6, 3, 4, 1, 5, 7], co: [0, 1, 2, 0, 0, 2, 1, 0], ep: [0, 1, 10, 3, 4, 5, 9, 7, 8, 2, 6, 11], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] },
  { cp: [0, 1, 3, 7, 4, 5, 2, 6], co: [0, 0, 1, 2, 0, 0, 2, 1], ep: [0, 1, 2, 11, 4, 5, 6, 10, 8, 9, 3, 7], eo: [0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 1, 1] },
];
const IDENTITY = { cp: [0, 1, 2, 3, 4, 5, 6, 7], co: [0, 0, 0, 0, 0, 0, 0, 0], ep: [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] };
function applyMove(c, m) {
  const cp = new Array(8), co = new Array(8), ep = new Array(12), eo = new Array(12);
  for (let to = 0; to < 8; to++) { const f = m.cp[to]; cp[to] = c.cp[f]; co[to] = (c.co[f] + m.co[to]) % 3; }
  for (let to = 0; to < 12; to++) { const f = m.ep[to]; ep[to] = c.ep[f]; eo[to] = (c.eo[f] + m.eo[to]) & 1; }
  return { cp, co, ep, eo };
}
function invertCube(c) {
  const cp = new Array(8), co = new Array(8), ep = new Array(12), eo = new Array(12);
  for (let i = 0; i < 8; i++) { cp[c.cp[i]] = i; co[c.cp[i]] = (3 - c.co[i]) % 3; }
  for (let i = 0; i < 12; i++) { ep[c.ep[i]] = i; eo[c.ep[i]] = c.eo[i]; }
  return { cp, co, ep, eo };
}
const FACE_LETTERS = 'URFDLB';
// The 18 half-turn-metric moves: for face f, indices 3f, 3f+1, 3f+2 are the
// clockwise quarter turn, the half turn and the counter-clockwise turn.
const MOVES18 = [];
for (let f = 0; f < 6; f++) { let c = IDENTITY; for (let p = 0; p < 3; p++) { c = applyMove(c, BASIC[f]); MOVES18.push(c); } }
const MOVE_NAMES = [];
for (let f = 0; f < 6; f++) for (const s of ['', '2', "'"]) MOVE_NAMES.push(FACE_LETTERS[f] + s);
const MOVE_FACE = new Int8Array(18);
for (let m = 0; m < 18; m++) MOVE_FACE[m] = (m / 3) | 0;
// Subgroup moves (phase 2): U, U2, U', D, D2, D', R2, L2, F2, B2.
const PHASE2_MOVES = [0, 1, 2, 9, 10, 11, 4, 7, 13, 16];
const EP_MOVE = MOVES18.map((m) => Int8Array.from(m.ep));

// ---------------------------------------------------------------------------
// Facelet string -> cubie cube. Facelet indices follow Kociemba's order:
// faces U, R, F, D, L, B, nine facelets each, row by row.
// ---------------------------------------------------------------------------
const CORNER_FACELET = [[8, 9, 20], [6, 18, 38], [0, 36, 47], [2, 45, 11], [29, 26, 15], [27, 44, 24], [33, 53, 42], [35, 17, 51]];
const CORNER_COLOR = [[0, 1, 2], [0, 2, 4], [0, 4, 5], [0, 5, 1], [3, 2, 1], [3, 4, 2], [3, 5, 4], [3, 1, 5]];
const EDGE_FACELET = [[5, 10], [7, 19], [3, 37], [1, 46], [32, 16], [28, 25], [30, 43], [34, 52], [23, 12], [21, 41], [50, 39], [48, 14]];
const EDGE_COLOR = [[0, 1], [0, 2], [0, 4], [0, 5], [3, 1], [3, 2], [3, 4], [3, 5], [2, 1], [2, 4], [5, 4], [5, 1]];
function cubeFromFacelets(s) {
  if (s.length !== 54) return null;
  const col = new Array(54);
  for (let i = 0; i < 54; i++) { const v = FACE_LETTERS.indexOf(s[i]); if (v < 0) return null; col[i] = v; }
  const cp = new Array(8), co = new Array(8), ep = new Array(12), eo = new Array(12);
  for (let i = 0; i < 8; i++) {
    const f = CORNER_FACELET[i];
    let found = false;
    for (let j = 0; j < 8 && !found; j++) for (let o = 0; o < 3; o++) {
      if (col[f[0]] === CORNER_COLOR[j][(3 - o) % 3] && col[f[1]] === CORNER_COLOR[j][(4 - o) % 3] && col[f[2]] === CORNER_COLOR[j][(5 - o) % 3]) { cp[i] = j; co[i] = o; found = true; break; }
    }
    if (!found) return null;
  }
  for (let i = 0; i < 12; i++) {
    const f = EDGE_FACELET[i];
    let found = false;
    for (let j = 0; j < 12 && !found; j++) for (let o = 0; o < 2; o++) {
      if (col[f[0]] === EDGE_COLOR[j][o] && col[f[1]] === EDGE_COLOR[j][1 - o]) { ep[i] = j; eo[i] = o; found = true; break; }
    }
    if (!found) return null;
  }
  return { cp, co, ep, eo };
}

// ---------------------------------------------------------------------------
// Whole-cube rotations, used to search the same cube from six views (three
// choices of subgroup axis, each also inverted). Facelet geometry: each
// facelet has a 3D position and an outward normal; a rotation permutes them.
// ---------------------------------------------------------------------------
function faceletGeom(i) {
  const face = (i / 9) | 0, r = ((i % 9) / 3) | 0, c = i % 3;
  switch (face) {
    case 0: return { p: [c - 1, 1, r - 1], n: [0, 1, 0] };
    case 1: return { p: [1, 1 - r, 1 - c], n: [1, 0, 0] };
    case 2: return { p: [c - 1, 1 - r, 1], n: [0, 0, 1] };
    case 3: return { p: [c - 1, -1, 1 - r], n: [0, -1, 0] };
    case 4: return { p: [-1, 1 - r, c - 1], n: [-1, 0, 0] };
    default: return { p: [1 - c, 1 - r, -1], n: [0, 0, -1] };
  }
}
const GEOM = [];
for (let i = 0; i < 54; i++) GEOM.push(faceletGeom(i));
function geomIndex(p, n) {
  for (let i = 0; i < 54; i++) {
    const g = GEOM[i];
    if (g.p[0] === p[0] && g.p[1] === p[1] && g.p[2] === p[2] && g.n[0] === n[0] && g.n[1] === n[1] && g.n[2] === n[2]) return i;
  }
  return -1;
}
function makeRotation(rot) {
  const perm = new Array(54);
  for (let i = 0; i < 54; i++) perm[i] = geomIndex(rot(GEOM[i].p), rot(GEOM[i].n));
  const normals = [[0, 1, 0], [1, 0, 0], [0, 0, 1], [0, -1, 0], [-1, 0, 0], [0, 0, -1]];
  const faceMap = new Array(6);
  for (let f = 0; f < 6; f++) for (let g = 0; g < 6; g++) {
    const rn = rot(normals[g]);
    if (rn[0] === normals[f][0] && rn[1] === normals[f][1] && rn[2] === normals[f][2]) faceMap[f] = g;
  }
  return { perm, faceMap };
}
const ROTATIONS = [
  makeRotation((v) => v),
  makeRotation(([x, y, z]) => [x, z, -y]),
  makeRotation(([x, y, z]) => [y, -x, z]),
];
// Mirror reflection (x -> -x) with L/R colours swapped back, giving six
// more views of the same cube. Reflection reverses rotation sense, so
// unmirroring a move flips its power (cw <-> ccw).
const MIRROR = (() => {
  const refl = ([x, y, z]) => [-x, y, z];
  const perm = new Array(54);
  for (let i = 0; i < 54; i++) perm[i] = geomIndex(refl(GEOM[i].p), refl(GEOM[i].n));
  const normals = [[0, 1, 0], [1, 0, 0], [0, 0, 1], [0, -1, 0], [-1, 0, 0], [0, 0, -1]];
  const faceMap = new Array(6);
  for (let f = 0; f < 6; f++) for (let g = 0; g < 6; g++) {
    const rn = refl(normals[g]);
    if (rn[0] === normals[f][0] && rn[1] === normals[f][1] && rn[2] === normals[f][2]) faceMap[f] = g;
  }
  return { perm, faceMap };
})();
function mirrorFacelets(s) {
  const out = new Array(54);
  for (let i = 0; i < 54; i++) {
    const ch = s[i];
    out[MIRROR.perm[i]] = ch === 'R' ? 'L' : ch === 'L' ? 'R' : ch;
  }
  return out.join('');
}
function unmirrorMoves(moves) {
  return moves.map((m) => {
    const p = m % 3;
    return MIRROR.faceMap[MOVE_FACE[m]] * 3 + (p === 1 ? 1 : 2 - p);
  });
}
function rotateFacelets(s, perm) {
  const out = new Array(54);
  for (let i = 0; i < 54; i++) out[perm[i]] = s[i];
  return out.join('');
}
function unrotateMoves(moves, faceMap) {
  return moves.map((m) => faceMap[MOVE_FACE[m]] * 3 + (m % 3));
}
function invertMoves(moves) {
  const out = [];
  for (let i = moves.length - 1; i >= 0; i--) {
    const m = moves[i], p = m % 3;
    out.push(MOVE_FACE[m] * 3 + (p === 1 ? 1 : 2 - p));
  }
  return out;
}

// ---------------------------------------------------------------------------
// Coordinates. twist: corner orientation (2187), flip: edge orientation
// (2048), slice: positions of the four slice edges FR FL BL BR (495),
// cornerPerm (40320), udEdgePerm (40320, subgroup only), slicePerm (24).
// ---------------------------------------------------------------------------
const POW3 = [1, 3, 9, 27, 81, 243, 729];
const FACT = [1, 1, 2, 6, 24, 120, 720, 5040, 40320];
const BINOM = [];
for (let n = 0; n < 13; n++) {
  BINOM.push(new Array(13).fill(0));
  BINOM[n][0] = 1;
  for (let k = 1; k <= n; k++) BINOM[n][k] = (BINOM[n - 1][k - 1] || 0) + (BINOM[n - 1][k] || 0);
}
function twistOf(co) { let t = 0; for (let i = 0; i < 7; i++) t += co[i] * POW3[6 - i]; return t; }
function flipOf(eo) { let f = 0; for (let i = 0; i < 11; i++) f += eo[i] << (10 - i); return f; }
function sliceOf(ep) {
  let idx = 0, seen = 0;
  for (let i = 0; i < 12; i++) if (ep[i] >= 8) { seen++; idx += BINOM[i][seen]; }
  return idx;
}
function permEncode(p, n) {
  let code = 0;
  for (let i = 0; i < n; i++) {
    let c = 0;
    for (let j = i + 1; j < n; j++) if (p[j] < p[i]) c++;
    code += c * FACT[n - 1 - i];
  }
  return code;
}
function permDecodeInto(code, n, out) {
  let used = 0;
  for (let i = 0; i < n; i++) {
    const f = FACT[n - 1 - i];
    let idx = (code / f) | 0;
    code -= idx * f;
    let v = -1;
    for (let cand = 0; cand < n; cand++) {
      if (used & (1 << cand)) continue;
      if (idx === 0) { v = cand; break; }
      idx--;
    }
    out[i] = v;
    used |= 1 << v;
  }
}
function cornerPermOf(cp) { return permEncode(cp, 8); }
function udEdgePermOf(ep) { return permEncode(ep, 8); }
function slicePermOf(ep) {
  return permEncode([ep[8] - 8, ep[9] - 8, ep[10] - 8, ep[11] - 8], 4);
}

// Move tables: for each coordinate value and each move, the new value.
// Built by decoding a representative cube, applying the move, re-encoding.
const scratch = { cp: new Array(8), co: new Array(8), ep: new Array(12), eo: new Array(12) };
const scratch2 = { cp: new Array(8), co: new Array(8), ep: new Array(12), eo: new Array(12) };
function setIdentity(c) {
  for (let i = 0; i < 8; i++) { c.cp[i] = i; c.co[i] = 0; }
  for (let i = 0; i < 12; i++) { c.ep[i] = i; c.eo[i] = 0; }
}
function applyMoveInto(c, m, out) {
  for (let to = 0; to < 8; to++) { const f = m.cp[to]; out.cp[to] = c.cp[f]; out.co[to] = (c.co[f] + m.co[to]) % 3; }
  for (let to = 0; to < 12; to++) { const f = m.ep[to]; out.ep[to] = c.ep[f]; out.eo[to] = (c.eo[f] + m.eo[to]) & 1; }
}
function buildMoveTable(size, setRep, extract) {
  const table = new Uint16Array(size * 18);
  for (let c = 0; c < size; c++) {
    setIdentity(scratch);
    setRep(scratch, c);
    for (let m = 0; m < 18; m++) {
      applyMoveInto(scratch, MOVES18[m], scratch2);
      table[c * 18 + m] = extract(scratch2);
    }
  }
  return table;
}
function buildPhase2MoveTable(size, setRep, extract) {
  const table = new Uint16Array(size * 10);
  for (let c = 0; c < size; c++) {
    setIdentity(scratch);
    setRep(scratch, c);
    for (let s = 0; s < 10; s++) {
      applyMoveInto(scratch, MOVES18[PHASE2_MOVES[s]], scratch2);
      table[c * 10 + s] = extract(scratch2);
    }
  }
  return table;
}
const twistMove = buildMoveTable(2187, (c, t) => {
  let sum = 0;
  for (let i = 0; i < 7; i++) { c.co[i] = ((t / POW3[6 - i]) | 0) % 3; sum += c.co[i]; }
  c.co[7] = (3 - (sum % 3)) % 3;
}, (c) => twistOf(c.co));
const flipMove = buildMoveTable(2048, (c, f) => {
  let sum = 0;
  for (let i = 0; i < 11; i++) { c.eo[i] = (f >> (10 - i)) & 1; sum += c.eo[i]; }
  c.eo[11] = sum & 1;
}, (c) => flipOf(c.eo));
const sliceMove = buildMoveTable(495, (c, s) => {
  let p3 = 11; while (BINOM[p3][4] > s) p3--; s -= BINOM[p3][4];
  let p2 = p3 - 1; while (BINOM[p2][3] > s) p2--; s -= BINOM[p2][3];
  let p1 = p2 - 1; while (BINOM[p1][2] > s) p1--; s -= BINOM[p1][2];
  const pos = [s, p1, p2, p3];
  let ud = 0, sl = 8;
  for (let i = 0; i < 12; i++) c.ep[i] = pos.includes(i) ? sl++ : ud++;
}, (c) => sliceOf(c.ep));
const cornerMove = buildMoveTable(40320, (c, code) => permDecodeInto(code, 8, c.cp), (c) => cornerPermOf(c.cp));
const udEdgeMove = buildPhase2MoveTable(40320, (c, code) => permDecodeInto(code, 8, c.ep), (c) => udEdgePermOf(c.ep));
const slicePermMove = buildPhase2MoveTable(24, (c, code) => {
  const p = [0, 0, 0, 0];
  permDecodeInto(code, 4, p);
  for (let i = 0; i < 4; i++) c.ep[8 + i] = p[i] + 8;
}, (c) => slicePermOf(c.ep));

// ---------------------------------------------------------------------------
// Breadth-first pattern databases. A PDB state is a pair of coordinates
// (a, b) packed as a * sizeB + b; transitions come from two move tables.
// Large tables use bitset frontiers (visited set stays cache-resident);
// small ones use a plain queue.
// ---------------------------------------------------------------------------
function bfsPair(sizeA, sizeB, startA, startB, moveA, moveB) {
  const dist = new Uint8Array(sizeA * sizeB).fill(255);
  const queue = new Int32Array(sizeA * sizeB);
  let head = 0, tail = 0;
  const start = startA * sizeB + startB;
  dist[start] = 0;
  queue[tail++] = start;
  while (head < tail) {
    const state = queue[head++];
    const d = dist[state] + 1;
    const a = (state / sizeB) | 0, b = state - a * sizeB;
    const ab = a * 18, bb = b * 18;
    for (let m = 0; m < 18; m++) {
      const ns = moveA[ab + m] * sizeB + moveB[bb + m];
      if (dist[ns] === 255) { dist[ns] = d; queue[tail++] = ns; }
    }
  }
  return dist;
}
function bfsPairPhase2(sizeA, sizeB, moveA18, moveB10) {
  const dist = new Uint8Array(sizeA * sizeB).fill(255);
  const queue = new Int32Array(sizeA * sizeB);
  let head = 0, tail = 0;
  dist[0] = 0;
  queue[tail++] = 0;
  while (head < tail) {
    const state = queue[head++];
    const d = dist[state] + 1;
    const a = (state / sizeB) | 0, b = state - a * sizeB;
    const ab = a * 18, bb = b * 10;
    for (let s = 0; s < 10; s++) {
      const ns = moveA18[ab + PHASE2_MOVES[s]] * sizeB + moveB10[bb + s];
      if (dist[ns] === 255) { dist[ns] = d; queue[tail++] = ns; }
    }
  }
  return dist;
}
function bfsSinglePhase2(size, move10) {
  const dist = new Uint8Array(size).fill(255);
  const queue = new Int32Array(size);
  let head = 0, tail = 0;
  dist[0] = 0;
  queue[tail++] = 0;
  while (head < tail) {
    const state = queue[head++];
    const d = dist[state] + 1, b = state * 10;
    for (let s = 0; s < 10; s++) {
      const ns = move10[b + s];
      if (dist[ns] === 255) { dist[ns] = d; queue[tail++] = ns; }
    }
  }
  return dist;
}
// Bitset BFS over a packed state space of N states. `expand(state, emit)`
// calls emit(ns) for each neighbour; emit is inlined by the JIT through the
// specialised builders below, which duplicate this loop with direct code.
const SOLVED_SLICE = 494;
const pruneTwistSlice = bfsPair(2187, 495, 0, SOLVED_SLICE, twistMove, sliceMove);
const pruneFlipSlice = bfsPair(2048, 495, 0, SOLVED_SLICE, flipMove, sliceMove);
const distTwistFlip = bfsPair(2187, 2048, 0, 0, twistMove, flipMove);
const pruneCornerSlicePerm = bfsPairPhase2(40320, 24, cornerMove, slicePermMove);
// Exact phase-1 distance within radius 7 of the subgroup, by BFS over
// (twist, flip, slice) states in an open-addressing hash table (key and
// distance interleaved). A state absent from the table has exact
// distance at least 8, which also strengthens the bound.
const EXACT_RADIUS = 7;
const EXACT_SIZE = 1 << 25;
const exactKeys = new Uint32Array(EXACT_SIZE).fill(0xffffffff);
const exactDist = new Uint8Array(EXACT_SIZE);
function exactInsert(key, d) {
  let h = (Math.imul(key, 2654435761) >>> 7);
  while (true) {
    const slot = h & (EXACT_SIZE - 1);
    if (exactKeys[slot] === 0xffffffff) { exactKeys[slot] = key; exactDist[slot] = d; return true; }
    if (exactKeys[slot] === key) return false;
    h++;
  }
}
function exactLookup(key) {
  let h = (Math.imul(key, 2654435761) >>> 7);
  while (true) {
    const slot = h & (EXACT_SIZE - 1);
    const k = exactKeys[slot];
    if (k === 0xffffffff) return -1;
    if (k === key) return exactDist[slot];
    h++;
  }
}
{
  exactInsert(SOLVED_SLICE, 0);
  let frontier = new Uint32Array(1 << 16);
  let frontierLen = 1;
  frontier[0] = SOLVED_SLICE;
  for (let d = 1; d <= EXACT_RADIUS; d++) {
    let next = new Uint32Array(Math.max(1 << 16, frontierLen * 12));
    let nextLen = 0;
    for (let fi = 0; fi < frontierLen; fi++) {
      const key = frontier[fi];
      const s = key % 495;
      const tmp = (key / 495) | 0;
      const f = tmp % 2048;
      const t = (tmp / 2048) | 0;
      const tb = t * 18, fb = f * 18, sb = s * 18;
      for (let m = 0; m < 18; m++) {
        const nk = (twistMove[tb + m] * 2048 + flipMove[fb + m]) * 495 + sliceMove[sb + m];
        if (exactInsert(nk, d)) {
          if (nextLen === next.length) { const grown = new Uint32Array(next.length * 2); grown.set(next); next = grown; }
          next[nextLen++] = nk;
        }
      }
    }
    frontier = next;
    frontierLen = nextLen;
  }
}
const pruneEdgeSlicePerm = bfsPairPhase2(40320, 24, (() => {
  const t = new Uint16Array(40320 * 18);
  for (let c = 0; c < 40320; c++) for (let s = 0; s < 10; s++) t[c * 18 + PHASE2_MOVES[s]] = udEdgeMove[c * 10 + s];
  return t;
})(), slicePermMove);

// Corner-permutation x slice PDB (18 moves): 40320 * 495 states.
const cornerScaled495 = new Int32Array(40320 * 18);
for (let i = 0; i < 40320 * 18; i++) cornerScaled495[i] = cornerMove[i] * 495;
const distCornerSlice = (() => {
  const N = 40320 * 495, WORDS = (N + 31) >> 5;
  const dist = new Uint8Array(N).fill(255);
  const visited = new Uint32Array(WORDS);
  let frontier = new Uint32Array(WORDS);
  let nextF = new Uint32Array(WORDS);
  dist[SOLVED_SLICE] = 0;
  visited[SOLVED_SLICE >> 5] |= 1 << (SOLVED_SLICE & 31);
  frontier[SOLVED_SLICE >> 5] |= 1 << (SOLVED_SLICE & 31);
  const CS = cornerScaled495, SM = sliceMove;
  let d = 0;
  while (true) {
    let any = false;
    const nd = d + 1;
    for (let w = 0; w < WORDS; w++) {
      let word = frontier[w];
      if (word === 0) continue;
      any = true;
      // Decode (cp, slice) once per word, then track incrementally across
      // the set bits (states increase within a word by at most 31).
      let state = w << 5;
      let cp = (state / 495) | 0, slice = state - cp * 495;
      while (word !== 0) {
        const bit = word & -word;
        const pos = 31 - Math.clz32(bit);
        const gap = (w << 5) + pos - state;
        state += gap;
        slice += gap;
        if (slice >= 495) { slice -= 495; cp++; }
        word ^= bit;
        const cb = cp * 18, sb = slice * 18;
        for (let m = 0; m < 18; m++) {
          const ns = CS[cb + m] + SM[sb + m];
          const nw = ns >> 5, nb = 1 << (ns & 31);
          if ((visited[nw] & nb) === 0) { visited[nw] |= nb; nextF[nw] |= nb; dist[ns] = nd; }
        }
      }
    }
    if (!any) break;
    const tmp = frontier; frontier = nextF; nextF = tmp; nextF.fill(0);
    d++;
  }
  return dist;
})();

// Phase-2 corner lower bound: the 18-move distance to solve the corner
// permutation with the slice edges in place (admissible for phase 2
// because phase-2 moves are a subset of the 18 moves, and admissible for
// the whole cube because every solution ends in that state).
const phase2LBcorner = new Uint8Array(40320);
for (let cp = 0; cp < 40320; cp++) phase2LBcorner[cp] = distCornerSlice[cp * 495 + SOLVED_SLICE];

// Phase-1 distance to the subgroup: maximum of the twist/slice,
// flip/slice and twist/flip projection distances.
function phase1H(twist, flip, slice) {
  const a = pruneTwistSlice[twist * 495 + slice];
  const b = pruneFlipSlice[flip * 495 + slice];
  const c = distTwistFlip[twist * 2048 + flip];
  return a > b ? (a > c ? a : c) : (b > c ? b : c);
}
// Lower bound on the total remaining moves from a phase-1 state.
function totalLB(twist, flip, slice, cp) {
  let h = phase1H(twist, flip, slice);
  const p2c = phase2LBcorner[cp];
  if (p2c > h) h = p2c;
  const cs = distCornerSlice[cp * 495 + slice];
  if (cs > h) h = cs;
  return h;
}

// ---------------------------------------------------------------------------
// Search. nodesLeft is the deterministic work budget; BUDGET_OUT aborts the
// current search when it runs out, FOUND_T ends an IDA* iteration when a
// solution within its target bound is recorded.
// ---------------------------------------------------------------------------
const BUDGET_OUT = { tag: 'budget' };
const FOUND_T = { tag: 'foundT' };
const FULL_POINTS_MOVES = 14;
let nodesLeft = 0;
let bestLen = Infinity;
let bestMoves = null;
const pathArr = new Int8Array(32);

function phase2LB(cp, ep, sp) {
  const a = pruneCornerSlicePerm[cp * 24 + sp];
  const b = pruneEdgeSlicePerm[ep * 24 + sp];
  return a > b ? a : b;
}
const p2Buf = [];
for (let i = 0; i < 24; i++) p2Buf.push({ s: new Int8Array(10), cp: new Uint16Array(10), ep: new Uint16Array(10), sp: new Uint8Array(10), h: new Uint8Array(10), n: 0 });
// Optimal phase-2 solve by branch-and-bound: one pass, bound tightening as
// shorter finishes are found. Returns the optimal path of length <= maxLen,
// or null when none exists.
let p2BestLen = 0;
let p2BestPath = null;
function phase2BB(cp, ep, sp, depth, prevFace, path) {
  if (cp === 0 && ep === 0 && sp === 0) {
    p2BestLen = depth;
    p2BestPath = path.slice();
    return;
  }
  if (depth + phase2LB(cp, ep, sp) >= p2BestLen) return;
  if (--nodesLeft < 0) throw BUDGET_OUT;
  const buf = p2Buf[depth];
  let n = 0;
  for (let s = 0; s < 10; s++) {
    const m = PHASE2_MOVES[s], face = MOVE_FACE[m];
    if (face === prevFace) continue;
    if (prevFace >= 0 && face % 3 === prevFace % 3 && face < prevFace) continue;
    const nc = cornerMove[cp * 18 + m], ne = udEdgeMove[ep * 10 + s], nsp = slicePermMove[sp * 10 + s];
    const ch = phase2LB(nc, ne, nsp);
    if (depth + 1 + ch >= p2BestLen) continue;
    buf.s[n] = s; buf.cp[n] = nc; buf.ep[n] = ne; buf.sp[n] = nsp; buf.h[n] = ch;
    n++;
  }
  // Insertion sort children by lower bound, ties by move slot (deterministic).
  for (let i = 1; i < n; i++) {
    const s = buf.s[i], c = buf.cp[i], e = buf.ep[i], p = buf.sp[i], h = buf.h[i];
    let j = i - 1;
    while (j >= 0 && (buf.h[j] > h || (buf.h[j] === h && buf.s[j] > s))) {
      buf.s[j + 1] = buf.s[j]; buf.cp[j + 1] = buf.cp[j]; buf.ep[j + 1] = buf.ep[j]; buf.sp[j + 1] = buf.sp[j]; buf.h[j + 1] = buf.h[j];
      j--;
    }
    buf.s[j + 1] = s; buf.cp[j + 1] = c; buf.ep[j + 1] = e; buf.sp[j + 1] = p; buf.h[j + 1] = h;
  }
  for (let i = 0; i < n; i++) {
    if (depth + 1 + buf.h[i] >= p2BestLen) continue;
    path.push(PHASE2_MOVES[buf.s[i]]);
    phase2BB(buf.cp[i], buf.ep[i], buf.sp[i], depth + 1, MOVE_FACE[PHASE2_MOVES[buf.s[i]]], path);
    path.pop();
  }
}
function phase2Solve(cp, ep, sp, maxLen) {
  // The subgroup diameter in the half-turn metric is 18, so a larger bound
  // never helps; capping also keeps the search finite when maxLen is
  // unbounded (no incumbent solution yet).
  p2BestLen = Math.min(maxLen, 18) + 1;
  p2BestPath = null;
  phase2BB(cp, ep, sp, 0, -1, []);
  return p2BestPath;
}

// ---------------------------------------------------------------------------
// Phase-1 search: iterative deepening on the phase-1 length d1. Nodes are
// kept lean (twist, flip, slice, cornerPerm only); the edge permutation is
// reconstructed by replaying the path when a subgroup state is reached,
// where phase2Solve finishes optimally. Children are ordered by their
// phase-1 distance (counting sort) so the dive reaches the subgroup fast.
// ---------------------------------------------------------------------------
const IN_P2 = new Uint8Array(18);
for (const m of PHASE2_MOVES) IN_P2[m] = 1;
// Moves allowed after each previous face (index prevFace + 1): no repeat of
// the same face, and opposite faces in increasing order (they commute).
const ALLOWED = [];
for (let pf = -1; pf < 6; pf++) {
  const list = [];
  for (let m = 0; m < 18; m++) {
    const face = MOVE_FACE[m];
    if (face === pf) continue;
    if (pf >= 0 && face % 3 === pf % 3 && face < pf) continue;
    list.push(m);
  }
  ALLOWED.push(Int8Array.from(list));
}
let phase2Cache = new Map();
let phase2CacheTotal = 0;
let ep0Ref = null;
const epBufA = new Int8Array(12);
const epBufB = new Int8Array(12);
function startPhase2(d1, cp) {
  let src = epBufA, dst = epBufB;
  for (let i = 0; i < 12; i++) src[i] = ep0Ref[i];
  for (let i = 0; i < d1; i++) {
    const epm = EP_MOVE[pathArr[i]];
    for (let to = 0; to < 12; to++) dst[to] = src[epm[to]];
    const tmp = src; src = dst; dst = tmp;
  }
  const epC = udEdgePermOf(src), sp = slicePermOf(src);
  if (cp === 0 && epC === 0 && sp === 0) {
    bestLen = d1;
    bestMoves = Array.from(pathArr.slice(0, d1));
    throw FOUND_T;
  }
  const key = (cp * 40320 + epC) * 24 + sp;
  let entry = phase2Cache.get(key);
  if (entry === undefined || (entry.lb !== undefined && d1 + entry.lb < bestLen)) {
    const maxLen = bestLen - 1 - d1;
    const sol2 = phase2Solve(cp, epC, sp, maxLen);
    entry = sol2 !== null ? { len: sol2.length, sol: sol2 } : { lb: maxLen + 1 };
    if (phase2CacheTotal < 400000) { phase2Cache.set(key, entry); phase2CacheTotal++; }
  }
  if (entry.len !== undefined && d1 + entry.len < bestLen) {
    bestLen = d1 + entry.len;
    bestMoves = Array.from(pathArr.slice(0, d1)).concat(entry.sol);
    if (bestLen <= FULL_POINTS_MOVES) throw FOUND_T;
  }
}
// Per-depth child buffers for phase1DFS (children are generated with their
// bounds, pruned, sorted best-first, then recursed in that order).
const p1Buf = [];
for (let i = 0; i < 20; i++) p1Buf.push({ m: new Int8Array(18), t: new Int16Array(18), f: new Int16Array(18), s: new Int16Array(18), cp: new Uint16Array(18), h: new Uint8Array(18), b: new Uint8Array(18) });
// Phase-1 transposition table: maps a phase-1 state (twist, flip, slice,
// cornerPerm, prevFace, togo) to a proven lower bound on the REMAINING
// moves (phase-1 remainder plus phase 2) needed from it. When a subtree
// at depth d finishes exploring with incumbent bestLen B, no solution
// shorter than B passes through it, so B - d is stored; a later visit
// (another move order reaching the same state) prunes immediately when
// depth + bound >= bestLen. Cleared per searchView call (keys are
// view-relative coordinates).
const TT_SIZE = 1 << 22;
const ttKeys = new Float64Array(TT_SIZE);
const ttVals = new Uint8Array(TT_SIZE);
function ttKeyOf(twist, flip, slice, cp, prevFace, togo) {
  return ((((twist * 2048 + flip) * 495 + slice) * 40320 + cp) * 7 + (prevFace + 1)) * 17 + togo;
}
function ttProbe(key) {
  const lo = key % 4294967296;
  const hi = (key - lo) / 4294967296;
  let h = (Math.imul(lo | 0, 2654435761) ^ Math.imul(hi | 0, 2246822519)) >>> 0;
  while (true) {
    const slot = h & (TT_SIZE - 1);
    const k = ttKeys[slot];
    if (k === -1) return -1;
    if (k === key) return ttVals[slot];
    h++;
  }
}
function ttStore(key, v) {
  const lo = key % 4294967296;
  const hi = (key - lo) / 4294967296;
  let h = (Math.imul(lo | 0, 2654435761) ^ Math.imul(hi | 0, 2246822519)) >>> 0;
  while (true) {
    const slot = h & (TT_SIZE - 1);
    const k = ttKeys[slot];
    if (k === -1 || k === key) { ttKeys[slot] = key; ttVals[slot] = v; return; }
    h++;
  }
}
function phase1DFS(twist, flip, slice, cp, depth, togo, prevFace, h1) {
  if (--nodesLeft < 0) throw BUDGET_OUT;
  if (h1 > togo) return;
  const p2c = phase2LBcorner[cp];
  const cs = distCornerSlice[cp * 495 + slice];
  let bound = h1 > p2c ? h1 : p2c;
  if (cs > bound) bound = cs;
  if (depth + bound >= bestLen) return;
  if (togo === 0) {
    if (h1 === 0 && (depth === 0 || !IN_P2[pathArr[depth - 1]])) startPhase2(depth, cp);
    return;
  }
  let ttKey = -1;
  if (depth >= 2) {
    ttKey = ttKeyOf(twist, flip, slice, cp, prevFace, togo);
    const tv = ttProbe(ttKey);
    if (tv >= 0 && depth + tv >= bestLen) return;
  }
  const tb = twist * 18, fb = flip * 18, sb = slice * 18, cb = cp * 18;
  const allowed = ALLOWED[prevFace + 1];
  const togo1 = togo - 1;
  const buf = p1Buf[depth];
  let n = 0;
  for (let ai = 0; ai < allowed.length; ai++) {
    const m = allowed[ai];
    const nt = twistMove[tb + m], nf = flipMove[fb + m], ns = sliceMove[sb + m];
    const a = pruneTwistSlice[nt * 495 + ns], b = pruneFlipSlice[nf * 495 + ns], c = distTwistFlip[nt * 2048 + nf];
    let ch1 = a > b ? (a > c ? a : c) : (b > c ? b : c);
    if (ch1 > togo1) continue;
    if (ch1 < EXACT_RADIUS + 1) {
      const ex = exactLookup((nt * 2048 + nf) * 495 + ns);
      ch1 = ex >= 0 ? ex : EXACT_RADIUS + 1;
      if (ch1 > togo1) continue;
    }
    const ncp = cornerMove[cb + m];
    const ncs = distCornerSlice[ncp * 495 + ns];
    const np2c = phase2LBcorner[ncp];
    let cbnd = ch1 > np2c ? ch1 : np2c;
    if (ncs > cbnd) cbnd = ncs;
    if (depth + 1 + cbnd >= bestLen) continue;
    buf.m[n] = m; buf.t[n] = nt; buf.f[n] = nf; buf.s[n] = ns; buf.cp[n] = ncp; buf.h[n] = ch1; buf.b[n] = cbnd;
    n++;
  }
  // Insertion sort children by bound, ties by move index (deterministic):
  // diving into the most promising child first finds short phase-2
  // finishes early, which tightens bestLen and prunes the rest.
  for (let i = 1; i < n; i++) {
    const m = buf.m[i], t = buf.t[i], f = buf.f[i], s = buf.s[i], c = buf.cp[i], h = buf.h[i], b = buf.b[i];
    let j = i - 1;
    while (j >= 0 && (buf.b[j] > b || (buf.b[j] === b && buf.m[j] > m))) {
      buf.m[j + 1] = buf.m[j]; buf.t[j + 1] = buf.t[j]; buf.f[j + 1] = buf.f[j]; buf.s[j + 1] = buf.s[j]; buf.cp[j + 1] = buf.cp[j]; buf.h[j + 1] = buf.h[j]; buf.b[j + 1] = buf.b[j];
      j--;
    }
    buf.m[j + 1] = m; buf.t[j + 1] = t; buf.f[j + 1] = f; buf.s[j + 1] = s; buf.cp[j + 1] = c; buf.h[j + 1] = h; buf.b[j + 1] = b;
  }
  for (let i = 0; i < n; i++) {
    if (depth + 1 + buf.b[i] >= bestLen) continue;
    pathArr[depth] = buf.m[i];
    phase1DFS(buf.t[i], buf.f[i], buf.s[i], buf.cp[i], depth + 1, togo1, MOVE_FACE[buf.m[i]], buf.h[i]);
  }
  if (ttKey >= 0 && bestLen !== Infinity) ttStore(ttKey, bestLen - depth);
}
// Run phase-1 rounds d1From..d1To on one cube view with a node budget.
// Returns the next uncompleted round, the cost of the last completed
// round, and whether the view is exhausted (no round can improve).
function searchView(cube, budget, d1From, d1To, cache) {
  const twist = twistOf(cube.co), flip = flipOf(cube.eo), slice = sliceOf(cube.ep), cp = cornerPermOf(cube.cp);
  ep0Ref = Int8Array.from(cube.ep);
  const d1min = phase1H(twist, flip, slice);
  phase2Cache = cache;
  ttKeys.fill(-1);
  nodesLeft = budget;
  let d1 = Math.max(d1From, d1min);
  let lastCost = 0;
  let exhausted = false;
  try {
    for (; d1 <= d1To && d1 < bestLen && d1 <= 16; d1++) {
      const before = nodesLeft;
      phase1DFS(twist, flip, slice, cp, 0, d1, -1, d1min);
      lastCost = before - nodesLeft;
      if (bestLen <= FULL_POINTS_MOVES) { d1++; break; }
    }
    exhausted = d1 > d1To ? false : true;
    if (bestLen <= FULL_POINTS_MOVES || d1 >= bestLen || d1 > 16) exhausted = true;
  } catch (e) {
    if (e === BUDGET_OUT) exhausted = false;
    else if (e === FOUND_T) exhausted = true;
    else throw e;
  }
  return { used: budget - nodesLeft, nextD1: d1, lastCost, exhausted };
}

function solvesCube(cube, moves) {
  let c = cube;
  for (const m of moves) c = applyMove(c, MOVES18[m]);
  for (let i = 0; i < 8; i++) if (c.cp[i] !== i || c.co[i] !== 0) return false;
  for (let i = 0; i < 12; i++) if (c.ep[i] !== i || c.eo[i] !== 0) return false;
  return true;
}

// ---------------------------------------------------------------------------
// Driver. Six views per cube (three subgroup axes x inverse). Phase A
// gives every view of every cube a small slice on shallow rounds; later
// stages spend the leftover on deeper rounds, cheapest first. (Mirror
// views were tried and reverted: under a fixed node pool they dilute
// the deep rounds that produce the improvements.)
// ---------------------------------------------------------------------------
const VIEWS = [
  { rot: 0, inv: false, mir: false },
  { rot: 0, inv: true, mir: false },
  { rot: 1, inv: false, mir: false },
  { rot: 2, inv: false, mir: false },
  { rot: 1, inv: true, mir: false },
  { rot: 2, inv: true, mir: false },
];
function runView(rec, viewIdx, budget, d1To) {
  const view = VIEWS[viewIdx];
  const vs = rec.viewStates[viewIdx];
  let fl = rotateFacelets(rec.facelets, ROTATIONS[view.rot].perm);
  if (view.mir) fl = mirrorFacelets(fl);
  let vcube = cubeFromFacelets(fl);
  if (view.inv) vcube = invertCube(vcube);
  const savedLen = bestLen, savedMoves = bestMoves;
  bestLen = rec.bestLen;
  bestMoves = null;
  const r = searchView(vcube, budget, vs.nextD1, d1To, vs.cache);
  const foundLen = bestLen, foundMoves = bestMoves;
  bestLen = savedLen;
  bestMoves = savedMoves;
  if (foundMoves !== null && foundLen < rec.bestLen) {
    let moves = foundMoves;
    if (view.inv) moves = invertMoves(moves);
    if (view.mir) moves = unmirrorMoves(moves);
    moves = unrotateMoves(moves, ROTATIONS[view.rot].faceMap);
    if (moves.length === foundLen && solvesCube(rec.cube, moves)) {
      rec.bestLen = foundLen;
      rec.bestMoves = moves;
      writeSolution(rec);
    }
  }
  vs.nextD1 = r.nextD1;
  if (r.lastCost > 0) vs.lastCost = r.lastCost;
  vs.exhausted = r.exhausted;
  return r;
}

const TOTAL_NODE_BUDGET = 22000000;
const inputDir = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const outputDir = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';
const ids = readdirSync(inputDir, { withFileTypes: true })
  .filter((d) => d.isDirectory())
  .map((d) => d.name)
  .sort();
const records = new Map();
let pool = TOTAL_NODE_BUDGET;
// Solutions are written as soon as they improve (and an empty file exists
// for every instance from the start), so a wall-clock kill still leaves a
// complete, valid output set. Write timing never affects the bytes: the
// search itself is budgeted by node count only.
function writeSolution(rec) {
  const moves = rec.bestMoves ?? [];
  mkdirSync(`${outputDir}/${rec.id}`, { recursive: true });
  writeFileSync(`${outputDir}/${rec.id}/solution.txt`, moves.map((m) => MOVE_NAMES[m]).join(' ') + (moves.length ? '\n' : ''));
}
for (let i = 0; i < ids.length; i++) {
  const id = ids[i];
  let facelets = '';
  try { facelets = readFileSync(`${inputDir}/${id}/cube.txt`, 'utf8').trim(); } catch { facelets = ''; }
  const rec = { id, facelets, cube: null, bestLen: Infinity, bestMoves: null, rootLB: 0, viewStates: [] };
  for (let v = 0; v < VIEWS.length; v++) rec.viewStates.push({ nextD1: 0, lastCost: 0, exhausted: false, cache: new Map(), failEst: 0 });
  if (/^[URFDLB]{54}$/.test(facelets)) {
    rec.cube = cubeFromFacelets(facelets);
    if (rec.cube !== null) {
      rec.rootLB = totalLB(twistOf(rec.cube.co), flipOf(rec.cube.eo), sliceOf(rec.cube.ep), cornerPermOf(rec.cube.cp));
    }
  }
  records.set(id, rec);
  writeSolution(rec);
}
// Phase A: every view of every cube runs rounds up to d1 = 11 with a
// small slice, which finds first solutions and measures each view's
// round costs for the greedy phase.
for (let i = 0; i < ids.length; i++) {
  const rec = records.get(ids[i]);
  if (rec.cube === null) continue;
  for (let v = 0; v < VIEWS.length && pool > 0; v++) {
    const r = runView(rec, v, 600000, 11);
    pool -= r.used;
  }
}
// Phase B: staged round allocation. Rounds run in order of increasing
// phase-1 depth across all views (cheapest estimated round first within
// each stage), because shallow rounds are cheap and deep rounds only
// pay off once shallow ones are exhausted everywhere. A reserve keeps
// enough pool for one deep round before the last stage spends freely.
function improvable(rec) {
  return rec.cube !== null && rec.bestLen > Math.max(FULL_POINTS_MOVES, rec.rootLB);
}
function pickRound(maxD1, minBest, exactD1) {
  let pick = null, pickEst = Infinity;
  for (const id of ids) {
    const rec = records.get(id);
    if (!improvable(rec) || rec.bestLen < minBest) continue;
    for (let v = 0; v < VIEWS.length; v++) {
      const vs = rec.viewStates[v];
      if (vs.exhausted || vs.nextD1 > maxD1 || vs.nextD1 >= rec.bestLen || vs.nextD1 > 16) continue;
      if (exactD1 && vs.nextD1 !== maxD1) continue;
      const est = vs.failEst > 0 ? vs.failEst : (vs.lastCost > 0 ? vs.lastCost * 12 : 2000000);
      if (est < pickEst) { pickEst = est; pick = { rec, v }; }
    }
  }
  return pick === null ? null : { pick, pickEst };
}
function runStage(maxD1, minBest, reserve, exactD1) {
  while (pool > reserve) {
    const found = pickRound(maxD1, minBest, exactD1);
    if (found === null) break;
    const { pick, pickEst } = found;
    const budget = Math.min(pool - reserve, Math.max(Math.floor(pickEst * 1.6), 2000000));
    if (budget <= 0) break;
    const vs = pick.rec.viewStates[pick.v];
    const d1Before = vs.nextD1;
    const r = runView(pick.rec, pick.v, budget, d1Before === 0 ? 11 : d1Before);
    pool -= r.used;
    if (!r.exhausted && vs.nextD1 === d1Before) vs.failEst = Math.floor(pickEst * 4);
    else vs.failEst = 0;
  }
}
runStage(12, 0, 0, false);
runStage(13, 20, 0, false);
runStage(13, 0, 24000000, false);
runStage(14, 19, 0, true);
runStage(13, 0, 0, false);
runStage(14, 0, 0, true);
runStage(15, 0, 0, true);
runStage(16, 0, 0, true);
// Fallback: any cube still without a solution gets a long view-0 search.
for (const id of ids) {
  const rec = records.get(id);
  if (rec.cube !== null && rec.bestMoves === null) runView(rec, 0, 50000000, 16);
}
for (const id of ids) {
  writeSolution(records.get(id));
}
