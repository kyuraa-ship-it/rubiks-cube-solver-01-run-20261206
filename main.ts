// Rubik's Cube solver for make.fun bounty rubiks-cube-solver-01-run-20261206.
//
// Method: Kociemba's two-phase search. Phase 1 runs iterative deepening
// on the phase-1 length over lean coordinates (twist, flip, slice,
// cornerPerm), pruned by the exact phase-1 distance within radius 8 of
// the subgroup (a symmetry-reduced BFS table over the 16 UD-axis
// symmetries, min2phase-style), the twist/slice, flip/slice and
// twist/flip projection distances beyond that radius, a 1-ply lookahead
// refinement for shallow states, and corner lower bounds; children are
// ordered by their bound. At subgroup states the edge permutation is
// reconstructed by replaying the path and phase 2 finishes inside the
// subgroup with a branch-and-bound search pruned by corner/slicePerm
// and edge/slicePerm pattern databases (a greedy first-solution dive
// seeds the incumbent). Six views (three subgroup axes, each also
// inverted) are tried per cube. Work is budgeted by node count only,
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
function faceletsFromCube(c) {
  const out = new Array(54);
  for (let f = 0; f < 6; f++) out[f * 9 + 4] = FACE_LETTERS[f];
  for (let i = 0; i < 8; i++) {
    const fl = CORNER_FACELET[i], col = CORNER_COLOR[c.cp[i]], o = c.co[i];
    for (let k = 0; k < 3; k++) out[fl[k]] = FACE_LETTERS[col[(3 - o + k) % 3]];
  }
  for (let i = 0; i < 12; i++) {
    const fl = EDGE_FACELET[i], col = EDGE_COLOR[c.ep[i]], o = c.eo[i];
    out[fl[0]] = FACE_LETTERS[col[o]];
    out[fl[1]] = FACE_LETTERS[col[1 - o]];
  }
  return out.join('');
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
// The 16 symmetries preserving the UD axis (rotations and reflections
// mapping the y axis to itself), used to symmetry-reduce the exact
// phase-1 distance table. A symmetry acts on a cube by permuting
// facelets spatially and relabeling colours so the centres stay fixed;
// this is a group automorphism preserving the subgroup, so phase-1
// distances are invariant under it. Twist and slice transform by
// coordinate alone; flip transforms by (flip, slice) jointly, because
// axis-swapping symmetries exchange the F/B and R/L reference axes for
// edges whose cubie type and position type differ.
// ---------------------------------------------------------------------------
const NORMALS = [[0, 1, 0], [1, 0, 0], [0, 0, 1], [0, -1, 0], [-1, 0, 0], [0, 0, -1]];
const EDGE_POS = [[1, 1, 0], [0, 1, 1], [-1, 1, 0], [0, 1, -1], [1, -1, 0], [0, -1, 1], [-1, -1, 0], [0, -1, -1], [1, 0, 1], [-1, 0, 1], [-1, 0, -1], [1, 0, -1]];
const SYM_MATS = [];
for (const sy of [1, -1]) {
  const d4 = [
    (x, z) => [x, z], (x, z) => [z, -x], (x, z) => [-x, -z], (x, z) => [-z, x],
    (x, z) => [-x, z], (x, z) => [x, -z], (x, z) => [z, x], (x, z) => [-z, -x],
  ];
  for (const g of d4) SYM_MATS.push((v) => { const [nx, nz] = g(v[0], v[2]); return [nx, sy * v[1], nz]; });
}
const SYMS = SYM_MATS.map((M) => {
  const perm = new Array(54);
  for (let i = 0; i < 54; i++) perm[i] = geomIndex(M(GEOM[i].p), M(GEOM[i].n));
  const faceMap = new Array(6);
  for (let f = 0; f < 6; f++) for (let g = 0; g < 6; g++) {
    const rn = M(NORMALS[g]);
    if (rn[0] === NORMALS[f][0] && rn[1] === NORMALS[f][1] && rn[2] === NORMALS[f][2]) faceMap[f] = g;
  }
  const relabel = new Array(6);
  for (let f = 0; f < 6; f++) relabel[faceMap[f]] = f;
  const sigma = new Array(12);
  for (let q = 0; q < 12; q++) {
    const p = M(EDGE_POS[q]);
    for (let i = 0; i < 12; i++) if (EDGE_POS[i][0] === p[0] && EDGE_POS[i][1] === p[1] && EDGE_POS[i][2] === p[2]) sigma[q] = i;
  }
  const axisSwap = M([0, 0, 1])[0] !== 0 ? 1 : 0;
  return { perm, relabel, sigma, axisSwap };
});
function symActionCube(C, k) {
  const s = faceletsFromCube(C);
  const { perm, relabel } = SYMS[k];
  const out = new Array(54);
  for (let i = 0; i < 54; i++) out[perm[i]] = FACE_LETTERS[relabel[FACE_LETTERS.indexOf(s[i])]];
  return cubeFromFacelets(out.join(''));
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
// Exact phase-1 distance within radius 8 of the subgroup, symmetry-
// reduced by the 16 UD-axis symmetries (min2phase-style). The (flip,
// slice) pair is canonicalized jointly into 64,430 symmetry classes;
// the table is indexed by class * 2187 + symmetrized twist (about
// 141M entries, one byte each) and built by BFS over class
// representatives. A state absent from the table (value 255) has
// exact distance at least 9. Canonicalization can map one orbit to
// several indices when a symmetry stabilizes the (flip, slice) pair;
// the BFS marks every duplicate index of an orbit with the same
// distance, so lookup by canonical index is exact.
//
// The BFS also records, for every orbit within radius 7, a move mask
// in representative frame: for each face, how the exact distance
// changes under its three moves (delta -1, 0 or +1, packed as a
// 5-bit code per face). Search nodes within radius 7 generate
// children from the mask alone (child distance = node distance +
// delta), with no per-child table lookups for the phase-1 bound.
// Masks are stored rank-indexed over the radius-7 visited bitset and
// duplicated to every canonical duplicate index of the orbit;
// `maskCompOf` records which duplicate transform each index came
// from, so the representative-frame mask can be conjugated into the
// node's own frame (see `conjMove`).
const EXACT_RADIUS = 8;
const MASK_RADIUS = 7;
const twistSym = new Uint16Array(16 * 2187);
const compSym = new Uint8Array(256);
const invSym = new Uint8Array(16);
const conjMove = new Uint8Array(16 * 18);
let FSclass, FSk, FSbase, exactPacked, maskVisited, maskPrefix, maskTable, maskCompOf;
// Exact distances are stored packed two per byte (nibble = distance
// 0..8, 15 = absent): the table halves to about 70 MB, which both
// cuts peak RSS and keeps more of the table cache-resident during
// search. exactAt is the single read path.
function exactAt(idx) {
  const b = exactPacked[idx >> 1];
  const v = (idx & 1) !== 0 ? b >> 4 : b & 15;
  return v === 15 ? 255 : v;
}
function exactSet(idx, d) {
  const bi = idx >> 1;
  if ((idx & 1) !== 0) exactPacked[bi] = (exactPacked[bi] & 15) | (d << 4);
  else exactPacked[bi] = (exactPacked[bi] & 240) | d;
}
const DELTA_TABLE = new Int8Array(27 * 3);
for (let code = 0; code < 27; code++) {
  DELTA_TABLE[code * 3] = ((code / 9) | 0) - 1;
  DELTA_TABLE[code * 3 + 1] = (((code / 3) | 0) % 3) - 1;
  DELTA_TABLE[code * 3 + 2] = (code % 3) - 1;
}
function popcount32(x) {
  x -= (x >>> 1) & 0x55555555;
  x = (x & 0x33333333) + ((x >>> 2) & 0x33333333);
  return (((x + (x >>> 4)) & 0x0f0f0f0f) * 0x01010101) >>> 24;
}
function maskRank(idx) {
  const w = idx >> 5;
  const bit = idx & 31;
  return maskPrefix[w] + (bit !== 0 ? popcount32(maskVisited[w] & ((1 << bit) - 1)) : 0);
}
// The mask lookup is inlined in phase1DFS: the node's move m
// corresponds to representative move conjMove[g * 18 + m], where g is
// the symmetry mapping the BFS representative state to this node;
// that move's mask delta is the node's exact distance change under m.
{
  const sliceSym = new Uint16Array(16 * 495);
  const flipPerm = new Uint16Array(16 * 2048);
  const flipMask = new Uint16Array(16 * 495);
  const repCube = { cp: new Array(8), co: new Array(8), ep: new Array(12), eo: new Array(12) };
  for (let k = 0; k < 16; k++) {
    for (let t = 0; t < 2187; t++) {
      setIdentity(repCube);
      let sum = 0;
      for (let i = 0; i < 7; i++) { repCube.co[i] = ((t / POW3[6 - i]) | 0) % 3; sum += repCube.co[i]; }
      repCube.co[7] = (3 - (sum % 3)) % 3;
      twistSym[k * 2187 + t] = twistOf(symActionCube(repCube, k).co);
    }
    for (let s = 0; s < 495; s++) {
      setIdentity(repCube);
      let p3 = 11; while (BINOM[p3][4] > s) p3--; let r = s - BINOM[p3][4];
      let p2 = p3 - 1; while (BINOM[p2][3] > r) p2--; r -= BINOM[p2][3];
      let p1 = p2 - 1; while (BINOM[p1][2] > r) p1--; r -= BINOM[p1][2];
      const pos = [r, p1, p2, p3];
      let ud = 0, sl = 8;
      for (let i = 0; i < 12; i++) repCube.ep[i] = pos.includes(i) ? sl++ : ud++;
      sliceSym[k * 495 + s] = sliceOf(symActionCube(repCube, k).ep);
      const { sigma, axisSwap } = SYMS[k];
      const sigInv = new Array(12);
      for (let q = 0; q < 12; q++) sigInv[sigma[q]] = q;
      const m = new Array(12).fill(0);
      if (axisSwap) for (let p = 0; p < 12; p++) { const q = sigInv[p]; if (pos.includes(q) !== (q >= 8)) m[p] = 1; }
      flipMask[k * 495 + s] = flipOf(m);
    }
    const { sigma } = SYMS[k];
    const sigInv = new Array(12);
    for (let q = 0; q < 12; q++) sigInv[sigma[q]] = q;
    for (let f = 0; f < 2048; f++) {
      const eo = new Array(12); let sum = 0;
      for (let i = 0; i < 11; i++) { eo[i] = (f >> (10 - i)) & 1; sum += eo[i]; }
      eo[11] = sum & 1;
      const eo2 = new Array(12);
      for (let p = 0; p < 12; p++) eo2[p] = eo[sigInv[p]];
      flipPerm[k * 2048 + f] = flipOf(eo2);
    }
  }
  const pairSymF = (k, f, s) => flipPerm[k * 2048 + f] ^ flipMask[k * 495 + s];
  FSclass = new Int32Array(2048 * 495).fill(-1);
  FSk = new Uint8Array(2048 * 495);
  const repF = [], repS = [];
  for (let f = 0; f < 2048; f++) for (let s = 0; s < 495; s++) {
    const idx = f * 495 + s;
    if (FSclass[idx] >= 0) continue;
    let bf = Infinity, bs = Infinity;
    for (let k = 0; k < 16; k++) {
      const ff = pairSymF(k, f, s), ss = sliceSym[k * 495 + s];
      if (ff < bf || (ff === bf && ss < bs)) { bf = ff; bs = ss; }
    }
    const cls = repF.length; repF.push(bf); repS.push(bs);
    for (let k = 0; k < 16; k++) {
      const ff = pairSymF(k, f, s), ss = sliceSym[k * 495 + s];
      const j = ff * 495 + ss;
      if (FSclass[j] >= 0) continue;
      let kk = 0;
      for (let k2 = 0; k2 < 16; k2++) if (pairSymF(k2, ff, ss) === bf && sliceSym[k2 * 495 + ss] === bs) { kk = k2; break; }
      FSclass[j] = cls; FSk[j] = kk;
    }
  }
  const NCLASS = repF.length;
  FSbase = new Int32Array(NCLASS);
  for (let c = 0; c < NCLASS; c++) FSbase[c] = c * 2187;
  // Representative transitions packed as (classBase << 4) | k.
  const repTrans = new Uint32Array(NCLASS * 18);
  for (let c = 0; c < NCLASS; c++) {
    const fb = repF[c] * 18, sb = repS[c] * 18;
    for (let m = 0; m < 18; m++) {
      const j = flipMove[fb + m] * 495 + sliceMove[sb + m];
      repTrans[c * 18 + m] = (FSbase[FSclass[j]] << 4) | FSk[j];
    }
  }
  // Symmetry composition on the twist coordinate: compSym[a * 16 + b]
  // is the symmetry that applies b first, then a. Used for duplicate
  // marking and for conjugating move masks into a node's frame.
  for (let a = 0; a < 16; a++) for (let b = 0; b < 16; b++) {
    let found = 0;
    for (let c = 0; c < 16; c++) {
      let ok = true;
      for (let t = 0; t < 2187; t++) if (twistSym[a * 2187 + twistSym[b * 2187 + t]] !== twistSym[c * 2187 + t]) { ok = false; break; }
      if (ok) { found = c; break; }
    }
    compSym[a * 16 + b] = found;
  }
  for (let a = 0; a < 16; a++) {
    for (let b = 0; b < 16; b++) if (compSym[a * 16 + b] === 0 && compSym[b * 16 + a] === 0) { invSym[a] = b; break; }
  }
  // Move conjugation: conjMove[g * 18 + m] is the move m' with
  // sym_g^-1 ( (sym_g C) after m ) = C after m' for every cube C, so a
  // representative-frame mask delta for m' is the distance change of
  // move m on the symmetrized state. Computed on the identity cube
  // (the symmetry action fixes the solved cube).
  const cubeEq = (a, b) => {
    for (let i = 0; i < 8; i++) if (a.cp[i] !== b.cp[i] || a.co[i] !== b.co[i]) return false;
    for (let i = 0; i < 12; i++) if (a.ep[i] !== b.ep[i] || a.eo[i] !== b.eo[i]) return false;
    return true;
  };
  for (let g = 0; g < 16; g++) for (let m = 0; m < 18; m++) {
    const x = symActionCube(applyMove(symActionCube(IDENTITY, g), MOVES18[m]), invSym[g]);
    for (let m2 = 0; m2 < 18; m2++) if (cubeEq(MOVES18[m2], x)) { conjMove[g * 18 + m] = m2; break; }
  }
  const dupCompStart = new Int32Array(NCLASS + 1);
  const dupCompList = [];
  for (let cls = 0; cls < NCLASS; cls++) {
    dupCompStart[cls] = dupCompList.length;
    const seen = new Set();
    for (let k = 0; k < 16; k++) {
      const fk = pairSymF(k, repF[cls], repS[cls]), sk = sliceSym[k * 495 + repS[cls]];
      const comp = compSym[FSk[fk * 495 + sk] * 16 + k];
      if (!seen.has(comp)) { seen.add(comp); dupCompList.push(comp); }
    }
  }
  dupCompStart[NCLASS] = dupCompList.length;
  const dupComps = Uint8Array.from(dupCompList);
  const N = NCLASS * 2187;
  exactPacked = new Uint8Array((N + 1) >> 1).fill(255);
  const visited = new Uint32Array((N + 31) >> 5);
  const startJ = 0 * 495 + SOLVED_SLICE;
  const start = FSbase[FSclass[startJ]] + twistSym[FSk[startJ] * 2187 + 0];
  exactSet(start, 0);
  visited[start >> 5] |= 1 << (start & 31);
  let frontier = new Uint32Array(1024);
  frontier[0] = start;
  let flen = 1;
  // Frontiers of levels 0..MASK_RADIUS and their move masks, in
  // discovery order, scattered into rank order after the BFS.
  const levelFrontiers = [frontier.slice(0, 1)];
  // Discovery-order masks in a growable typed array: a plain JS array
  // of ~10M numbers costs twice the bytes and repeated reallocation
  // copies during the BFS, both of which show up in peak RSS.
  let masksDisc = new Uint32Array(1 << 20);
  let masksLen = 0;
  let visitedMask = null;
  // Frontier bitsets for the two previous levels (including duplicate
  // indices): a neighbour of a level d-1 state has delta -1 when it
  // lies in level d-2, 0 in level d-1, and +1 otherwise.
  const fBufs = [new Uint32Array((N + 31) >> 5), new Uint32Array((N + 31) >> 5), new Uint32Array((N + 31) >> 5)];
  fBufs[0][start >> 5] |= 1 << (start & 31);
  for (let d = 1; d <= EXACT_RADIUS; d++) {
    let next = new Uint32Array(Math.max(1024, flen * 6));
    let nlen = 0;
    const fPrev2 = fBufs[(d + 1) % 3], fPrev1 = fBufs[(d + 2) % 3], fNext = fBufs[d % 3];
    fNext.fill(0);
    const recordMask = d - 1 <= MASK_RADIUS;
    for (let i = 0; i < flen; i++) {
      const idx = frontier[i];
      const cls = (idx / 2187) | 0, t = idx - cls * 2187;
      const cb = cls * 18, tb = t * 18;
      let mask = 0;
      for (let m = 0; m < 18; m++) {
        const packed = repTrans[cb + m];
        const nidx = (packed >>> 4) + twistSym[(packed & 15) * 2187 + twistMove[tb + m]];
        const w = nidx >> 5, bit = 1 << (nidx & 31);
        if (recordMask) {
          const delta = (fPrev2[w] & bit) !== 0 ? -1 : ((fPrev1[w] & bit) !== 0 ? 0 : 1);
          // Accumulate per-face delta code (5 bits per face): the code
          // is (d0+1)*9 + (d1+1)*3 + (d2+1) over the face's 3 moves.
          const face = (m / 3) | 0, pow = m % 3;
          if (pow === 0) mask += (delta + 1) * 9 << (face * 5);
          else if (pow === 1) mask += (delta + 1) * 3 << (face * 5);
          else mask += (delta + 1) << (face * 5);
        }
        if ((visited[w] & bit) === 0) {
          const ncls = (nidx / 2187) | 0, nt = nidx - ncls * 2187, nbase = FSbase[ncls];
          for (let ci = dupCompStart[ncls]; ci < dupCompStart[ncls + 1]; ci++) {
            const dup = nbase + twistSym[dupComps[ci] * 2187 + nt];
            visited[dup >> 5] |= 1 << (dup & 31);
            fNext[dup >> 5] |= 1 << (dup & 31);
            exactSet(dup, d);
          }
          if (nlen === next.length) { const g = new Uint32Array(next.length * 2); g.set(next); next = g; }
          next[nlen++] = nidx;
        }
      }
      if (recordMask) {
        if (masksLen === masksDisc.length) { const g = new Uint32Array(masksDisc.length * 2); g.set(masksDisc); masksDisc = g; }
        masksDisc[masksLen++] = mask;
      }
    }
    if (d === MASK_RADIUS) visitedMask = visited.slice();
    if (d <= MASK_RADIUS) levelFrontiers.push(next.slice(0, nlen));
    frontier = next;
    flen = nlen;
  }
  // Rank structures over the radius-7 visited bitset: one prefix
  // count per 32-bit word, so a rank lookup is one load plus one
  // masked popcount.
  maskVisited = visitedMask;
  const WORDS = maskVisited.length;
  maskPrefix = new Uint32Array(WORDS + 1);
  let acc = 0;
  for (let w = 0; w < WORDS; w++) {
    maskPrefix[w] = acc;
    acc += popcount32(maskVisited[w]);
  }
  maskPrefix[WORDS] = acc;
  maskTable = new Uint32Array(acc);
  maskCompOf = new Uint8Array(acc);
  // Scatter each orbit's mask to every canonical duplicate index of
  // the orbit, recording the duplicate transform for conjugation.
  let mp = 0;
  for (const lev of levelFrontiers) {
    for (let i = 0; i < lev.length; i++) {
      const idx = lev[i];
      const cls = (idx / 2187) | 0, t = idx - cls * 2187;
      const mask = masksDisc[mp++];
      for (let ci = dupCompStart[cls]; ci < dupCompStart[cls + 1]; ci++) {
        const comp = dupComps[ci];
        const dup = FSbase[cls] + twistSym[comp * 2187 + t];
        const r = maskRank(dup);
        maskTable[r] = mask;
        maskCompOf[r] = comp;
      }
    }
  }
}
// Phase-1 distance bound: exact within radius 8, else the projection
// maximum raised to at least 9. `phase1HRefined` adds a 1-ply
// lookahead for beyond-radius states (exact up to distance 9).
function phase1H(twist, flip, slice) {
  const j = flip * 495 + slice;
  const v = exactAt(FSbase[FSclass[j]] + twistSym[FSk[j] * 2187 + twist]);
  if (v !== 255) return v;
  const a = pruneTwistSlice[twist * 495 + slice];
  const b = pruneFlipSlice[flip * 495 + slice];
  const c = distTwistFlip[twist * 2048 + flip];
  const pm = a > b ? (a > c ? a : c) : (b > c ? b : c);
  return pm > EXACT_RADIUS + 1 ? pm : EXACT_RADIUS + 1;
}
function phase1HRefined(twist, flip, slice) {
  const h = phase1H(twist, flip, slice);
  if (h <= EXACT_RADIUS) return h;
  let best = Infinity;
  const tb = twist * 18, fb = flip * 18, sb = slice * 18;
  for (let m = 0; m < 18; m++) {
    const ch = phase1H(twistMove[tb + m], flipMove[fb + m], sliceMove[sb + m]);
    if (ch < best) { best = ch; if (best <= EXACT_RADIUS) break; }
  }
  return best + 1;
}
// Memoized 1-ply lookahead refinement for states beyond the
// exact radius: exact up to distance 10 (a distance-9 child has
// phase1H 9, so min child + 1 is exact through distance 10) and
// an admissible lower bound beyond that. The shallow levels of a
// d1 = 14 round are where its tree is widest and where the
// projection bounds are weakest, so the stronger bound shrinks
// exactly the rounds that dominate the node budget. Results are
// memoized per (twist, flip, slice, prevFace) — the legal-move
// set depends on the previous face — and the memo is capped so
// it cannot grow without bound on a hard instance set. The exact
// table is consulted first: within the radius the exact value
// returns directly, and beyond it every child has phase1H at
// least 8, which is what makes the early break admissible.
const refinedMemo1 = new Map();
const REFINED_MEMO_CAP = 400000;
function refined1(twist, flip, slice, prevFace) {
  const j = flip * 495 + slice;
  const v = exactAt(FSbase[FSclass[j]] + twistSym[FSk[j] * 2187 + twist]);
  if (v !== 255) return v;
  const key = ((twist * 2048 + flip) * 495 + slice) * 7 + prevFace + 1;
  const hit = refinedMemo1.get(key);
  if (hit !== undefined) return hit;
  const tb = twist * 18, fb = flip * 18, sb = slice * 18;
  const allowed = ALLOWED[prevFace + 1];
  let best = 99;
  for (let ai = 0; ai < allowed.length; ai++) {
    const m = allowed[ai];
    const ch = phase1H(twistMove[tb + m], flipMove[fb + m], sliceMove[sb + m]);
    if (ch < best) { best = ch; if (best === EXACT_RADIUS) break; }
  }
  const bound = best + 1;
  if (refinedMemo1.size < REFINED_MEMO_CAP) refinedMemo1.set(key, bound);
  return bound;
}
const pruneEdgeSlicePerm = bfsPairPhase2(40320, 24, (() => {
  const t = new Uint16Array(40320 * 18);
  for (let c = 0; c < 40320; c++) for (let s = 0; s < 10; s++) t[c * 18 + PHASE2_MOVES[s]] = udEdgeMove[c * 10 + s];
  return t;
})(), slicePermMove);

// Corner-permutation x slice PDB (18 moves): 40320 * 495 states.
let cornerScaled495 = new Int32Array(40320 * 18);
for (let i = 0; i < 40320 * 18; i++) cornerScaled495[i] = cornerMove[i] * 495;
let distCornerSlice = (() => {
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
// Combined corner bound: max of the corner/slice distance and the
// phase-2 corner bound, one lookup instead of two in the search loop.
const cornerBound = new Uint8Array(40320 * 495);
for (let cp = 0; cp < 40320; cp++) {
  const base = cp * 495, p2c = phase2LBcorner[cp];
  for (let s = 0; s < 495; s++) { const v = distCornerSlice[base + s]; cornerBound[base + s] = v > p2c ? v : p2c; }
}
// The corner/slice PDB and its scaled move table are only needed to
// build cornerBound; release them so the search runs with more of
// the 512 MB budget in hand.
distCornerSlice = null;
cornerScaled495 = null;

// Lower bound on the total remaining moves from a phase-1 state.
function totalLB(twist, flip, slice, cp) {
  const h = phase1H(twist, flip, slice);
  const cb = cornerBound[cp * 495 + slice];
  return cb > h ? cb : h;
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
const p2Path = new Int8Array(24);
const p2BestArr = new Int8Array(24);
// Generate phase-2 children into p2Buf[depth], pruned against `limit`
// (a child is kept when depth + 1 + childLB < limit), sorted by lower
// bound with ties by move slot (deterministic). Returns the count.
function fillP2Children(cp, ep, sp, depth, prevFace, limit) {
  const buf = p2Buf[depth];
  let n = 0;
  for (let s = 0; s < 10; s++) {
    const m = PHASE2_MOVES[s], face = MOVE_FACE[m];
    if (face === prevFace) continue;
    if (prevFace >= 0 && face % 3 === prevFace % 3 && face < prevFace) continue;
    const nc = cornerMove[cp * 18 + m], ne = udEdgeMove[ep * 10 + s], nsp = slicePermMove[sp * 10 + s];
    const ch = phase2LB(nc, ne, nsp);
    if (depth + 1 + ch >= limit) continue;
    buf.s[n] = s; buf.cp[n] = nc; buf.ep[n] = ne; buf.sp[n] = nsp; buf.h[n] = ch;
    n++;
  }
  for (let i = 1; i < n; i++) {
    const s = buf.s[i], c = buf.cp[i], e = buf.ep[i], p = buf.sp[i], h = buf.h[i];
    let j = i - 1;
    while (j >= 0 && (buf.h[j] > h || (buf.h[j] === h && buf.s[j] > s))) {
      buf.s[j + 1] = buf.s[j]; buf.cp[j + 1] = buf.cp[j]; buf.ep[j + 1] = buf.ep[j]; buf.sp[j + 1] = buf.sp[j]; buf.h[j + 1] = buf.h[j];
      j--;
    }
    buf.s[j + 1] = s; buf.cp[j + 1] = c; buf.ep[j + 1] = e; buf.sp[j + 1] = p; buf.h[j + 1] = h;
  }
  return n;
}
function phase2BB(cp, ep, sp, depth, prevFace) {
  if (cp === 0 && ep === 0 && sp === 0) {
    p2BestLen = depth;
    for (let i = 0; i < depth; i++) p2BestArr[i] = p2Path[i];
    p2BestPath = Array.from(p2BestArr.slice(0, depth));
    return;
  }
  if (depth + phase2LB(cp, ep, sp) >= p2BestLen) return;
  if (--nodesLeft < 0) throw BUDGET_OUT;
  const buf = p2Buf[depth];
  const n = fillP2Children(cp, ep, sp, depth, prevFace, p2BestLen);
  for (let i = 0; i < n; i++) {
    if (depth + 1 + buf.h[i] >= p2BestLen) continue;
    p2Path[depth] = PHASE2_MOVES[buf.s[i]];
    phase2BB(buf.cp[i], buf.ep[i], buf.sp[i], depth + 1, MOVE_FACE[PHASE2_MOVES[buf.s[i]]]);
  }
}
function phase2Solve(cp, ep, sp, maxLen) {
  // The subgroup diameter in the half-turn metric is 18, so a larger bound
  // never helps; capping also keeps the search finite when maxLen is
  // unbounded (no incumbent solution yet). Returns an optimal solution
  // of length at most maxLen, or null when none exists (proven).
  p2BestLen = Math.min(maxLen, 18) + 1;
  p2BestPath = null;
  phase2BB(cp, ep, sp, 0, -1);
  return p2BestPath;
}
// Greedy phase-2 dive: depth-first by lower bound, first solution wins.
// Seeds the first incumbent without paying to prove phase-2 optimality
// for that leaf. Aborts (returns null) after a node cap; the caller
// then falls back to the branch-and-bound.
const GREEDY_ABORT = { tag: 'greedyAbort' };
let greedyLeft = 0;
function phase2GreedyDFS(cp, ep, sp, depth, prevFace) {
  if (cp === 0 && ep === 0 && sp === 0) return depth;
  if (depth + phase2LB(cp, ep, sp) > 18) return -1;
  if (--nodesLeft < 0) throw BUDGET_OUT;
  if (--greedyLeft < 0) throw GREEDY_ABORT;
  const buf = p2Buf[depth];
  const n = fillP2Children(cp, ep, sp, depth, prevFace, 19);
  for (let i = 0; i < n; i++) {
    p2Path[depth] = PHASE2_MOVES[buf.s[i]];
    const r = phase2GreedyDFS(buf.cp[i], buf.ep[i], buf.sp[i], depth + 1, MOVE_FACE[PHASE2_MOVES[buf.s[i]]]);
    if (r >= 0) return r;
  }
  return -1;
}
function phase2Greedy(cp, ep, sp) {
  greedyLeft = 30000;
  try {
    const len = phase2GreedyDFS(cp, ep, sp, 0, -1);
    return len >= 0 ? Array.from(p2Path.slice(0, len)) : null;
  } catch (e) {
    if (e === GREEDY_ABORT) return null;
    throw e;
  }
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
  // Cache entry: { len, sol, lb } — len/sol hold a known solution when
  // one is known, lb is a proven lower bound on the optimal phase-2
  // length (lb === len means the stored solution is optimal).
  let entry = phase2Cache.get(key);
  if (entry === undefined) {
    const lb0 = phase2LB(cp, epC, sp);
    if (bestLen === Infinity) {
      const sol2 = phase2Greedy(cp, epC, sp);
      entry = sol2 !== null ? { len: sol2.length, sol: sol2, lb: lb0 } : { lb: lb0 };
    } else {
      const maxLen = bestLen - 1 - d1;
      const sol2 = phase2Solve(cp, epC, sp, maxLen);
      entry = sol2 !== null ? { len: sol2.length, sol: sol2, lb: sol2.length } : { lb: maxLen + 1 };
    }
    if (phase2CacheTotal < 200000) { phase2Cache.set(key, entry); phase2CacheTotal++; }
  }
  if (entry.len !== undefined && d1 + entry.len < bestLen) {
    bestLen = d1 + entry.len;
    bestMoves = Array.from(pathArr.slice(0, d1)).concat(entry.sol);
    if (bestLen <= FULL_POINTS_MOVES) throw FOUND_T;
  }
  if (d1 + entry.lb < bestLen && (entry.len === undefined || entry.lb < entry.len)) {
    const maxLen = bestLen - 1 - d1;
    const sol2 = phase2Solve(cp, epC, sp, maxLen);
    if (sol2 !== null) {
      entry.len = sol2.length; entry.sol = sol2; entry.lb = sol2.length;
      bestLen = d1 + entry.len;
      bestMoves = Array.from(pathArr.slice(0, d1)).concat(entry.sol);
      if (bestLen <= FULL_POINTS_MOVES) throw FOUND_T;
    } else if (maxLen + 1 > entry.lb) {
      entry.lb = maxLen + 1;
    }
  }
}
// Per-depth child buffers for phase1DFS (children are generated with their
// bounds, pruned, sorted best-first, then recursed in that order).
const p1Buf = [];
for (let i = 0; i < 20; i++) p1Buf.push({ m: new Int8Array(18), t: new Int16Array(18), f: new Int16Array(18), s: new Int16Array(18), cp: new Uint16Array(18), h: new Uint8Array(18), b: new Uint8Array(18), key: new Uint16Array(18), ex: new Uint8Array(18) });
// Per-depth decoded move-mask deltas (representative frame), decoded
// once per mask node instead of per child.
const maskDeltas = [];
for (let i = 0; i < 20; i++) maskDeltas.push(new Int8Array(18));
// A phase-1 transposition table was measured and removed: its hit
// rate was about 1% of probes, and the hash plus random access into
// a 48 MB table cost more time (and memory) than the pruned subtrees
// saved. The exact distance table and move masks carry the pruning.
function phase1DFS(twist, flip, slice, cp, depth, togo, prevFace, h1, bound, hExact) {
  if (--nodesLeft < 0) throw BUDGET_OUT;
  if (h1 > togo) return;
  if (depth + bound >= bestLen) return;
  if (togo === 0) {
    if (twist === 0 && flip === 0 && slice === SOLVED_SLICE && (depth === 0 || !IN_P2[pathArr[depth - 1]])) startPhase2(depth, cp);
    return;
  }
  const tb = twist * 18, fb = flip * 18, sb = slice * 18, cb = cp * 18;
  const allowed = ALLOWED[prevFace + 1];
  const togo1 = togo - 1;
  const buf = p1Buf[depth];
  let n = 0;
  if (hExact && h1 <= MASK_RADIUS) {
    // Move-mask generation: child distance = h1 + delta(move), so no
    // per-child bound lookups are needed beyond the corner bound. The
    // mask lives in representative frame; conjMove maps this node's
    // move m to the representative move with the same delta.
    const mj = flip * 495 + slice;
    const mkk = FSk[mj];
    const mr = maskRank(FSbase[FSclass[mj]] + twistSym[mkk * 2187 + twist]);
    const mask = maskTable[mr];
    const conjBase = compSym[invSym[mkk] * 16 + maskCompOf[mr]] * 18;
    const dlt = maskDeltas[depth];
    for (let face = 0; face < 6; face++) {
      const code3 = ((mask >> (face * 5)) & 31) * 3;
      dlt[face * 3] = DELTA_TABLE[code3];
      dlt[face * 3 + 1] = DELTA_TABLE[code3 + 1];
      dlt[face * 3 + 2] = DELTA_TABLE[code3 + 2];
    }
    const maxDelta = togo - h1 - 1;
    for (let ai = 0; ai < allowed.length; ai++) {
      const m = allowed[ai];
      const delta = dlt[conjMove[conjBase + m]];
      if (delta > maxDelta) continue;
      const ch1 = h1 + delta;
      const nt = twistMove[tb + m], nf = flipMove[fb + m], ns = sliceMove[sb + m];
      const ncp = cornerMove[cb + m];
      const cbn0 = phase2LBcorner[ncp];
      let cbnd = ch1 > cbn0 ? ch1 : cbn0;
      if (depth + 1 + cbnd >= bestLen) continue;
      const cbn = cornerBound[ncp * 495 + ns];
      if (cbn > cbnd) { cbnd = cbn; if (depth + 1 + cbnd >= bestLen) continue; }
      buf.m[n] = m; buf.t[n] = nt; buf.f[n] = nf; buf.s[n] = ns; buf.cp[n] = ncp; buf.h[n] = ch1; buf.b[n] = cbnd; buf.ex[n] = 1;
      buf.key[n] = (cbnd * 32 + cbn) * 32 + n;
      n++;
    }
  } else for (let ai = 0; ai < allowed.length; ai++) {
    const m = allowed[ai];
    const nt = twistMove[tb + m], nf = flipMove[fb + m], ns = sliceMove[sb + m];
    // Projection maximum first (small cache-resident tables), then the
    // corner bound; the exact table (141 MB, random access) is only
    // touched for children neither bound prunes, and skipped when the
    // projection bound is at least 3 below the prune threshold (the
    // exact distance exceeds the projection maximum by 4+ for well
    // under 1% of states, so the weaker bound costs almost no tree).
    const pa = pruneTwistSlice[nt * 495 + ns], pb = pruneFlipSlice[nf * 495 + ns], pc = distTwistFlip[nt * 2048 + nf];
    let ch1 = pa > pb ? (pa > pc ? pa : pc) : (pb > pc ? pb : pc);
    if (ch1 > togo1) continue;
    const ncp = cornerMove[cb + m];
    const cbn0 = phase2LBcorner[ncp];
    if (depth + 1 + (ch1 > cbn0 ? ch1 : cbn0) >= bestLen) continue;
    const cbn = cornerBound[ncp * 495 + ns];
    if (depth + 1 + (ch1 > cbn ? ch1 : cbn) >= bestLen) continue;
    let cex = 0;
    // The exact table is also read when the projection bound is at
    // most MASK_RADIUS: knowing the child distance exactly lets the
    // child generate its own children from a move mask.
    if (togo1 - ch1 < 3 || ch1 <= MASK_RADIUS) {
    const j = nf * 495 + ns;
    const v = exactAt(FSbase[FSclass[j]] + twistSym[FSk[j] * 2187 + nt]);
    if (v !== 255) {
      ch1 = v;
      cex = v <= MASK_RADIUS ? 1 : 0;
      if (ch1 > togo1) continue;
    } else {
      if (ch1 < EXACT_RADIUS + 1) ch1 = EXACT_RADIUS + 1;
      if (ch1 > togo1) continue;
      if (togo1 <= 10) {
        // Beyond the exact radius: refine with the memoized
        // 1-ply lookahead over the moves the search may legally
        // play next. The refined bound is exact up to distance
        // 10, so it can only prune when togo1 <= 10.
        ch1 = refined1(nt, nf, ns, MOVE_FACE[m]);
        if (ch1 > togo1) continue;
      }
    }
    }
    const cbnd = ch1 > cbn ? ch1 : cbn;
    if (depth + 1 + cbnd >= bestLen) continue;
    buf.m[n] = m; buf.t[n] = nt; buf.f[n] = nf; buf.s[n] = ns; buf.cp[n] = ncp; buf.h[n] = ch1; buf.b[n] = cbnd; buf.ex[n] = cex;
    buf.key[n] = (cbnd * 32 + cbn) * 32 + n;
    n++;
  }
  // Insertion sort packed child keys (bound, then corner bound, then
  // index): diving into the most promising child first finds short
  // phase-2 finishes early, which tightens bestLen and prunes the
  // rest; the corner-bound tie-break prefers children whose corner
  // permutation is cheapest to finish. Near
  // the leaves (togo <= 4) the subtree is tiny and ordering cannot
  // matter, so the sort is skipped there.
  if (togo > 4) for (let i = 1; i < n; i++) {
    const key = buf.key[i];
    let j = i - 1;
    while (j >= 0 && buf.key[j] > key) { buf.key[j + 1] = buf.key[j]; j--; }
    buf.key[j + 1] = key;
  }
  for (let i = 0; i < n; i++) {
    const ci = buf.key[i] & 31;
    if (depth + 1 + buf.b[ci] >= bestLen) continue;
    pathArr[depth] = buf.m[ci];
    phase1DFS(buf.t[ci], buf.f[ci], buf.s[ci], buf.cp[ci], depth + 1, togo1, MOVE_FACE[buf.m[ci]], buf.h[ci], buf.b[ci], buf.ex[ci] === 1);
  }
}
// Run phase-1 rounds d1From..d1To on one cube view with a node budget.
// Returns the next uncompleted round, the cost of the last completed
// round, and whether the view is exhausted (no round can improve).
function searchView(cube, budget, d1From, d1To, cache) {
  const twist = twistOf(cube.co), flip = flipOf(cube.eo), slice = sliceOf(cube.ep), cp = cornerPermOf(cube.cp);
  ep0Ref = Int8Array.from(cube.ep);
  const d1min = refined1(twist, flip, slice, -1);
  const rootBound = Math.max(d1min, totalLB(twist, flip, slice, cp));
  const rootJ = flip * 495 + slice;
  const rootV = exactAt(FSbase[FSclass[rootJ]] + twistSym[FSk[rootJ] * 2187 + twist]);
  const rootExact = rootV !== 255 && rootV <= MASK_RADIUS;
  phase2Cache = cache;
  nodesLeft = budget;
  let d1 = Math.max(d1From, d1min);
  let lastCost = 0;
  let exhausted = false;
  try {
    for (; d1 <= d1To && d1 < bestLen && d1 <= 16; d1++) {
      const before = nodesLeft;
      phase1DFS(twist, flip, slice, cp, 0, d1, -1, d1min, rootBound, rootExact);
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

// Node budget: 40M. The counting entry spends 30M nodes and needs
// about 53 s of CPU for it on the build VM (its transposition-table
// probes and heavier child generation cost more per node); this
// solver's mask generation, packed exact table and memoized
// refinement make each node cheaper, so 40M nodes runs at about
// the counting entry's proven server CPU load.
const TOTAL_NODE_BUDGET = 40000000;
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
  for (let v = 0; v < VIEWS.length; v++) rec.viewStates.push({ nextD1: 0, lastCost: 0, exhausted: false, cache: new Map(), failEst: 0, hot: false, capMark: 0, attSeq: 0, attempts: 0, capGain: 0 });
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
// Phase B: staged round allocation, cheapest estimated round first
// within each stage. Round 4 splits it into a strict-superset
// replication of the counting entry's stage sequence (phase B1)
// and an adaptive spend of the extra pool (phase B2); see the
// stage sequence below for the dominance argument.
function improvable(rec) {
  return rec.cube !== null && rec.bestLen > Math.max(FULL_POINTS_MOVES, rec.rootLB);
}
let capSeq = 0;
let stageSeq = 0;
function pickRound(maxD1, minBest, exactD1, capMarkSeq = 0) {
  let pick = null, pickEst = Infinity;
  for (const id of ids) {
    const rec = records.get(id);
    if (!improvable(rec) || rec.bestLen < minBest) continue;
    for (let v = 0; v < VIEWS.length; v++) {
      const vs = rec.viewStates[v];
      if (vs.exhausted || vs.nextD1 > maxD1 || vs.nextD1 >= rec.bestLen || vs.nextD1 > 16) continue;
      if (exactD1 && vs.nextD1 !== maxD1) continue;
      if (capMarkSeq > 0 && vs.capMark === capMarkSeq) continue;
      // A round that already failed twice in this stage is deferred
      // to a later stage: retrying it here with an inflated estimate
      // is how a single monster round burns a whole stage's pool
      // (measured: 15M nodes for zero improvement).
      if (vs.attSeq === stageSeq && vs.attempts >= 3) continue;
      const est = vs.failEst > 0 ? vs.failEst : (vs.lastCost > 0 ? vs.lastCost * 12 : 2000000);
      if (est < pickEst) { pickEst = est; pick = { rec, v }; }
    }
  }
  return pick === null ? null : { pick, pickEst };
}
function noteAttempt(vs, completed) {
  if (vs.attSeq !== stageSeq) { vs.attSeq = stageSeq; vs.attempts = 0; }
  if (!completed) vs.attempts++;
}
function runStage(maxD1, minBest, reserve, exactD1, spendCap = 0) {
  stageSeq++;
  const startPool = pool;
  while (pool > reserve && (spendCap === 0 || startPool - pool < spendCap)) {
    const found = pickRound(maxD1, minBest, exactD1);
    if (found === null) break;
    const { pick, pickEst } = found;
    let budget = Math.min(pool - reserve, Math.max(Math.floor(pickEst * 1.6), 2000000));
    if (spendCap > 0) budget = Math.min(budget, spendCap - (startPool - pool));
    if (budget <= 0) break;
    const vs = pick.rec.viewStates[pick.v];
    const d1Before = vs.nextD1;
    const r = runView(pick.rec, pick.v, budget, d1Before === 0 ? 11 : d1Before);
    pool -= r.used;
    const completed = r.exhausted || vs.nextD1 !== d1Before;
    noteAttempt(vs, completed);
    if (!completed) vs.failEst = Math.floor(pickEst * 4);
    else vs.failEst = 0;
  }
}
// Capped stage: every picked round gets at most `cap` nodes. Deep
// rounds find their improving leaves early (best-first order), so a
// capped pass over all views captures most improvements for a
// fraction of the completion cost; views that improved are then
// completed first by the following uncapped stage.
function runStageCap(maxD1, minBest, reserve, exactD1, cap) {
  const seq = ++capSeq;
  while (pool > reserve) {
    const found = pickRound(maxD1, minBest, exactD1, seq);
    if (found === null) break;
    const { pick, pickEst } = found;
    const budget = Math.min(pool - reserve, cap);
    if (budget <= 0) break;
    const vs = pick.rec.viewStates[pick.v];
    vs.capMark = seq;
    const d1Before = vs.nextD1;
    const bestBefore = pick.rec.bestLen;
    const r = runView(pick.rec, pick.v, budget, d1Before === 0 ? 11 : d1Before);
    pool -= r.used;
    if (!r.exhausted && vs.nextD1 === d1Before) {
      if (pick.rec.bestLen < bestBefore) { vs.hot = true; vs.failEst = 1000000; vs.capGain = Math.max(vs.capGain, bestBefore - pick.rec.bestLen); }
      else vs.failEst = Math.max(pickEst * 2, cap * 2);
    } else vs.failEst = 0;
  }
}
// Complete rounds that improved during a capped pass: with the
// tighter incumbent the completion is cheaper, and it unlocks the
// next depth for a view already known to produce gains.
function runHotStage(maxD1, reserve, spendCap = 0) {
  stageSeq++;
  const startPool = pool;
  while (pool > reserve && (spendCap === 0 || startPool - pool < spendCap)) {
    let pick = null, pickEst = Infinity;
    for (const id of ids) {
      const rec = records.get(id);
      if (!improvable(rec)) continue;
      for (let v = 0; v < VIEWS.length; v++) {
        const vs = rec.viewStates[v];
        if (!vs.hot || vs.exhausted || vs.nextD1 !== maxD1 || vs.nextD1 >= rec.bestLen) continue;
        if (vs.attSeq === stageSeq && vs.attempts >= 3) continue;
        const est = vs.failEst > 0 ? vs.failEst : 1000000;
        if (est < pickEst) { pickEst = est; pick = { rec, v }; }
      }
    }
    if (pick === null) break;
    let budget = Math.min(pool - reserve, Math.max(Math.floor(pickEst * 1.6), 2000000));
    if (spendCap > 0) budget = Math.min(budget, spendCap - (startPool - pool));
    if (budget <= 0) break;
    const vs = pick.rec.viewStates[pick.v];
    const r = runView(pick.rec, pick.v, budget, maxD1);
    pool -= r.used;
    const completed = r.exhausted || vs.nextD1 !== maxD1;
    noteAttempt(vs, completed);
    if (!completed) vs.failEst = pickEst * 2;
    else { vs.hot = false; vs.failEst = 0; }
  }
}
// Hot-touch stage: re-touch rounds that improved under an earlier
// capped pass with a deeper cap. Completing a hot d1 = 14 round
// outright costs more than 10M nodes (measured: a funded unlock
// stage completed none), but the improving leaves sit early in
// the best-first dive, so a deeper touch captures most of what
// completion would find for a fraction of the cost. A hot round
// that improves again stays hot for the next pass; one that does
// not is cooled (its remaining improvements, if any, sit deeper
// than this cap reaches, and the completion tail covers them).
function runHotTouchStage(maxD1, cap, spendCap) {
  stageSeq++;
  const startPool = pool;
  while (pool > 0 && startPool - pool < spendCap) {
    let pick = null, pickKey = -1;
    for (const id of ids) {
      const rec = records.get(id);
      if (!improvable(rec)) continue;
      for (let v = 0; v < VIEWS.length; v++) {
        const vs = rec.viewStates[v];
        if (!vs.hot || vs.exhausted || vs.nextD1 !== maxD1 || vs.nextD1 >= rec.bestLen) continue;
        const key = rec.bestLen * 100 + vs.capGain * 10;
        if (key > pickKey) { pickKey = key; pick = { rec, v }; }
      }
    }
    if (pick === null) break;
    const vs = pick.rec.viewStates[pick.v];
    const budget = Math.min(pool, spendCap - (startPool - pool), cap);
    if (budget <= 0) break;
    const bestBefore = pick.rec.bestLen;
    const r = runView(pick.rec, pick.v, budget, maxD1);
    pool -= r.used;
    const completed = r.exhausted || vs.nextD1 !== maxD1;
    if (completed) { vs.hot = false; vs.failEst = 0; }
    else if (pick.rec.bestLen < bestBefore) { vs.capGain = Math.max(vs.capGain, bestBefore - pick.rec.bestLen); vs.failEst = 1000000; }
    else { vs.hot = false; vs.failEst = Math.max(vs.failEst, cap * 2); }
  }
}
// Round-4 stage sequence, redesigned from measured stage costs
// and head-to-head holdout runs against the counting entry:
//
// - Completed d1 = 13 rounds for the worst cubes are the
//   dominance floor: a completed round's outcome is independent
//   of child order and engine speed, so completing them here
//   reproduces the counting entry's wins exactly. Capping this
//   stage's spend measurably lost holdout cubes, so it runs
//   uncapped against a reserve that protects the stages behind.
// - Capped d1 = 14 touches find the improvements that sit early
//   in the best-first dive (round 3's practice wins cost 6M
//   this way), and completing the rounds that improved under a
//   touch finds the optima that sit deeper — on holdout sets
//   those completions, not the touches, produced most of the
//   margin, so hot completions are funded before wider touches.
// - best = 19 cubes are covered after the worst-cube core:
//   their d1 = 13 rounds complete (advancing views to
//   nextD1 = 14), then their d1 = 14 rounds are touched and
//   completed the same way. Round 3 never funded this coverage
//   and lost a cube to it.
// - Spend caps and a three-attempt deferral keep any one stage
//   from retrying monster rounds until the pool is dry; the
//   pool a stage cannot use productively flows to the stages
//   behind it, and the tail completes whatever remains.
runStage(12, 0, 0, false, 0);
runStage(13, 20, 12000000, false, 0);
runStageCap(14, 20, 0, true, 500000);
runHotStage(14, 0, 12000000);
runStage(13, 0, 0, false, 3000000);
runStageCap(14, 19, 0, true, 500000);
runHotStage(14, 0, 4000000);
runStage(14, 20, 0, true, 0);
runStageCap(15, 18, 0, true, 1500000);
runHotStage(15, 0, 2000000);
runStageCap(16, 20, 0, true, 2000000);
runStage(14, 0, 0, true, 0);
runStage(15, 0, 0, true, 0);
runStage(16, 0, 0, true, 0);
// Fallback: any cube still without a solution gets a bounded
// view-0 rescue search, never an unbounded one: the rescue spends
// at most the remaining pool, with a small floor so a cube that
// somehow reached this point unsolved still gets a real attempt
// without risking the wall-clock budget.
for (const id of ids) {
  const rec = records.get(id);
  if (rec.cube !== null && rec.bestMoves === null) {
    const fb = pool > 2000000 ? pool : 2000000;
    const fr = runView(rec, 0, fb, 16);
    pool -= fr.used;
  }
}
for (const id of ids) {
  writeSolution(records.get(id));
}
