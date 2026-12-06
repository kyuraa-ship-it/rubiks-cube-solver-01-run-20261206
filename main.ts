// Test v3: two-phase quick solve + branch-and-bound improvement with (corner x slice) 18-move bound.
import { readFileSync, readdirSync, mkdirSync, writeFileSync } from 'node:fs';

const FULL_POINTS_MOVES = 14;
const BASIC = [
  { cp: [3, 0, 1, 2, 4, 5, 6, 7], co: [0, 0, 0, 0, 0, 0, 0, 0], ep: [3, 0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] },
  { cp: [4, 1, 2, 0, 7, 5, 6, 3], co: [2, 0, 0, 1, 1, 0, 0, 2], ep: [8, 1, 2, 3, 11, 5, 6, 7, 4, 9, 10, 0], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] },
  { cp: [1, 5, 2, 3, 0, 4, 6, 7], co: [1, 2, 0, 0, 2, 1, 0, 0], ep: [0, 9, 2, 3, 4, 8, 6, 7, 1, 5, 10, 11], eo: [0, 1, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0] },
  { cp: [0, 1, 2, 3, 5, 6, 7, 4], co: [0, 0, 0, 0, 0, 0, 0, 0], ep: [0, 1, 2, 3, 5, 6, 7, 4, 8, 9, 10, 11], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] },
  { cp: [0, 2, 6, 3, 4, 1, 5, 7], co: [0, 1, 2, 0, 0, 2, 1, 0], ep: [0, 1, 10, 3, 4, 5, 9, 7, 8, 2, 6, 11], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] },
  { cp: [0, 1, 3, 7, 4, 5, 2, 6], co: [0, 0, 1, 2, 0, 0, 2, 1], ep: [0, 1, 2, 11, 4, 5, 6, 10, 8, 9, 3, 7], eo: [0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 1, 1] },
];
const IDENTITY = { cp: [0,1,2,3,4,5,6,7], co: [0,0,0,0,0,0,0,0], ep: [0,1,2,3,4,5,6,7,8,9,10,11], eo: [0,0,0,0,0,0,0,0,0,0,0,0] };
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
const MOVES18 = [];
for (let f = 0; f < 6; f++) { let c = IDENTITY; for (let p = 0; p < 3; p++) { c = applyMove(c, BASIC[f]); MOVES18.push(c); } }
const MOVE_NAMES = [];
for (let f = 0; f < 6; f++) for (const s of ['', '2', "'"]) MOVE_NAMES.push(FACE_LETTERS[f] + s);
const PHASE2_MOVES = [0, 1, 2, 9, 10, 11, 4, 7, 13, 16];
const MOVE_FACE = new Int8Array(18); for (let m = 0; m < 18; m++) MOVE_FACE[m] = (m / 3) | 0;
const EP_MOVE = MOVES18.map((m) => Int8Array.from(m.ep));

const CORNER_FACELET = [[8,9,20],[6,18,38],[0,36,47],[2,45,11],[29,26,15],[27,44,24],[33,53,42],[35,17,51]];
const CORNER_COLOR = [[0,1,2],[0,2,4],[0,4,5],[0,5,1],[3,2,1],[3,4,2],[3,5,4],[3,1,5]];
const EDGE_FACELET = [[5,10],[7,19],[3,37],[1,46],[32,16],[28,25],[30,43],[34,52],[23,12],[21,41],[50,39],[48,14]];
const EDGE_COLOR = [[0,1],[0,2],[0,4],[0,5],[3,1],[3,2],[3,4],[3,5],[2,1],[2,4],[5,4],[5,1]];
function cubeFromFacelets(s) {
  if (s.length !== 54) return null;
  const col = new Array(54);
  for (let i = 0; i < 54; i++) { const v = FACE_LETTERS.indexOf(s[i]); if (v < 0) return null; col[i] = v; }
  const cp = new Array(8), co = new Array(8), ep = new Array(12), eo = new Array(12);
  for (let i = 0; i < 8; i++) {
    const f = CORNER_FACELET[i]; let found = false;
    for (let j = 0; j < 8 && !found; j++) for (let o = 0; o < 3; o++) {
      if (col[f[0]] === CORNER_COLOR[j][(3 - o) % 3] && col[f[1]] === CORNER_COLOR[j][(4 - o) % 3] && col[f[2]] === CORNER_COLOR[j][(5 - o) % 3]) { cp[i] = j; co[i] = o; found = true; break; }
    }
    if (!found) return null;
  }
  for (let i = 0; i < 12; i++) {
    const f = EDGE_FACELET[i]; let found = false;
    for (let j = 0; j < 12 && !found; j++) for (let o = 0; o < 2; o++) {
      if (col[f[0]] === EDGE_COLOR[j][o] && col[f[1]] === EDGE_COLOR[j][1 - o]) { ep[i] = j; eo[i] = o; found = true; break; }
    }
    if (!found) return null;
  }
  return { cp, co, ep, eo };
}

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
const GEOM = []; for (let i = 0; i < 54; i++) GEOM.push(faceletGeom(i));
function geomIndex(p, n) {
  for (let i = 0; i < 54; i++) { const g = GEOM[i]; if (g.p[0] === p[0] && g.p[1] === p[1] && g.p[2] === p[2] && g.n[0] === n[0] && g.n[1] === n[1] && g.n[2] === n[2]) return i; }
  return -1;
}
function makeRotation(rot) {
  const perm = new Array(54);
  for (let i = 0; i < 54; i++) perm[i] = geomIndex(rot(GEOM[i].p), rot(GEOM[i].n));
  const normals = [[0,1,0],[1,0,0],[0,0,1],[0,-1,0],[-1,0,0],[0,0,-1]];
  const faceMap = new Array(6);
  for (let f = 0; f < 6; f++) for (let g = 0; g < 6; g++) { const rn = rot(normals[g]); if (rn[0] === normals[f][0] && rn[1] === normals[f][1] && rn[2] === normals[f][2]) faceMap[f] = g; }
  return { perm, faceMap };
}
const ROTATIONS = [makeRotation((v) => v), makeRotation(([x, y, z]) => [x, z, -y]), makeRotation(([x, y, z]) => [y, -x, z])];
function rotateFacelets(s, perm) { const out = new Array(54); for (let i = 0; i < 54; i++) out[perm[i]] = s[i]; return out.join(''); }
function unrotateMoves(moves, faceMap) { return moves.map((m) => faceMap[MOVE_FACE[m]] * 3 + (m % 3)); }

const POW3 = [1, 3, 9, 27, 81, 243, 729];
const FACT = [1, 1, 2, 6, 24, 120, 720, 5040, 40320];
const BINOM = [];
for (let n = 0; n < 13; n++) { BINOM.push(new Array(13).fill(0)); BINOM[n][0] = 1; for (let k = 1; k <= n; k++) BINOM[n][k] = (BINOM[n - 1][k - 1] || 0) + (BINOM[n - 1][k] || 0); }
function twistOf(co) { let t = 0; for (let i = 0; i < 7; i++) t += co[i] * POW3[6 - i]; return t; }
function flipOf(eo) { let f = 0; for (let i = 0; i < 11; i++) f += eo[i] << (10 - i); return f; }
function sliceOf(ep) { let idx = 0, seen = 0; for (let i = 0; i < 12; i++) if (ep[i] >= 8) { seen++; idx += BINOM[i][seen]; } return idx; }
function permEncode(p, n) { let code = 0; for (let i = 0; i < n; i++) { let c = 0; for (let j = i + 1; j < n; j++) if (p[j] < p[i]) c++; code += c * FACT[n - 1 - i]; } return code; }
function permDecodeInto(code, n, out) {
  const avail = [0,1,2,3,4,5,6,7];
  for (let i = 0; i < n; i++) { const f = FACT[n - 1 - i]; const idx = (code / f) | 0; code -= idx * f; out[i] = avail[idx]; avail.splice(idx, 1); }
}
function cornerPermOf(cp) { return permEncode(cp, 8); }
function udEdgePermOf(ep) { return permEncode(ep.slice(0, 8), 8); }
function slicePermOf(ep) { return permEncode([ep[8] - 8, ep[9] - 8, ep[10] - 8, ep[11] - 8], 4); }

const scratch = { cp: new Array(8), co: new Array(8), ep: new Array(12), eo: new Array(12) };
const scratch2 = { cp: new Array(8), co: new Array(8), ep: new Array(12), eo: new Array(12) };
function setIdentity(c) { for (let i = 0; i < 8; i++) { c.cp[i] = i; c.co[i] = 0; } for (let i = 0; i < 12; i++) { c.ep[i] = i; c.eo[i] = 0; } }
function applyMoveInto(c, m, out) {
  for (let to = 0; to < 8; to++) { const f = m.cp[to]; out.cp[to] = c.cp[f]; out.co[to] = (c.co[f] + m.co[to]) % 3; }
  for (let to = 0; to < 12; to++) { const f = m.ep[to]; out.ep[to] = c.ep[f]; out.eo[to] = (c.eo[f] + m.eo[to]) & 1; }
}
function buildMoveTable(size, setRep, extract) {
  const table = new Uint16Array(size * 18);
  for (let c = 0; c < size; c++) {
    setIdentity(scratch); setRep(scratch, c);
    for (let m = 0; m < 18; m++) { applyMoveInto(scratch, MOVES18[m], scratch2); table[c * 18 + m] = extract(scratch2); }
  }
  return table;
}
function buildPhase2MoveTable(size, setRep, extract) {
  const table = new Uint16Array(size * 10);
  for (let c = 0; c < size; c++) {
    setIdentity(scratch); setRep(scratch, c);
    for (let s = 0; s < 10; s++) { applyMoveInto(scratch, MOVES18[PHASE2_MOVES[s]], scratch2); table[c * 10 + s] = extract(scratch2); }
  }
  return table;
}

const T_START = Date.now();
const twistMove = buildMoveTable(2187, (c, t) => { let sum = 0; for (let i = 0; i < 7; i++) { c.co[i] = ((t / POW3[6 - i]) | 0) % 3; sum += c.co[i]; } c.co[7] = (3 - (sum % 3)) % 3; }, (c) => twistOf(c.co));
const flipMove = buildMoveTable(2048, (c, f) => { let sum = 0; for (let i = 0; i < 11; i++) { c.eo[i] = (f >> (10 - i)) & 1; sum += c.eo[i]; } c.eo[11] = sum & 1; }, (c) => flipOf(c.eo));
const sliceMove = buildMoveTable(495, (c, s) => {
  let p3 = 11; while (BINOM[p3][4] > s) p3--; s -= BINOM[p3][4];
  let p2 = p3 - 1; while (BINOM[p2][3] > s) p2--; s -= BINOM[p2][3];
  let p1 = p2 - 1; while (BINOM[p1][2] > s) p1--; s -= BINOM[p1][2];
  const pos = [s, p1, p2, p3]; let ud = 0, sl = 8;
  for (let i = 0; i < 12; i++) c.ep[i] = pos.includes(i) ? sl++ : ud++;
}, (c) => sliceOf(c.ep));
const cornerMove = buildMoveTable(40320, (c, code) => permDecodeInto(code, 8, c.cp), (c) => cornerPermOf(c.cp));
const udEdgeMove = buildPhase2MoveTable(40320, (c, code) => permDecodeInto(code, 8, c.ep), (c) => udEdgePermOf(c.ep));
const slicePermMove = buildPhase2MoveTable(24, (c, code) => { const p = [0,0,0,0]; permDecodeInto(code, 4, p); for (let i = 0; i < 4; i++) c.ep[8 + i] = p[i] + 8; }, (c) => slicePermOf(c.ep));

// Specialized BFS (no callbacks): state = a * B + b, moves via moveA/moveB tables (18 moves).
function bfs18(sizeA, sizeB, startA, startB, moveA, moveB) {
  const dist = new Uint8Array(sizeA * sizeB).fill(255);
  const queue = new Int32Array(sizeA * sizeB);
  let head = 0, tail = 0;
  const start = startA * sizeB + startB;
  dist[start] = 0; queue[tail++] = start;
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
function bfsPhase2(sizeA, sizeB, moveA18, moveB10) {
  const dist = new Uint8Array(sizeA * sizeB).fill(255);
  const queue = new Int32Array(sizeA * sizeB);
  let head = 0, tail = 0;
  dist[0] = 0; queue[tail++] = 0;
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
function bfsPhase2Single(size, move10) {
  const dist = new Uint8Array(size).fill(255);
  const queue = new Int32Array(size);
  let head = 0, tail = 0;
  dist[0] = 0; queue[tail++] = 0;
  while (head < tail) {
    const state = queue[head++];
    const d = dist[state] + 1, b = state * 10;
    for (let s = 0; s < 10; s++) { const ns = move10[b + s]; if (dist[ns] === 255) { dist[ns] = d; queue[tail++] = ns; } }
  }
  return dist;
}

const SOLVED_SLICE = 494;
const pruneTwistSlice = bfs18(2187, 495, 0, SOLVED_SLICE, twistMove, sliceMove);
const pruneFlipSlice = bfs18(2048, 495, 0, SOLVED_SLICE, flipMove, sliceMove);
const pruneCornerSlicePerm = bfsPhase2(40320, 24, cornerMove, slicePermMove);
const pruneUDEdge = bfsPhase2Single(40320, udEdgeMove);
const T_PRUNE = Date.now();
const cornerMoveScaled = new Int32Array(40320 * 18);
for (let i = 0; i < 40320 * 18; i++) cornerMoveScaled[i] = cornerMove[i] * 495;
const distCornerSlice18 = (() => {
  const dist = new Uint8Array(40320 * 495).fill(255);
  const queue = new Int32Array(40320 * 495);
  let head = 0, tail = 0;
  dist[SOLVED_SLICE] = 0; queue[tail++] = SOLVED_SLICE;
  while (head < tail) {
    const state = queue[head++];
    const d = dist[state] + 1;
    const cp = (state / 495) | 0, slice = state - cp * 495;
    const cb = cp * 18, sb = slice * 18;
    for (let m = 0; m < 18; m++) {
      const ns = cornerMoveScaled[cb + m] + sliceMove[sb + m];
      if (dist[ns] === 255) { dist[ns] = d; queue[tail++] = ns; }
    }
  }
  return dist;
})();

// Phase-2 corner distance (guidance only): min phase-2 moves to solve corner permutation.
const cornerDist2 = bfsPhase2Single(40320, (() => {
  const t = new Uint16Array(40320 * 10);
  for (let c = 0; c < 40320; c++) for (let s = 0; s < 10; s++) t[c * 10 + s] = cornerMove[c * 18 + PHASE2_MOVES[s]];
  return t;
})());
// Edge-6 PDB: positions + permutation of cubies 0..5 (UR UF UL UB DR DF), 924 * 720 = 665280 states.
const E6_SIZE = 665280;
function e6Extract(ep) {
  let combo = 0, seen = 0;
  const perm = [];
  for (let i = 0; i < 12; i++) if (ep[i] < 6) { seen++; combo += BINOM[i][seen]; perm.push(ep[i]); }
  return combo * 720 + permEncode(perm, 6);
}
const T_E6A = Date.now();
const e6Move = new Uint32Array(E6_SIZE * 18);
const T_E6B = Date.now();
const distE6 = new Uint8Array(E6_SIZE);

const E6B_SIZE = 665280;
function e6bExtract(ep) {
  let combo = 0, seen = 0;
  const perm = [];
  for (let i = 0; i < 12; i++) if (ep[i] >= 6) { seen++; combo += BINOM[i][seen]; perm.push(ep[i] - 6); }
  return combo * 720 + permEncode(perm, 6);
}
const e6bMove = new Uint32Array(E6B_SIZE * 18);
const distE6b = new Uint8Array(E6B_SIZE);



const distTwistFlip = bfs18(2187, 2048, 0, 0, twistMove, flipMove);
const pruneEdgeSlicePerm = bfsPhase2(40320, 24, (() => {
  const t = new Uint16Array(40320 * 18);
  for (let c = 0; c < 40320; c++) for (let s = 0; s < 10; s++) t[c * 18 + PHASE2_MOVES[s]] = udEdgeMove[c * 10 + s];
  return t;
})(), slicePermMove);


const cornerScaled2187 = new Int32Array(40320 * 18);
for (let i = 0; i < 40320 * 18; i++) cornerScaled2187[i] = cornerMove[i] * 2187;
const cornerPDB = (() => {
  const N = 40320 * 2187, WORDS = (N + 31) >> 5;
  const dist = new Uint8Array(N).fill(255);
  const visited = new Uint32Array(WORDS);
  let frontier = new Uint32Array(WORDS);
  let nextF = new Uint32Array(WORDS);
  dist[0] = 0; visited[0] = 1; frontier[0] = 1;
  let d = 0;
  while (true) {
    let any = false;
    const nd = d + 1;
    for (let w = 0; w < WORDS; w++) {
      let word = frontier[w];
      if (word === 0) continue;
      any = true;
      while (word !== 0) {
        const bit = word & -word;
        const state = (w << 5) + (31 - Math.clz32(bit));
        word ^= bit;
        const cp = (state / 2187) | 0, tw = state - cp * 2187;
        const cb = cp * 18, tb = tw * 18;
        for (let m = 0; m < 18; m++) {
          const ns = cornerScaled2187[cb + m] + twistMove[tb + m];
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



// 6-edge pattern databases (positions + permutation + orientation of 6 tracked cubies).
// Transitions factor through two tables over (combo,perm): permTrans (next combo,perm) and
// flipDelta (orientation xor mask by cubie). BFS over (comboPerm x flip6) with bitset frontier.
const POS_AFTER = (() => {
  // POS_AFTER[m][p] = position a cubie at p moves to under move m; EO_DELTA[m][q] = orientation delta for a cubie landing at q.
  const pa = new Uint8Array(18 * 12), ed = new Uint8Array(18 * 12);
  for (let m = 0; m < 18; m++) {
    const epm = EP_MOVE[m], eom = MOVES18[m].eo;
    for (let to = 0; to < 12; to++) { pa[m * 12 + epm[to]] = to; ed[m * 12 + to] = eom[to]; }
  }
  return { pa, ed };
})();
const COMBO_POS = (() => {
  const table = new Uint8Array(924 * 6);
  for (let combo = 0; combo < 924; combo++) {
    let rem = combo, hi = 11;
    for (let k = 6; k >= 1; k--) { while (BINOM[hi][k] > rem) hi--; table[combo * 6 + (k - 1)] = hi; rem -= BINOM[hi][k]; hi--; }
  }
  return table;
})();
function comboOf6(sortedPos) {
  let c = 0;
  for (let i = 0; i < 6; i++) c += BINOM[sortedPos[i]][i + 1];
  return c;
}
const { permTrans64, flipDelta } = (() => {
  const permTrans64 = new Uint32Array(665280 * 18);
  const flipDelta = new Uint8Array(665280 * 18);
  const comboTrans = new Uint16Array(924 * 18);
  const sortedRanks = new Uint8Array(924 * 18 * 6);
  const flipBit = new Uint8Array(924 * 18 * 6);
  const newPosArr = new Int8Array(6), sorted = new Int8Array(6);
  for (let combo = 0; combo < 924; combo++) {
    const cbase = combo * 6;
    for (let m = 0; m < 18; m++) {
      const pa = POS_AFTER.pa, ed = POS_AFTER.ed, mb = m * 12;
      for (let i = 0; i < 6; i++) newPosArr[i] = pa[mb + COMBO_POS[cbase + i]];
      const order = [0,1,2,3,4,5].sort((x, y) => newPosArr[x] - newPosArr[y]);
      for (let j = 0; j < 6; j++) { sorted[j] = newPosArr[order[j]]; sortedRanks[(combo * 18 + m) * 6 + j] = order[j]; }
      comboTrans[combo * 18 + m] = comboOf6(sorted);
      for (let i = 0; i < 6; i++) flipBit[(combo * 18 + m) * 6 + i] = ed[mb + newPosArr[i]];
    }
  }
  const dec = [0,0,0,0,0,0], ndec = [0,0,0,0,0,0];
  for (let combo = 0; combo < 924; combo++) {
    for (let perm = 0; perm < 720; perm++) {
      const state = combo * 720 + perm;
      permDecodeInto(perm, 6, dec);
      const base = state * 18;
      for (let m = 0; m < 18; m++) {
        const cm = combo * 18 + m, srBase = cm * 6;
        for (let j = 0; j < 6; j++) ndec[j] = dec[sortedRanks[srBase + j]];
        let fd = 0;
        for (let i = 0; i < 6; i++) if (flipBit[srBase + i]) fd |= 1 << dec[i];
        permTrans64[base + m] = (comboTrans[cm] * 720 + permEncode(ndec, 6)) * 64;
        flipDelta[base + m] = fd;
      }
    }
  }
  return { permTrans64, flipDelta };
})();
function edgePDB6(startComboPerm) {
  const N = 665280 * 64, WORDS = (N + 31) >> 5;
  const dist = new Uint8Array(N).fill(255);
  const visited = new Uint32Array(WORDS);
  let frontier = new Uint32Array(WORDS);
  let nextF = new Uint32Array(WORDS);
  const start = startComboPerm * 64;
  dist[start] = 0; visited[start >> 5] |= 1 << (start & 31); frontier[start >> 5] |= 1 << (start & 31);
  let d = 0;
  while (true) {
    let any = false;
    const nd = d + 1;
    for (let w = 0; w < WORDS; w++) {
      let word = frontier[w];
      if (word === 0) continue;
      any = true;
      while (word !== 0) {
        const bit = word & -word;
        const state = (w << 5) + (31 - Math.clz32(bit));
        word ^= bit;
        const cp6 = (state / 64) | 0, fl = state - cp6 * 64;
        const base = cp6 * 18;
        for (let m = 0; m < 18; m++) {
          const ns = permTrans64[base + m] + (fl ^ flipDelta[base + m]);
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
}
function e6fExtract(ep, offset) {
  // tracked cubies offset..offset+5; returns (combo,perm)*64 + flip6 where flip bit c = orientation of cubie offset+c
  const pos = [0,0,0,0,0,0];
  for (let i = 0; i < 12; i++) { const c = ep[i] - offset; if (c >= 0 && c < 6) pos[c] = i; }
  const order = [0,1,2,3,4,5].sort((a, b) => pos[a] - pos[b]);
  const sorted = order.map((c) => pos[c]);
  return (comboOf6(sorted) * 720 + permEncode(order, 6)) * 64;
}
const edgePDB_A = edgePDB6((() => { const s = e6fExtract([0,1,2,3,4,5,6,7,8,9,10,11], 0); return (s / 64) | 0; })());
const edgePDB_B = edgePDB6((() => { const s = e6fExtract([0,1,2,3,4,5,6,7,8,9,10,11], 6); return (s / 64) | 0; })());

const cpFlipPDB = new Uint8Array(40320 * 2048);

const T_TABLES = Date.now();

// Search state
const BUDGET_OUT = { tag: 'budget' };
const FOUND_FIRST = { tag: 'found' };
let nodesLeft = 0;
let bestLen = 99, bestMoves = null;
let ep0Ref = null;

function phase2LB3(cp, ep, sp) {
  const a = pruneCornerSlicePerm[cp * 24 + sp], b = pruneUDEdge[ep], c = pruneEdgeSlicePerm[ep * 24 + sp];
  return Math.max(a, b, c);
}
function phase2DFS(cp, ep, sp, depth, bound, prevFace, path) {
  if (cp === 0 && ep === 0 && sp === 0) return true;
  if (depth + phase2LB3(cp, ep, sp) > bound) return false;
  if (--nodesLeft < 0) throw BUDGET_OUT;
  for (let s = 0; s < 10; s++) {
    const m = PHASE2_MOVES[s], face = MOVE_FACE[m];
    if (face === prevFace) continue;
    if (prevFace >= 0 && face % 3 === prevFace % 3 && face < prevFace) continue;
    path.push(m);
    if (phase2DFS(cornerMove[cp * 18 + m], udEdgeMove[ep * 10 + s], slicePermMove[sp * 10 + s], depth + 1, bound, face, path)) return true;
    path.pop();
  }
  return false;
}
function phase2Solve(cp, ep, sp, maxLen) {
  for (let bound = phase2LB3(cp, ep, sp); bound <= maxLen; bound++) {
    const path = [];
    if (phase2DFS(cp, ep, sp, 0, bound, -1, path)) return path;
  }
  return null;
}
function edgesAfterPath(path, depth) {
  let ep = ep0Ref;
  for (let i = 0; i < depth; i++) {
    const epm = EP_MOVE[path[i]], next = new Array(12);
    for (let to = 0; to < 12; to++) next[to] = ep[epm[to]];
    ep = next;
  }
  return ep;
}

const pathArr = new Int8Array(32);
// Two-phase search with increasing phase-1 depth bound (to 16), a per-round transposition
// table, phase-2 lower-bound branch pruning, and optimal phase-2 finishes at subgroup nodes
// (which may also be left again, so late subgroup entry is covered).
let viewBestLen = Infinity, viewBestMoves = null;
const epStack = [];
for (let i = 0; i < 32; i++) epStack.push(new Int8Array(12));
const c2Buf = [];
for (let i = 0; i < 32; i++) c2Buf.push({ m: new Int8Array(18), tw: new Uint16Array(18), fl: new Uint16Array(18), sl: new Uint16Array(18), cp: new Uint16Array(18), ea: new Uint32Array(18), eb: new Uint32Array(18), key: new Uint16Array(18), n: 0 });
function classic2DFS(twist, flip, slice, cp, e6fA, e6fB, depth, maxD1, prevFace) {
  if (--nodesLeft < 0) throw BUDGET_OUT;
  const a = pruneTwistSlice[twist * 495 + slice], b = pruneFlipSlice[flip * 495 + slice];
  const h = a > b ? a : b;
  if (depth + h > maxD1) return;
  const enhanced = maxD1 >= 13;
  if (enhanced) {
    const fh = fullH(twist, flip, slice, cp, e6fA, e6fB);
    if (depth + fh >= viewBestLen) return;
    const ep = epStack[depth];
    const lb = phase2LB3(cp, udEdgePermOf(ep), slicePermOf(ep));
    if (depth + h + Math.max(0, lb - 3 * h) >= viewBestLen) return;
  } else if (depth + h + Math.max(0, p2Approx(cp, twist, flip) - 3 * h) >= viewBestLen) return;
  const k1 = cp * 2187 + twist, k2 = flip * 495 + slice;
  let slot = ttSlot(k1, k2, 0);
  let storeSlot = -1;
  for (let probe = 0; probe < 8; probe++) {
    const s = (slot + probe) & TT_MASK;
    if (ttRem[s] === 255) { storeSlot = s; break; }
    if (ttKA[s] === k1 && ttKB[s] === k2) {
      if (ttRem[s] <= depth) return;
      storeSlot = s;
      break;
    }
    if (probe === 7) storeSlot = s;
  }
  if (storeSlot >= 0 && depth <= 11) { ttKA[storeSlot] = k1; ttKB[storeSlot] = k2; ttRem[storeSlot] = depth; }
  if (h === 0) {
    const epArr = Array.from(epStack[depth]);
    const ep = udEdgePermOf(epArr), sp = slicePermOf(epArr);
    const key = (cp * 40320 + ep) * 24 + sp;
    let entry = phase2Cache.get(key);
    if (entry === undefined) {
      const sol2 = phase2Solve(cp, ep, sp, viewBestLen - 1 - depth);
      entry = sol2 !== null ? { len: sol2.length, sol: sol2 } : { lb: viewBestLen - depth };
      phase2Cache.set(key, entry);
    } else if (entry.lb !== undefined && depth + entry.lb < viewBestLen) {
      const sol2 = phase2Solve(cp, ep, sp, viewBestLen - 1 - depth);
      entry = sol2 !== null ? { len: sol2.length, sol: sol2 } : { lb: viewBestLen - depth };
      phase2Cache.set(key, entry);
    }
    if (entry.len !== undefined && depth + entry.len < viewBestLen) {
      viewBestLen = depth + entry.len;
      viewBestMoves = Array.from(pathArr.slice(0, depth)).concat(entry.sol);
      if (viewBestLen <= FULL_POINTS_MOVES) throw FOUND_FIRST;
    }
    if (cp === 0 && ep === 0 && sp === 0) return;
    if (maxD1 <= 12) return;
  }
  const tb = twist * 18, fb = flip * 18, sb = slice * 18, cb = cp * 18;
  const aBase = ((e6fA / 64) | 0) * 18, aFl = e6fA % 64;
  const bBase = ((e6fB / 64) | 0) * 18, bFl = e6fB % 64;
  const ep = epStack[depth], epNext = epStack[depth + 1];
  if (!enhanced) {
    for (let m = 0; m < 18; m++) {
      const face = MOVE_FACE[m];
      if (face === prevFace) continue;
      if (prevFace >= 0 && face % 3 === prevFace % 3 && face < prevFace) continue;
      const nt = twistMove[tb + m], nf = flipMove[fb + m], ns = sliceMove[sb + m];
      if (h === 0) {
        const ch1 = Math.max(pruneTwistSlice[nt * 495 + ns], pruneFlipSlice[nf * 495 + ns]);
        if (ch1 === 0) continue;
      }
      const epm = EP_MOVE[m];
      for (let to = 0; to < 12; to++) epNext[to] = ep[epm[to]];
      pathArr[depth] = m;
      classic2DFS(nt, nf, ns, cornerMove[cb + m], permTrans64[aBase + m] + (aFl ^ flipDelta[aBase + m]), permTrans64[bBase + m] + (bFl ^ flipDelta[bBase + m]), depth + 1, maxD1, face);
    }
    return;
  }
  const buf = c2Buf[depth];
  let n = 0;
  for (let m = 0; m < 18; m++) {
    const face = MOVE_FACE[m];
    if (face === prevFace) continue;
    if (prevFace >= 0 && face % 3 === prevFace % 3 && face < prevFace) continue;
    const nt = twistMove[tb + m], nf = flipMove[fb + m], ns = sliceMove[sb + m], nc = cornerMove[cb + m];
    const ch1 = Math.max(pruneTwistSlice[nt * 495 + ns], pruneFlipSlice[nf * 495 + ns]);
    if (h === 0 && ch1 === 0) continue;
    if (depth + 1 + ch1 > maxD1) continue;
    const nea = permTrans64[aBase + m] + (aFl ^ flipDelta[aBase + m]);
    const neb = permTrans64[bBase + m] + (bFl ^ flipDelta[bBase + m]);
    const cfh = fullH(nt, nf, ns, nc, nea, neb);
    if (depth + 1 + cfh >= viewBestLen) continue;
    buf.m[n] = m; buf.tw[n] = nt; buf.fl[n] = nf; buf.sl[n] = ns; buf.cp[n] = nc;
    buf.ea[n] = nea; buf.eb[n] = neb;
    buf.key[n] = ch1 * 16 + cfh;
    n++;
  }
  buf.n = n;
  for (let done = 0; done < n; done++) {
    let bi = -1, bk = 65535;
    for (let i = 0; i < n; i++) if (buf.key[i] < bk) { bk = buf.key[i]; bi = i; }
    if (bi < 0) break;
    buf.key[bi] = 65535;
    const epm = EP_MOVE[buf.m[bi]];
    for (let to = 0; to < 12; to++) epNext[to] = ep[epm[to]];
    pathArr[depth] = buf.m[bi];
    classic2DFS(buf.tw[bi], buf.fl[bi], buf.sl[bi], buf.cp[bi], buf.ea[bi], buf.eb[bi], depth + 1, maxD1, MOVE_FACE[buf.m[bi]]);
  }
}
function classic2Improve(cube, minD1 = 0) {
  ep0Ref = cube.ep;
  const twist = twistOf(cube.co), flip = flipOf(cube.eo), slice = sliceOf(cube.ep), cp = cornerPermOf(cube.cp);
  const e6fA = e6fFull(cube.ep, cube.eo, 0), e6fB = e6fFull(cube.ep, cube.eo, 6);
  for (let i = 0; i < 12; i++) epStack[0][i] = cube.ep[i];
  const h1 = Math.max(pruneTwistSlice[twist * 495 + slice], pruneFlipSlice[flip * 495 + slice]);
  for (let maxD1 = Math.max(h1, minD1); maxD1 <= 16 && maxD1 < viewBestLen; maxD1++) {
    ttRem.fill(255);
    const before = nodesLeft, t0 = Date.now();
    classic2DFS(twist, flip, slice, cp, e6fA, e6fB, 0, maxD1, -1);
    if (viewBestLen <= 16) return;
  }
}

let phase2Cache = new Map();
// Depth-first branch and bound over the full cube. State = coordinates only (no ep array):
// (twist, flip, slice, cp, e6, e6b) determines the full cube, and h==0 implies solved.
// Transposition hash table persists for the whole search; bound only tightens, so pruning
// a revisit at depth >= stored depth is sound.
const TT_SIZE = 1 << 24, TT_MASK = TT_SIZE - 1;
const ttKA = new Uint32Array(TT_SIZE), ttKB = new Uint32Array(TT_SIZE), ttKC = new Uint32Array(TT_SIZE);
const ttRem = new Uint8Array(TT_SIZE).fill(255);
function ttKeys(cp, twist, flip, slice, e6fA, e6fB) {
  const k1 = cp * 2187 + twist;
  const k2 = flip * 495 + slice;
  return [k1, (k2 | ((e6fA & 0xfff) << 20)) >>> 0, ((e6fA >>> 12) | (e6fB << 14)) >>> 0];
}
function ttSlot(ka, kb, kc) {
  let h = (ka * 2654435761) >>> 0;
  h = (h ^ (kb * 2246822519)) >>> 0;
  h = (h ^ (kc * 3266489917)) >>> 0;
  return (h >>> 8) & TT_MASK;
}
const childBuf = [];
for (let i = 0; i < 32; i++) childBuf.push({ m: new Int8Array(18), tw: new Uint16Array(18), fl: new Uint16Array(18), sl: new Uint16Array(18), cp: new Uint16Array(18), ea: new Uint32Array(18), eb: new Uint32Array(18), h: new Uint8Array(18), n: 0 });
function fullH(twist, flip, slice, cp, e6fA, e6fB) {
  const a = pruneTwistSlice[twist * 495 + slice], b = pruneFlipSlice[flip * 495 + slice];
  let h = a > b ? a : b;
  const cpd = cornerPDB[cp * 2187 + twist];
  if (cpd > h) h = cpd;
  const ea = edgePDB_A[e6fA];
  if (ea > h) h = ea;
  const eb = edgePDB_B[e6fB];
  if (eb > h) h = eb;
  return h;
}
// Depth-first search over phase-1 paths with a dynamic target bound: a node survives only if
// depth + h1 + max(0, phase2LBapprox - 2*h1) <= bestLen - 1 (guidance bound) and
// depth + fullH < bestLen (admissible bound). Subgroup nodes finish with an optimal phase-2
// solve. Children are ordered by (h1, phase2LBapprox) so the dive reaches the subgroup fast.
let dfsPhase2Cache = new Map();
function p2Approx(cp, twist, flip) {
  const a = cornerDist2[cp];
  const c = pruneTwistSlice[twist * 495 + 494];
  const d = pruneFlipSlice[flip * 495 + 494];
  return Math.max(a, c, d);
}
function dfsDFS(twist, flip, slice, cp, e6fA, e6fB, depth, prevFace) {
  if (--nodesLeft < 0) throw BUDGET_OUT;
  const h = fullH(twist, flip, slice, cp, e6fA, e6fB);
  if (depth + h >= bestLen) return h;
  if (h === 0) {
    bestLen = depth;
    bestMoves = Array.from(pathArr.slice(0, depth));
    if (bestLen <= FULL_POINTS_MOVES) throw FOUND_FIRST;
    return 0;
  }
  const [ka, kb, kc] = ttKeys(cp, twist, flip, slice, e6fA, e6fB);
  let slot = ttSlot(ka, kb, kc);
  let storeSlot = -1, storedRem = -1;
  for (let probe = 0; probe < 8; probe++) {
    const s = (slot + probe) & TT_MASK;
    if (ttRem[s] === 255) { storeSlot = s; break; }
    if (ttKA[s] === ka && ttKB[s] === kb && ttKC[s] === kc) {
      storedRem = ttRem[s];
      if (depth + storedRem >= bestLen) return storedRem;
      storeSlot = s;
      break;
    }
    if (probe === 7) storeSlot = s;
  }
  const a1 = pruneTwistSlice[twist * 495 + slice], b1 = pruneFlipSlice[flip * 495 + slice];
  const h1 = a1 > b1 ? a1 : b1;
  if (h1 === 0) {
    const ep = epFromE6f(e6fA, e6fB);
    const epC = udEdgePermOf(ep), sp = slicePermOf(ep);
    const key = (cp * 40320 + epC) * 24 + sp;
    let entry = dfsPhase2Cache.get(key);
    if (entry === undefined) {
      const sol2 = phase2Solve(cp, epC, sp, bestLen - 1 - depth);
      entry = sol2 !== null ? { len: sol2.length, sol: sol2 } : { lb: bestLen - depth };
      dfsPhase2Cache.set(key, entry);
    } else if (entry.lb !== undefined && depth + entry.lb < bestLen) {
      const sol2 = phase2Solve(cp, epC, sp, bestLen - 1 - depth);
      entry = sol2 !== null ? { len: sol2.length, sol: sol2 } : { lb: bestLen - depth };
      dfsPhase2Cache.set(key, entry);
    }
    if (entry.len !== undefined && depth + entry.len < bestLen) {
      bestLen = depth + entry.len;
      bestMoves = Array.from(pathArr.slice(0, depth)).concat(entry.sol);
      if (bestLen <= FULL_POINTS_MOVES) throw FOUND_FIRST;
      return entry.len;
    }
    if (cp === 0 && epC === 0 && sp === 0) return 0;
  }
  const tb = twist * 18, fb = flip * 18, sb = slice * 18, cb = cp * 18;
  const aBase = ((e6fA / 64) | 0) * 18, aFl = e6fA % 64;
  const bBase = ((e6fB / 64) | 0) * 18, bFl = e6fB % 64;
  const buf = childBuf[depth];
  let n = 0;
  let remLB = Infinity;
  const target = bestLen - 1;
  for (let m = 0; m < 18; m++) {
    const face = MOVE_FACE[m];
    if (face === prevFace) continue;
    if (prevFace >= 0 && face % 3 === prevFace % 3 && face < prevFace) continue;
    const nt = twistMove[tb + m], nf = flipMove[fb + m], ns = sliceMove[sb + m], nc = cornerMove[cb + m];
    const nea = permTrans64[aBase + m] + (aFl ^ flipDelta[aBase + m]);
    const neb = permTrans64[bBase + m] + (bFl ^ flipDelta[bBase + m]);
    const nh = fullH(nt, nf, ns, nc, nea, neb);
    if (depth + 1 + nh >= bestLen) { if (1 + nh < remLB) remLB = 1 + nh; continue; }
    const ch1 = Math.max(pruneTwistSlice[nt * 495 + ns], pruneFlipSlice[nf * 495 + ns]);
    if (h1 === 0 && ch1 === 0) continue;
    const cp2 = p2Approx(nc, nt, nf);
    if (depth + 1 + ch1 + Math.max(0, cp2 - 3 * ch1) > target) continue;
    buf.m[n] = m; buf.tw[n] = nt; buf.fl[n] = nf; buf.sl[n] = ns; buf.cp[n] = nc; buf.ea[n] = nea; buf.eb[n] = neb;
    buf.h[n] = ch1 * 16 + cp2;
    n++;
  }
  buf.n = n;
  for (let done = 0; done < n; done++) {
    let bi = -1, bh = 65535;
    for (let i = 0; i < n; i++) if (buf.h[i] < bh) { bh = buf.h[i]; bi = i; }
    if (bi < 0) break;
    buf.h[bi] = 65535;
    pathArr[depth] = buf.m[bi];
    const childRem = dfsDFS(buf.tw[bi], buf.fl[bi], buf.sl[bi], buf.cp[bi], buf.ea[bi], buf.eb[bi], depth + 1, MOVE_FACE[buf.m[bi]]);
    if (1 + childRem < remLB) remLB = 1 + childRem;
  }
  if (remLB === Infinity) remLB = h;
  if (storedRem > remLB) remLB = storedRem;
  if (depth <= 14 && storeSlot >= 0) {
    ttKA[storeSlot] = ka; ttKB[storeSlot] = kb; ttKC[storeSlot] = kc;
    ttRem[storeSlot] = remLB > 250 ? 250 : remLB;
  }
  return remLB;
}
function epFromE6f(e6fA, e6fB) {
  const ep = new Array(12);
  const comboA = (((e6fA / 64) | 0) / 720) | 0, permA = ((e6fA / 64) | 0) % 720;
  const comboB = (((e6fB / 64) | 0) / 720) | 0, permB = ((e6fB / 64) | 0) % 720;
  const decA = [0,0,0,0,0,0]; permDecodeInto(permA, 6, decA);
  const decB = [0,0,0,0,0,0]; permDecodeInto(permB, 6, decB);
  for (let i = 0; i < 6; i++) ep[COMBO_POS[comboA * 6 + i]] = decA[i];
  for (let i = 0; i < 6; i++) ep[COMBO_POS[comboB * 6 + i]] = decB[i] + 6;
  return ep;
}
function dfsImprove(cube) {
  const twist = twistOf(cube.co), flip = flipOf(cube.eo), slice = sliceOf(cube.ep), cp = cornerPermOf(cube.cp);
  const e6fA = e6fFull(cube.ep, cube.eo, 0), e6fB = e6fFull(cube.ep, cube.eo, 6);
  ttRem.fill(255);
  dfsPhase2Cache = new Map();
  const before = nodesLeft, t0 = Date.now();
  try { dfsDFS(twist, flip, slice, cp, e6fA, e6fB, 0, -1); } catch (e) { if (e !== FOUND_FIRST) throw e; }
}

function e6fFull(ep, eo, offset) {
  let s = e6fExtract(ep, offset);
  // flip bits by cubie: orientation of cubie offset+c = eo[position of that cubie]
  const pos = [0,0,0,0,0,0];
  for (let i = 0; i < 12; i++) { const c = ep[i] - offset; if (c >= 0 && c < 6) pos[c] = i; }
  let fl = 0;
  for (let c = 0; c < 6; c++) if (eo[pos[c]]) fl |= 1 << c;
  return s + fl;
}
function invertMoves(moves) {
  const out = [];
  for (let i = moves.length - 1; i >= 0; i--) { const m = moves[i]; out.push(MOVE_FACE[m] * 3 + (m % 3 === 1 ? 1 : 2 - (m % 3))); }
  return out;
}

function solvesCube(cube, moves) {
  let c = cube;
  for (const m of moves) c = applyMove(c, MOVES18[m]);
  for (let i = 0; i < 8; i++) if (c.cp[i] !== i || c.co[i] !== 0) return false;
  for (let i = 0; i < 12; i++) if (c.ep[i] !== i || c.eo[i] !== 0) return false;
  return true;
}
const VIEWS = [
  { rot: 0, inv: false },
  { rot: 0, inv: true },
  { rot: 1, inv: false },
  { rot: 2, inv: false },
  { rot: 1, inv: true },
  { rot: 2, inv: true },
];
function runViews(facelets, cube, budget, minD1, viewIdxs) {
  let spent = 0;
  for (let k = 0; k < viewIdxs.length && bestLen > 16; k++) {
    const vi = viewIdxs[k];
    if (minD1 === 0 && vi >= 2 && bestLen <= 18) break;
    const view = VIEWS[vi];
    let vcube = cubeFromFacelets(rotateFacelets(facelets, ROTATIONS[view.rot].perm));
    if (view.inv) vcube = invertCube(vcube);
    viewBestLen = bestLen; viewBestMoves = null;
    const remaining = budget - spent;
    const left = viewIdxs.length - k;
    nodesLeft = minD1 === 0 && k < 2 ? Math.floor(remaining * 0.6) : Math.floor(remaining / left);
    if (nodesLeft <= 0) break;
    const before = nodesLeft;
    try { classic2Improve(vcube, minD1); } catch (e) { if (e !== BUDGET_OUT && e !== FOUND_FIRST) throw e; }
    spent += before - nodesLeft;
    if (viewBestMoves !== null && viewBestLen < bestLen) {
      let moves = viewBestMoves;
      if (view.inv) moves = invertMoves(moves);
      moves = unrotateMoves(moves, ROTATIONS[view.rot].faceMap);
      if (solvesCube(cube, moves)) { bestLen = viewBestLen; bestMoves = moves; }
    }
  }
  return spent;
}
function solveCube(facelets, budget) {
  const cube = cubeFromFacelets(facelets);
  bestMoves = null; bestLen = Infinity;
  phase2Cache = new Map();
  const spent = runViews(facelets, cube, budget, 0, [0, 1, 2, 3, 4, 5]);
  return { moves: bestMoves ?? [], nodesUsed: spent };
}
function improveCube(facelets, budget, curMoves) {
  const cube = cubeFromFacelets(facelets);
  bestMoves = curMoves; bestLen = curMoves.length;
  phase2Cache = new Map();
  const spent = runViews(facelets, cube, budget, 13, [0, 1]);
  return { moves: bestMoves ?? curMoves, nodesUsed: spent };
}
// ---- driver ----
const TOTAL_NODE_BUDGET = 170_000_000;
const inputDir = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const outputDir = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';
const ids = readdirSync(inputDir, { withFileTypes: true })
  .filter((d) => d.isDirectory())
  .map((d) => d.name)
  .sort();
const results = new Map();
let pool = TOTAL_NODE_BUDGET;
// Pass 1: every cube gets a fair share; leftover rolls forward.
for (let i = 0; i < ids.length; i++) {
  const id = ids[i];
  let facelets = '';
  try { facelets = readFileSync(`${inputDir}/${id}/cube.txt`, 'utf8').trim(); } catch { facelets = ''; }
  const share = Math.floor(pool / (ids.length - i));
  let moves = [];
  if (/^[URFDLB]{54}$/.test(facelets)) {
    const r = solveCube(facelets, share);
    moves = r.moves;
    pool -= r.nodesUsed;
  }
  results.set(id, { facelets, moves });
}
// Pass 2: spend the leftover on the cubes with the longest solutions (deep rounds only).
const order = [...ids].sort((x, y) => (results.get(y).moves.length - results.get(x).moves.length) || (x < y ? -1 : 1));
for (let i = 0; i < order.length && pool > 0; i++) {
  const id = order[i];
  const cur = results.get(id);
  if (cur.moves.length <= 16) continue;
  const share = Math.floor(pool / (order.length - i));
  if (share <= 0) break;
  const r = improveCube(cur.facelets, share, cur.moves);
  pool -= r.nodesUsed;
  results.set(id, { facelets: cur.facelets, moves: r.moves });
}
for (const id of ids) {
  const moves = results.get(id).moves;
  mkdirSync(`${outputDir}/${id}`, { recursive: true });
  writeFileSync(`${outputDir}/${id}/solution.txt`, moves.map((m) => MOVE_NAMES[m]).join(' ') + (moves.length ? '\n' : ''));
}
