// Rubik's Cube solver: Herbert Kociemba's two-phase algorithm, written from scratch
// in this build session.
//
// Phase 1 drives the cube into the subgroup G1 (corners and edges oriented,
// middle-slice edges in the slice) using the 18 face turns; phase 2 finishes it
// using only the 10 subgroup moves. Coordinates and pruning tables are built at
// run time inside this program, so the repository ships no tables.
//
// The driver keeps searching after its first solution, within a fixed NODE
// budget per cube, so the program is fully deterministic: it never reads the
// wall clock, the environment (other than the input/output directories the
// harness sets), or any randomness. Two executions write byte-identical output.
import { mkdirSync, readdirSync, readFileSync, statSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

// ---------------------------------------------------------------------------
// The cube: cubie model. Faces U, R, F, D, L, B.
// A facelet string is Kociemba's order: faces U, R, F, D, L, B, nine facelets
// each, read row by row as the face is seen from outside, U up for R, F, L, B.
// ---------------------------------------------------------------------------
const FACES = 'URFDLB';
const MOVE_NAMES = ['U', 'U2', "U'", 'R', 'R2', "R'", 'F', 'F2', "F'", 'D', 'D2', "D'", 'L', 'L2', "L'", 'B', 'B2', "B'"];
const OPP = [3, 4, 5, 0, 1, 2]; // opposite face of U, R, F, D, L, B

// One clockwise quarter turn of each face, as cubie permutation + orientation
// deltas. For a move m: the cubie now at position `to` came from position
// cp[to] and gains co[to] twist (mod 3); edges likewise with eo (mod 2).
const BASIC_CP = [
  [3, 0, 1, 2, 4, 5, 6, 7], // U
  [4, 1, 2, 0, 7, 5, 6, 3], // R
  [1, 5, 2, 3, 0, 4, 6, 7], // F
  [0, 1, 2, 3, 5, 6, 7, 4], // D
  [0, 2, 6, 3, 4, 1, 5, 7], // L
  [0, 1, 3, 7, 4, 5, 2, 6], // B
];
const BASIC_CO = [
  [0, 0, 0, 0, 0, 0, 0, 0],
  [2, 0, 0, 1, 1, 0, 0, 2],
  [1, 2, 0, 0, 2, 1, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0],
  [0, 1, 2, 0, 0, 2, 1, 0],
  [0, 0, 1, 2, 0, 0, 2, 1],
];
const BASIC_EP = [
  [3, 0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11], // U
  [8, 1, 2, 3, 11, 5, 6, 7, 4, 9, 10, 0], // R
  [0, 9, 2, 3, 4, 8, 6, 7, 1, 5, 10, 11], // F
  [0, 1, 2, 3, 5, 6, 7, 4, 8, 9, 10, 11], // D
  [0, 1, 10, 3, 4, 5, 9, 7, 8, 2, 6, 11], // L
  [0, 1, 2, 11, 4, 5, 6, 10, 8, 9, 3, 7], // B
];
const BASIC_EO = [
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 1, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 1, 1],
];

// Facelet positions of each cubie in the 54-letter string.
const FL = (face, n) => 9 * FACES.indexOf(face) + n - 1;
const CORNER_FACELET = [
  [FL('U', 9), FL('R', 1), FL('F', 3)], // URF
  [FL('U', 7), FL('F', 1), FL('L', 3)], // UFL
  [FL('U', 1), FL('L', 1), FL('B', 3)], // ULB
  [FL('U', 3), FL('B', 1), FL('R', 3)], // UBR
  [FL('D', 3), FL('F', 9), FL('R', 7)], // DFR
  [FL('D', 1), FL('L', 9), FL('F', 7)], // DLF
  [FL('D', 7), FL('B', 9), FL('L', 7)], // DBL
  [FL('D', 9), FL('R', 9), FL('B', 7)], // DRB
];
const EDGE_FACELET = [
  [FL('U', 6), FL('R', 2)], // UR
  [FL('U', 8), FL('F', 2)], // UF
  [FL('U', 4), FL('L', 2)], // UL
  [FL('U', 2), FL('B', 2)], // UB
  [FL('D', 6), FL('R', 8)], // DR
  [FL('D', 2), FL('F', 8)], // DF
  [FL('D', 4), FL('L', 8)], // DL
  [FL('D', 8), FL('B', 8)], // DB
  [FL('F', 6), FL('R', 4)], // FR
  [FL('F', 4), FL('L', 6)], // FL
  [FL('B', 6), FL('L', 4)], // BL
  [FL('B', 4), FL('R', 6)], // BR
];
const CORNER_COLOR = ['URF', 'UFL', 'ULB', 'UBR', 'DFR', 'DLF', 'DBL', 'DRB'];
const EDGE_COLOR = ['UR', 'UF', 'UL', 'UB', 'DR', 'DF', 'DL', 'DB', 'FR', 'FL', 'BL', 'BR'];
// Sorted colour keys, for identifying a cubie from the colours on a position.
const CORNER_KEY = CORNER_COLOR.map((c) => c.split('').sort().join(''));
const EDGE_KEY = EDGE_COLOR.map((c) => c.split('').sort().join(''));

// Factorials and binomial coefficients (n <= 12).
const FACT = [1, 1, 2, 6, 24, 120, 720, 5040, 40320];
const BINOM = [];
for (let n = 0; n <= 12; n++) {
  BINOM[n] = [];
  for (let k = 0; k <= 12; k++) BINOM[n][k] = 0;
  BINOM[n][0] = 1;
  for (let k = 1; k <= n; k++) BINOM[n][k] = BINOM[n - 1][k - 1] + BINOM[n - 1][k];
}

// ---------------------------------------------------------------------------
// Cubie helpers
// ---------------------------------------------------------------------------
// Parse a 54-letter facelet string into cp/co/ep/eo. The primary colour of a
// corner (U or D) sits at facelet index co; of an edge, at facelet index eo.
function parseFacelets(s) {
  const cp = new Array(8);
  const co = new Array(8);
  const ep = new Array(12);
  const eo = new Array(12);
  for (let i = 0; i < 8; i++) {
    const f = CORNER_FACELET[i];
    const key = [s[f[0]], s[f[1]], s[f[2]]].sort().join('');
    cp[i] = CORNER_KEY.indexOf(key);
    co[i] = (s[f[0]] === 'U' || s[f[0]] === 'D') ? 0 : (s[f[1]] === 'U' || s[f[1]] === 'D') ? 1 : 2;
  }
  for (let i = 0; i < 12; i++) {
    const f = EDGE_FACELET[i];
    const key = [s[f[0]], s[f[1]]].sort().join('');
    ep[i] = EDGE_KEY.indexOf(key);
    eo[i] = s[f[0]] === EDGE_COLOR[ep[i]][0] ? 0 : 1;
  }
  return { cp, co, ep, eo };
}

// Apply one basic face turn to a cubie state, in place, using scratch arrays.
const TMP_CP = new Array(8);
const TMP_CO = new Array(8);
const TMP_EP = new Array(12);
const TMP_EO = new Array(12);
function applyBasicInPlace(st, face) {
  const mcp = BASIC_CP[face];
  const mco = BASIC_CO[face];
  const mep = BASIC_EP[face];
  const meo = BASIC_EO[face];
  for (let i = 0; i < 8; i++) {
    TMP_CP[i] = st.cp[mcp[i]];
    TMP_CO[i] = (st.co[mcp[i]] + mco[i]) % 3;
  }
  for (let i = 0; i < 12; i++) {
    TMP_EP[i] = st.ep[mep[i]];
    TMP_EO[i] = (st.eo[mep[i]] + meo[i]) % 2;
  }
  for (let i = 0; i < 8; i++) { st.cp[i] = TMP_CP[i]; st.co[i] = TMP_CO[i]; }
  for (let i = 0; i < 12; i++) { st.ep[i] = TMP_EP[i]; st.eo[i] = TMP_EO[i]; }
}

// Replay a move list (18-move numbers) on a cube, returning a fresh state.
function replayMoves(init, moves) {
  const st = { cp: init.cp.slice(), co: init.co.slice(), ep: init.ep.slice(), eo: init.eo.slice() };
  for (const m of moves) {
    const face = (m / 3) | 0;
    const times = (m % 3) + 1;
    for (let k = 0; k < times; k++) applyBasicInPlace(st, face);
  }
  return st;
}

// ---------------------------------------------------------------------------
// Coordinate conversions
// ---------------------------------------------------------------------------
// Corner twist: base-3 number over corners 0..6 (corner 7 follows from the sum).
function twistToCo(t) {
  const co = [0, 0, 0, 0, 0, 0, 0, 0];
  let sum = 0;
  for (let i = 6; i >= 0; i--) {
    co[i] = t % 3;
    sum += co[i];
    t = (t / 3) | 0;
  }
  co[7] = (3 - (sum % 3)) % 3;
  return co;
}
function coToTwist(co) {
  let t = 0;
  for (let i = 0; i < 7; i++) t = t * 3 + co[i];
  return t;
}
// Edge flip: 11-bit number over edges 0..10 (edge 11 follows from parity).
function flipToEo(f) {
  const eo = new Array(12).fill(0);
  let sum = 0;
  for (let i = 10; i >= 0; i--) {
    eo[i] = f % 2;
    sum += eo[i];
    f = (f / 2) | 0;
  }
  eo[11] = sum % 2;
  return eo;
}
function eoToFlip(eo) {
  let f = 0;
  for (let i = 0; i < 11; i++) f = f * 2 + eo[i];
  return f;
}
// Slice: which 4 of the 12 edge slots hold a middle-slice edge (ids 8..11),
// ranked by combinadic over the MIRRORED sorted slot positions, so the
// solved cube (slice edges in slots 8, 9, 10, 11) has index 0.
function positionsToSlice(pos) {
  return BINOM[11 - pos[3]][1] + BINOM[11 - pos[2]][2] + BINOM[11 - pos[1]][3] + BINOM[11 - pos[0]][4];
}
function sliceToPositions(s) {
  const r = [0, 0, 0, 0];
  let rem = s;
  for (let k = 4; k >= 1; k--) {
    let p = k - 1;
    while (p + 1 <= 11 && BINOM[p + 1][k] <= rem) p++;
    r[k - 1] = p;
    rem -= BINOM[p][k];
  }
  return [11 - r[3], 11 - r[2], 11 - r[1], 11 - r[0]];
}
function sliceToEp(s) {
  const pos = sliceToPositions(s);
  const ep = new Array(12);
  let u = 0;
  let sl = 8;
  for (let i = 0; i < 12; i++) {
    if (pos.includes(i)) ep[i] = sl++;
    else ep[i] = u++;
  }
  return ep;
}
function epToSlice(ep) {
  const pos = [];
  for (let i = 0; i < 12; i++) if (ep[i] >= 8) pos.push(i);
  return positionsToSlice(pos);
}
// Permutation index (Lehmer code) and back.
function permIndex(p) {
  let idx = 0;
  const n = p.length;
  for (let i = 0; i < n; i++) {
    let c = 0;
    for (let j = i + 1; j < n; j++) if (p[j] < p[i]) c++;
    idx += c * FACT[n - 1 - i];
  }
  return idx;
}
function permFromIndex(idx, n) {
  const avail = [];
  for (let i = 0; i < n; i++) avail.push(i);
  const p = new Array(n);
  for (let i = 0; i < n; i++) {
    const f = FACT[n - 1 - i];
    const q = (idx / f) | 0;
    p[i] = avail.splice(q, 1)[0];
    idx -= q * f;
  }
  return p;
}

// ---------------------------------------------------------------------------
// Move tables for the coordinates, built by applying each move to a
// representative state and reading the resulting coordinate back.
// ---------------------------------------------------------------------------
const TWIST_N = 2187;
const FLIP_N = 2048;
const SLICE_N = 495;
const CP_N = 40320;
const EP_N = 40320;
const SP_N = 24;

// The 10 subgroup moves of phase 2 (U/D quarter and half turns, R/L/F/B half
// turns), as 18-move numbers, with their faces.
const P2_MOVES = [0, 1, 2, 9, 10, 11, 4, 13, 7, 16];
const P2_FACES = [0, 0, 0, 3, 3, 3, 1, 4, 2, 5];
// The 18-move numbers that are subgroup moves (phase 2's moves).
const IS_SUBGROUP_MOVE = new Uint8Array(18);
for (const m of P2_MOVES) IS_SUBGROUP_MOVE[m] = 1;

function buildCoordMoveTables() {
  const twistMove = new Uint16Array(TWIST_N * 18);
  const flipMove = new Uint16Array(FLIP_N * 18);
  const sliceMove = new Uint16Array(SLICE_N * 18);
  for (let t = 0; t < TWIST_N; t++) {
    const co0 = twistToCo(t);
    for (let m = 0; m < 18; m++) {
      const face = (m / 3) | 0;
      const times = (m % 3) + 1;
      let co = co0;
      for (let k = 0; k < times; k++) {
        const nc = new Array(8);
        const mcp = BASIC_CP[face];
        const mco = BASIC_CO[face];
        for (let i = 0; i < 8; i++) nc[i] = (co[mcp[i]] + mco[i]) % 3;
        co = nc;
      }
      twistMove[t * 18 + m] = coToTwist(co);
    }
  }
  for (let f = 0; f < FLIP_N; f++) {
    const eo0 = flipToEo(f);
    for (let m = 0; m < 18; m++) {
      const face = (m / 3) | 0;
      const times = (m % 3) + 1;
      let eo = eo0;
      for (let k = 0; k < times; k++) {
        const ne = new Array(12);
        const mep = BASIC_EP[face];
        const meo = BASIC_EO[face];
        for (let i = 0; i < 12; i++) ne[i] = (eo[mep[i]] + meo[i]) % 2;
        eo = ne;
      }
      flipMove[f * 18 + m] = eoToFlip(eo);
    }
  }
  for (let s = 0; s < SLICE_N; s++) {
    const ep0 = sliceToEp(s);
    for (let m = 0; m < 18; m++) {
      const face = (m / 3) | 0;
      const times = (m % 3) + 1;
      let ep = ep0;
      for (let k = 0; k < times; k++) {
        const ne = new Array(12);
        const mep = BASIC_EP[face];
        for (let i = 0; i < 12; i++) ne[i] = ep[mep[i]];
        ep = ne;
      }
      sliceMove[s * 18 + m] = epToSlice(ep);
    }
  }
  return { twistMove, flipMove, sliceMove };
}

function buildPhase2MoveTables() {
  const cpMove = new Uint16Array(CP_N * 10);
  const epMove = new Uint16Array(EP_N * 10);
  const spMove = new Uint8Array(SP_N * 10);
  for (let idx = 0; idx < CP_N; idx++) {
    const p0 = permFromIndex(idx, 8);
    for (let mi = 0; mi < 10; mi++) {
      const face = P2_FACES[mi];
      const times = (P2_MOVES[mi] % 3) + 1;
      let p = p0;
      for (let k = 0; k < times; k++) {
        const q = new Array(8);
        const mcp = BASIC_CP[face];
        for (let i = 0; i < 8; i++) q[i] = p[mcp[i]];
        p = q;
      }
      cpMove[idx * 10 + mi] = permIndex(p);
    }
  }
  // The UD-edge and slice-edge tables must apply each subgroup move to a
  // FULL 12-edge array: a half turn passes through a quarter turn that takes
  // the cube out of the subgroup, so a partial array cannot be updated move
  // by move. (The corner table above is safe: corners form a closed set.)
  for (let idx = 0; idx < EP_N; idx++) {
    const u0 = permFromIndex(idx, 8); // UD edge ids in slots 0..7
    const ep0 = u0.concat([8, 9, 10, 11]); // slice edges identity in slots 8..11
    for (let mi = 0; mi < 10; mi++) {
      const face = P2_FACES[mi];
      const times = (P2_MOVES[mi] % 3) + 1;
      let ep = ep0;
      for (let k = 0; k < times; k++) {
        const q = new Array(12);
        const mep = BASIC_EP[face];
        for (let i = 0; i < 12; i++) q[i] = ep[mep[i]];
        ep = q;
      }
      epMove[idx * 10 + mi] = permIndex(ep.slice(0, 8));
    }
  }
  for (let idx = 0; idx < SP_N; idx++) {
    const s0 = permFromIndex(idx, 4); // slice edge ids 0..3 in slots 8..11
    const ep0 = [0, 1, 2, 3, 4, 5, 6, 7].concat(s0.map((v) => v + 8));
    for (let mi = 0; mi < 10; mi++) {
      const face = P2_FACES[mi];
      const times = (P2_MOVES[mi] % 3) + 1;
      let ep = ep0;
      for (let k = 0; k < times; k++) {
        const q = new Array(12);
        const mep = BASIC_EP[face];
        for (let i = 0; i < 12; i++) q[i] = ep[mep[i]];
        ep = q;
      }
      spMove[idx * 10 + mi] = permIndex(ep.slice(8, 12).map((v) => v - 8));
    }
  }
  return { cpMove, epMove, spMove };
}

// ---------------------------------------------------------------------------
// Pruning tables: breadth-first distances over a pair of coordinates.
// buildPairPrun(nA, nB, moveA, moveB, nMoves) returns an Int8Array of size
// nA*nB holding the distance of (a, b) from (0, 0).
// ---------------------------------------------------------------------------
function buildPairPrun(nA, nB, moveA, moveB, nMoves) {
  const size = nA * nB;
  const tab = new Int8Array(size).fill(-1);
  const q = new Int32Array(size);
  tab[0] = 0;
  q[0] = 0;
  let head = 0;
  let tail = 1;
  while (head < tail) {
    const cur = q[head++];
    const d = tab[cur];
    const a = (cur / nB) | 0;
    const b = cur - a * nB;
    const ab = a * nMoves;
    const bb = b * nMoves;
    for (let m = 0; m < nMoves; m++) {
      const n = moveA[ab + m] * nB + moveB[bb + m];
      if (tab[n] < 0) {
        tab[n] = d + 1;
        q[tail++] = n;
      }
    }
  }
  return tab;
}

// ---------------------------------------------------------------------------
// Search state (per cube)
// ---------------------------------------------------------------------------
const MAX_LEN = 22; // no solution longer than this is ever kept
const NODE_BUDGET = 20000000; // search nodes per cube; the only budget, so the run is deterministic

let twistMove;
let flipMove;
let sliceMove;
let cpMove;
let epMove;
let spMove;
let twistSlicePrun; // [twist * 495 + slice]
let flipSlicePrun; // [flip * 495 + slice]
let cornerSlicePrun; // [cornerPerm * 24 + slicePerm]
let edgeSlicePrun; // [udEdgePerm * 24 + slicePerm]

let nodes = 0; // nodes spent on the current cube
let aborted = false; // node budget spent
let firstOnly = false; // fallback mode: stop at the first solution found
let bestMoves = [];
let bestLen = MAX_LEN + 1;

// Phase-2 depth-first search with iterative deepening on the target depth.
// Returns the move list (18-move numbers) of the shortest completion found
// at exactly `target` moves, or null.
function dfs2(depth, cp, ep, sp, lastFace, target, moves) {
  if (aborted) return null;
  nodes++;
  if (nodes > NODE_BUDGET) {
    aborted = true;
    return null;
  }
  const p2 = Math.max(cornerSlicePrun[cp * 24 + sp], edgeSlicePrun[ep * 24 + sp]);
  if (depth + p2 > target) return null;
  if (depth === target) return cp === 0 && ep === 0 && sp === 0 ? moves.slice() : null;
  for (let mi = 0; mi < 10; mi++) {
    const f = P2_FACES[mi];
    if (f === lastFace) continue;
    if (f === OPP[lastFace] && f < lastFace) continue; // opposite faces commute: one order only
    moves.push(P2_MOVES[mi]);
    const r = dfs2(depth + 1, cpMove[cp * 10 + mi], epMove[ep * 10 + mi], spMove[sp * 10 + mi], f, target, moves);
    moves.pop();
    if (r) return r;
    if (aborted) return null;
  }
  return null;
}

// Try to finish a phase-1 state (given as the phase-1 move list from the
// initial cube) with phase 2, looking for a strictly shorter total than the
// best so far. Phase 2 is tried at increasing lengths from its lower bound,
// so the first completion found is the shortest for this phase-1 path.
function tryPhase2(init, moves1, lastFace) {
  const st = replayMoves(init, moves1);
  const cp = permIndex(st.cp);
  const ep = permIndex(st.ep.slice(0, 8));
  const sp = permIndex(st.ep.slice(8, 12).map((v) => v - 8));
  const depth1 = moves1.length;
  const p2b = Math.max(cornerSlicePrun[cp * 24 + sp], edgeSlicePrun[ep * 24 + sp]);
  if (depth1 + p2b >= bestLen || depth1 + p2b > MAX_LEN) return false;
  for (let target = p2b; depth1 + target < bestLen; target++) {
    const sol = dfs2(0, cp, ep, sp, lastFace, target, []);
    if (sol) {
      bestMoves = moves1.concat(sol);
      bestLen = depth1 + sol.length;
      if (bestLen <= 14) aborted = true; // cannot do better than full points
      if (firstOnly) aborted = true;
      return true;
    }
    if (aborted) return false;
  }
  return false;
}

// Phase-1 depth-first search to EXACTLY `togo` more moves. Only a leaf that
// lands in the subgroup runs phase 2. The driver calls this with togo = 0, 1,
// 2, ... so short phase-1 prefixes are tried before long ones: a search that
// dives straight to depth 22 instead wastes its budget in deep subtrees
// before ever backtracking to the shallow prefixes that hold the solutions.
function dfs1(init, depth, togo, twist, flip, slice, lastFace, moves) {
  if (aborted) return;
  nodes++;
  if (nodes > NODE_BUDGET) {
    aborted = true;
    return;
  }
  const p1 = Math.max(twistSlicePrun[twist * SLICE_N + slice], flipSlicePrun[flip * SLICE_N + slice]);
  if (p1 > togo) return;
  if (togo === 0) {
    // A phase-1 path ending in a subgroup move is a duplicate: the same
    // solution is reached from the shorter phase-1 path with that move in
    // phase 2, which a smaller depth already tried.
    if (p1 === 0 && (depth === 0 || !IS_SUBGROUP_MOVE[moves[depth - 1]])) tryPhase2(init, moves, lastFace);
    return;
  }
  for (let m = 0; m < 18; m++) {
    const f = (m / 3) | 0;
    if (f === lastFace) continue;
    if (f === OPP[lastFace] && f < lastFace) continue; // opposite faces commute: one order only
    moves.push(m);
    dfs1(init, depth + 1, togo - 1, twistMove[twist * 18 + m], flipMove[flip * 18 + m], sliceMove[slice * 18 + m], f, moves);
    moves.pop();
    if (aborted) return;
  }
}

// Solve one cube (54-letter facelet string) into a list of 18-move numbers.
function solveCube(facelets) {
  const init = parseFacelets(facelets);
  const twist = coToTwist(init.co);
  const flip = eoToFlip(init.eo);
  const slice = epToSlice(init.ep);
  bestMoves = [];
  bestLen = MAX_LEN + 1;
  nodes = 0;
  aborted = false;
  firstOnly = false;
  for (let d1 = 0; d1 < bestLen && !aborted; d1++) {
    dfs1(init, 0, d1, twist, flip, slice, -1, []);
  }
  if (bestLen > MAX_LEN) {
    // Nothing found within the budget (should not happen): one plain
    // first-solution pass with a fresh budget, then give up on this cube.
    nodes = 0;
    aborted = false;
    firstOnly = true;
    for (let d1 = 0; d1 < bestLen && !aborted; d1++) {
      dfs1(init, 0, d1, twist, flip, slice, -1, []);
    }
    firstOnly = false;
  }
  return bestMoves;
}

// ---------------------------------------------------------------------------
// Driver: build the tables once, then answer every instance in the input
// directory, writing one move string per instance.
// ---------------------------------------------------------------------------
function buildTables() {
  const c = buildCoordMoveTables();
  twistMove = c.twistMove;
  flipMove = c.flipMove;
  sliceMove = c.sliceMove;
  const p2 = buildPhase2MoveTables();
  cpMove = p2.cpMove;
  epMove = p2.epMove;
  spMove = p2.spMove;
  twistSlicePrun = buildPairPrun(TWIST_N, SLICE_N, twistMove, sliceMove, 18);
  flipSlicePrun = buildPairPrun(FLIP_N, SLICE_N, flipMove, sliceMove, 18);
  cornerSlicePrun = buildPairPrun(CP_N, SP_N, cpMove, spMove, 10);
  edgeSlicePrun = buildPairPrun(EP_N, SP_N, epMove, spMove, 10);
}

const INPUT_DIR = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const OUTPUT_DIR = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';

buildTables();

for (const id of readdirSync(INPUT_DIR).sort()) {
  let line = '\n';
  try {
    if (statSync(join(INPUT_DIR, id)).isDirectory()) {
      const facelets = readFileSync(join(INPUT_DIR, id, 'cube.txt'), 'utf8').trim();
      if (/^[URFDLB]{54}$/.test(facelets)) {
        const moves = solveCube(facelets);
        if (moves.length > 0) line = moves.map((m) => MOVE_NAMES[m]).join(' ') + '\n';
      }
    }
  } catch {
    line = '\n'; // an unreadable or unsolvable instance stays answered in format
  }
  mkdirSync(join(OUTPUT_DIR, id), { recursive: true });
  writeFileSync(join(OUTPUT_DIR, id, 'solution.txt'), line);
}
