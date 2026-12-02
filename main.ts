// Nonogram solver for make.fun nonogram-solver-01-run-20261202.
//
// Method: exact DP line solving propagated to a fixed point, fully probing
// (every unknown cell tried both ways; a value that contradicts is ruled
// out, cells both trials agree on are kept), and deterministic depth-first
// backtracking. For the big 60-70 puzzles, cavity-corrected belief
// propagation (loopy BP over row/column line factors, extrinsic messages)
// guides decimation: batches of the most confident cells are fixed and
// validated by a bounded probe, then the residual is finished by DFS.
// Budgets are counted in line solves / BP evaluations (work), never wall
// clock, so two runs write byte-identical outputs.
//
// Reads /input/<id>/puzzle.txt (or $MAKEFUN_INPUT_DIR), writes
// /output/<id>/solution.txt (or $MAKEFUN_OUTPUT_DIR). Plain JavaScript, no
// dependencies, no network, no clock, no randomness.

import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

const IN = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const OUT = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';

// Cell states: 0 unknown, 1 filled, 2 empty.
const UNK = 0, FIL = 1, EMP = 2;

// ---------------------------------------------------------------- parsing
function parsePuzzle(text) {
  const lines = text.trim().split('\n');
  const [W, H] = lines[0].trim().split(/\s+/).map(Number);
  const clue = (l) => (l.trim() === '0' ? [] : l.trim().split(/\s+/).map(Number));
  const rows = [], cols = [];
  for (let r = 0; r < H; r++) rows.push(clue(lines[1 + r]));
  for (let c = 0; c < W; c++) cols.push(clue(lines[1 + H + c]));
  return { W, H, rows, cols };
}

// ------------------------------------------------------- line DP analysis
// Scratch buffers, sized to the largest line seen. pre[i*(k+1)+j]: first j
// blocks fit in cells [0,i). suf[i*(k+1)+j]: blocks j..k-1 fit in cells [i,n).
let _pre = new Int8Array(0), _suf = new Int8Array(0);
let _pE = new Int32Array(0);
let _canF = new Int8Array(0), _canE = new Int8Array(0);

function ensureScratch(n, k) {
  const need = (n + 1) * (k + 1);
  if (_pre.length < need) { _pre = new Int8Array(need); _suf = new Int8Array(need); }
  if (_pE.length < n + 1) { _pE = new Int32Array(n + 1); }
  if (_canF.length < n) { _canF = new Int8Array(n); _canE = new Int8Array(n); }
}

// Analyse one line. vals: Int8Array length n of cell states. clue: block
// lengths. Returns false when no completion exists; else fills _canF/_canE
// (per cell: 1 when some consistent completion fills / empties it).
function analyzeLine(vals, n, clue) {
  const k = clue.length, st = k + 1;
  ensureScratch(n, k);
  const pre = _pre, suf = _suf, pE = _pE, canF = _canF, canE = _canE;
  for (let i = 0; i < n; i++) pE[i + 1] = pE[i] + (vals[i] === EMP ? 1 : 0);
  pE[0] = 0;
  // forward: pre[i][j] = first j blocks fit in [0,i)
  for (let j = 0; j <= k; j++) pre[j] = 0;
  pre[0] = 1;
  for (let i = 1; i <= n; i++) {
    pre[i * st] = (pre[(i - 1) * st] && vals[i - 1] !== FIL) ? 1 : 0;
    for (let j = 1; j <= k; j++) {
      let v = (vals[i - 1] !== FIL && pre[(i - 1) * st + j]) ? 1 : 0;
      if (!v) {
        const b = clue[j - 1], s = i - b;
        if (s >= 0 && pE[s + b] - pE[s] === 0) {
          // Block j-1 starts at s: the first j-1 blocks fit before it and
          // cell s-1 (when j>1) is the separator, so it must not be filled.
          if (j === 1) v = pre[s * st] ? 1 : 0;
          else if (s >= 1 && vals[s - 1] !== FIL && pre[(s - 1) * st + j - 1]) v = 1;
        }
      }
      pre[i * st + j] = v;
    }
  }
  if (!pre[n * st + k]) return false;
  // backward: suf[i][j] = blocks j..k-1 fit in [i,n)
  for (let j = 0; j <= k; j++) suf[n * st + j] = (j === k) ? 1 : 0;
  for (let i = n - 1; i >= 0; i--) {
    suf[i * st + k] = (vals[i] !== FIL && suf[(i + 1) * st + k]) ? 1 : 0;
    for (let j = k - 1; j >= 0; j--) {
      let v = (vals[i] !== FIL && suf[(i + 1) * st + j]) ? 1 : 0;
      if (!v) {
        const b = clue[j], e = i + b;
        if (e <= n && pE[e] - pE[i] === 0) {
          if (e === n) v = (j + 1 === k) ? 1 : 0;
          else if (vals[e] !== FIL && suf[(e + 1) * st + j + 1]) v = 1;
        }
      }
      suf[i * st + j] = v;
    }
  }
  // per-cell possibilities. canE: a cell can be empty iff some split point
  // leaves it outside all blocks. canF via placement enumeration: a cell
  // can be filled iff some valid placement of some block covers it.
  // Enumerating placements once (n*k checks) instead of once per covered
  // cell (n*k*b) gives identical canF values with far fewer iterations.
  for (let c = 0; c < n; c++) {
    let e = 0;
    for (let j = 0; j <= k; j++) if (pre[c * st + j] && suf[(c + 1) * st + j]) { e = 1; break; }
    canE[c] = e;
    canF[c] = 0;
  }
  for (let j = 0; j < k; j++) {
    const b = clue[j];
    for (let s = 0; s + b <= n; s++) {
      if (pE[s + b] - pE[s] !== 0) continue;
      // First j blocks before s, cell s-1 (when j>0) a separator.
      const left = j === 0 ? pre[s * st] === 1 : (s >= 1 && vals[s - 1] !== FIL && pre[(s - 1) * st + j] === 1);
      if (!left) continue;
      const e2 = s + b;
      let right;
      if (e2 === n) right = (j + 1 === k);
      else right = vals[e2] !== FIL && suf[(e2 + 1) * st + j + 1];
      if (!right) continue;
      for (let c = s; c < e2; c++) canF[c] = 1;
    }
  }
  return true;
}

// ---- per-cell fill probabilities of a line (forward-backward counting) ----
// Float count DPs: fc[i*(k+1)+j] = number of ways to place the first j blocks
// in [0,i); bc[i*(k+1)+j] = number of ways for blocks j.. in [i,n). Returns a
// Float64Array of fill probabilities, or null when the line is inconsistent.
let _fc = new Float64Array(0), _bc = new Float64Array(0), _mpE = new Int32Array(0);
function lineMarginals(vals, n, clue) {
  const k = clue.length, st = k + 1;
  const need = (n + 1) * st;
  if (_fc.length < need) { _fc = new Float64Array(need); _bc = new Float64Array(need); }
  if (_mpE.length < n + 1) _mpE = new Int32Array(n + 1);
  const fc = _fc, bc = _bc, pE = _mpE;
  for (let i = 0; i < n; i++) pE[i + 1] = pE[i] + (vals[i] === EMP ? 1 : 0);
  pE[0] = 0;
  const noEmpty = (a, b) => pE[b] - pE[a] === 0;
  for (let j = 0; j <= k; j++) fc[j] = 0;
  fc[0] = 1;
  for (let i = 1; i <= n; i++) {
    fc[i * st] = (vals[i - 1] !== FIL) ? fc[(i - 1) * st] : 0;
    for (let j = 1; j <= k; j++) {
      let v = (vals[i - 1] !== FIL) ? fc[(i - 1) * st + j] : 0;
      const b = clue[j - 1], s = i - b;
      if (s >= 0 && noEmpty(s, s + b)) {
        if (j === 1) v += fc[s * st];
        else if (s >= 1 && vals[s - 1] !== FIL) v += fc[(s - 1) * st + j - 1];
      }
      fc[i * st + j] = v;
    }
  }
  const total = fc[n * st + k];
  if (total <= 0) return null;
  for (let j = 0; j <= k; j++) bc[n * st + j] = (j === k) ? 1 : 0;
  for (let i = n - 1; i >= 0; i--) {
    bc[i * st + k] = (vals[i] !== FIL) ? bc[(i + 1) * st + k] : 0;
    for (let j = k - 1; j >= 0; j--) {
      let v = (vals[i] !== FIL) ? bc[(i + 1) * st + j] : 0;
      const b = clue[j], e = i + b;
      if (e <= n && noEmpty(i, e)) {
        if (j === k - 1) v += bc[e * st + k];
        else if (e < n && vals[e] !== FIL) v += bc[(e + 1) * st + j + 1];
      }
      bc[i * st + j] = v;
    }
  }
  // Fill probabilities via placement enumeration: each valid placement of
  // block j contributes left*right to every cell it covers. For a fixed cell
  // the contributions still arrive in (j, s) ascending order, so the sums
  // are bit-identical to the per-cell version, with far fewer iterations.
  const prob = new Float64Array(n);
  for (let j = 0; j < k; j++) {
    const b = clue[j];
    for (let s = 0; s + b <= n; s++) {
      if (!noEmpty(s, s + b)) continue;
      let left;
      if (j === 0) left = fc[s * st];
      else if (s >= 1 && vals[s - 1] !== FIL) left = fc[(s - 1) * st + j];
      else continue;
      if (left === 0) continue;
      const e = s + b;
      let right;
      if (j === k - 1) right = bc[e * st + k];
      else if (e < n && vals[e] !== FIL) right = bc[(e + 1) * st + j + 1];
      else continue;
      if (right === 0) continue;
      const w = left * right;
      for (let c = s; c < e; c++) prob[c] += w;
    }
  }
  for (let c = 0; c < n; c++) prob[c] /= total;
  return prob;
}

// ------------------------------------------- belief propagation (BP) -----
// Loopy BP over the grid: each row/column line is a factor, each cell a
// variable. Messages are per-cell fill probabilities, computed by the
// weighted line DP (lineMarginalsW) with the other direction's messages as
// priors. The crucial detail is the CAVITY correction: the message a line
// factor sends to a cell must exclude that cell's own incoming message,
// otherwise the belief double-counts and grows overconfident (the naive
// version fixes wrong cells and dead-ends the search). Messages are kept in
// log-odds; the extrinsic message is logit(marginal) - logit(own prior).
// Beliefs then guide decimation: fix the most confident cells in batches,
// validate each batch with a bounded probe (a contradiction proves the
// batch wrong and it is shrunk and retried), re-run BP, repeat. All budgets
// are counted in operations (line solves / BP line evaluations), never wall
// clock, so two runs are byte-identical.
let _logW = new Float64Array(0);
let _bpPrior = new Float64Array(0);
let _bpNewRowL = new Float64Array(0), _bpNewColL = new Float64Array(0);
let _wF = new Float64Array(0), _wE = new Float64Array(0);

function logit(p) {
  if (p <= 1e-9) p = 1e-9;
  if (p >= 1 - 1e-9) p = 1 - 1e-9;
  return Math.log(p / (1 - p));
}
function sigmoid(l) {
  if (l > 30) return 1 - 1e-9;
  if (l < -30) return 1e-9;
  return 1 / (1 + Math.exp(-l));
}

// Weighted line marginals: prior[i] = fill probability from the other
// direction (a BP message). Returns Float64Array fill probs or null.
function lineMarginalsW(vals, n, clue, prior) {
  const k = clue.length, st = k + 1;
  const need = (n + 1) * st;
  if (_fc.length < need) { _fc = new Float64Array(need); _bc = new Float64Array(need); }
  if (_logW.length < n + 1) _logW = new Float64Array(n + 1);
  if (_mpE.length < n + 1) _mpE = new Int32Array(n + 1);
  if (_wF.length < n) { _wF = new Float64Array(n); _wE = new Float64Array(n); }
  const fc = _fc, bc = _bc, pE = _mpE, logW = _logW;
  const wF = _wF, wE = _wE;
  for (let i = 0; i < n; i++) {
    if (vals[i] === FIL) { wF[i] = 1; wE[i] = 0; }
    else if (vals[i] === EMP) { wF[i] = 0; wE[i] = 1; }
    else { let q = prior[i]; if (q < 1e-6) q = 1e-6; if (q > 1 - 1e-6) q = 1 - 1e-6; wF[i] = q; wE[i] = 1 - q; }
    pE[i + 1] = pE[i] + (vals[i] === EMP ? 1 : 0);
  }
  pE[0] = 0;
  logW[0] = 0;
  for (let i = 0; i < n; i++) logW[i + 1] = logW[i] + Math.log(wF[i] < 1e-9 ? 1e-9 : wF[i]);
  const noEmpty = (a, b) => pE[b] - pE[a] === 0;
  for (let j = 0; j <= k; j++) fc[j] = 0;
  fc[0] = 1;
  for (let i = 1; i <= n; i++) {
    fc[i * st] = vals[i - 1] !== FIL ? fc[(i - 1) * st] * wE[i - 1] : 0;
    for (let j = 1; j <= k; j++) {
      let v = vals[i - 1] !== FIL ? fc[(i - 1) * st + j] * wE[i - 1] : 0;
      const b = clue[j - 1], s = i - b;
      if (s >= 0 && noEmpty(s, s + b)) {
        const bw = Math.exp(logW[s + b] - logW[s]);
        if (j === 1) v += fc[s * st] * bw;
        else if (s >= 1 && vals[s - 1] !== FIL) v += fc[(s - 1) * st + j - 1] * wE[s - 1] * bw;
      }
      fc[i * st + j] = v;
    }
  }
  const total = fc[n * st + k];
  if (!(total > 0)) return null;
  for (let j = 0; j <= k; j++) bc[n * st + j] = j === k ? 1 : 0;
  for (let i = n - 1; i >= 0; i--) {
    bc[i * st + k] = vals[i] !== FIL ? bc[(i + 1) * st + k] * wE[i] : 0;
    for (let j = k - 1; j >= 0; j--) {
      let v = vals[i] !== FIL ? bc[(i + 1) * st + j] * wE[i] : 0;
      const b = clue[j], e = i + b;
      if (e <= n && noEmpty(i, e)) {
        const bw = Math.exp(logW[e] - logW[i]);
        if (j === k - 1) v += bc[e * st + k] * bw;
        else if (e < n && vals[e] !== FIL) v += bc[(e + 1) * st + j + 1] * wE[e] * bw;
      }
      bc[i * st + j] = v;
    }
  }
  const prob = new Float64Array(n);
  for (let j = 0; j < k; j++) {
    const b = clue[j];
    for (let s = 0; s + b <= n; s++) {
      if (!noEmpty(s, s + b)) continue;
      let left;
      if (j === 0) left = fc[s * st];
      else if (s >= 1 && vals[s - 1] !== FIL) left = fc[(s - 1) * st + j] * wE[s - 1];
      else continue;
      if (left === 0) continue;
      const e = s + b;
      let right;
      if (j === k - 1) right = bc[e * st + k];
      else if (e < n && vals[e] !== FIL) right = bc[(e + 1) * st + j + 1] * wE[e];
      else continue;
      if (right === 0) continue;
      const w = left * Math.exp(logW[e] - logW[s]) * right;
      for (let c = s; c < e; c++) prob[c] += w;
    }
  }
  for (let c = 0; c < n; c++) prob[c] /= total;
  return prob;
}

// One BP run: iterate messages (warm-started from the previous round) and
// return per-cell beliefs plus the messages for the next warm start.
// bpCounter counts lineMarginalsW calls against bpCounter.limit; when the
// limit is hit the run stops early and returns the beliefs so far (null
// when no iteration completed).
function bpBeliefs(p, st, maxIters, warm, bpCounter) {
  const { W, H } = p;
  const N = W * H;
  const rowL = warm ? warm.rowL.slice() : new Float64Array(N);
  const colL = warm ? warm.colL.slice() : new Float64Array(N);
  if (_bpPrior.length < Math.max(W, H)) _bpPrior = new Float64Array(Math.max(W, H));
  if (_bpNewRowL.length < N) { _bpNewRowL = new Float64Array(N); _bpNewColL = new Float64Array(N); }
  const newRowL = _bpNewRowL, newColL = _bpNewColL;
  const prior = _bpPrior;
  let ran = 0;
  for (let it = 0; it < maxIters; it++) {
    if (bpCounter.calls >= bpCounter.limit) break;
    ran++;
    newRowL.fill(0); newColL.fill(0);
    for (let rr = 0; rr < H; rr++) {
      let unk = 0;
      const n = p.readLine(st.g, rr, true);
      for (let c = 0; c < n; c++) { prior[c] = sigmoid(colL[rr * W + c]); if (p.line[c] === UNK) unk++; }
      if (unk === 0) continue;
      bpCounter.calls++;
      const mp = lineMarginalsW(p.line, n, p.rows[rr], prior);
      if (!mp) continue;
      for (let c = 0; c < n; c++) {
        const cell = rr * W + c;
        if (st.g[cell] !== UNK) continue;
        newRowL[cell] = logit(mp[c]) - colL[cell];
      }
    }
    for (let cc = 0; cc < W; cc++) {
      let unk = 0;
      const n = p.readLine(st.g, cc, false);
      for (let rr = 0; rr < n; rr++) { prior[rr] = sigmoid(rowL[rr * W + cc]); if (p.line[rr] === UNK) unk++; }
      if (unk === 0) continue;
      bpCounter.calls++;
      const mp = lineMarginalsW(p.line, n, p.cols[cc], prior);
      if (!mp) continue;
      for (let rr = 0; rr < n; rr++) {
        const cell = rr * W + cc;
        if (st.g[cell] !== UNK) continue;
        newColL[cell] = logit(mp[rr]) - rowL[cell];
      }
    }
    let maxD = 0;
    for (let i = 0; i < N; i++) {
      if (st.g[i] !== UNK) { rowL[i] = 0; colL[i] = 0; continue; }
      const nr = 0.5 * rowL[i] + 0.5 * newRowL[i];
      const nc = 0.5 * colL[i] + 0.5 * newColL[i];
      const d = Math.max(Math.abs(nr - rowL[i]), Math.abs(nc - colL[i]));
      if (d > maxD) maxD = d;
      rowL[i] = nr; colL[i] = nc;
    }
    if (maxD < 0.02) break; // converged (value-based, deterministic)
  }
  if (ran === 0) return null;
  const bel = new Float64Array(N);
  for (let i = 0; i < N; i++) bel[i] = st.g[i] === FIL ? 1 : st.g[i] === EMP ? 0 : sigmoid(rowL[i] + colL[i]);
  return { bel, rowL, colL };
}

// BP decimation on a big puzzle. Returns 'solved' | 'stuck' (residual state
// left in st for the DFS finish). Fix batches of the most confident cells
// (belief >= 0.95), at most 8% of the unknowns per round; each batch is
// validated by a bounded probe (budget VAL_WORK line solves) — a probe
// contradiction proves the batch wrong, so it is restored and halved.
// A batch that passes validation is kept even if it is wrong in detail:
// the probe only rules out contradictions it can find, and the final DFS
// is the backstop for the residual.
const BP_MAX_ITERS = 8;
const BP_THRESH = 0.95;
const BP_FRAC = 0.08;
const BP_VAL_WORK = 1000;
const BP_MAX_ROUNDS = 40;
function bpDecimate(p, st, counter, bpCounter) {
  const { W, H } = p;
  const N = W * H;
  let r = propagate(p, st, counter, allLines(p), counter.limit);
  if (r === 'solved') return 'solved';
  if (r !== 'ok') return 'stuck';
  let warm = null;
  for (let round = 0; round < BP_MAX_ROUNDS; round++) {
    if (counter.work >= counter.limit || bpCounter.calls >= bpCounter.limit) return 'stuck';
    const unk0 = countUnknown(st);
    if (unk0 === 0) return 'solved';
    const bc = bpBeliefs(p, st, BP_MAX_ITERS, warm, bpCounter);
    if (!bc) return 'stuck';
    warm = bc;
    const bel = bc.bel;
    const cands = [];
    for (let i = 0; i < N; i++) {
      if (st.g[i] !== UNK) continue;
      const b = bel[i];
      if (b >= BP_THRESH || b <= 1 - BP_THRESH) cands.push([Math.abs(b - 0.5), i, b >= 0.5 ? FIL : EMP]);
    }
    if (!cands.length) return 'stuck';
    cands.sort((a, b) => b[0] - a[0]);
    let k = Math.max(1, Math.min(cands.length, Math.floor(unk0 * BP_FRAC)));
    let accepted = false, tried = 0;
    while (k >= 1 && !accepted && tried < 6) {
      tried++;
      const snap = cloneState(st);
      const q = [], inQ = new Uint8Array(H + W);
      let ok = true;
      for (let t = 0; t < k; t++) {
        const [, cell, v] = cands[t];
        if (!setCell(p, st, (cell / W) | 0, cell % W, v, q, inQ)) { ok = false; break; }
      }
      if (ok) {
        const s2 = propagate(p, st, counter, q, counter.limit);
        if (s2 === 'solved') return 'solved';
        if (s2 === 'ok') {
          const vr = probe(p, st, counter, BP_VAL_WORK);
          if (vr === 'solved') return 'solved';
          if (vr === 'stuck') accepted = true;
        }
      }
      if (!accepted) { adopt(st, snap); k = Math.floor(k / 2); }
    }
    if (!accepted) return 'stuck';
  }
  return countUnknown(st) === 0 ? 'solved' : 'stuck';
}

// ---------------------------------------------------------------- solver
// State: { g: Int8Array (W*H cell states), ru: Int16Array (unknowns per row),
//          cu: Int16Array (unknowns per column) }.
function newState(W, H) {
  return { g: new Int8Array(W * H), ru: new Int16Array(H).fill(W), cu: new Int16Array(W).fill(H), log: [] };
}
function cloneState(st) {
  return { g: st.g.slice(), ru: st.ru.slice(), cu: st.cu.slice(), log: [] };
}

class Puzzle {
  constructor(W, H, rows, cols) {
    this.W = W; this.H = H; this.rows = rows; this.cols = cols;
    this.line = new Int8Array(Math.max(W, H));
  }
  readLine(g, idx, isRow) {
    const { W, H } = this;
    if (isRow) { const o = idx * W; for (let i = 0; i < W; i++) this.line[i] = g[o + i]; return W; }
    for (let i = 0; i < H; i++) this.line[i] = g[i * W + idx];
    return H;
  }
}

// Set one cell; returns false on conflict. Enqueues its row and column.
function setCell(p, st, r, c, v, queue, inQ) {
  const o = r * p.W + c, cur = st.g[o];
  if (cur === v) return true;
  if (cur !== UNK) return false;
  st.g[o] = v;
  st.log.push(o);
  st.ru[r]--; st.cu[c]--;
  if (!inQ[r]) { inQ[r] = 1; queue.push(r); }
  const ci = p.H + c;
  if (!inQ[ci]) { inQ[ci] = 1; queue.push(ci); }
  return true;
}

// Solve one line (by id: row r -> r, col c -> H+c), applying forced cells.
// Returns false on contradiction. counter.work counts line solves.
function solveLineId(p, st, id, queue, inQ, counter) {
  const { W, H } = p;
  const isRow = id < H, idx = isRow ? id : id - H;
  const n = p.readLine(st.g, idx, isRow);
  counter.work++;
  const clue = isRow ? p.rows[idx] : p.cols[idx];
  if (!analyzeLine(p.line, n, clue)) return false;
  for (let i = 0; i < n; i++) {
    if (p.line[i] !== UNK) continue;
    const f = _canF[i], e = _canE[i];
    if (f && !e) {
      if (!setCell(p, st, isRow ? idx : i, isRow ? i : idx, FIL, queue, inQ)) return false;
    } else if (e && !f) {
      if (!setCell(p, st, isRow ? idx : i, isRow ? i : idx, EMP, queue, inQ)) return false;
    }
  }
  return true;
}

// Propagate from the given seed lines to a fixed point, spending at most
// `limit` line solves (counter.work). Returns 'ok' | 'contradiction' |
// 'solved' | 'over' (limit spent).
function propagate(p, st, counter, seed, limit) {
  const { W, H } = p;
  st.log.length = 0;
  const queue = [], inQ = new Uint8Array(H + W);
  for (const id of seed) {
    const isRow = id < H, idx = isRow ? id : id - H;
    const unk = isRow ? st.ru[idx] : st.cu[idx];
    if (unk > 0 && !inQ[id]) { inQ[id] = 1; queue.push(id); }
  }
  while (queue.length) {
    const id = queue.pop();
    inQ[id] = 0;
    if (!solveLineId(p, st, id, queue, inQ, counter)) return 'contradiction';
    if (counter.work > limit) return 'over';
  }
  for (let i = 0; i < W * H; i++) if (st.g[i] === UNK) return 'ok';
  return 'solved';
}

function allLines(p) {
  const out = [];
  for (let r = 0; r < p.H; r++) out.push(r);
  for (let c = 0; c < p.W; c++) out.push(p.H + c);
  return out;
}

function countUnknown(st) {
  let n = 0;
  for (let i = 0; i < st.g.length; i++) if (st.g[i] === UNK) n++;
  return n;
}

// Fully probing, bounded: spends at most `budget` extra line solves in this
// call, then returns 'stuck' with whatever forced cells it found (sound, as
// every cell it sets is forced). Try every unknown cell both ways; a value
// that contradicts is ruled out (the other is kept), and cells both trials
// agree on are kept. Repeats passes until nothing moves or the budget ends.
// Returns 'solved' | 'stuck' | 'contradiction' | 'over' (puzzle budget spent).
function probe(p, st, counter, budget) {
  const { W, H } = p;
  const callLimit = Math.min(counter.limit, counter.work + budget);
  let r = propagate(p, st, counter, allLines(p), callLimit);
  if (r === 'over') return counter.work > counter.limit ? 'over' : 'stuck';
  if (r !== 'ok') return r;
  for (let moved = true; moved;) {
    moved = false;
    for (let cell = 0; cell < W * H; cell++) {
      if (st.g[cell] !== UNK) continue;
      if (counter.work > callLimit) return 'stuck';
      const cr = (cell / W) | 0, cc = cell % W;
      // Trial A: filled.
      const a = cloneState(st);
      const qa = [], inQa = new Uint8Array(H + W);
      setCell(p, a, cr, cc, FIL, qa, inQa);
      const sa = propagate(p, a, counter, qa, callLimit);
      if (sa === 'solved') { adopt(st, a); return 'solved'; }
      // Trial B: empty.
      const b = cloneState(st);
      const qb = [], inQb = new Uint8Array(H + W);
      setCell(p, b, cr, cc, EMP, qb, inQb);
      const sb = propagate(p, b, counter, qb, callLimit);
      if (sb === 'solved') { adopt(st, b); return 'solved'; }
      if (counter.work > counter.limit) return 'over';
      if (sa === 'over' || sb === 'over') return 'stuck';
      if (sa === 'contradiction' && sb === 'contradiction') return 'contradiction';
      if (sa === 'contradiction') { adopt(st, b); moved = true; continue; }
      if (sb === 'contradiction') { adopt(st, a); moved = true; continue; }
      // Both stuck: keep the cells both trials agree on. Only cells a trial
      // actually set can agree, so scan a.log, not the whole grid.
      const agreed = [];
      for (const i of a.log) {
        if (st.g[i] === UNK && a.g[i] !== UNK && a.g[i] === b.g[i]) agreed.push(i);
      }
      if (agreed.length) {
        const q = [], inQ = new Uint8Array(H + W);
        let ok = true;
        for (const i of agreed) {
          if (!setCell(p, st, (i / W) | 0, i % W, a.g[i], q, inQ)) { ok = false; break; }
        }
        if (!ok) return 'contradiction';
        const s2 = propagate(p, st, counter, q, callLimit);
        if (s2 === 'over') return 'stuck';
        if (s2 !== 'ok') return s2;
        moved = true;
      }
    }
  }
  return 'stuck';
}

function adopt(st, other) {
  st.g.set(other.g); st.ru.set(other.ru); st.cu.set(other.cu);
}

// Branch choice: among the most constrained lines (fewest unknown cells),
// pick the unknown cell whose combined row/column fill probability is most
// extreme, and try the likelier value first. Returns {cell, first} or null.
function branchChoice(p, st) {
  const { W, H } = p;
  // Candidate lines: up to 4 rows and 4 columns with fewest unknowns.
  const rows = [], cols = [];
  for (let r = 0; r < H; r++) if (st.ru[r] > 0) rows.push(r);
  for (let c = 0; c < W; c++) if (st.cu[c] > 0) cols.push(c);
  rows.sort((a, b) => st.ru[a] - st.ru[b]);
  cols.sort((a, b) => st.cu[a] - st.cu[b]);
  const candR = rows.slice(0, 4), candC = cols.slice(0, 4);
  // Per-cell row/column fill probabilities for the candidate lines.
  const rowP = new Map(), colP = new Map();
  for (const r of candR) {
    const n = p.readLine(st.g, r, true);
    const mp = lineMarginals(p.line, n, p.rows[r]);
    if (mp) rowP.set(r, mp);
  }
  for (const c of candC) {
    const n = p.readLine(st.g, c, false);
    const mp = lineMarginals(p.line, n, p.cols[c]);
    if (mp) colP.set(c, mp);
  }
  let bestCell = -1, bestConf = -1, bestP = 0.5;
  const consider = (cell, pr, pc) => {
    if (pr == null && pc == null) return;
    let pp;
    if (pr == null) pp = pc;
    else if (pc == null) pp = pr;
    else pp = (pr * pc) / (pr * pc + (1 - pr) * (1 - pc));
    const conf = Math.abs(pp - 0.5);
    if (conf > bestConf) { bestConf = conf; bestCell = cell; bestP = pp; }
  };
  for (const r of candR) {
    const mp = rowP.get(r);
    for (let c = 0; c < W; c++) {
      if (st.g[r * W + c] !== UNK) continue;
      const cp = colP.get(c);
      consider(r * W + c, mp ? mp[c] : null, cp ? cp[r] : null);
    }
  }
  for (const c of candC) {
    const mp = colP.get(c);
    for (let r = 0; r < H; r++) {
      if (st.g[r * W + c] !== UNK) continue;
      const rp = rowP.get(r);
      if (rp) continue; // already considered via its row
      consider(r * W + c, null, mp ? mp[r] : null);
    }
  }
  if (bestCell < 0) return null;
  return { cell: bestCell, first: bestP >= 0.5 ? FIL : EMP };
}

// Depth-first search. Returns a solved state or null. Probing is bounded per
// call (generous at the root, tight deeper) so the search can branch instead
// of spending all its work inside one probe.
function dfs(p, st, counter, depth) {
  const probeBudget = depth === 0 ? 250000 : 40000;
  const r = probe(p, st, counter, probeBudget);
  if (r === 'solved') return st;
  if (r !== 'stuck') return null;
  const bc = branchChoice(p, st);
  if (!bc) return null;
  const { W } = p;
  const cr = (bc.cell / W) | 0, cc = bc.cell % W;
  const second = bc.first === FIL ? EMP : FIL;
  for (const v of [bc.first, second]) {
    const s2 = cloneState(st);
    const q = [], inQ = new Uint8Array(p.H + p.W);
    setCell(p, s2, cr, cc, v, q, inQ);
    const res = dfs(p, s2, counter, depth + 1);
    if (res) return res;
    if (counter.work > counter.limit) return null;
  }
  return null;
}

// Work budget (line solves) per puzzle, scaled to size. The big puzzles
// now run the BP-decimation path (practice: 17k-61k line solves each), so
// the big tier gets 100k; the medium tiers get 150k (practice i005 needs
// 104k; the scored set's medium puzzles are fresh draws). Small puzzles
// stay at 200k (they spend ~3k in practice; the cap only binds on a
// pathological scored draw).
function workBudget(cells) {
  if (cells <= 700) return 200000;
  if (cells <= 1200) return 150000;
  if (cells <= 2500) return 150000;
  return 100000;
}

// BP budget: lineMarginalsW calls. One call costs roughly 2-3 line solves.
// Practice spends ~8k-17k calls per big puzzle (~48k for the four); the
// caps below leave headroom while bounding the BP wall time.
const BP_PER_PUZZLE_LIMIT = 25000;
const BP_GLOBAL_LIMIT = 80000;

// One wall budget for the whole set, counted in work (never clock): the run
// must finish well inside 60s even on a much slower machine, so the total
// work over all ten puzzles is capped. Round 1 (800k work, 16.9s local) was
// REJECTED on the server with a dev-phase timeout: the server sandbox CPU is
// at least ~3.5x slower than this VM. Practice spends ~296k line solves +
// ~48k BP calls and runs in ~9s local; the 400k cap bounds the worst case
// (a harder scored draw burning every budget) to roughly 15s local.
const GLOBAL_WORK_LIMIT = 400000;

function solveOne(puz, workLeft, bpLeft) {
  const { W, H } = puz;
  const p = new Puzzle(W, H, puz.rows, puz.cols);
  const st = newState(W, H);
  const counter = { work: 0, limit: Math.min(workBudget(W * H), workLeft) };
  let solved = null;
  if (W * H > 2500) {
    // Big tier: BP decimation first, then the usual DFS on the residual.
    const bpCounter = { calls: 0, limit: Math.min(BP_PER_PUZZLE_LIMIT, bpLeft) };
    const dec = bpDecimate(p, st, counter, bpCounter);
    bpLeft -= bpCounter.calls;
    if (dec === 'solved') solved = st;
    else solved = dfs(p, st, counter, 0);
  } else {
    solved = dfs(p, st, counter, 0);
  }
  return { grid: (solved ?? st).g, solved: !!solved, work: counter.work, bpLeft };
}

function gridToText(g, W, H) {
  const out = [];
  for (let r = 0; r < H; r++) {
    let s = '';
    for (let c = 0; c < W; c++) s += g[r * W + c] === FIL ? '#' : '.';
    out.push(s);
  }
  return out.join('\n') + '\n';
}

function main() {
  const ids = readdirSync(IN).sort();
  const jobs = [];
  for (const id of ids) {
    const puz = parsePuzzle(readFileSync(join(IN, id, 'puzzle.txt'), 'utf8'));
    jobs.push({ id, puz });
  }
  jobs.sort((a, b) => (a.puz.W * a.puz.H) - (b.puz.W * b.puz.H));
  let workLeft = GLOBAL_WORK_LIMIT;
  let bpLeft = BP_GLOBAL_LIMIT;
  for (const { id, puz } of jobs) {
    const res = solveOne(puz, workLeft, bpLeft);
    workLeft -= res.work;
    bpLeft = res.bpLeft;
    mkdirSync(join(OUT, id), { recursive: true });
    writeFileSync(join(OUT, id, 'solution.txt'), gridToText(res.grid, puz.W, puz.H));
  }
}

main();
