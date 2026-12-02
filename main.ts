// Nonogram solver for make.fun nonogram-solver-01-run-20261202.
//
// Method: exact DP line solving (per cell, whether it can be filled / can be
// empty in some completion of the line, given the known cells) propagated to
// a fixed point, fully probing (every unknown cell tried both ways; a value
// that contradicts is ruled out, cells both trials agree on are kept), and
// deterministic depth-first backtracking. Budgets are counted in line solves
// (work), never wall clock, so two runs write byte-identical outputs.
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

// Work budget (line solves) per puzzle, scaled to size. The big puzzles get
// a token chance only: they do not solve within millions of work units on the
// practice set (the kit's own reference fails them at 2M work), so a large
// budget there only burns wall time. The medium tiers stay at 200k because
// the scored set's medium puzzles are fresh draws and may cost more than
// practice's 104k.
function workBudget(cells) {
  if (cells <= 700) return 200000;
  if (cells <= 1200) return 200000;
  if (cells <= 2500) return 200000;
  return 10000;
}

// One wall budget for the whole set, counted in work (never clock): the run
// must finish well inside 60s even on a much slower machine, so the total
// work over all ten puzzles is capped. Round 1 (800k work, 16.9s local) was
// REJECTED on the server with a dev-phase timeout: the server sandbox CPU is
// at least ~3.5x slower than this VM. At 200k work the practice set runs in
// 2.8s local (~4.5s worst case if the scored set burns the whole budget:
// medium work runs ~50-70k/s, big-puzzle work ~31k/s), so ~36s even at 8x
// server slowdown.
const GLOBAL_WORK_LIMIT = 200000;

function solveOne(puz, workLeft) {
  const { W, H } = puz;
  const p = new Puzzle(W, H, puz.rows, puz.cols);
  const st = newState(W, H);
  const counter = { work: 0, limit: Math.min(workBudget(W * H), workLeft) };
  const solved = dfs(p, st, counter, 0);
  return { grid: (solved ?? st).g, solved: !!solved, work: counter.work };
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
  for (const { id, puz } of jobs) {
    const { grid, work } = solveOne(puz, workLeft);
    workLeft -= work;
    mkdirSync(join(OUT, id), { recursive: true });
    writeFileSync(join(OUT, id, 'solution.txt'), gridToText(grid, puz.W, puz.H));
  }
}

main();
