// Nonogram solver for make.fun nonogram-solver-01-run-20261202.
//
// Approach (designed here, from first principles):
//  1. Exact line solving: for every row/column, a forward/backward dynamic
//     program over its block clues finds the cells every consistent
//     placement agrees on (and detects contradictions). Propagated to a
//     fixed point over dirty lines only, with all scratch tables reused.
//  2. Probing: every still-unknown cell is tried both ways (on a copy,
//     propagated from that cell's row/column only). A value that
//     contradicts is ruled out; cells both trials agree on are set.
//     Cells are tried most-constrained first, and the whole phase is
//     capped in line solves, so it can never overrun the wall.
//  3. Depth-first search: branch on a cell of the most-constrained line,
//     value order by that line's placement marginals (closest to a coin
//     flip first), with a failed-literal check on the branch cell and
//     deterministic restarts (fixed seeds, jittered value order).
//  4. Everything is budgeted in work units (line solves, nodes, trials),
//     never in wall-clock time, so two runs write identical bytes.
//
// A puzzle that resists all phases is still answered in the stated format
// (unknown cells written '.'), so the run always passes the gate; it just
// earns 0 on that instance.

import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

const UNKNOWN = 0;
const FILLED = 1;
const EMPTY = 2;

// Placement-count cap: ratios stay meaningful, counts never overflow.
const CAP = 1e12;

function mulberry32(seed) {
  let a = seed >>> 0;
  return () => {
    a |= 0;
    a = (a + 0x6d2b79f5) | 0;
    let t = Math.imul(a ^ (a >>> 15), 1 | a);
    t = (t + Math.imul(t ^ (t >>> 7), 61 | t)) ^ t;
    return ((t ^ (t >>> 14)) >>> 0) / 4294967296;
  };
}

function parsePuzzle(text) {
  const lines = text.trim().split('\n');
  const parts = lines[0].trim().split(/\s+/);
  const width = Number(parts[0]);
  const height = Number(parts[1]);
  const clue = (l) => (l.trim() === '0' ? [] : l.trim().split(/\s+/).map(Number));
  const rows = [];
  const cols = [];
  for (let y = 0; y < height; y++) rows.push(clue(lines[1 + y]));
  for (let x = 0; x < width; x++) cols.push(clue(lines[1 + height + x]));
  return { width, height, rows, cols };
}

function lineClue(cells) {
  const out = [];
  let run = 0;
  for (let i = 0; i < cells.length; i++) {
    if (cells[i] === FILLED) run++;
    else if (run > 0) {
      out.push(run);
      run = 0;
    }
  }
  if (run > 0) out.push(run);
  return out;
}

function sameClue(a, b) {
  if (a.length !== b.length) return false;
  for (let i = 0; i < a.length; i++) if (a[i] !== b[i]) return false;
  return true;
}

// Independent verification of a full grid against the clues.
function verify(puzzle, grid) {
  const W = puzzle.width;
  const H = puzzle.height;
  const line = new Int8Array(Math.max(W, H));
  for (let y = 0; y < H; y++) {
    for (let x = 0; x < W; x++) line[x] = grid[y * W + x];
    if (!sameClue(lineClue(line.subarray(0, W)), puzzle.rows[y])) return false;
  }
  for (let x = 0; x < W; x++) {
    for (let y = 0; y < H; y++) line[y] = grid[y * W + x];
    if (!sameClue(lineClue(line.subarray(0, H)), puzzle.cols[x])) return false;
  }
  return true;
}

class Solver {
  constructor(p) {
    this.W = p.width;
    this.H = p.height;
    this.rows = p.rows;
    this.cols = p.cols;
    const L = Math.max(this.W, this.H);
    let K = 0;
    for (const c of p.rows) if (c.length > K) K = c.length;
    for (const c of p.cols) if (c.length > K) K = c.length;
    this.maxL = L;
    this.maxK = K;
    // Boolean DP tables (fast path) and count tables (marginals on demand).
    this.fwdB = new Uint8Array((K + 1) * (L + 1));
    this.bwdB = new Uint8Array((K + 1) * (L + 2));
    this.fwd = new Float64Array((K + 1) * (L + 1));
    this.bwd = new Float64Array((K + 1) * (L + 2));
    this.lineBuf = new Int8Array(L);
    this.lineOut = new Int8Array(L);
    this.marg = new Float64Array(L);
    this.fillPossible = new Uint8Array(L);
    this.emptyBefore = new Int32Array(L + 1);
    this.filledBefore = new Int32Array(L + 1);
    this.work = 0; // line solves spent (the deterministic budget unit)
    this.nodes = 0;
    this.workLimit = Infinity; // absolute cap on this.work, honoured by search
  }

  // Exact line solve on `line` (first `len` cells) against `clue`.
  // Writes forced cells into `out` (first `len` cells). Returns false on
  // contradiction. With marginals=true also fills this.marg[c] with the
  // fraction of valid placements having cell c filled, and
  // this.totalPlacements with the (capped) placement count.
  solveLine(line, len, clue, out, marginals) {
    const L = len;
    const k = clue.length;
    const W1 = L + 1;
    const W2 = L + 2;
    const eb = this.emptyBefore;
    const fb = this.filledBefore;
    eb[0] = 0;
    fb[0] = 0;
    for (let i = 0; i < L; i++) {
      eb[i + 1] = eb[i] + (line[i] === EMPTY ? 1 : 0);
      fb[i + 1] = fb[i] + (line[i] === FILLED ? 1 : 0);
    }
    if (!marginals) {
      const fwd = this.fwdB;
      const bwd = this.bwdB;
      fwd.fill(0, 0, (k + 1) * W1);
      bwd.fill(0, 0, (k + 1) * W2);
      for (let i = 0; i <= L; i++) fwd[i] = fb[i] === 0 ? 1 : 0;
      for (let j = 1; j <= k; j++) {
        const bl = clue[j - 1];
        const base = j * W1;
        const prev = (j - 1) * W1;
        for (let i = 1; i <= L; i++) {
          let ok = fwd[base + i - 1] === 1 && line[i - 1] !== FILLED;
          if (!ok) {
            const s = i - bl;
            if (s >= 0 && eb[i] === eb[s]) {
              if (j === 1) ok = fwd[s] === 1;
              else ok = s >= 1 && line[s - 1] !== FILLED && fwd[prev + s - 1] === 1;
            }
          }
          fwd[base + i] = ok ? 1 : 0;
        }
      }
      if (fwd[k * W1 + L] !== 1) return false;
      for (let i = 0; i <= L; i++) bwd[k * W2 + i] = fb[L] === fb[i] ? 1 : 0;
      for (let j = k - 1; j >= 0; j--) {
        const bl = clue[j];
        const base = j * W2;
        const next = (j + 1) * W2;
        for (let i = L - 1; i >= 0; i--) {
          let ok = line[i] !== FILLED && bwd[base + i + 1] === 1;
          if (!ok) {
            const e = i + bl;
            if (e <= L && eb[e] === eb[i]) {
              if (j === k - 1) ok = bwd[k * W2 + e] === 1;
              else ok = e < L && line[e] !== FILLED && bwd[next + e + 1] === 1;
            }
          }
          bwd[base + i] = ok ? 1 : 0;
        }
      }
      const fp = this.fillPossible;
      fp.fill(0, 0, L);
      for (let j = 0; j < k; j++) {
        const bl = clue[j];
        for (let s = 0; s + bl <= L; s++) {
          if (eb[s + bl] !== eb[s]) continue;
          const left = j === 0 ? fwd[s] === 1 : s >= 1 && line[s - 1] !== FILLED && fwd[j * W1 + s - 1] === 1;
          if (!left) continue;
          const e = s + bl;
          const right = j === k - 1 ? bwd[k * W2 + e] === 1 : e < L && line[e] !== FILLED && bwd[(j + 1) * W2 + e + 1] === 1;
          if (!right) continue;
          for (let c = s; c < e; c++) fp[c] = 1;
        }
      }
      for (let c = 0; c < L; c++) {
        if (line[c] === FILLED) {
          out[c] = FILLED;
          continue;
        }
        let canE = false;
        for (let j = 0; j <= k; j++) {
          if (fwd[j * W1 + c] === 1 && bwd[j * W2 + c + 1] === 1) {
            canE = true;
            break;
          }
        }
        const canF = fp[c] === 1;
        if (!canE && !canF) return false;
        out[c] = !canE ? FILLED : !canF ? EMPTY : UNKNOWN;
      }
      return true;
    }
    // Count path: same recurrences with capped placement counts.
    const fwd = this.fwd;
    const bwd = this.bwd;
    fwd.fill(0, 0, (k + 1) * W1);
    bwd.fill(0, 0, (k + 1) * W2);
    for (let i = 0; i <= L; i++) fwd[i] = fb[i] === 0 ? 1 : 0;
    for (let j = 1; j <= k; j++) {
      const bl = clue[j - 1];
      const base = j * W1;
      const prev = (j - 1) * W1;
      for (let i = 1; i <= L; i++) {
        let v = 0;
        if (fwd[base + i - 1] > 0 && line[i - 1] !== FILLED) v = fwd[base + i - 1];
        const s = i - bl;
        if (s >= 0 && eb[i] === eb[s]) {
          let w = 0;
          if (j === 1) w = fwd[s];
          else if (s >= 1 && line[s - 1] !== FILLED) w = fwd[prev + s - 1];
          v += w;
          if (v > CAP) v = CAP;
        }
        fwd[base + i] = v;
      }
    }
    const total = fwd[k * W1 + L];
    if (total === 0) return false;
    this.totalPlacements = total;
    for (let i = 0; i <= L; i++) bwd[k * W2 + i] = fb[L] === fb[i] ? 1 : 0;
    for (let j = k - 1; j >= 0; j--) {
      const bl = clue[j];
      const base = j * W2;
      const next = (j + 1) * W2;
      for (let i = L - 1; i >= 0; i--) {
        let v = 0;
        if (line[i] !== FILLED && bwd[base + i + 1] > 0) v = bwd[base + i + 1];
        const e = i + bl;
        if (e <= L && eb[e] === eb[i]) {
          let w = 0;
          if (j === k - 1) w = bwd[k * W2 + e];
          else if (e < L && line[e] !== FILLED) w = bwd[next + e + 1];
          v += w;
          if (v > CAP) v = CAP;
        }
        bwd[base + i] = v;
      }
    }
    const marg = this.marg;
    for (let c = 0; c < L; c++) marg[c] = 0;
    for (let j = 0; j < k; j++) {
      const bl = clue[j];
      const fBase = j * W1;
      const bBase = (j + 1) * W2;
      for (let s = 0; s + bl <= L; s++) {
        if (eb[s + bl] !== eb[s]) continue;
        let left = 0;
        if (j === 0) left = fwd[s];
        else if (s >= 1 && line[s - 1] !== FILLED) left = fwd[fBase + s - 1];
        if (left === 0) continue;
        const e = s + bl;
        let right = 0;
        if (j === k - 1) right = bwd[k * W2 + e];
        else if (e < L && line[e] !== FILLED) right = bwd[bBase + e + 1];
        if (right === 0) continue;
        const ways = Math.min(CAP, left * right);
        for (let c = s; c < e; c++) {
          marg[c] += ways;
          if (marg[c] > CAP) marg[c] = CAP;
        }
      }
    }
    for (let c = 0; c < L; c++) {
      if (line[c] === FILLED) {
        out[c] = FILLED;
        marg[c] = 1;
        continue;
      }
      let canE = false;
      for (let j = 0; j <= k; j++) {
        if (fwd[j * W1 + c] > 0 && bwd[j * W2 + c + 1] > 0) {
          canE = true;
          break;
        }
      }
      const canF = marg[c] > 0;
      if (!canE && !canF) return false;
      out[c] = !canE ? FILLED : !canF ? EMPTY : UNKNOWN;
      marg[c] = canF ? Math.min(1, marg[c] / total) : 0;
    }
    return true;
  }

  // Fixed-point propagation on grid (in place). dr/dc are dirty flags,
  // cleared as lines are solved, set again when a cell changes.
  // Returns 'solved' | 'stuck' | 'contradiction'.
  propagate(grid, dr, dc) {
    const W = this.W;
    const H = this.H;
    const lb = this.lineBuf;
    const lo = this.lineOut;
    let more = true;
    while (more) {
      more = false;
      for (let y = 0; y < H; y++) {
        if (!dr[y]) continue;
        dr[y] = 0;
        let unk = 0;
        for (let x = 0; x < W; x++) {
          const v = grid[y * W + x];
          lb[x] = v;
          if (v === UNKNOWN) unk++;
        }
        if (unk === 0) continue;
        this.work++;
        if (!this.solveLine(lb, W, this.rows[y], lo, false)) return 'contradiction';
        for (let x = 0; x < W; x++) {
          if (lo[x] !== lb[x]) {
            grid[y * W + x] = lo[x];
            dc[x] = 1;
            more = true;
          }
        }
      }
      for (let x = 0; x < W; x++) {
        if (!dc[x]) continue;
        dc[x] = 0;
        let unk = 0;
        for (let y = 0; y < H; y++) {
          const v = grid[y * W + x];
          lb[y] = v;
          if (v === UNKNOWN) unk++;
        }
        if (unk === 0) continue;
        this.work++;
        if (!this.solveLine(lb, H, this.cols[x], lo, false)) return 'contradiction';
        for (let y = 0; y < H; y++) {
          if (lo[y] !== lb[y]) {
            grid[y * W + x] = lo[y];
            dr[y] = 1;
            more = true;
          }
        }
      }
    }
    for (let i = 0; i < grid.length; i++) if (grid[i] === UNKNOWN) return 'stuck';
    return 'solved';
  }

  propagateAll(grid) {
    const dr = new Uint8Array(this.H).fill(1);
    const dc = new Uint8Array(this.W).fill(1);
    return this.propagate(grid, dr, dc);
  }

  // Trial: set cell to v on a copy, propagate from that cell's row/col.
  trial(grid, cell, v) {
    const W = this.W;
    const g = grid.slice();
    g[cell] = v;
    const dr = new Uint8Array(this.H);
    const dc = new Uint8Array(this.W);
    dr[(cell / W) | 0] = 1;
    dc[cell % W] = 1;
    const st = this.propagate(g, dr, dc);
    return { status: st, grid: st === 'contradiction' ? null : g };
  }

  unknowns(grid) {
    let n = 0;
    for (let i = 0; i < grid.length; i++) if (grid[i] === UNKNOWN) n++;
    return n;
  }

  mostConstrained(grid) {
    const W = this.W;
    const H = this.H;
    let best = null;
    for (let y = 0; y < H; y++) {
      let n = 0;
      let first = -1;
      for (let x = 0; x < W; x++) {
        if (grid[y * W + x] === UNKNOWN) {
          n++;
          if (first < 0) first = y * W + x;
        }
      }
      if (n > 0 && (!best || n < best.n)) best = { isRow: true, i: y, n, first };
    }
    for (let x = 0; x < W; x++) {
      let n = 0;
      let first = -1;
      for (let y = 0; y < H; y++) {
        if (grid[y * W + x] === UNKNOWN) {
          n++;
          if (first < 0) first = y * W + x;
        }
      }
      if (n > 0 && (!best || n < best.n)) best = { isRow: false, i: x, n, first };
    }
    return best;
  }

  // Probing, most-constrained cells first, repeated while a pass moves
  // anything. `workCap` bounds the extra line solves this phase may spend
  // (deterministic abort). Returns 'solved' | 'stuck' | 'contradiction'.
  probe(grid, workCap) {
    const W = this.W;
    const H = this.H;
    const startWork = this.work;
    for (let pass = 0; pass < 10; pass++) {
      const ru = new Int32Array(H);
      const cu = new Int32Array(W);
      for (let y = 0; y < H; y++) {
        for (let x = 0; x < W; x++) {
          if (grid[y * W + x] === UNKNOWN) {
            ru[y]++;
            cu[x]++;
          }
        }
      }
      const cells = [];
      for (let i = 0; i < grid.length; i++) if (grid[i] === UNKNOWN) cells.push(i);
      if (cells.length === 0) return 'stuck';
      cells.sort((a, b) => ru[(a / W) | 0] + cu[a % W] - (ru[(b / W) | 0] + cu[b % W]));
      let changed = false;
      for (const cell of cells) {
        if (this.work - startWork >= workCap) return 'stuck';
        if (grid[cell] !== UNKNOWN) continue;
        const a = this.trial(grid, cell, FILLED);
        if (a.status === 'solved') {
          grid.set(a.grid);
          return 'solved';
        }
        const b = this.trial(grid, cell, EMPTY);
        if (b.status === 'solved') {
          grid.set(b.grid);
          return 'solved';
        }
        if (a.status === 'contradiction' && b.status === 'contradiction') return 'contradiction';
        if (a.status === 'contradiction') {
          grid.set(b.grid);
          changed = true;
        } else if (b.status === 'contradiction') {
          grid.set(a.grid);
          changed = true;
        } else {
          for (let i = 0; i < grid.length; i++) {
            if (grid[i] === UNKNOWN && a.grid[i] !== UNKNOWN && a.grid[i] === b.grid[i]) {
              grid[i] = a.grid[i];
              changed = true;
            }
          }
        }
        if (changed) {
          const st = this.propagateAll(grid);
          if (st !== 'stuck') return st;
        }
      }
      if (!changed) return 'stuck';
    }
    return 'stuck';
  }

  // Marginals of one line's cells (single count-path line solve).
  lineMarginals(grid, isRow, i) {
    const W = this.W;
    const H = this.H;
    const lb = this.lineBuf;
    const lo = this.lineOut;
    if (isRow) {
      for (let x = 0; x < W; x++) lb[x] = grid[i * W + x];
      if (!this.solveLine(lb, W, this.rows[i], lo, true)) return null;
      return this.marg.slice(0, W);
    }
    for (let y = 0; y < H; y++) lb[y] = grid[y * W + i];
    if (!this.solveLine(lb, H, this.cols[i], lo, true)) return null;
    return this.marg.slice(0, H);
  }

  // Depth-first search from `start` (already propagated). nodeBudget in
  // nodes; workLimit is an absolute cap on this.work. probeDepth: full
  // probing at depths <= this (use -1 for none). rnd: deterministic rng
  // for value-order jitter, or null. useFL: failed-literal check on the
  // branch cell. branchMode: 'marg' or 'first'.
  search(start, nodeBudget, probeDepth, rnd, useFL, branchMode) {
    const W = this.W;
    const H = this.H;
    this.nodes = 0;
    const visit = (g, d, dr, dc) => {
      if (this.nodes >= nodeBudget || this.work >= this.workLimit) return null;
      this.nodes++;
      let st = this.propagate(g, dr, dc);
      if (st === 'contradiction') return null;
      if (st === 'solved') return g;
      if (d <= probeDepth) {
        st = this.probe(g, 60000);
        if (st === 'contradiction') return null;
        if (st === 'solved') return g;
      }
      const mc = this.mostConstrained(g);
      if (!mc) return null;
      const lm = branchMode === 'marg' ? this.lineMarginals(g, mc.isRow, mc.i) : null;
      const cells = [];
      if (mc.isRow) {
        for (let x = 0; x < W; x++) if (g[mc.i * W + x] === UNKNOWN) cells.push({ cell: mc.i * W + x, pos: x });
      } else {
        for (let y = 0; y < H; y++) if (g[y * W + mc.i] === UNKNOWN) cells.push({ cell: y * W + mc.i, pos: y });
      }
      let cell = cells[0].cell;
      let bestScore = -1;
      for (let k = 0; k < cells.length; k++) {
        const m = lm ? lm[cells[k].pos] : 0.5;
        const s = 0.5 - Math.abs(m - 0.5);
        if (s > bestScore) {
          bestScore = s;
          cell = cells[k].cell;
        }
      }
      if (useFL) {
        const a = this.trial(g, cell, FILLED);
        if (a.status === 'solved') return a.grid;
        const b = this.trial(g, cell, EMPTY);
        if (b.status === 'solved') return b.grid;
        if (a.status === 'contradiction' && b.status === 'contradiction') return null;
        if (a.status === 'contradiction' || b.status === 'contradiction') {
          const forced = a.status === 'contradiction' ? b.grid : a.grid;
          const dr2 = new Uint8Array(H).fill(1);
          const dc2 = new Uint8Array(W).fill(1);
          return visit(forced, d, dr2, dc2);
        }
      }
      const m = lm ? (mc.isRow ? lm[cell % W] : lm[(cell / W) | 0]) : 0.5;
      let order = m >= 0.5 ? [FILLED, EMPTY] : [EMPTY, FILLED];
      if (rnd && rnd() < 0.15) order = [order[1], order[0]];
      for (let v = 0; v < order.length; v++) {
        const g2 = g.slice();
        g2[cell] = order[v];
        const dr2 = new Uint8Array(H);
        const dc2 = new Uint8Array(W);
        dr2[(cell / W) | 0] = 1;
        dc2[cell % W] = 1;
        const s = visit(g2, d + 1, dr2, dc2);
        if (s) return s;
        if (this.nodes >= nodeBudget || this.work >= this.workLimit) return null;
      }
      return null;
    };
    const dr = new Uint8Array(H).fill(1);
    const dc = new Uint8Array(W).fill(1);
    return visit(start, 0, dr, dc);
  }
}

// Solve one puzzle. Budgets are in work units (line solves / nodes) and
// scale with size, so the whole set fits the wall on any machine.
function solvePuzzle(puzzle) {
  const s = new Solver(puzzle);
  const W = puzzle.width;
  const H = puzzle.height;
  const side = Math.max(W, H);
  const grid = new Int8Array(W * H);
  let st = s.propagateAll(grid);
  if (st === 'solved') return { grid, solved: true };
  if (st === 'contradiction') return { grid, solved: false }; // cannot happen: a solution exists

  // Phase 2: probing. Medium puzzles are where it pays (it collapses
  // them); on the big ones it settles almost nothing for a fortune, so
  // it is skipped there.
  if (side <= 50) {
    const probeCap = side <= 30 ? 60000 : 460000;
    st = s.probe(grid, probeCap);
    if (st === 'solved') return { grid, solved: true };
    if (st === 'contradiction') return { grid, solved: false };
  }

  // Phase 3: DFS with deterministic restarts. Small/medium get real
  // budgets and marginal-guided branching; big ones a cheap lottery
  // ticket (they may still be easy on a fresh draw).
  const attempts = side <= 50 ? 3 : 1;
  for (let a = 0; a < attempts; a++) {
    const nodeBudget = side <= 30 ? 60000 : side <= 50 ? 30000 : 800;
    s.workLimit = s.work + (side <= 30 ? 400000 : side <= 50 ? 300000 : 60000);
    const rnd = a === 0 ? null : mulberry32(1000 + a * 7919 + W * 131 + H * 17);
    const sol = s.search(grid.slice(), nodeBudget, -1, rnd, side <= 50, side <= 50 ? 'marg' : 'first');
    if (sol) return { grid: sol, solved: true };
    if (s.work >= s.workLimit) break;
  }
  return { grid, solved: false };
}

function gridText(puzzle, grid) {
  const W = puzzle.width;
  const H = puzzle.height;
  const rows = [];
  for (let y = 0; y < H; y++) {
    let line = '';
    for (let x = 0; x < W; x++) line += grid[y * W + x] === FILLED ? '#' : '.';
    rows.push(line);
  }
  return rows.join('\n') + '\n';
}

const INPUT = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const OUTPUT = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';

for (const id of readdirSync(INPUT).sort()) {
  const puzzle = parsePuzzle(readFileSync(join(INPUT, id, 'puzzle.txt'), 'utf8'));
  const { grid, solved } = solvePuzzle(puzzle);
  // Write the grid we have: verified solutions earn points; anything else
  // is still a well-formed answer, so the run always passes the gate.
  const text = gridText(puzzle, grid);
  mkdirSync(join(OUTPUT, id), { recursive: true });
  writeFileSync(join(OUTPUT, id, 'solution.txt'), text);
}
