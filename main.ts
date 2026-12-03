// Nonogram solver: exact line DP + probing + DFS, work-budgeted (deterministic). See README.md.
import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';
const U = 0;
const F = 1;
const E = 2;
const CAP = 1e12;
function mb(seed) {
let a = seed >>> 0;
return () => {
a |= 0;
a = (a + 0x6d2b79f5) | 0;
let t = Math.imul(a ^ (a >>> 15), 1 | a);
t = (t + Math.imul(t ^ (t >>> 7), 61 | t)) ^ t;
return ((t ^ (t >>> 14)) >>> 0) / 4294967296;
};
}
function pp(text) {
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
function lc(cs) {
const out = [];
let run = 0;
for (let i = 0; i < cs.length; i++) {
if (cs[i] === F) run++;
else if (run > 0) {
out.push(run);
run = 0;
}
}
if (run > 0) out.push(run);
return out;
}
function sc(a, b) {
if (a.length !== b.length) return false;
for (let i = 0; i < a.length; i++) if (a[i] !== b[i]) return false;
return true;
}
function vf(puzzle, grid) {
const W = puzzle.width;
const H = puzzle.height;
const line = new Int8Array(Math.max(W, H));
for (let y = 0; y < H; y++) {
for (let x = 0; x < W; x++) line[x] = grid[y * W + x];
if (!sc(lc(line.subarray(0, W)), puzzle.rows[y])) return false;
}
for (let x = 0; x < W; x++) {
for (let y = 0; y < H; y++) line[y] = grid[y * W + x];
if (!sc(lc(line.subarray(0, H)), puzzle.cols[x])) return false;
}
return true;
}
class Sv {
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
this.fwdB = new Uint8Array((K + 1) * (L + 1));
this.bwdB = new Uint8Array((K + 1) * (L + 2));
this.fwd = new Float64Array((K + 1) * (L + 1));
this.bwd = new Float64Array((K + 1) * (L + 2));
this.lb = new Int8Array(L);
this.lo = new Int8Array(L);
this.M = new Float64Array(L);
this.fp = new Uint8Array(L);
this.eb = new Int32Array(L + 1);
this.fb = new Int32Array(L + 1);
this.wk = 0;
this.nodes = 0;
this.wl = Infinity;
}
sl(line, len, clue, out, mg) {
const L = len;
const k = clue.length;
const W1 = L + 1;
const W2 = L + 2;
const eb = this.eb;
const fb = this.fb;
eb[0] = 0;
fb[0] = 0;
for (let i = 0; i < L; i++) {
eb[i + 1] = eb[i] + (line[i] === E ? 1 : 0);
fb[i + 1] = fb[i] + (line[i] === F ? 1 : 0);
}
if (!mg) {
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
let ok = fwd[base + i - 1] === 1 && line[i - 1] !== F;
if (!ok) {
const s = i - bl;
if (s >= 0 && eb[i] === eb[s]) {
if (j === 1) ok = fwd[s] === 1;
else ok = s >= 1 && line[s - 1] !== F && fwd[prev + s - 1] === 1;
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
let ok = line[i] !== F && bwd[base + i + 1] === 1;
if (!ok) {
const e = i + bl;
if (e <= L && eb[e] === eb[i]) {
if (j === k - 1) ok = bwd[k * W2 + e] === 1;
else ok = e < L && line[e] !== F && bwd[next + e + 1] === 1;
}
}
bwd[base + i] = ok ? 1 : 0;
}
}
const fp = this.fp;
fp.fill(0, 0, L);
for (let j = 0; j < k; j++) {
const bl = clue[j];
for (let s = 0; s + bl <= L; s++) {
if (eb[s + bl] !== eb[s]) continue;
const left = j === 0 ? fwd[s] === 1 : s >= 1 && line[s - 1] !== F && fwd[j * W1 + s - 1] === 1;
if (!left) continue;
const e = s + bl;
const right = j === k - 1 ? bwd[k * W2 + e] === 1 : e < L && line[e] !== F && bwd[(j + 1) * W2 + e + 1] === 1;
if (!right) continue;
for (let c = s; c < e; c++) fp[c] = 1;
}
}
for (let c = 0; c < L; c++) {
if (line[c] === F) {
out[c] = F;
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
out[c] = !canE ? F : !canF ? E : U;
}
return true;
}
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
if (fwd[base + i - 1] > 0 && line[i - 1] !== F) v = fwd[base + i - 1];
const s = i - bl;
if (s >= 0 && eb[i] === eb[s]) {
let w = 0;
if (j === 1) w = fwd[s];
else if (s >= 1 && line[s - 1] !== F) w = fwd[prev + s - 1];
v += w;
if (v > CAP) v = CAP;
}
fwd[base + i] = v;
}
}
const total = fwd[k * W1 + L];
if (total === 0) return false;
this.tp = total;
for (let i = 0; i <= L; i++) bwd[k * W2 + i] = fb[L] === fb[i] ? 1 : 0;
for (let j = k - 1; j >= 0; j--) {
const bl = clue[j];
const base = j * W2;
const next = (j + 1) * W2;
for (let i = L - 1; i >= 0; i--) {
let v = 0;
if (line[i] !== F && bwd[base + i + 1] > 0) v = bwd[base + i + 1];
const e = i + bl;
if (e <= L && eb[e] === eb[i]) {
let w = 0;
if (j === k - 1) w = bwd[k * W2 + e];
else if (e < L && line[e] !== F) w = bwd[next + e + 1];
v += w;
if (v > CAP) v = CAP;
}
bwd[base + i] = v;
}
}
const M = this.M;
for (let c = 0; c < L; c++) M[c] = 0;
for (let j = 0; j < k; j++) {
const bl = clue[j];
const fBase = j * W1;
const bBase = (j + 1) * W2;
for (let s = 0; s + bl <= L; s++) {
if (eb[s + bl] !== eb[s]) continue;
let left = 0;
if (j === 0) left = fwd[s];
else if (s >= 1 && line[s - 1] !== F) left = fwd[fBase + s - 1];
if (left === 0) continue;
const e = s + bl;
let right = 0;
if (j === k - 1) right = bwd[k * W2 + e];
else if (e < L && line[e] !== F) right = bwd[bBase + e + 1];
if (right === 0) continue;
const ways = Math.min(CAP, left * right);
for (let c = s; c < e; c++) {
M[c] += ways;
if (M[c] > CAP) M[c] = CAP;
}
}
}
for (let c = 0; c < L; c++) {
if (line[c] === F) {
out[c] = F;
M[c] = 1;
continue;
}
let canE = false;
for (let j = 0; j <= k; j++) {
if (fwd[j * W1 + c] > 0 && bwd[j * W2 + c + 1] > 0) {
canE = true;
break;
}
}
const canF = M[c] > 0;
if (!canE && !canF) return false;
out[c] = !canE ? F : !canF ? E : U;
M[c] = canF ? Math.min(1, M[c] / total) : 0;
}
return true;
}
pg(grid, dr, dc) {
const W = this.W;
const H = this.H;
const lb = this.lb;
const lo = this.lo;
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
if (v === U) unk++;
}
if (unk === 0) continue;
this.wk++;
if (!this.sl(lb, W, this.rows[y], lo, false)) return 'contradiction';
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
if (v === U) unk++;
}
if (unk === 0) continue;
this.wk++;
if (!this.sl(lb, H, this.cols[x], lo, false)) return 'contradiction';
for (let y = 0; y < H; y++) {
if (lo[y] !== lb[y]) {
grid[y * W + x] = lo[y];
dr[y] = 1;
more = true;
}
}
}
}
for (let i = 0; i < grid.length; i++) if (grid[i] === U) return 'stuck';
return 'solved';
}
pa(grid) {
const dr = new Uint8Array(this.H).fill(1);
const dc = new Uint8Array(this.W).fill(1);
return this.pg(grid, dr, dc);
}
tr(grid, cell, v) {
const W = this.W;
const g = grid.slice();
g[cell] = v;
const dr = new Uint8Array(this.H);
const dc = new Uint8Array(this.W);
dr[(cell / W) | 0] = 1;
dc[cell % W] = 1;
const st = this.pg(g, dr, dc);
return { status: st, grid: st === 'contradiction' ? null : g };
}
un(grid) {
let n = 0;
for (let i = 0; i < grid.length; i++) if (grid[i] === U) n++;
return n;
}
mc(grid) {
const W = this.W;
const H = this.H;
let best = null;
for (let y = 0; y < H; y++) {
let n = 0;
let first = -1;
for (let x = 0; x < W; x++) {
if (grid[y * W + x] === U) {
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
if (grid[y * W + x] === U) {
n++;
if (first < 0) first = y * W + x;
}
}
if (n > 0 && (!best || n < best.n)) best = { isRow: false, i: x, n, first };
}
return best;
}
pb(grid, workCap) {
const W = this.W;
const H = this.H;
const sw = this.wk;
for (let pass = 0; pass < 10; pass++) {
const ru = new Int32Array(H);
const cu = new Int32Array(W);
for (let y = 0; y < H; y++) {
for (let x = 0; x < W; x++) {
if (grid[y * W + x] === U) {
ru[y]++;
cu[x]++;
}
}
}
const cs = [];
for (let i = 0; i < grid.length; i++) if (grid[i] === U) cs.push(i);
if (cs.length === 0) return 'stuck';
cs.sort((a, b) => ru[(a / W) | 0] + cu[a % W] - (ru[(b / W) | 0] + cu[b % W]));
let changed = false;
for (const cell of cs) {
if (this.wk - sw >= workCap) return 'stuck';
if (grid[cell] !== U) continue;
const a = this.tr(grid, cell, F);
if (a.status === 'solved') {
grid.set(a.grid);
return 'solved';
}
const b = this.tr(grid, cell, E);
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
if (grid[i] === U && a.grid[i] !== U && a.grid[i] === b.grid[i]) {
grid[i] = a.grid[i];
changed = true;
}
}
}
if (changed) {
const st = this.pa(grid);
if (st !== 'stuck') return st;
}
}
if (!changed) return 'stuck';
}
return 'stuck';
}
lm(grid, isRow, i) {
const W = this.W;
const H = this.H;
const lb = this.lb;
const lo = this.lo;
if (isRow) {
for (let x = 0; x < W; x++) lb[x] = grid[i * W + x];
if (!this.sl(lb, W, this.rows[i], lo, true)) return null;
return this.M.slice(0, W);
}
for (let y = 0; y < H; y++) lb[y] = grid[y * W + i];
if (!this.sl(lb, H, this.cols[i], lo, true)) return null;
return this.M.slice(0, H);
}
sh(start, nb, pd, rnd, useFL, bm) {
const W = this.W;
const H = this.H;
this.nodes = 0;
const visit = (g, d, dr, dc) => {
if (this.nodes >= nb || this.wk >= this.wl) return null;
this.nodes++;
let st = this.pg(g, dr, dc);
if (st === 'contradiction') return null;
if (st === 'solved') return g;
if (d <= pd) {
st = this.pb(g, 60000);
if (st === 'contradiction') return null;
if (st === 'solved') return g;
}
const mc = this.mc(g);
if (!mc) return null;
const lm = bm === 'M' ? this.lm(g, mc.isRow, mc.i) : null;
const cs = [];
if (mc.isRow) {
for (let x = 0; x < W; x++) if (g[mc.i * W + x] === U) cs.push({ cell: mc.i * W + x, pos: x });
} else {
for (let y = 0; y < H; y++) if (g[y * W + mc.i] === U) cs.push({ cell: y * W + mc.i, pos: y });
}
let cell = cs[0].cell;
let bestScore = -1;
for (let k = 0; k < cs.length; k++) {
const m = lm ? lm[cs[k].pos] : 0.5;
const s = 0.5 - Math.abs(m - 0.5);
if (s > bestScore) {
bestScore = s;
cell = cs[k].cell;
}
}
if (useFL) {
const a = this.tr(g, cell, F);
if (a.status === 'solved') return a.grid;
const b = this.tr(g, cell, E);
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
let order = m >= 0.5 ? [F, E] : [E, F];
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
if (this.nodes >= nb || this.wk >= this.wl) return null;
}
return null;
};
const dr = new Uint8Array(H).fill(1);
const dc = new Uint8Array(W).fill(1);
return visit(start, 0, dr, dc);
}
}

// --- Belief propagation (rescues 60-70 puzzles v1 DFS cannot crack) ---
// Weighted counting DP: out[c] = log-odds cell c is filled, under this line clue + incoming odds.
function bpLM(L, clue, odds, out, sc) {
const k = clue.length;
const W1 = L + 1, W2 = L + 2;
const fwd = sc.fwd, bwd = sc.bwd, lP = sc.lP;
const NEG = -1e18;
const la = (a, b) => {
if (a < NEG / 2) return b;
if (b < NEG / 2) return a;
if (a < b) { const t = a; a = b; b = t; }
const d = a - b;
if (d > 30) return a;
return a + Math.log1p(Math.exp(-d));
};
lP[0] = 0;
for (let i = 0; i < L; i++) lP[i + 1] = lP[i] + Math.log(odds[i]);
for (let i = 0; i <= L; i++) fwd[i] = 0;
for (let j = 1; j <= k; j++) {
const len = clue[j - 1];
const base = j * W1, prevB = (j - 1) * W1;
fwd[base] = NEG;
for (let i = 1; i <= L; i++) {
let v = fwd[base + i - 1];
const s = i - len;
if (s >= 0) {
let w;
if (j === 1) w = 0;
else if (s === 0) w = NEG;
else w = fwd[prevB + s - 1];
if (w > NEG / 2) { w += lP[i] - lP[s]; v = la(v, w); }
}
fwd[base + i] = v;
}
}
const total = fwd[k * W1 + L];
if (total < NEG / 2) return false;
for (let i = 0; i <= L; i++) bwd[k * W2 + i] = 0;
for (let j = 0; j < k; j++) bwd[j * W2 + L] = NEG;
for (let j = k - 1; j >= 0; j--) {
const len = clue[j];
const base = j * W2, next = (j + 1) * W2;
for (let i = L - 1; i >= 0; i--) {
let v = bwd[base + i + 1];
const e = i + len;
if (e <= L) {
let w;
if (j === k - 1) w = 0;
else if (e >= L) w = NEG;
else w = bwd[next + e + 1];
if (w > NEG / 2) { w += lP[e] - lP[i]; v = la(v, w); }
}
bwd[base + i] = v;
}
}
for (let c = 0; c < L; c++) {
let logF = NEG;
for (let j = 0; j < k; j++) {
const len = clue[j];
for (let s = Math.max(0, c - len + 1); s <= c && s + len <= L; s++) {
const e = s + len;
let left;
if (j === 0) left = 0;
else if (s === 0) continue;
else left = fwd[j * W1 + s - 1];
if (left < NEG / 2) continue;
let right;
if (j === k - 1) right = 0;
else if (e >= L) continue;
else right = bwd[(j + 1) * W2 + e + 1];
if (right < NEG / 2) continue;
logF = la(logF, left + (lP[e] - lP[s]) + right);
}
}
let logE = NEG;
for (let j = 0; j <= k; j++) {
const a = fwd[j * W1 + c];
const b = bwd[j * W2 + c + 1];
if (a < NEG / 2 || b < NEG / 2) continue;
logE = la(logE, a + b);
}
out[c] = logF - logE;
}
return true;
}
function bpRun(p, iters, damp, fixed, sc) {
const W = p.width, H = p.height, N = W * H;
const rMsg = new Float64Array(N);
const cMsg = new Float64Array(N);
const odds = sc.odds, out = sc.out, newR = sc.newR, newC = sc.newC;
for (let it = 0; it < iters; it++) {
for (let y = 0; y < H; y++) {
for (let x = 0; x < W; x++) {
const f = fixed ? fixed[y * W + x] : 0;
odds[x] = f === 1 ? Math.exp(8) : f === 2 ? Math.exp(-8) : Math.exp(Math.max(-8, Math.min(8, cMsg[y * W + x])));
}
bpLM(W, p.rows[y], odds, out, sc);
for (let x = 0; x < W; x++) newR[y * W + x] = out[x] - cMsg[y * W + x];
}
for (let x = 0; x < W; x++) {
for (let y = 0; y < H; y++) {
const f = fixed ? fixed[y * W + x] : 0;
odds[y] = f === 1 ? Math.exp(8) : f === 2 ? Math.exp(-8) : Math.exp(Math.max(-8, Math.min(8, rMsg[y * W + x])));
}
bpLM(H, p.cols[x], odds, out, sc);
for (let y = 0; y < H; y++) newC[y * W + x] = out[y] - rMsg[y * W + x];
}
for (let i = 0; i < N; i++) {
rMsg[i] = damp * rMsg[i] + (1 - damp) * newR[i];
cMsg[i] = damp * cMsg[i] + (1 - damp) * newC[i];
}
}
const belief = new Float64Array(N);
for (let i = 0; i < N; i++) belief[i] = rMsg[i] + cMsg[i];
return belief;
}
// BP decimation: fix the most confident cells (threshold 5), propagate, repeat.
// Returns {grid, solved} or null on contradiction.
function bpDec(s, p) {
const W = p.width, H = p.height, N = W * H;
const L = Math.max(W, H);
let K = 0;
for (const c of p.rows) if (c.length > K) K = c.length;
for (const c of p.cols) if (c.length > K) K = c.length;
const sc = {
fwd: new Float64Array((K + 1) * (L + 1)),
bwd: new Float64Array((K + 1) * (L + 2)),
lP: new Float64Array(L + 1),
odds: new Float64Array(L),
out: new Float64Array(L),
newR: new Float64Array(N),
newC: new Float64Array(N),
};
const fixed = new Int8Array(N);
const cands = [];
let lastBelief = null;
for (let round = 0; round < 40; round++) {
const belief = bpRun(p, 15, 0.5, fixed, sc);
lastBelief = belief;
cands.length = 0;
for (let i = 0; i < N; i++) if (fixed[i] === 0) cands.push(i);
if (cands.length === 0) return { grid: fixed.slice(), solved: true, belief: null };
cands.sort((a, b) => Math.abs(belief[b]) - Math.abs(belief[a]));
let take = Math.min(100, cands.length);
while (take > 0 && Math.abs(belief[cands[take - 1]]) <= 5) take--;
if (take === 0) break;
for (let t = 0; t < take; t++) fixed[cands[t]] = belief[cands[t]] > 0 ? 1 : 2;
const grid = fixed.slice();
const st = s.pa(grid);
if (st === 'contradiction') return null;
for (let i = 0; i < N; i++) if (grid[i] !== 0) fixed[i] = grid[i];
if (st === 'solved') { if (vf(p, grid)) return { grid, solved: true, belief: null }; return null; }
}
return { grid: fixed.slice(), solved: false, belief: lastBelief };
}
// Belief-ordered DFS on the decimated remainder (v1 sh thrashes here).
function bpDfs(s, p, start, belief, nb) {
let nodes = 0;
const visit = (g) => {
if (nodes >= nb) return null;
nodes++;
const grid = g.slice();
const st = s.pa(grid);
if (st === 'contradiction') return null;
if (st === 'solved') return vf(p, grid) ? grid : null;
let best = -1, bestAbs = -1;
for (let i = 0; i < grid.length; i++) {
if (grid[i] === 0) {
const a = belief ? Math.abs(belief[i]) : 0;
if (a > bestAbs) { bestAbs = a; best = i; }
}
}
if (best < 0) return null;
const order = belief && belief[best] > 0 ? [1, 2] : [2, 1];
for (let v = 0; v < order.length; v++) {
const g2 = grid.slice();
g2[best] = order[v];
const res = visit(g2);
if (res) return res;
if (nodes >= nb) return null;
}
return null;
};
return visit(start);
}
function sp(puzzle) {
const s = new Sv(puzzle);
const W = puzzle.width;
const H = puzzle.height;
const side = Math.max(W, H);
const grid = new Int8Array(W * H);
let st = s.pa(grid);
if (st === 'solved') return { grid, solved: true };
if (st === 'contradiction') return { grid, solved: false };
if (side > 30) {
const dec = bpDec(s, puzzle);
if (dec) {
if (dec.solved) return { grid: dec.grid, solved: true };
const sol2 = bpDfs(s, puzzle, dec.grid.slice(), dec.belief, 2000);
if (sol2) return { grid: sol2, solved: true };
}
}
if (side <= 50) {
const probeCap = side <= 30 ? 60000 : 460000;
st = s.pb(grid, probeCap);
if (st === 'solved') return { grid, solved: true };
if (st === 'contradiction') return { grid, solved: false };
}
const attempts = side <= 50 ? 3 : 1;
for (let a = 0; a < attempts; a++) {
const nb = side <= 30 ? 60000 : side <= 50 ? 30000 : 800;
s.wl = s.wk + (side <= 30 ? 400000 : side <= 50 ? 300000 : 60000);
const rnd = a === 0 ? null : mb(1000 + a * 7919 + W * 131 + H * 17);
const sol = s.sh(grid.slice(), nb, -1, rnd, side <= 50, side <= 50 ? 'M' : 'first');
if (sol) return { grid: sol, solved: true };
if (s.wk >= s.wl) break;
}
return { grid, solved: false };
}
function gt(puzzle, grid) {
const W = puzzle.width;
const H = puzzle.height;
const rows = [];
for (let y = 0; y < H; y++) {
let line = '';
for (let x = 0; x < W; x++) line += grid[y * W + x] === F ? '#' : '.';
rows.push(line);
}
return rows.join('\n') + '\n';
}
const INPUT = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const OUTPUT = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';
for (const id of readdirSync(INPUT).sort()) {
const puzzle = pp(readFileSync(join(INPUT, id, 'puzzle.txt'), 'utf8'));
const { grid, solved } = sp(puzzle);
const text = gt(puzzle, grid);
mkdirSync(join(OUTPUT, id), { recursive: true });
writeFileSync(join(OUTPUT, id, 'solution.txt'), text);
}
