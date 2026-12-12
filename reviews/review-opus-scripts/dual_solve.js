// Referee check 2: independent numerical solve of V = sup Phi via the reduced dual (20),
//   D(a,b) = -1 - int a - int b + int_{-1}^{2} log(1 + T(e^{a+b}))(s) ds,
// with my own basis/quadrature/Newton code (not the author's), then primal residuals.
'use strict';
function gaussLegendre(q) { // nodes/weights on [0,1]
  const x = [], w = [];
  for (let i = 1; i <= q; i++) {
    let z = Math.cos(Math.PI * (i - 0.25) / (q + 0.5)), pp = 0;
    for (let it = 0; it < 100; it++) {
      let p1 = 1, p2 = 0;
      for (let j = 1; j <= q; j++) { const p3 = p2; p2 = p1; p1 = ((2 * j - 1) * z * p2 - (j - 1) * p3) / j; }
      pp = q * (z * p1 - p2) / (z * z - 1);
      const dz = p1 / pp; z -= dz; if (Math.abs(dz) < 1e-16) break;
    }
    x.push((1 - z) / 2); w.push(1 / ((1 - z * z) * pp * pp));
  }
  return { x, w };
}
function legendre(kmax, t) { // P_0..P_kmax at t in [-1,1]
  const P = [1, t]; for (let k = 1; k < kmax; k++) P.push(((2 * k + 1) * t * P[k] - k * P[k - 1]) / (k + 1)); return P.slice(0, kmax + 1);
}
function makeModel(d, q) {
  const aDeg = []; for (let k = 2; k <= d; k += 2) aDeg.push(k);
  const nb = d + 1, na = aDeg.length, dim = na + nb;
  const basis = (x, y) => { // basis values of a(x)+b(y)
    const v = new Float64Array(dim);
    const Pa = legendre(Math.max(d, 1), 2 * x - 1); for (let k = 0; k < na; k++) v[k] = Pa[aDeg[k]];
    const z = Math.min(2 * y, 2 - 2 * y); const Pb = legendre(Math.max(d, 1), 2 * z - 1); for (let k = 0; k < nb; k++) v[na + k] = Pb[k];
    return v;
  };
  const gl = gaussLegendre(q);
  // outer nodes: s in three panels; inner segments chosen so b's kink (y=1/2) is a segment end
  const outer = [];
  for (const r of [-1, 0, 1]) for (let o = 0; o < q; o++) {
    const t = gl.x[o], s = r + t, W = gl.w[o];
    let segs;
    if (r === -1) segs = [[-s, 1]]; else if (r === 0) segs = [[0, 1 - s], [1 - s, 1]]; else segs = [[0, 2 - s]];
    const X = [], wts = [];
    for (const [lo, hi] of segs) for (let i = 0; i < q; i++) { const x = lo + (hi - lo) * gl.x[i]; X.push(basis(x, (s + x) / 2)); wts.push(0.5 * (hi - lo) * gl.w[i]); }
    outer.push({ s, W, X, wts });
  }
  return { d, q, na, nb, dim, basis, outer, aDeg };
}
function evalD(M, th, wantDeriv) {
  let D = -1 - th[M.na]; // -int b = -beta_0
  const g = new Float64Array(M.dim), H = wantDeriv ? Array.from({ length: M.dim }, () => new Float64Array(M.dim)) : null;
  if (wantDeriv) g[M.na] = -1;
  for (const o of M.outer) {
    const e = o.X.map((X, j) => { let u = 0; for (let k = 0; k < M.dim; k++) u += X[k] * th[k]; return o.wts[j] * Math.exp(u); });
    const c = e.reduce((a, b) => a + b, 0);
    D += o.W * Math.log(1 + c);
    if (wantDeriv) {
      const mu = new Float64Array(M.dim);
      for (let j = 0; j < e.length; j++) { const pj = e[j] / (1 + c); for (let k = 0; k < M.dim; k++) mu[k] += pj * o.X[j][k]; }
      for (let k = 0; k < M.dim; k++) g[k] += o.W * mu[k];
      for (let j = 0; j < e.length; j++) { const pj = e[j] / (1 + c), X = o.X[j]; for (let k = 0; k < M.dim; k++) { const t = o.W * pj * X[k]; for (let l = 0; l < M.dim; l++) H[k][l] += t * X[l]; } }
      for (let k = 0; k < M.dim; k++) for (let l = 0; l < M.dim; l++) H[k][l] -= o.W * mu[k] * mu[l];
    }
  }
  return { D, g, H };
}
function solveLin(A, b) { const n = b.length, M = A.map((r, i) => [...r, b[i]]);
  for (let c = 0; c < n; c++) { let p = c; for (let r = c + 1; r < n; r++) if (Math.abs(M[r][c]) > Math.abs(M[p][c])) p = r; [M[c], M[p]] = [M[p], M[c]];
    for (let r = c + 1; r < n; r++) { const f = M[r][c] / M[c][c]; for (let k = c; k <= n; k++) M[r][k] -= f * M[c][k]; } }
  const x = new Float64Array(n); for (let r = n - 1; r >= 0; r--) { let s = M[r][n]; for (let k = r + 1; k < n; k++) s -= M[r][k] * x[k]; x[r] = s / M[r][r]; } return x; }
function newton(M, th0) {
  let th = th0 ? Float64Array.from(th0) : new Float64Array(M.dim);
  let gn = 0;
  for (let it = 0; it < 60; it++) {
    const { D, g, H } = evalD(M, th, true);
    gn = Math.sqrt(g.reduce((a, b) => a + b * b, 0));
    if (gn < 1e-15) break;
    const step = solveLin(H, g);
    let t = 1; for (; t > 1e-8; t /= 2) { const tr = th.map((v, k) => v - t * step[k]); if (evalD(M, tr, false).D <= D + 1e-15) { th = tr; break; } }
    if (t <= 1e-8) break;
  }
  return { th, D: evalD(M, th, false).D, gn };
}
// ---------- run the degree ladder of the table in 6.2 ----------
const ladder = [[0, 16], [1, 16], [2, 16], [3, 16], [4, 20], [6, 24], [8, 32], [12, 48], [16, 64], [20, 80]];
const out = [];
for (const [d, q] of ladder) {
  const M = makeModel(d, q); const r = newton(M);
  out.push({ d, q, M, r });
  console.log(`d=${String(d).padStart(2)} q=${String(q).padStart(2)}  dual D = ${r.D.toFixed(15)}   exp = ${Math.exp(r.D).toFixed(15)}   |grad| = ${r.gn.toExponential(1)}`);
}
// quadrature sensitivity: same degree, more nodes
{ const M = makeModel(12, 96); const r = newton(M); console.log(`d=12 q=96 (quadrature check): D = ${r.D.toFixed(15)}`); }
// ---------- primal diagnostics at the d=20 solution ----------
const { M, r } = out[out.length - 1];
const th = r.th;
const gl = gaussLegendre(60);
const aF = x => { const P = legendre(M.d, 2 * x - 1); let u = 0; for (let k = 0; k < M.na; k++) u += th[k] * P[M.aDeg[k]]; return u; };
const bF = y => { const z = Math.min(2 * y, 2 - 2 * y), P = legendre(M.d, 2 * z - 1); let u = 0; for (let k = 0; k < M.nb; k++) u += th[M.na + k] * P[k]; return u; };
const integ = (f, lo, hi) => { let s = 0; for (let i = 0; i < gl.x.length; i++) s += gl.w[i] * f(lo + (hi - lo) * gl.x[i]); return s * (hi - lo); };
const cF = s => { // T(AB)(s)
  const f = x => Math.exp(aF(x) + bF((s + x) / 2)) / 2;
  if (s <= 0) return integ(f, -s, 1); if (s >= 1) return integ(f, 0, 2 - s); return integ(f, 0, 1 - s) + integ(f, 1 - s, 1);
};
const HF = s => 1 / (1 + cF(s));
const Rrow = x => { // row integral of G = A B H(2y-x); breakpoints in y at x/2, 1/2, (1+x)/2
  const f = y => Math.exp(aF(x) + bF(y)) * HF(2 * y - x); const br = [0, x / 2, 0.5, (1 + x) / 2, 1].sort((p, q) => p - q);
  let s = 0; for (let k = 0; k < 4; k++) if (br[k + 1] > br[k]) s += integ(f, br[k], br[k + 1]); return s; };
const Ccol = y => { // column integral; breakpoints in x at 2y, 2y-1
  const f = x => Math.exp(aF(x) + bF(y)) * HF(2 * y - x); const br = [0, 1, Math.min(1, Math.max(0, 2 * y)), Math.min(1, Math.max(0, 2 * y - 1))].sort((p, q) => p - q);
  let s = 0; for (let k = 0; k < 3; k++) if (br[k + 1] > br[k]) s += integ(f, br[k], br[k + 1]); return s; };
let eps = 0, gmin = Infinity, gmax = 0, hmin = Infinity, fmax = 0, sAt = 0;
for (let t = 0; t <= 200; t++) { const x = t / 200; eps = Math.max(eps, Math.abs(Rrow(x) - 1), Math.abs(Ccol(x) - 1)); }
for (let t = 0; t <= 600; t++) { const s = -1 + 3 * t / 600, c = cF(s), H = 1 / (1 + c); hmin = Math.min(hmin, H); if (H * c > fmax) { fmax = H * c; sAt = s; } }
for (let i = 0; i <= 100; i++) for (let j = 0; j <= 100; j++) { const x = i / 100, y = j / 100, G = Math.exp(aF(x) + bF(y)) * HF(2 * y - x); gmin = Math.min(gmin, G); gmax = Math.max(gmax, G); }
console.log(`sampled marginal residual eps ~ ${eps.toExponential(2)}; G range [${gmin.toFixed(12)}, ${gmax.toFixed(12)}]; H min ${hmin.toFixed(6)}; max score density ${fmax.toFixed(12)} at s=${sAt.toFixed(3)}`);
console.log(`repair-gap estimate (9/g0 + 75/(4h0)) eps^2 = ${((9 / gmin + 75 / (4 * hmin)) * eps * eps).toExponential(2)}`);
// direct primal evaluation of Phi at G (independent of the dual formula): -int phi(G) - 1 - int phi(1 - T G)
const glo = gaussLegendre(48);
const integ2 = (f, lo, hi) => { let s = 0; for (let i = 0; i < glo.x.length; i++) s += glo.w[i] * f(lo + (hi - lo) * glo.x[i]); return s * (hi - lo); };
let boardEnt = 0; // split x at 1/2? G is smooth in x; split y at 1/2 and along lines y = x/2, (1+x)/2 via inner breakpoints
boardEnt = integ2(x => { const f = y => { const G = Math.exp(aF(x) + bF(y)) * HF(2 * y - x); return G * Math.log(G); };
  const br = [0, x / 2, 0.5, (1 + x) / 2, 1].sort((p, q) => p - q); let s = 0; for (let k = 0; k < 4; k++) if (br[k + 1] > br[k]) s += integ2(f, br[k], br[k + 1]); return s; }, 0, 1);
let vac = 0; for (const [lo, hi] of [[-1, 0], [0, 1], [1, 2]]) vac += integ2(s => { const c = cF(s), w = 1 - c / (1 + c); return w * Math.log(w); }, lo, hi);
const PhiG = -boardEnt - 1 - vac;
console.log(`direct primal Phi(G) = ${PhiG.toFixed(15)}   (dual D = ${r.D.toFixed(15)}, difference ${(r.D - PhiG).toExponential(2)})`);
