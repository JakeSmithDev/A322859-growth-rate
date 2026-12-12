// Referee check 1: brute-force a(n) from the definition, exact marginals p_ij,
// and the finite-n entropy chain of Section 2 (before any o(n) is taken).
// Also checks the kernel step of 2.3 numerically on the actual p_ij.
'use strict';
const NMAX = +(process.argv[2] || 11);
const phi = w => (w > 0 ? w * Math.log(w) : 0);
// F_d(w) = int_0^1 log(w + (1-w) u^d) du  (closed forms; checked against quadrature below)
function F1(w) { if (w >= 1) return 0; if (w <= 0) return -1; return -1 - w * Math.log(w) / (1 - w); }
function F2(w) { if (w >= 1) return 0; if (w <= 0) return -2; const c = w / (1 - w), sc = Math.sqrt(c); return -2 + 2 * sc * Math.atan(1 / sc); }
function quadF(w, d) { // midpoint check
  const N = 200000; let s = 0; for (let k = 0; k < N; k++) { const u = (k + 0.5) / N; s += Math.log(w + (1 - w) * Math.pow(u, d)); } return s / N; }
for (const w of [1e-6, 0.01, 0.3, 0.9]) {
  if (Math.abs(F1(w) - quadF(w, 1)) > 1e-4 || Math.abs(F2(w) - quadF(w, 2)) > 1e-4) { console.log('closed form mismatch', w); process.exit(1); }
}
const lfact = n => { let s = 0; for (let i = 2; i <= n; i++) s += Math.log(i); return s; };
// kernel K = T1
const K = z => (z < -1 || z > 2) ? 0 : (z < 0 ? (1 + z) / 2 : (z <= 1 ? 0.5 : (2 - z) / 2));
// sum_k K(z-k) = 1 check
let kmax = 0; for (let t = 0; t < 1000; t++) { const z = -3 + 7 * Math.random(); let s = 0; for (let k = -10; k <= 10; k++) s += K(z - k); kmax = Math.max(kmax, Math.abs(s - 1)); }
console.log('kernel partition of unity: max |sum_k K(z-k) - 1| over 1000 random z =', kmax.toExponential(2));

console.log(' n        a(n)   (1/n)logP_n   LHS=log a+log(2n)!   RHS(chain)   slack   Phi(g_n)   int phi(1-Tg_n) <= (1/n)sum phi(h)?');
for (let n = 2; n <= NMAX; n++) {
  const cnt = new Float64Array(n * n);
  const usedC = new Uint8Array(n), usedS = new Uint8Array(3 * n + 2);
  const p = new Int32Array(n);
  let a = 0;
  let ownerOK = true;
  const checkOwners = n <= 7;
  (function rec(i) {
    if (i === n) {
      a++;
      for (let r = 0; r < n; r++) cnt[r * n + p[r]]++;
      if (checkOwners) {
        // owner-distinctness claim of 2.2: for every row r and choice j != p(r), owner(col j) != owner(score 2j-r)
        const inv = new Int32Array(n); for (let r = 0; r < n; r++) inv[p[r]] = r;
        const ownS = new Map(); for (let r = 0; r < n; r++) ownS.set(2 * p[r] - r, r);
        for (let r = 0; r < n; r++) for (let j = 0; j < n; j++) if (j !== p[r]) {
          const o1 = inv[j], s = 2 * j - r; const o2 = ownS.has(s) ? ownS.get(s) : 'aux';
          if (o1 === o2 || o1 === r || o2 === r) ownerOK = false;
        }
      }
      return;
    }
    for (let j = 0; j < n; j++) {
      if (usedC[j]) continue; const s = 2 * j - i + n; if (usedS[s]) continue;
      usedC[j] = 1; usedS[s] = 1; p[i] = j; rec(i + 1); usedC[j] = 0; usedS[s] = 0;
    }
  })(0);
  // marginals
  const P = Array.from({ length: n }, (_, i) => Array.from({ length: n }, (_, j) => cnt[i * n + j] / a));
  const h = new Map(); for (let k = -n; k <= 2 * n - 1; k++) h.set(k, 1);
  for (let i = 0; i < n; i++) for (let j = 0; j < n; j++) h.set(2 * j - i, h.get(2 * j - i) - P[i][j]);
  let Hreal = 0, availReal = 0, Dn = 0;
  for (let i = 0; i < n; i++) for (let j = 0; j < n; j++) { const q = P[i][j]; if (q > 0) { Hreal -= q * Math.log(q); availReal += q * F2(q); Dn += q * Math.log(n * q) / n; } }
  let sumPhiH = 0, availAux = 0, sumH = 0;
  for (const [k, hk] of h) { sumPhiH += phi(hk); sumH += hk; availAux += hk * F1(hk / (2 * n)); }
  const Haux = 2 * n * Math.log(2 * n) - sumPhiH;
  const LHS = Math.log(a) + lfact(2 * n);
  const RHS = Hreal + Haux + availReal + availAux;
  // continuum comparison of 2.3: Tg_n(s) = sum_k (1-h_k) K(ns-k); integrate phi(1 - Tg_n) on [-1,2]
  const M = 3000 * n; let I = 0, minVac = Infinity;
  for (let t = 0; t < M; t++) {
    const s = -1 + 3 * (t + 0.5) / M; let T = 0; const z = n * s;
    for (let k = Math.floor(z) - 2; k <= Math.floor(z) + 1; k++) { const hk = h.has(k) ? h.get(k) : 1; T += (1 - hk) * K(z - k); }
    minVac = Math.min(minVac, 1 - T); I += phi(1 - T) * 3 / M;
  }
  const Phi = -Dn - 1 - I;
  const logPn = Math.log(a) - lfact(n);
  console.log(`${String(n).padStart(2)} ${String(a).padStart(11)}   ${(logPn / n).toFixed(5)}    ${LHS.toFixed(4).padStart(10)}   ${RHS.toFixed(4).padStart(10)}  ${(RHS - LHS).toFixed(4).padStart(7)}  ${Phi.toFixed(5)}   ${I.toFixed(5)} <= ${(sumPhiH / n).toFixed(5)} ${I <= sumPhiH / n + 1e-9 ? 'yes' : 'NO'}  (sum h=${sumH.toFixed(6)}=2n? min vacancy ${minVac.toFixed(3)})${checkOwners ? ' owners distinct: ' + ownerOK : ''}`);
}
