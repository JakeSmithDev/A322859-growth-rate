// Referee check 3: (a) is the stated rho interval exp() of the stated V interval? (b) d=0 row by a
// closed-form one-parameter minimisation; (c) ratios of the exact counts vs rho.
'use strict';
const DIG = 60n, ONE = 10n ** DIG;
const parse = s => { const neg = s.startsWith('-'); const [i, f = ''] = s.replace('-', '').split('.'); const v = BigInt(i) * ONE + BigInt((f + '0'.repeat(Number(DIG))).slice(0, Number(DIG))); return neg ? -v : v; };
const fmt = v => { const neg = v < 0n; if (neg) v = -v; const i = v / ONE, f = (v % ONE).toString().padStart(Number(DIG), '0'); return (neg ? '-' : '') + i + '.' + f.slice(0, 33); };
function expFixed(x) { // exp(x) for |x| < 1 by Taylor series in 60-digit fixed point
  let term = ONE, sum = ONE; for (let k = 1n; k < 80n; k++) { term = term * x / ONE / k; sum += term; if (term === 0n) break; } return sum; }
const Vlo = parse('-0.242466474121626914440943029'), Vhi = parse('-0.242466474121626914440942909');
console.log('exp(V_lo) =', fmt(expFixed(Vlo)), ' stated rho_lo = 0.784690054561067457641304236');
console.log('exp(V_hi) =', fmt(expFixed(Vhi)), ' stated rho_hi = 0.784690054561067457641304330');
console.log('V interval width =', fmt(Vhi - Vlo));
// (b) d = 0: minimise over beta  D(beta) = -1 - beta + int_{-1}^{2} log(1 + e^beta K(s)) ds, K = T1.
// int_{-1}^0 log(1+e^b(1+s)/2) ds = 2 int_0^{1/2} log(1+e^b w) dw = 2[((1+e^b w)log(1+e^b w) - e^b w)/e^b]_0^{1/2}
const Dd0 = b => { const e = Math.exp(b), u = 1 + e / 2; const side = 2 * ((u * Math.log(u) - e / 2) / e); return -1 - b + 2 * side + Math.log(u); };
let lo = -3, hi = 3; for (let it = 0; it < 200; it++) { const m1 = lo + (hi - lo) / 3, m2 = hi - (hi - lo) / 3; if (Dd0(m1) < Dd0(m2)) hi = m2; else lo = m1; }
console.log('d=0 closed form: min D =', Dd0((lo + hi) / 2).toFixed(15), ' (table: -0.237692311106659)');
console.log('Phi(1) = -1/4 is a lower bound; d=0 dual is an upper bound: V in [-0.25, ' + Dd0((lo + hi) / 2).toFixed(6) + ']');
// (c) exact counts: n<=11 confirmed by my brute force; 12..20 from checks.js (unverified by me); a(22) from the brief
const A = { 4: 14n, 10: 500000n, 11: 4250180n, 12: 40738880n, 13: 410140060n, 14: 4572668112n, 15: 53214384548n, 16: 676739353112n,
  17: 8936781587252n, 18: 127651008968880n, 19: 1885965043925824n, 20: 29896026106422368n, 22: 8510681144596334784n };
const lf = n => { let s = 0; for (let i = 2; i <= n; i++) s += Math.log(i); return s; };
const rho = Math.exp(-0.242466474121627);
for (let n = 12; n <= 20; n++) console.log(`n=${n}: (1/n)log P_n = ${((Math.log(Number(A[n])) - lf(n)) / n).toFixed(5)}   a(n)/(n a(n-1)) = ${(Number(A[n]) / Number(A[n - 1]) / n).toFixed(5)}`);
console.log(`n=22: (1/n)log P_n = ${((Math.log(Number(A[22])) - lf(22)) / 22).toFixed(5)}   sqrt(a(22)/(22*21*a(20))) = ${Math.sqrt(Number(A[22]) / Number(A[20]) / 462).toFixed(5)}   rho = ${rho.toFixed(5)}`);
