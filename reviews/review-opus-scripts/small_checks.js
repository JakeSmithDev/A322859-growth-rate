// Referee check 4: elementary inequalities used in Sections 2, 4, 5 and the discretisation (6).
'use strict';
let worst = -Infinity;
// (a) int_0^1 log(u^d + m) du <= -d + (3+log2) sqrt(m), d = 1, 2, m in (0,1]
const I = (d, m) => { const N = 400000; let s = 0; for (let k = 0; k < N; k++) { const u = (k + 0.5) / N; s += Math.log(Math.pow(u, d) + m); } return s / N; };
for (const d of [1, 2]) for (const m of [1e-8, 1e-6, 1e-4, 1e-2, 0.1, 0.5, 1]) worst = Math.max(worst, I(d, m) - (-d + (3 + Math.LN2) * Math.sqrt(m)));
console.log('(a) max over grid of [int log(u^d+m) - (-d+(3+log2)sqrt m)] =', worst.toExponential(2), worst <= 0 ? '(holds)' : '(FAILS)');
// (b) (1-x)^-3 - 1 <= 48x and log(1-z) >= -2z on [0,1/2]
let okb = true; for (let t = 1; t <= 1000; t++) { const x = 0.5 * t / 1000; if (Math.pow(1 - x, -3) - 1 > 48 * x + 1e-12) okb = false; if (Math.log(1 - x) < -2 * x - 1e-12) okb = false; }
console.log('(b) (1-x)^-3-1 <= 48x and log(1-z) >= -2z on [0,1/2]:', okb);
// (c) discretisation (6): lambda_s = sum_{2j-i=s} w_ij with w_ij = n * int_cell g, vs Tg(s/n); report n * max error
const tests = { 'g=1': (x, y) => 1, 'g=1+.5cos(2pi x)cos(2pi y)': (x, y) => 1 + 0.5 * Math.cos(2 * Math.PI * x) * Math.cos(2 * Math.PI * y) };
for (const [name, g] of Object.entries(tests)) {
  const Tg = s => { const lo = Math.max(0, -s), hi = Math.min(1, 2 - s); if (hi <= lo) return 0; const N = 4000; let t = 0; for (let k = 0; k < N; k++) { const x = lo + (hi - lo) * (k + 0.5) / N; t += g(x, (s + x) / 2); } return 0.5 * t * (hi - lo) / N; };
  const row = [];
  for (const n of [25, 50, 100, 200]) {
    const lam = new Map(); const Q = 4; // cell integral by Q x Q midpoint (exact enough for smooth g)
    for (let i = 0; i < n; i++) for (let j = 0; j < n; j++) { let c = 0; for (let a = 0; a < Q; a++) for (let b = 0; b < Q; b++) c += g((i + (a + 0.5) / Q) / n, (j + (b + 0.5) / Q) / n); const w = c / (Q * Q) / n; lam.set(2 * j - i, (lam.get(2 * j - i) || 0) + w); }
    let e = 0; for (let s = -n; s <= 2 * n - 1; s++) e = Math.max(e, Math.abs((lam.get(s) || 0) - Tg(s / n)));
    row.push(`n=${n}: n*max|lambda_s - Tg(s/n)| = ${(n * e).toFixed(3)}`);
  }
  console.log('(c) ' + name + ': ' + row.join('; '));
}
