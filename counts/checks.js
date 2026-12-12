// Brute-force checks of the proof steps in the note (my own code, exact rational arithmetic via BigInt).
const A = [1n,1n,2n,4n,14n,52n,256n,1396n,9064n,62420n,500000n,4250180n,40738880n,410140060n,4572668112n,
  53214384548n,676739353112n,8936781587252n,127651008968880n,1885965043925824n,29896026106422368n];
const fact = n => { let f = 1n; for (let i = 2n; i <= BigInt(n); i++) f *= i; return f; };
function* perms(n) { const a = [...Array(n).keys()]; const c = Array(n).fill(0); yield a.slice(); let i = 0;
  while (i < n) { if (c[i] < i) { const k = i % 2 ? c[i] : 0; [a[k], a[i]] = [a[i], a[k]]; yield a.slice(); c[i]++; i = 0; } else { c[i] = 0; i++; } } }
const valid = (p, u, v) => new Set(p.map((j, i) => u * j - v * i)).size === p.length;
function marks(p, u, v) { const s = new Set(p.map((j, i) => u * j - v * i)); let m = 0;
  for (let i = 0; i < p.length; i++) for (let c = 0; c < p.length; c++) if (c !== p[i] && s.has(u * c - v * i)) m++; return m; }
const lower = (n, r) => { let s = 0; for (let d = 1; d <= Math.floor(n / r); d++) s += n - r * d; return 2 * s; };
// exact rationals
const gcd = (a, b) => { a = a < 0n ? -a : a; while (b) [a, b] = [b, a % b]; return a; };
const R = (p, q = 1n) => { const g = gcd(p, q); return [p / g, q / g]; };
const mul = (a, b) => R(a[0] * b[0], a[1] * b[1]);
const add = (a, b) => R(a[0] * b[1] + b[0] * a[1], a[1] * b[1]);
const leq = (a, b) => a[0] * b[1] <= b[0] * a[1];
function bound(n, r) { // finite product bound from page 2
  let b = R(1n); const L = BigInt(lower(n, r));
  for (let t = 0; t < n; t++) { const num = L * BigInt(t) * BigInt(n - 1 - t), den = BigInt(n) * BigInt(n - 1) * BigInt(n - 2) * BigInt(n - t);
    b = mul(b, R(den - num, den)); }
  return b;
}
const toNum = a => Number(a[0] * 10n ** 12n / a[1]) / 1e12;

// 1. Finite bounds against the exact counts, n = 3..20
let ok = true;
for (let n = 3; n <= 20; n++) {
  const P = R(A[n], fact(n)), B = bound(n, 3), simple = Math.exp(1 / 6 - n / 18);
  if (!leq(P, B) || toNum(P) > simple) ok = false;
  if (n % 5 === 0 || n === 19) console.log(`n=${n}: P_n=${toNum(P).toFixed(5)}  product bound=${toNum(B).toFixed(5)}  exp(1/6-n/18)=${simple.toFixed(5)}`);
}
console.log('1. both upper bounds hold for the exact counts n=3..20:', ok);

// 2. Branching identities for every valid shuffle and every row order, n = 3..7
for (let n = 3; n <= 7; n++) {
  const orders = [...perms(n)]; let good = true, total = R(0n), worstRatio = Infinity; const nf = fact(n);
  for (const p of orders) {
    if (!valid(p, 2, 1)) continue;
    const M = marks(p, 2, 1); if (M < lower(n, 3)) good = false;
    const perT = Array(n).fill(0); let prob = R(0n);
    const denCount = new Map();
    for (const ord of orders) {
      const free = new Set([...Array(n).keys()]), used = new Set(); let den = 1n;
      for (let t = 0; t < n; t++) { const i = ord[t]; let opts = 0;
        for (const c of free) if (!used.has(2 * c - i)) opts++;
        if (free.has(p[i]) === false || used.has(2 * p[i] - i)) good = false;
        perT[t] += free.size - opts; den *= BigInt(opts); free.delete(p[i]); used.add(2 * p[i] - i); }
      denCount.set(den, (denCount.get(den) || 0n) + 1n);
    }
    for (const [den, f] of denCount) prob = add(prob, R(f, den * nf));
    // E sum B_t = M/6, and per-step formula E B_t = M t (n-1-t) / (n(n-1)(n-2))
    const sumB = perT.reduce((a, b) => a + b, 0);
    if (BigInt(6 * sumB) !== nf * BigInt(M)) good = false;
    for (let t = 0; t < n; t++) if (BigInt(perT[t]) * BigInt(n * (n - 1) * (n - 2)) !== nf * BigInt(M * t * (n - 1 - t))) good = false;
    // P(output p) >= e^{M/(6n)}/n!  and  >= 1/(n! * productBound)
    const pn = toNum(mul(prob, R(nf)));
    worstRatio = Math.min(worstRatio, pn / Math.exp(M / (6 * n)));
    if (pn < Math.exp(M / (6 * n)) * (1 - 1e-9)) good = false;
    if (!leq(R(1n), mul(mul(prob, R(nf)), bound(n, 3)))) good = false;
    total = add(total, prob);
  }
  if (!leq(total, R(1n))) good = false;
  console.log(`2. n=${n}: identities and inequalities hold: ${good}; total output probability=${toNum(total).toFixed(4)}; min n!*P(p)/e^(M/6n)=${worstRatio.toFixed(3)}`);
}

// 3. General slopes: mark lower bound, finite bound, prepend-extension, n = 3..8
let g = true;
for (const [u, v] of [[1, 1], [1, 2], [2, 1], [3, 1], [1, 3], [2, 3], [3, 2], [5, 2]]) {
  const r = u + v;
  for (let n = 3; n <= 8; n++) { let cnt = 0n;
    for (const p of perms(n)) { if (!valid(p, u, v)) continue; cnt++;
      if (marks(p, u, v) < lower(n, r)) g = false;
      if (!valid([n, ...p], u, v)) g = false; }
    if (!leq(R(cnt, fact(n)), bound(n, r))) g = false; }
}
console.log('3. general slopes (8 pairs, n=3..8): mark bound, product bound, extension all hold:', g);

// 4. Second OEIS conjecture (n-2)a(n-1) <= a(n) <= (n-1)a(n-1)
const lo = [], hi = [];
for (let n = 2; n <= 20; n++) { if (A[n] < BigInt(n - 2) * A[n - 1]) lo.push(n); if (A[n] > BigInt(n - 1) * A[n - 1]) hi.push(n); }
console.log('4. lower inequality fails at n =', lo.join(','), '| upper inequality fails at n =', hi.join(','));
console.log('   ratios a(n)/a(n-1)/n:', Array.from({ length: 8 }, (_, k) => 13 + k).map(n => (Number(A[n]) / Number(A[n - 1]) / n).toFixed(4)).join(' '));
console.log('   log(n!/a(n))/log(n):', [10, 14, 18, 20].map(n => `${n}:${(Math.log(Number(fact(n)) / Number(A[n])) / Math.log(n)).toFixed(3)}`).join('  '));
console.log('   P_n/P_{n-1}:', [16, 17, 18, 19, 20].map(n => (Number(A[n]) / Number(A[n - 1]) / n).toFixed(4)).join(' '), ' vs bounds 1/e=0.3679 and 9/(4e)=' + (9 / (4 * Math.E)).toFixed(4));
