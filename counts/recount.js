// Independent recount of OEIS A322859 (written from the definition; does not use the supplied programs).
// a(n) = number of permutations p of {1..n} with 2p(i)-i all distinct.
// Part A: brute force straight from the definition (small n).
// Part B: parity split, F tables built by plain DFS with explicit diagonal masks, no symmetry reductions.
const { Worker, isMainThread, parentPort, workerData } = require('worker_threads');
const os = require('os');

if (!isMainThread) {
  // Worker: enumerate injections x:[0..k-1] -> [0..n-1] with x_j - j distinct, tally by value set.
  const { n, k, tasks, counterBuf } = workerData;
  const counter = new Int32Array(counterBuf);
  const cnt = new Uint32Array(1 << n);
  const full = (1 << n) - 1;
  const last = k - 1;
  function dfs(j, used, diag) {
    const sh = last - j;
    let avail = full & ~used & ~(diag >>> sh);
    if (j === last) {
      while (avail) { const b = avail & -avail; avail ^= b; cnt[used | b]++; }
      return;
    }
    while (avail) { const b = avail & -avail; avail ^= b; dfs(j + 1, used | b, diag | (b << sh)); }
  }
  for (;;) {
    const t = Atomics.add(counter, 0, 1);
    if (t >= tasks.length) break;
    const [j, used, diag] = tasks[t];
    dfs(j, used, diag);
  }
  parentPort.postMessage(cnt, [cnt.buffer]);
} else {
  const MAXN = +(process.argv[2] || 20);
  const BRUTE = +(process.argv[3] || 12);

  function brute(n) {
    // positions i=1..n, values v=1..n, score 2v-i in [2-n, 2n-1]
    const usedV = new Uint8Array(n + 1), usedS = new Uint8Array(3 * n + 2);
    let c = 0;
    (function rec(i) {
      if (i > n) { c++; return; }
      for (let v = 1; v <= n; v++) {
        if (usedV[v]) continue;
        const s = 2 * v - i + n;
        if (usedS[s]) continue;
        usedV[v] = 1; usedS[s] = 1; rec(i + 1); usedV[v] = 0; usedS[s] = 0;
      }
    })(1);
    return c;
  }

  function table(n, k) {
    // returns Promise<Uint32Array(1<<n)>: F_k(S) for each k-subset S of [0..n-1]
    if (k === 0) { const a = new Uint32Array(1 << n); a[0] = 1; return Promise.resolve(a); }
    if (k === 1) { const a = new Uint32Array(1 << n); for (let i = 0; i < n; i++) a[1 << i] = 1; return Promise.resolve(a); }
    const last = k - 1;
    const tasks = [];
    const depth = k >= 4 ? 2 : 1; // prefix depth for task splitting
    (function gen(j, used, diag) {
      if (j === depth) { tasks.push([j, used, diag]); return; }
      const sh = last - j;
      let avail = ((1 << n) - 1) & ~used & ~(diag >>> sh);
      while (avail) { const b = avail & -avail; avail ^= b; gen(j + 1, used | b, diag | (b << sh)); }
    })(0, 0, 0);
    const nw = Math.min(os.cpus().length, tasks.length);
    const counterBuf = new SharedArrayBuffer(4);
    return new Promise((resolve, reject) => {
      const total = new Uint32Array(1 << n);
      let done = 0;
      for (let w = 0; w < nw; w++) {
        const wk = new Worker(__filename, { workerData: { n, k, tasks, counterBuf } });
        wk.on('message', (cnt) => {
          for (let s = 0; s < total.length; s++) total[s] += cnt[s];
          if (++done === nw) resolve(total);
        });
        wk.on('error', reject);
      }
    });
  }

  function popcount(x) { let c = 0; while (x) { x &= x - 1; c++; } return c; }

  function combine(n, big, small) {
    // a(n) = sum over S of size ceil(n/2) of F(S) * F(complement in [n])
    const kb = (n + 1) >> 1;
    const full = (1 << n) - 1;
    let acc = 0n, part = 0;
    for (let s = 0; s <= full; s++) {
      if (popcount(s) !== kb) continue;
      part += big[s] * small[full ^ s];
      if (part > 2 ** 50) { acc += BigInt(part); part = 0; }
    }
    return acc + BigInt(part);
  }

  (async () => {
    const t0 = Date.now();
    const direct = [];
    for (let n = 0; n <= BRUTE; n++) direct.push(brute(n));
    console.log('direct (definition) n=0..' + BRUTE + ': ' + direct.join(', ') + '   [' + ((Date.now() - t0) / 1000).toFixed(1) + 's]');
    const out = { 0: 1n, 1: 1n };
    let prev = null; // table for k-1 on width min(2k-1, MAXN)
    for (let k = 1; k <= (MAXN + 1) >> 1; k++) {
      const width = Math.min(2 * k + 1, MAXN);
      const cur = await table(width, k);
      for (let n = Math.max(2, 2 * k - 1); n <= Math.min(2 * k, MAXN); n++) {
        // odd n: big side k, small side k-1 (from prev, restricted to [n]); even n: both k
        const small = (n % 2) ? prev : cur;
        out[n] = combine(n, cur, small);
        console.log(n + ' ' + out[n] + '   [' + ((Date.now() - t0) / 1000).toFixed(1) + 's]');
      }
      prev = cur;
    }
    for (let n = 0; n <= Math.min(BRUTE, MAXN); n++)
      if (BigInt(direct[n]) !== out[n]) { console.log('MISMATCH direct vs split at n=' + n); process.exitCode = 1; }
    console.log('split matches direct enumeration for n<=' + Math.min(BRUTE, MAXN));
    console.log('RESULT ' + Array.from({ length: MAXN + 1 }, (_, i) => out[i]).join(','));
  })();
}
