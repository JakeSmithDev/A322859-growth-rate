# Referee report on Section 13.1 (general slopes; the case (1,1) = OEIS A099152)

Reviewer: Claude (Fable), 12 Dec 2026. Material: the frozen copy in `slope-snapshot/`. I did not read any other reviewer's report and did not open the Lean project.

## 1. Verdict

**PASS WITH FIXES.** No fatal error. I found no mathematical error in Theorem (53), in the special step for (1,1), or in the printed interval for exp(V_{1,1}). The fixes are about what is missing from the supplied material, not about wrong mathematics: the certificate cannot be re-run as shipped and its error bound cites an identity that is not in the snapshot (F1, F2), and Section 13.1 is a list of edits to another proof that leaves several routine restatements to the reader (F3).

What this verdict covers and what it rests on:

- **Covered:** the limit (53) for coprime positive (u,v), including (1,1); the enclosure 0.65545318586834740913932260911… ≤ exp(V_{1,1}) ≤ 0.65545318586834740913932260923….
- **Rests on:** Sections 2 to 5 being correct as written. I re-read them line by line for dependence on the scoring rule (Section 3 of this report), but the only machine check that exists is for 2p(i) − i. Nothing I was given machine-checks the (1,1) case; for (1,1) the evidence is this paper review plus the numerical tests below.
- **Not covered:** the prefactor claim (54), Section 14, Sections 13.2 and 13.3, any statement of the form a(n) ~ C·n!·ρ^n, and whether the result is new.

## 2. Findings

### F1. The certificate cannot be re-run from the supplied files — needs repair

`slope-snapshot/code/rate_check.py`, lines 10–11:

    from certify import add,rev,product,require,show,decimal
    from edge import powers,bound_abs,log_near_one

Neither module is in `slope-snapshot/code/`. `certify.py` exists elsewhere in the working folder (`certificate-snapshot/code/`); `edge.py` exists nowhere in it. Running the checker as shipped stops with `ModuleNotFoundError: No module named 'certify'`. `bound_abs` is the function that bounds every residual, so the one routine the whole enclosure depends on was not available for review.

What I did instead (details in Section 4):

- Wrote my own exact-rational checker for the (1,1) trial that shares no code with `rate_check.py`, `certify.py` or `edge.py`. It reproduces the printed enclosure for pair (1,1) digit for digit.
- Wrote stand-ins for the three `edge` functions from their call sites. With them and the `certify.py` from `certificate-snapshot/`, `rate_check.py` reproduces all 192 lines of `data/rate-check.txt` byte for byte. This suggests, but does not prove, that my stand-ins match the missing originals.

Repair: ship `edge.py` and `certify.py` with the checker.

### F2. The proof of the error bound (56d) is not in the snapshot — needs repair

`slope-snapshot/notes/13c-rate-table.md`, paragraph after (56d): "Indeed (21a) holds for the new score because …". There is no (21a) in notes 01 to 06 as supplied (Section 6 has (18) to (21) only). The same file also cites Sections 6.6, 13.4 and 26.2, none of which is supplied.

This is load-bearing. For 2p(i) − i the interval in Section 6.4 comes from the dual value D and inequality (21). For (1,1) the checker does not compute D at all; it uses the corner value w = 1/(A(1)B(1)) and (56d). So the printed interval depends on an identity the reader cannot see.

I re-derived it; (56d) is correct as stated. Write a = log A, b = log B, η = log H, G = A(x)B(y)H(uy − vx), R and C for the row and column integrals of G, m = ∫G, and suppose |R − 1|, |C − 1|, |H + TG − 1| ≤ ε.

1. G is Lipschitz, so by the divergence theorem ∫∫(x∂ₓ + y∂ᵧ)G = R(1) + C(1) − 2m (the faces x = 0 and y = 0 contribute nothing).
2. With s = uy − vx we have x∂ₓs + y∂ᵧs = s, so (x∂ₓ + y∂ᵧ)G = G·(x a′(x) + y b′(y) + s η′(s)), and the integral is ∫x a′R dx + ∫y b′C dy + ∫s η′(s)·TG(s) ds.
3. ∫₀¹ x a′ = a(1) − ∫a, likewise for b. Since Hη′ = H′ and H(−v) = H(u) = 1, ∫ s η′(1 − H) ds = [s(η − H)] − ∫(η − H) = −(u+v) − ∫η + ∫H.
4. Replacing R, C, TG by 1, 1, 1 − H costs at most ε(K_A/2 + K_B/2 + K_H(u² + v²)/2), using ∫₀¹x dx = 1/2 and ∫|s| ds = (u² + v²)/2.
5. Comparing with D = −1 − ∫a − ∫b − ∫η + m + ∫H − (u+v) gives D = −a(1) − b(1) + (R(1) − 1) + (C(1) − 1) − (m − 1) − E, hence |D − log w| ≤ (3 + (K_A + K_B + (u²+v²)K_H)/2)ε.
6. (19) holds with −3 replaced by −(u+v) (I expanded both d-terms again), so D − gap ≤ V ≤ D with gap ≤ (9/m_G + (u+v)(1+3/u)²/m_H)ε² for the repaired density. Together this is (56d).

The hypotheses used are: A, B, H continuous and piecewise polynomial, H = 1 at both ends, positive lower bounds. `rate_check.py` checks each of these exactly (`join`, `score endpoints`, `negative range bound`, `repair`). A floating-point cross-check agrees: for the stored trial, D by quadrature is −0.422428395768325 and log w is −0.422428395768321.

Repair: put this derivation (or the original (21a)) into the text that accompanies the certificate.

### F3. Section 13.1 leaves routine restatements to the reader — needs repair (presentation only)

File `slope-snapshot/notes/13-slopes.md`, Section 13.1. Each "the proof of … applies" is true, but a reader has to supply the following. I checked each one; none changes the result.

- **Existence of a valid permutation** (upper bound, first sentence). Section 2 uses the reverse permutation. It also works here (u(n−1−i) − vi is strictly decreasing), but it is not restated, and the identity permutation does not work when u = v.
- **Auxiliary clock error.** The display "a log a − Σφ(h_s) − a − log(a!) = −Σφ(h_s) + O(log n)" omits the clock error for the auxiliary rows, which is a·(3 + log 2)/√a = O(√n). Harmless, since only o(n) is needed.
- **Constants after mixing with g₀.** Section 3 is written with g ≥ δ and Tg ≤ 1 − δ/2. With g₀ these become g ≥ δ/2 and Tg ≤ 1 − δ/6, so the later thresholds in Section 3 ("δ/2 ≤ u", "Tu ≤ 1 − δ/4", "Tv ≤ 1 − δ/8", "vacancies in [δ/8, 1]", "outside [−3, 4]") all need restating. With the general constants: u ≥ δ/2 − d, Tu ≤ 1 − δ/6 + d/u + d/v, Tv ≤ (bound for Tu) + 2Bε(1/u + 1/v), and both score densities vanish outside [−v − (u+v)ε, u + (u+v)ε].
- **"Exchange u, v if necessary."** This silently uses V_{u,v} = V_{v,u}. It is true (transpose g and reflect s), but it is not stated. The exchange is also unnecessary: sup T_{u,v}1 = 1/max(u,v) in either order and nothing else in the paragraph uses u ≥ v.
- **Section 5.3** says "The A322859 labels have the required injectivity"; the general statement is the first sentence of the upper-bound paragraph.

Repair: for a public claim about (1,1), write the (1,1) proof out in full rather than as a diff against the 2p(i) − i proof.

### F4. Notation collisions — cosmetic

In 13.1, u, v, m, M, r and a are coefficients, min, max, u+v and (r−1)n. In Sections 3 to 5 the same letters are the truncated density u, the smoothed density v, m = n − r, the truncation level M, r = ⌈n/L²⌉, and a(n). Section 13.1 sidesteps one clash by renaming a density to w, but the others remain.

### F5. The theorem block asserts more than was reviewed — scope warning, not an error

The displayed theorem in 13.1 contains (54) and the sentence "For (1,1) … Section 14 proves (54)". Neither was in scope and Section 14 is not in the snapshot. If the (1,1) result is quoted, quote only the exponential rate: lim (1/n)·log(a(n)/n!) = V_{1,1}. The published terms are compatible with a(n) ≈ C·n!·ρⁿ with C near 1.59 (Section 4.5), but that is an observation on 23 terms, not something I refereed.

### F6. No experiment at reachable n can test Sections 4.3 to 5.1 quantitatively — observation

In my simulation of the greedy process for (1,1) the quantity E_k passes the stopping threshold 1/2 near the end of the run for n = 400, 800, 1500 (Section 4.7). This is expected and is not evidence against the proof: the concentration step needs n^(1/3)/(log n)⁸ large, and with r = n/(log n)² the last steps have about n/(log n)⁴ < 1 free cells per row at these sizes (0.3 at n = 400, 0.5 at n = 1500). The same would happen for 2p(i) − i. It does mean the lower bound rests on the proof text alone; the simulation only confirms that the process, the path-probability formula and the switch completion behave as described at moderate n.

### F7. What changed since the formalized version — observation

I compared notes 01 to 05 under review with the older copy in `proof-snapshot/`. The differences are five small edits: a heading in 01, two added "CITED · Method" paragraphs (02 and 04), the placement of "almost every" in Section 2.3, and a reworded sentence about switch preimages in Section 5.1. No formula or inequality in 01 to 05 differs. I cannot confirm that `proof-snapshot/` is the version the Lean work started from.

## 3. What I verified in full, and what I only skimmed

### Verified in full detail (by hand, each inequality and its direction)

**Upper bound of 13.1, against Sections 2.1 to 2.3.**

- Labels: all scores uj − vi lie in S_n = {−vn, …, un−1}; |S_n| = (u+v)n; n are used, so (r−1)n are vacant and the auxiliary bijection exists.
- Owners: a competing column j of real row i has column owner p⁻¹(j) and score owner of σ(i,j); they differ because σ(i′,j) = σ(i,j) forces i′ = i (needs v ≠ 0), and σ(i,j) ≠ σ(i,p(i)) (needs u ≠ 0). So the factor (1−t)² stands.
- Entropy count: log a(n) + log(a!) ≤ n log n − nD_n + a log a − Σφ(h_k) − 2n − a + o(n) with a = (r−1)n; after subtracting log(a!) and log(n!) this is (4) unchanged.
- D_n > 2 case: gives (1/n) log P_n ≤ −1 + o(1), and V_{u,v} ≥ Φ(1) ≥ −1. For (1,1), Φ(1) = −1/2.
- Kernel: a cell contributes the density of (k + uU − vW)/n with U, W uniform on [0,1]; in centred variables this is K_c(ns − k − (u−v)/2), as claimed.
- Partition of unity: given U the noise is uniform on an interval of length v with density 1/v, and exactly v integer translates cover almost every point, so the translates sum to 1.
- Jensen step and feasibility of g_n, including labels outside S_n set to h = 1.

**Interior approximation of 13.1, against Section 3.**

- g₀: marginals 1; range [1/2, 3/2]; ∫₀^{1−s}(2x−1)(2x+2s−1)dx = (1−s)((1−s)²/3 − s²); T g₀(s) = 5/6 − |s|/2 − |s|³/3; maximum 5/6 at s = 0; slack 1/6. Also checked numerically to 2·10⁻¹⁵.
- Concavity step: 1 − T((1−δ)g + δg₀) is the same convex combination of the two vacancies, φ is convex, Φ(g₀) is finite (−0.430372 numerically), so Φ of the mixture is at least (1−δ)Φ(g) + δΦ(g₀). The mixture has g ≥ δ/2 and Tg ≤ 1 − δ/6.
- Truncation: the row repair adds at most d/u and the column repair at most d/v to T (substitution y = (s+vx)/u); marginals stay exactly 1; entropy and vacancy convergence as in Section 3.
- Smoothing: a shift by (a,c) moves the score density to (Tw)(s + va − uc); vertical strips have x-measure 2a, horizontal strips 2uc/v, Jacobian 1/u, so the wrapping error is at most 2B(a/u + c/v). For (2,1) this reduces to the 3Bε of Section 3.

**Lower bound of 13.1, against Sections 3.1, 4 and 5.**

- Section uj − vi = k: one residue class of i modulo u, mesh u/n, λ_k = T_{u,v}g(k/n) + O(1/n); for u = 1 every i is admissible and λ_k = (1/n)Σ g(i/n, (k+vi)/n) + O(1/n). (7) follows.
- Hypotheses of (8): (u+v)n labels; no label repeated in a row or column; b/n ≤ w_e ≤ B/n; row and column sums 1; λ_s ≤ 1 − η/2. All hold.
- Sections 4 and 5: I re-derived (9), (10), (11), (12), the Gronwall step in 4.3, the loss and gain counts and (15), (16) in 5.1, the switch and its inverse, (17) and the final count in 5.2, looking for any use of the 2p(i) − i structure. I found none. The only label facts used are the three listed in the lemma plus "each label occurs at most n times", which follows from row injectivity.

**Certificate.**

- (56d), including the corner identity (F2), and (19) with u+v in place of 3.
- `rate_check.py` line by line: range bounds (c₀ − Σ|c_j| in the basis T_j(2t−1)), slope bounds (2·stretch·Σ j²|c_j|), the convolution formula in `correlate`, the three residual tests and their denominators, the mass test, the repair conditions, the radius, and w(1 ± 2L).
- The panel formulas (56c) for u = v = 1, by hand.

### Read but not checked independently

- The stopped-process bookkeeping in 4.1 and 4.3 (freezing at τ, the crossing on the last step). I followed it but did not rebuild it.
- (56c) for pairs other than (1,1): only through byte-identical reproduction of the output, not by hand.
- `rate_project.py` (the generator). Nothing in the verification depends on it.
- `certify.py`: only the six helpers that `rate_check.py` imports.

### Skimmed or not read

- `01-audit.md` (context), `06-value.md` Sections 6.2 to 6.5 (the 2p(i) − i certificate).
- Sections 13.2 and 13.3 (out of scope).

## 4. Computations

Python 3.12.14 with `-I` (standard library, NumPy only for 4.3 and 4.6), Node 26.13. Scripts are in `review-slope-fable-checks/`, full outputs in `review-slope-fable-checks/out/`. Nothing in `slope-snapshot/` was modified.

### 4.1 Independent exact check of the (1,1) trial — `mycheck.py`

Own code: Chebyshev-to-monomial conversion, a direct O(d³) formula for ∫₀^{1−t} p(x)q(t+x)dx (not the factorial convolution used by the authors), residual sup norms bounded by the sum of absolute Chebyshev coefficients, all in `Fraction` arithmetic.

    (abridged; full text in out/mycheck-out.txt)
    pair 1 1, degree 52 , den = 2·10^65
    A == B as polynomials: False ; A symmetric under t->1-t: True ; H(-s)=H(s): True
    H(-1)=1, H(1)=1, H continuous at 0: exact
    lower bounds: A 0.764384025396 B 1.80577270367 H 0.0583267235944 G 0.0805085986959
    log-derivative bounds: K_A 3.21484019519 K_B 3.21484019519 K_H 32.8069691143
    int G three ways equal: True  int G - 1 = 2.33823e-31
    sup|row - 1| <= 4.6990092818682688865e-31   (deg 157)
    sup|col - 1| <= 4.6990092818682688865e-31   (deg 157)
    sup|score[-1,0] - 1| <= 1.0907461009672696057e-30   (deg 157)
    sup|score[0,1] - 1| <= 1.0907461009672696057e-30   (deg 157)
    linear term 4.2562886357006947474e-29  quadratic gap 7.8572298766538335149e-58
    w = 1/(A(1)B(1)) = 0.65545318586834740913932260917329795398042444495560
    exp(V) in [0.65545318586834740913932260911750199505551919,
               0.65545318586834740913932260922909391290532970]

The two endpoints are identical to the "exp(V)" line for pair 1 1 in `data/rate-check.txt`.

### 4.2 Re-run of the supplied checker — `driver.py`, `shim/edge.py`

    as shipped:  ModuleNotFoundError: No module named 'certify'
    with certificate-snapshot/code/certify.py and my stand-in for edge.py:
      pair 1,1: output IDENTICAL to the first 6 lines of data/rate-check.txt
      all 32 pairs (17 s): 192 lines, IDENTICAL to data/rate-check.txt

### 4.3 Independent solution of the continuum problem — `spectral11.py`

Double precision, no input trial: block coordinate descent on the dual from A = B = 1, Chebyshev collocation with N nodes, split Gauss–Legendre quadrature with Q nodes.

      N   Q  iters   D (dual value)        exp(D)               1/(A(1)B(1))
      8  24    71  -0.422429782851879  0.655452276700641  0.655584180624932
     12  32    71  -0.422428392308702  0.655453188135966  0.655453615209532
     16  40    71  -0.422428395774777  0.655453185864116  0.655453188022209
     24  56    74  -0.422428395768322  0.655453185868347  0.655453185868396
     32  72    71  -0.422428395768321  0.655453185868347  0.655453185868347
     40  90    72  -0.422428395768322  0.655453185868347  0.655453185868348

Agrees with the certified interval to all 15 digits available. At the optimum the score density at s = 0 is 0.7333 (H(0) = 0.2667), so the capacity constraint is not active.

### 4.4 Finite-n test of the upper-bound inequalities — `expose.js`

For each n all valid permutations are enumerated, giving exact p_ij and h_k. Two statements that the proof makes for every n are tested:

- (E1) log a(n) + log(((r−1)n)!) ≤ Σ_i H(p_i·) + a log a − Σφ(h_k) + Σ_i ∫₀¹log(u² + m_i)du + a∫₀¹log(u + max_k h_k/a)du;
- (E2) U_n := −D_n − 1 − (1/n)Σφ(h_k) ≤ Φ(g_n) ≤ V_{u,v}, with Φ(g_n) computed from the interpolated score density Σ(1 − h_k)K(ns − k).

For (1,1), with V_{1,1} = −0.422428:

     n      a(n)   E1 lhs   E1 rhs      U_n      Phi(g_n)
     4         7    5.1240   9.4739  -0.559704  -0.543306
     6        83   10.9981  17.4802  -0.445477  -0.437494
     8      2113   18.2605  26.0092  -0.428075  -0.425020
     9     12657   22.2478  30.5139  -0.425817  -0.423431
    10     82297   26.4225  35.3343  -0.425363  -0.423460
    11    596483   30.8011  40.2369  -0.424748  -0.423171
    12   4698655   35.3500  45.3281  -0.424398  -0.423076

Both hold for every n from 2 to 12. Φ(g_n) stays below V and comes within 7·10⁻⁴ of it at n = 12; a single n with Φ(g_n) > −0.422428 would have refuted either the interpolation step or the certified value. The same tests pass for (2,1) to n = 10, (3,2), (1,2) and (1,3) to n = 9, against the table values of V. The counts a(n) agree with A099152 and A322859.

### 4.5 Published terms of A099152 — `terms.js`

With ρ = 0.655453185868347 and C_n = a(n)/(n!·ρⁿ):

     n   sqrt(P_n/P_{n-2})    C_n       n²·(C_n − C_{n−2})
    16      0.6563058      1.5660794      1.0410
    17      0.6560313      1.5672936      0.7979
    18      0.6559360      1.5683876      0.7479
    19      0.6559166      1.5695104      0.8003
    20      0.6558942      1.5704989      0.8445
    21      0.6558356      1.5713425      0.8080
    22      0.6557958      1.5721411      0.7948

C_n − C_{n−2} behaves like 0.8/n², that is C_n ≈ 1.59 − 0.4/n. If the true rate differed from the claimed one by a relative 10⁻⁴, n²·(C_n − C_{n−2}) would drift by about 0.15 at n = 22, which is larger than the scatter seen. So the terms support the value to about four digits, and no more than that. The two-step ratio 0.65580 at n = 22 extrapolates to 0.6553–0.6557 under a 1/n² correction. The terms in the data file agree with the OEIS page for A099152 as of today (a(0..22)).

### 4.6 The special profile — `g0.py`

    max |T g0(s) - (5/6-|s|/2-|s|^3/3)| on 401 points: 2.0e-15
    Phi(g0) = -0.430372   (int phi(g0)=0.014109, vacancy integral=-0.583737)
    Phi(1)  = -0.500000   (exact -1/2)

### 4.7 Greedy process and completion for (1,1) — `greedy11.js`

Weights: discrete product weights a_i b_j h_{j−i}/n with exact row and column sums, n·w in [0.41, 1.53], largest label weight 0.7333.

    n=400   reached m=388;  E_k: 0.07 (q=.8) 0.12 (.6) 0.26 (.4) 0.51 (.2) 5.8 (end)
            log(path prob)/n = -9.50933, prediction/n = -9.50987
            candidates N_ij(m): min 37; completion by 12 switches: valid permutation
    n=800   reached m=782;  E_k: 0.04 0.08 0.15 0.41 6.5
            log(path prob)/n = -10.88654, prediction/n = -10.88863
            candidates: min 79; completion by 18 switches: valid permutation
    n=1500  reached m=1471; E_k: 0.03 0.06 0.12 0.25 6.2
            log(path prob)/n = -12.13188, prediction/n = -12.13402
            candidates: min 161; completion by 29 switches: valid permutation

At fixed q, E_k falls as n grows; near the end it exceeds 1/2 at these sizes (see F6).

### 4.8 Structure of the optimizer against exact enumeration — `occ.js`

Probability that a given difference k = p(i) − i is used by a uniformly random valid permutation, n = 13 (40,071,743 permutations), against the continuum optimum 1 − H(k/13):

    enumeration:  0.7250 0.7160 0.7035 0.6863 0.6643 0.6340 0.5973 0.5492 0.4907 0.4175 0.3312 0.2304 0.1173
    continuum:    0.7333 0.7232 0.7091 0.6903 0.6658 0.6344 0.5947 0.5452 0.4844 0.4111 0.3245 0.2254 0.1159

Agreement within 0.01 at every k. This is independent of the growth-rate data and supports that the variational problem describes the right objects.

### 4.9 Literature

The OEIS entry for A099152 states no asymptotic. Two web searches found the toroidal result of Eberhard, Manners and Mrazović and Simkin's n-queens paper, but no published constant for the non-toroidal count. I did not check Kotesovec's book (cited on the OEIS page, pp. 732–736), which may contain a conjectured value worth comparing. This was a quick look, not a novelty search.
