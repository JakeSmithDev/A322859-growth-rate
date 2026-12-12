# Referee report on `proof-snapshot/01-audit.md` … `06-value.md` (A322859 growth rate)

## 1. Verdict

**PASS WITH FIXES.** I found no fatal error. I could not falsify the limit formula (1), proved in Sections 2–5. I checked every step line by line and tested the claims that could be tested cheaply. The claim that V lies in the 27-digit interval of `06-value.md` **is not verifiable from the material**. The rational certificate, its verifier and all output files cited in Section 6 are missing from the snapshot. My own floating-point solve reproduces the reported value to about 15 significant digits. Until the certificate is supplied and re-run by someone other than its author, publish only a value of about 14 digits, not the 27-digit interval.

What this verdict covers: one referee's careful reading plus cheap numerical checks. It is not a formal verification, and the Lean attempt should still go ahead. The argument is written tersely. Several routine sub-steps (constants in Section 4, measure-theoretic details in Section 3) are asserted in a sentence. I re-derived them and they hold, but a formalizer will need to expand them.

## 2. Findings

Severity scale: **fatal** / **needs repair** / **cosmetic**. No fatal findings.

### F1 — needs repair (blocks publishing the 27-digit interval)
**Where:** `06-value.md` §6.2 ("The full run … is in `data/spectral.txt`. The calculation in `code/spectral.py` …") and §6.4 ("The file `data/witness.json` …", "`code/certify.py` … produced `data/certify.txt`").
**What is wrong:** None of `code/spectral.py`, `code/certify.py`, `data/witness.json`, `data/certify.txt` or `data/spectral.txt` is in the snapshot or anywhere in the working folder. These include the rational witness, the exact-arithmetic verifier and its output. The claimed enclosure
−0.242466474121626914440943029 ≤ V ≤ −0.242466474121626914440942909
therefore rests on files nobody else can inspect. The mathematics behind the certificate (the duality identity (19), the repair bound (21), the panel identities, the Bernstein and log-series enclosures) is correct as written; see §3 below. The certificate's *execution* cannot be checked.
**Repair:** Add the five files to the write-up, and have someone other than the author re-run `certify.py`. Until then, state the value as numerical: V = −0.24246647412163 (±1e−14), ρ = e^V = 0.78469005456107. Both are independently reproduced (Computation C2).

### F2 — needs repair (certificate presentation; check once the code exists)
**Where:** `06-value.md` §6.3, inequality (21), and §6.4, "The witness has A=A* and M=M*".
**What is wrong:**
- **(a) The bounds g₀ and h₀ are not explained.** (21) needs g₀ ≤ inf G over the whole square and h₀ ≤ inf H over [−1,2]. The text never says how the verifier obtains them, for example as a product of Bernstein lower bounds for A, B₀, L and M.
- **(b) The panel formulas need exact symmetry.** The closed forms R = A·S([B₀,L]* + [M,B₀]), C(z/2) = …, c(t) = S([A,B₀]) use H(1−s) = H(s) and A(1−x) = A(x). This holds only if A = A* and M = M* *exactly* in rational arithmetic. If the witness is only approximately symmetric, the verifier certifies residuals of the wrong functions.
- **(c) The upward rounding of D is not stated.** The upper bound V ≤ D needs an outward-rounded *upper* enclosure of D: −∫log terms rounded up, ∫G and ∫H exact. §6.4 says decimal endpoints are rounded outward but does not state this for D itself.

**Repair:** Add one sentence for each point, and make the verifier check (a)–(c). The reported numbers are at least self-consistent: the interval width 1.20e−25 matches the stated repair gap 1.19155e−25. With ε = 4.9e−14 and my sampled minima g₀ ≈ 0.6877, h₀ ≈ 0.5195, (9/g₀ + 75/(4h₀))ε² ≈ 1.18e−25. The verifier's coefficient (≈ 49.6) is slightly larger, as expected from rigorous rather than sampled minima.

### F3 — needs repair (wording of any public or OEIS statement)
**Where:** `01-audit.md` main theorem, and `05-completion.md` §5.3, "continuity of exp gives ρ=e^V".
**What is wrong:** The theorem gives only lim (a(n)/n!)^{1/n} = e^V, that is, a(n) = n!·ρⁿ·e^{o(n)}. The o(n) terms are very weak. The upper bound loses about 6n/√(log n) (from (3) and Cauchy–Schwarz). The lower bound loses at least 2n/log n (from the n^{2r} completion multiplicity) plus the concentration errors. Nothing in the proof controls the subexponential factor. The exact data are also far from the limit: (1/n) log P_n = −0.222 at n = 22, against V = −0.2425. The ratio a(n)/(n·a(n−1)) oscillates by parity: ≈0.793 for even n and ≈0.778 for odd n at n ≈ 20. So any formula with a constant prefactor would need parity-dependent constants, and none is proved.
**Repair:** The OEIS line should read "lim_{n→∞} (a(n)/n!)^{1/n} = 0.78469005456106…". It must not say "a(n) ~ c·n!·ρⁿ". Define ρ explicitly; it is used in §5.3 and §6.4 without a definition.

### F4 — cosmetic
**Where:** `02-upper.md` §2.2, "This integral is at most −d+(3+log 2)√m."
**What is wrong:** The derivation that follows is written for d = 2, via log(1+m/u²). For d = 1 (auxiliary rows) it also holds, because log(1+m/u) ≤ log(1+m/u²) on (0,1]. The text does not say so. Computation C4(a) confirms the inequality for d = 1 and d = 2.
**Repair:** Add that clause.

### F5 — cosmetic
**Where:** `04-greedy.md` §4.3, "The L⁶/n term bounds the sum of 1/(n²q³) over all steps."
**What is wrong:** The true bound is n·Σ_{i>r} i⁻³ ≤ L⁴/(2n). The stated bound is a harmless overestimate.
**Repair:** None needed, or replace with the sharper bound.

### F6 — cosmetic
**Where:** `06-value.md` §6.2, "The reported −0.24246647 agrees on rounding."
**What is wrong:** No source is given for the "reported" value. It presumably comes from the earlier heuristic grid solver (`rate.js`).
**Repair:** Cite the source or delete the sentence.

### F7 — cosmetic
**Where:** `01-audit.md`, "Elementary estimates used below" and "Uniform/Toroidal/Queens tests".
**What is wrong:** These paragraphs are tagged PROVED but are consistency checks. They are not used in the proof of (1). Only Φ(1) = −1/4, which gives V ≥ −1/4, is used, in §2.1. The block-count formula Π rᵢ! Π cⱼ!/Π bᵢⱼ! is never used.
**Repair:** Mark them as sanity checks, so a reader does not think the proof depends on Eberhard–Manners–Mrazović (EMM) or Simkin.

### F8 — cosmetic
**Where:** `01-audit.md`, "CITED · Two diagonal families".
**What is wrong:** Nothing; the citations are correct. They were checked against the arXiv texts: Simkin Definition 2.9 (constant 2log2 − 3, KL divergence from U[−1,1]), Claim 2.23 (−1.9449 ≤ H_q(γ*) ≤ −1.94) and Theorem 2.24 all exist and say what is claimed. EMM Theorem 1.2 is s_n = (e^{−1/2}+o(1)) n!³/n^{n−1} for odd n, where the paper's bijections go from {1,…,n} to Z/nZ. Simkin's abstract quotes α = 1.942 ± 3·10⁻³, while Theorem 1.1 says 1.94 < α < 1.9449.
**Repair:** Optionally, cite Theorem 1.1's form when quoting.

No other errors found. Points I specifically tried to break and could not are listed in §3.

## 3. What I verified in detail and what I only skimmed

**Verified in full detail** (re-derived by hand; inequality directions, constants and uniformity checked):

- **`01` Geometry.**
  - The identity ∫b·Tg = ∫b(2y−x)g, which gives ∫f = 1, ∫h = 2, ‖Tu‖₁ ≤ ‖u‖₁ and ‖Tu‖_∞ ≤ ‖u‖_∞/2.
  - Strict concavity of Φ.
  - K = T1, ∫φ(1−K) = −3/4, Φ(1) = −1/4.
  - The toroidal and queens normalisations.
  - The heuristic band computation.
- **`02` Upper bound.** Every step:
  - (2) and its conditional use: conditional support ⊆ E, w > 0 on the support, averaging the cross term gives the marginal entropy.
  - Uniformity of X on a(n)(2n)! outcomes; auxiliary marginal h_k/(2n); Σh_k = 2n.
  - (3) via the atom split.
  - The (1−t)² claim. Every label has exactly one owner thanks to the auxiliary bijection. The two owners for a non-chosen (i,j) are distinct: a real owner of both would satisfy 2j−i′ = 2j−i. Their clocks are independent of X.
  - Jensen over clocks: E[log W | X,t] ≤ log(w + (1−w)u^d) ≤ log(m + u^d).
  - The (3+log 2)√m bound; Cauchy–Schwarz giving o(n); the D_n > 2 branch (uses V ≥ −1/4); the factorial bookkeeping to (4).
- **`02` §2.3.**
  - The kernel identity Tg_n = Σ(1−h_k)K(ns−k): cell mass p/n, score (k + 2U − W)/n, density nK(ns−k).
  - Σ_k K(z−k) = 1.
  - Feasibility of g_n.
  - Jensen with weights K(ns−k), which goes the right way for an upper bound.
  - Why parity asymmetry between even and odd rows cannot beat V: (4) holds for arbitrary p_ij, and Jensen only lowers the vacancy penalty.
- **`03` Approximation lemma.**
  - Mixing: Tg ≤ 1 − δ/2 because K ≤ 1/2.
  - Truncation: exact marginals; the bounds T(R) ≤ d/2 and T(C) ≤ d; ‖g−u‖₁ ≤ 4d; both entropy error terms → 0, using d·log M ≤ ∫_{g>M} g log g.
  - Smoothing: wrapped and ordinary translates differ only on strips of total x-length 2a + 4c along each line y = (s+x)/2. The ordinary translate projects to Tu(s+a−2c). |Tv − f̄| ≤ 3Bε. Jensen for f̄. Support in [−3,4]. Order of limits δ → M → ε.
- **`03` §3.1.**
  - (6): parity class of rows, spacing 2/n, the interval [0,1) ∩ [−s/n, 2−s/n), the Lipschitz property of Tg.
  - (7).
- **`04` Greedy process.**
  - The one-triple property.
  - (9): Z = q⁻¹Σ_{free rows} D_i.
  - (10): numerator D_v − λ_v − λ_vθ, with 1 + θ ≥ 1/2.
  - (11): inclusion–exclusion slack ≤ C(j,2); pair probability ≤ 2B/(n²q³); q_v ≥ q for labels because λ_s ≤ 1; denominator expansion; ≥ 1/8.
  - (12): drift by summing (11) with D_v ≤ 3/2 and Z/n ≤ 3/2. Increments: relative factor (1−1/(nq))⁻³ − 1 ≤ 48/(nq); at most one killed term per newly used vertex for D_v; killed weight ≤ 9C₀/(2nq) for W_c; also on the step entering the stop.
  - (13): Azuma, with deterministic bounds d_j after freezing.
  - Union bound over O(n²) processes and end times.
  - Discrete Grönwall with Σ1/(n−j) ≤ log(n/r) = 2 log L, giving aL^{2C} < n^{−1/4}, so τ = m on the good event.
  - (14), including the W_c statement.
- **`05` Completion and counting.**
  - The candidate definition and its loss/gain counts (≤ 2 lost, ≤ 1 gained).
  - The free-label hazard ≤ 3/(nγ), using q_s ≥ 1 − λ_s ≥ γ.
  - The exclusion count 5kn + 3n; c₀ = 2b/9 (each such cell has Y_e ≥ 1).
  - (15); the weighted Azuma for Σd^{m−1−k}ξ_k with |ξ| ≤ 3; (16) with d^m ≥ e^{−2C₁}.
  - Switch validity; candidate drop ≤ 5 per switch.
  - The n^{2r} preimage bound: the pair (i,j) determines b′ from row i and a from column j.
  - (17): the conditional mean nW_c/Z; m/n factor cost O(r); per-label Riemann error O((1+r)/n); ∫λ log(1−tλ) = −λ − (1−λ)log(1−λ); Σλ_s = n.
  - log π bookkeeping, including Σ log q(k) = −n + o(n).
  - Paths → partial matchings (÷ m!) → permutations (÷ n^{2r}), giving exactly (8).
  - §5.3 assembly with γ = η/2 and (7).
- **`06`.**
  - The identity (19), by expanding both d-terms; d ≥ 0 and d ≤ (u−v)²/v.
  - The reduced dual (20): pointwise minimisation H = 1/(1+c).
  - The repair: exact marginals, |g−G| ≤ 3ε, |1−Tg−H| ≤ 5ε/2, feasibility, and (21) with constants 9/g₀ and 3·25/(4h₀).
  - All panel identities in §6.4: R, C(z/2), c(t−1) = [B₀,A]*(t)/2, c(t) = S([A,B₀])(t).
  - The Bernstein enclosure formula; the log-series tail bound.

**Skimmed or not verified:**

- The certificate's execution (F1): the files are absent.
- The Galerkin description in §6.2. I re-implemented the method independently rather than auditing the author's code.
- The cited papers beyond their headline statements (via a web read): I did not check Simkin's Section 6 or EMM's proofs. They are not used in the proof of (1).
- The heuristic paragraphs: there is nothing to verify.
- The explicit numerical values of the generic constants C in §4. I checked only that they are independent of n and k. I did not track their size, which only affects how large n must be.

## 4. Computations

All scripts are mine, in `review-opus-scripts/` (Node v26). The author's scripts were read but not used for any conclusion.

**C1 — brute force, finite-n entropy chain, kernel step** (`upper_chain.js`)

From the definition (0-indexed), this script computes:
- a(n) and the exact marginals p_ij of the uniform valid permutation;
- both sides of the *finite* inequality implied by §2.2 before any o(n):
  log a(n) + log(2n)! ≤ Σ H(marginals) + Σ_rows E[∫₀¹ log(w_act + (1−w_act)u^d) du];
- Φ(g_n) for the cell density g_n, and the Jensen step ∫φ(1−Tg_n) ≤ (1/n)Σφ(h_k).

For n ≤ 7 it also checks the owner-distinctness claim for every valid permutation, row and alternative choice.

```
kernel partition of unity: max |sum_k K(z-k) - 1| over 1000 random z = 0.00e+0
 n        a(n)   (1/n)logP_n   LHS=log a+log(2n)!   RHS(chain)   slack   Phi(g_n)   int phi(1-Tg_n) <= (1/n)sum phi(h)?
 2           2   0.00000        3.8712       4.9777   1.1065  -0.25000   -0.75000 <= -0.69315 yes  owners distinct: true
 3           4   -0.13516        7.9655       9.9312   1.9656  -0.28554   -0.77336 <= -0.72146 yes  owners distinct: true
 4          14   -0.13475       13.2437      15.8613   2.6177  -0.24832   -0.76192 <= -0.74680 yes  owners distinct: true
 5          52   -0.16725       19.0557      22.3405   3.2849  -0.24531   -0.76805 <= -0.75199 yes  owners distinct: true
 6         256   -0.17235       25.5324      29.3774   3.8450  -0.24421   -0.76468 <= -0.75929 yes  owners distinct: true
 7        1396   -0.18340       32.4326      36.8042   4.3716  -0.24329   -0.76519 <= -0.75733 yes  owners distinct: true
 8        9064   -0.18657       39.7839      44.6499   4.8660  -0.24306   -0.76400 <= -0.76096 yes
 9       62420   -0.19558       47.4371      52.7954   5.3583  -0.24291   -0.76495 <= -0.76022 yes
10      500000   -0.19820       55.4580      61.2713   5.8133  -0.24288   -0.76429 <= -0.76236 yes
11     4250180   -0.20362       63.7337      69.9893   6.2556  -0.24273   -0.76466 <= -0.76148 yes
```

What this shows:
- The definition reproduces a(4) = 14 and a(10) = 500000.
- The finite entropy chain holds with positive slack at every n.
- The Jensen/kernel step holds, and the minimum vacancy is ≥ 0.5, so g_n is feasible.
- Φ(g_n) for the *actual* uniform-permutation marginals increases towards V from below: −0.24273 at n = 11, against V = −0.24247. This is consistent with g_n converging to the maximiser.

**C2 — independent solve of the variational problem** (`dual_solve.js`)

My own Gauss–Legendre panel quadrature, basis and damped Newton method on the reduced dual (20), then primal diagnostics at the solution:

```
d= 0 q=16  dual D = -0.237692311106658   exp = 0.788445249621891
d= 1 q=16  dual D = -0.241773271730903   exp = 0.785234192159819
d= 2 q=16  dual D = -0.242465940693922   exp = 0.784690473136594
d= 3 q=16  dual D = -0.242466345805162   exp = 0.784690155249728
d= 4 q=20  dual D = -0.242466474096912   exp = 0.784690054580461
d= 6 q=24  dual D = -0.242466474121622   exp = 0.784690054561071
d= 8 q=32  dual D = -0.242466474121627   exp = 0.784690054561068
d=12 q=48  dual D = -0.242466474121628   exp = 0.784690054561066
d=16 q=64  dual D = -0.242466474121628   exp = 0.784690054561067
d=20 q=80  dual D = -0.242466474121628   exp = 0.784690054561067
d=12 q=96 (quadrature check): D = -0.242466474121628
sampled marginal residual eps ~ 7.66e-15; G range [0.687745643846, 1.274388523453]; H min 0.519491; max score density 0.480509135823 at s=0.500
repair-gap estimate (9/g0 + 75/(4h0)) eps^2 = 2.89e-27
direct primal Phi(G) = -0.242466474121627   (dual D = -0.242466474121628, difference -5.55e-17)
```

Every row of the author's table is reproduced to within 1–2 units in the 15th digit, as are the stated density range and peak score density. The primal and dual values agree to 6e−17. So V = −0.24246647412163 is independently confirmed to about 1e−14 in double precision. This is strong numerical evidence, not a rigorous enclosure.

**C3 — interval consistency, d = 0 row, exact data** (`interval_check.js`; 60-digit fixed point)

```
exp(V_lo) = 0.784690054561067457641304235818221  stated rho_lo = 0.784690054561067457641304236
exp(V_hi) = 0.784690054561067457641304329981028  stated rho_hi = 0.784690054561067457641304330
V interval width = 0.000000000000000000000000120000000
d=0 closed form: min D = -0.237692311106659  (table: -0.237692311106659)
n=12: (1/n)log P_n = -0.20538   a(n)/(n a(n-1)) = 0.79877
n=13: (1/n)log P_n = -0.20924   a(n)/(n a(n-1)) = 0.77443
...
n=19: (1/n)log P_n = -0.21930   a(n)/(n a(n-1)) = 0.77760
n=20: (1/n)log P_n = -0.21996   a(n)/(n a(n-1)) = 0.79259
n=22: (1/n)log P_n = -0.22197   sqrt(a(22)/(22*21*a(20))) = 0.78497   rho = 0.78469
```

- The ρ interval is exactly exp of the V interval, rounded outward.
- The d = 0 table row matches a closed-form one-parameter minimisation.
- The counts for n = 12–20 come from `checks.js`. I confirmed n ≤ 11 myself, and a(22) is from the brief.
- The two-step ratio at n = 22 is within 4·10⁻⁴ of ρ. The one-step ratios show the parity oscillation noted in F3.

**C4 — elementary inequalities and the discretisation (6)** (`small_checks.js`)

```
(a) max over grid of [int log(u^d+m) - (-d+(3+log2)sqrt m)] = -5.52e-5 (holds)
(b) (1-x)^-3-1 <= 48x and log(1-z) >= -2z on [0,1/2]: true
(c) g=1: n=25..200: n*max|lambda_s - Tg(s/n)| = 0.500 (constant)
(c) g=1+.5cos(2pi x)cos(2pi y): n=25..200: n*max|lambda_s - Tg(s/n)| = 0.747, 0.749, 0.750, 0.750
```

(6) behaves as O(1/n), uniformly in s.

**C5 — literature**

A web read of the arXiv HTML for 1510.05987v3 and 2107.13460v3 gave the results reported in F8. Nothing was posted or uploaded.

*Process notes:* I did not open `review-fable.md`, which is not present in the folder anyway, and did not coordinate with the other referee or with the Lean session. The proof snapshot was not modified.
