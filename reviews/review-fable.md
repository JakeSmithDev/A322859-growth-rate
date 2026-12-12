# Referee report on "A variational formula for A322859" (`proof-snapshot/01`–`06`)

Referee: Claude (Fable), 12 Dec 2026. Written without sight of any other report.

## 1. Verdict

**PASS WITH FIXES.** No fatal error found.

I read every step and tried to break each one. I found no wrong inequality, no misapplied lemma and no wrong constant in the proof that lim (1/n) log P_n exists and equals V = sup Φ. The stated numerical interval for V agrees with my own independent computation to all 27 quoted digits.

Two things need repair before public posting:

- The rational certificate of Section 6.4 cannot be checked from the snapshot, because the witness and the verifier it relies on are not included (finding 1).
- The write-up never defines ρ and should say exactly what is and is not proved about a(n) (finding 2).

Everything else is cosmetic.

What this verdict is worth: it is one referee's line-by-line reading plus targeted falsification attempts. It is not a formal verification. The part I can support only by reading is the large-n behaviour of the greedy process (Sections 4.2–4.3 and 5.1), because the regime the proof works in is far beyond anything a simulation can reach (finding 4). That is where the Lean effort should look hardest.

On the question asked: I think the proof is sound enough to go forward to formal verification now. For public posting I would wait for findings 1 and 2 to be fixed, and I would want the second referee or the formalisation to have confirmed Sections 4 and 5 independently.

## 2. Findings

### Finding 1 — needs repair — the 27-digit enclosure is not reproducible from the snapshot

**Where.** `06-value.md`:
- §6.2 "NUMERICAL · Selected rows of the raw output": "The full run, including gradient norms, is in `data/spectral.txt`. The calculation in `code/spectral.py` used NumPy."
- §6.4 "PROVED · Range and series bounds": "The file `data/witness.json` specifies rational coefficients…"
- §6.4 "NUMERICAL · Exact-arithmetic output": "The standard-library script `code/certify.py` with the supplied rational witness produced `data/certify.txt`."

**What is wrong.** None of these five files is in `proof-snapshot`. The implication (21) is proved, and I checked it. But the claim that a particular rational witness has residual below 4.90·10⁻¹⁴ and that the verifier's enclosure of D is correct rests entirely on code and data I could not see. I could not check that the verifier implements the §6.4 identities, that D₀ = 256 is at least the degree of every polynomial whose range it encloses, that every rounding is outward, or that the series tails are applied with the multiplicities 1, 1, 2, 1.

**What I could establish independently.**
- My own solver (different basis, no symmetry imposed, 320-bit arithmetic) gives
  V ≈ −0.2424664741216269144409429092432040892521 and
  e^V ≈ 0.7846900545610674576413043297901882369031,
  stable to about 10⁻⁴⁸ between polynomial degrees 26 and 30. Both lie inside the stated intervals (V sits 2.4·10⁻²⁸ below the stated upper endpoint and 1.2·10⁻²⁵ above the lower). This is not a rigorous enclosure: quadrature error is controlled only by comparing resolutions, and the residual sup norm is sampled.
- The quoted numbers are internally consistent: with ε = 4.9·10⁻¹⁴, h₀ ≈ 0.5195 and g₀ ≈ 0.662 (the product of the minima of A, B, H that I measure), (9/g₀ + 75/(4h₀))ε² ≈ 1.19·10⁻²⁵, matching "1.19154982·10⁻²⁵" and the interval width.
- The series constants are comfortably sufficient for the ranges I measure (A ∈ [0.939, 1.033], B ∈ [1.357, 1.900], H ∈ [0.5397, 1] on the outer panels and [0.5195, 0.5397] on the middle one): with the stated centres every radius is at most 1/3, so the degree-72 tails are below 10⁻³⁶.

**Repair.** Ship the five files with the write-up and have someone other than the author re-run `certify.py`. Until then, tag the interval NUMERICAL rather than presenting it as a proved enclosure, or quote fewer digits. The 27 quoted digits of ρ are supported by two independent computations (the author's and mine), neither of which a third party has yet re-run.

### Finding 2 — needs repair (wording) — ρ is undefined, and the scope of the theorem should be stated

**Where.** `05-completion.md` §5.3: "continuity of exp gives ρ = e^V"; `06-value.md` §6.4, the interval for ρ. The symbol ρ appears nowhere earlier.

**What is wrong.** ρ is presumably lim (a(n)/n!)^(1/n), but this is never said. More importantly for the OEIS entry: the theorem gives only a(n) = n!·ρ^(n+o(n)). It does not give a(n) ~ c·ρⁿ·n!, any polynomial factor, or any rate. The data do look like c·ρⁿ·n! with c ≈ 1.57 and a decaying even/odd oscillation (computation C4), but nothing in the proof supports that.

**Repair.** Define ρ := lim (a(n)/n!)^(1/n) in the main theorem. In the OEIS comment write the limit, for example "lim_{n→∞} (a(n)/n!)^(1/n) = 0.78469005456106745764…", and do not write an asymptotic equivalence. Note also that "exact" here means a variational characterisation, not a closed form.

### Finding 3 — cosmetic — one-line gap in the integral bound for auxiliary rows

**Where.** `02-upper.md` §2.2: "This integral is at most −d+(3+log 2)√m. Subtract ∫₀¹ d log u du = −d and bound the difference by ∫₀¹ log(1+m/u²) du."

**What is wrong.** For d = 2 the difference is exactly ∫ log(1+m/u²). For d = 1 (auxiliary rows) it is ∫ log(1+m/u). The stated bound still holds because u ≤ 1 gives m/u ≤ m/u², but the text does not say so. The estimate also uses m ≤ 1.

**Repair.** Add that sentence.

### Finding 4 — cosmetic — the lower bound is asymptotic only, with an astronomically late onset

**Where.** `04-greedy.md` §4.3: "For sufficiently large n it is less than n^(−1/4). This excludes a threshold crossing, including on the last step", and (14).

**What is the issue.** The statement is correct, but "sufficiently large" is extreme. Taking the constants as the text gives them (8·12 from (11), times 3/2 in (12), so C = 144), the bound a·L^(2C) < n^(−1/4) needs roughly n^(1/12) > (log n)^288, that is log n of order 10⁴ or more. In simulation (C3) for n from 500 to 6000, E_k passes 1/2 at around k ≈ 0.8n to 0.9n and is between 4 and 9 at k = m, so the stop rule as written would fire.

This does not contradict the proof. The observed sizes match the natural fluctuation scale (log n)²·√(log n)/√n, which tends to zero, and I see no systematic drift: at n = 6000, Z(k)/n stays within about 0.3% of 1 until q ≈ 0.1, and at all four sizes the log path probability matches the m-step prediction of §5.2 to within ±2 (out of 9·10⁴ at n = 6000).

**Repair.** Say explicitly that every o(n) is ineffective and that no finite-n bound is claimed.

### Finding 5 — cosmetic — tags and unused material in the audit section

**Where.** `01-audit.md`: "PROVED · Toroidal test", "PROVED · Normalization", "PROVED · Queens test"; second half of "PROVED · Elementary estimates" (the rectangular-partition count).

**What is the issue.** The toroidal and queens paragraphs check the arithmetic of an analogous formula for two other problems. They are consistency checks, not steps of the proof, and "PROVED" reads as more than that. The rectangular-partition count is never used later.

**Citations.** I had the statement numbers checked against arXiv v3 of each paper (HTML rendering). Eberhard–Manners–Mrazović Theorem 1.2 is as quoted (odd n, (e^(−1/2)+o(1))·n!³/n^(n−1)). Simkin Theorem 1.1 (1.94 < α < 1.9449), Definition 2.9 (constant 2 log 2 − 3), Claim 2.23 and Theorem 2.24 are as quoted. I did not check the page anchors in the links or the proofs in those papers; neither is needed for the theorem.

**Repair.** Relabel the three paragraphs as checks; delete or mark the unused estimate.

### Finding 6 — cosmetic — notation collisions (these will matter for formalisation)

- m: max_j p_ij (§2), n − r (§4–5), ∫G (§6.3).
- d: exponent (§2.2), ∫(g−p) (§3), 1 − C₁/n (§5.1), degree and d(u,v) (§6).
- B, C: bounds and generic constants versus the functions B(y), C(y) (§6).
- L: log n (§4) versus a score panel (§6.4). r: ⌈n/L²⌉ versus a sup-norm radius (§6.4). b: lower density bound, the function b(y), and a series centre.
- h: true vacancy probability h_k (§2) versus target vacancy h_s = 1 − λ_s (§3.1).

### Finding 7 — cosmetic — thresholds left implicit in the truncation step

**Where.** `03-targets.md`, "Truncation with exactly uniform marginals": "For large M, δ/2 ≤ u ≤ M+2" and "Tu ≤ 1−δ/2+3d/2 ≤ 1−δ/4 for large M".

**What is the issue.** Both are right, but the conditions are d ≤ δ/2 and d ≤ δ/6 respectively (and M ≥ max(1, δ)). Stating them saves a formaliser from reconstructing them.

### Finding 8 — cosmetic — statement of the counting lemma

**Where.** `04-greedy.md`, "PROVED · Counting lemma" and §4.2.

**What is the issue.** The lemma should say "for all n ≥ n₀" with n₀ depending on b, B, γ and the label ratio. The proof of (11) silently uses 1/(nq) ≤ 1/2, which is r ≥ 2. The hypothesis "labels form a set of size O(n)" is used only for the union bound in §4.3, which is worth saying.

### Finding 9 — cosmetic — candidate counts during the switching phase

**Where.** `05-completion.md` §5.1, "PROVED · Switch and inverse".

**What is the issue.** N_ij is defined "after k choices" of the greedy process and then reused for the matching as it changes under switches. The argument is sound (only the bound (16) at time m and the "at most five per switch" accounting are used), but the definition should say it is applied to the current matching and current set of used labels. The preimage bound n^(2r) needs the completion map to be deterministic, so "Resolve all choices by fixed orders" should come before the count rather than inside it.

### Finding 10 — cosmetic — §6.2 "PROVED · Discretization" describes code

**Where.** `06-value.md` §6.2.

**What is the issue.** This paragraph is a description of a program, not a deduction, and the program is not in the snapshot. My own code reproduces every row of the table to the last or second-last digit, and the reported sampled values (maximum score density 0.480509135823 at s = 0.5, density range [0.687745643846, 1.274388523453]). The symmetric solution appears without being imposed.

## 3. What I verified in full detail, and what I only skimmed

**Verified in full detail (every inequality, direction, constant and hypothesis).**

- §1: the change-of-variables identity, ‖Tu‖ bounds, K = T1, ∫φ(1−K) = −3/4, Φ(1) = −1/4, the factorial estimate.
- §2: inequality (2); the bound log a(n) ≤ n log n − nD_n; (3); the clock argument, including that conditional support lies in E; the two-distinct-owners argument behind (1−t)²; the Jensen step and the monotonicity in w that justifies replacing the actual weight by m; the integral bound; the assembly of (4) including the −4n and both factorials; the kernel formula for Tg_n; Σ_k K(z−k) = 1; feasibility of g_n; the Jensen step of §2.3 and its direction.
- §3: mixing; truncation (exact marginals, pointwise bounds, the d/2 and d contributions to T, L¹ distance 4d, convergence of both integrals including d log M → 0); smoothing (Lipschitz constant, the four strips, the 2a+4c count, the constant 3Bε, both Jensen steps, the comparison range [−3,4]); (6) including empty sections; (7).
- §4: the linearity property; (9); (10); the pair bound; (11) including the 4/(nq)² and 1/8; (12) including 48/(nq), 3B/(nq²) and 9C₀/(2nq); the proof of (13); the application with stopped, deterministically bounded differences; the union bound; the induction giving E_k ≤ a∏(1+C/(n−j)); (14).
- §5: at most two lost and one added; the hazard bound 3/(nγ); the count n² − 5kn − 3n; c₀ = 2b/9; (15); the weighted application of (13); (16); validity of the switch; the drop of at most five; the inverse and n^(2r); the transition-probability identity; (17) including the integral; the two displayed lines for log π; the passage from paths to permutations giving (8); §5.3.
- §6.1 and §6.3: identity (19), d(u,v) ≤ (u−v)²/v, the reduced dual (20), the repair and (21).
- §6.4: the formulas for R, C and c on each panel, the Bernstein range enclosure, the two series tails, the multiplicities.

**Checked only by reading, with no possible numerical confirmation.** The large-n conclusions of §4.3 and §5.1 (see finding 4).

**Skimmed or not verified.**

- The run of the §6.4 verifier and the §6.2 program (files absent; finding 1).
- The proofs inside the two cited papers, and the page anchors of the links.
- The "HEURISTIC" paragraph and the "Stress test" paragraphs, which are commentary.
- The toroidal and queens comparisons beyond their arithmetic.

## 4. Computations

All scripts and full outputs are in `review-fable-checks/` (`cN_*.js`, `out_cN.txt`). Node.js only. Nothing here uses the folder's older scripts, except that C4 reads the values a(13..20) listed in `checks.js`.

### C1. Exact form of the entropy inequality, n ≤ 12 (`c1_entropy.js`)

Brute-force enumeration from the definition gives a(n) and the exact marginals p_ij. The script then tests the inequality of §2.2 before any asymptotic simplification,

log a(n) + log (2n)! ≤ Σ_i H(p_i·) + 2n·H(h/2n) + Σ_ij p_ij·I₂(p_ij) + Σ_k h_k·I₁(h_k/2n), with I_d(w) = ∫₀¹ log(w+(1−w)u^d) du,

and the Jensen step of §2.3.

```
n=4  a(n)=14        LHS=13.243660 RHS_exact=15.861337 slack=2.617676 OK
n=10 a(n)=500000    LHS=55.457980 RHS_exact=61.271265 slack=5.813285 OK
n=11 a(n)=4250180   LHS=63.733653 RHS_exact=69.989294 slack=6.255641 OK
n=12 a(n)=40738880  LHS=72.307423 RHS_exact=78.981730 slack=6.674307 OK
      (1/n)logP_n=-0.205377  Phi(g_n)=-0.242740  min(1-Tg_n)=0.519879
      Jensen 2.3: int phi(1-Tg_n)=-0.764194 <= (1/n)sum phi(h)=-0.762849 OK
```

(Lines abridged.) The inequality holds for every n from 1 to 12, with slack/n falling from 0.65 at n = 4 to 0.56 at n = 12. Φ(g_n) for the true marginals is below the claimed V for every n, as it must be, and approaches it (−0.24274 at n = 12 against V = −0.24247). a(4) = 14 and a(10) = 500000 match the brief.

### C1b. The fact behind (1−t)² (`c1b_owners.js`)

```
(row, alternative column) pairs checked: 5069372; violations of "two distinct other owners": 0
t=0.5: P(alternative cell of a real row available) = 0.2496 vs (1-t)^2 = 0.2500;
       P(alternative label of an auxiliary row available) = 0.5004 vs 1-t = 0.5000
```

All valid permutations for n ≤ 9; Monte Carlo over clocks for one configuration at n = 4 (t = 0.2 and 0.8 agree likewise).

### C2. Independent double-precision solve of the dual (20) (`c2_dual.js`)

Legendre series for a on [0,1] and separately for b on [0,1/2] and [1/2,1]; no symmetry assumed; Newton from zero.

```
d=0 q=16  D=-0.237692311106658  exp=0.788445249621891
d=2 q=16  D=-0.242465940693921  exp=0.784690473136594
d=4 q=20  D=-0.242466474096912  exp=0.784690054580461
d=8 q=32  D=-0.242466474121627  exp=0.784690054561068
d=20 q=56 D=-0.242466474121628  exp=0.784690054561067
symmetry found without imposing it: max|odd coeff of a|=1.72e-16  max|bL_k-(-1)^k bR_k|=7.13e-16
sampled: max score density 0.480509135823 at s=0.500;  G range [0.687745643846, 1.274388523453];  min H=0.519491
```

Every row of the §6.2 table is reproduced.

### C3. Simulation of the weighted greedy process and the switches (`c3_greedy.js`)

Uniform target on the A322859 board, process exactly as in §4.1, n = 500, 1500, 3000, 6000. Output for n = 6000, abridged:

```
n=6000 seed=4  r=80 m=5920
  k=2958  E_k=0.0435  Z(k)/n=1.0000
  k=4930  E_k=0.1751  Z(k)/n=0.9987
  k=5423  E_k=0.4011  Z(k)/n=0.9978
  k=5920  E_k=4.1875
  log(path prob)=-90402.63  m-step prediction=-90401.78  diff=-0.85 (n^(2/3)=330.2)
  min over the 80x80 free pairs of N_ij(m) = 1650  (need > 5r = 400)
  after 80 switches: full permutation with all 2p(i)-i distinct? true
  undoing the switches from (full matching, list of 80 pairs) recovers the partial matching? true
```

The path-probability formula of §5.2, the candidate counts of §5.1, the switch and its inverse all behave as claimed. E_k exceeds 1/2 before m at these sizes; see finding 4.

### C4. Compatibility with the known values of a(n) (`c4_trend.js`)

Abridged:

```
n   (1/n)logP_n   ratio a(n)/(n a(n-1))   logP_n - V n
18  -0.217507     0.793543                0.44927
19  -0.219298     0.777599                0.44019
20  -0.219956     0.792592                0.45021
22  -0.221969     -                       0.45093
slope (logP_20-logP_10)/10 = -0.241707   slope (logP_22-logP_20)/2 = -0.242107   (V = -0.242466)
```

log P_n − V·n is nearly constant from n = 10 on, and same-parity slopes climb towards V. The data are compatible with V and clearly separate it from the uniform-target value −1/4. This is a compatibility test, not evidence of proof.

### C5. Independent high-precision value of V (`c5_hiprec.js`)

320-bit fixed-point arithmetic; the same dual as C2; gradient refined to about 10⁻⁷². Abridged:

```
D_min(d=14,q=40) = -0.242466474121626914440942909061810756551282635
D_min(d=18,q=48) = -0.242466474121626914440942909243204055196493865
D_min(d=26,q=64) = -0.242466474121626914440942909243204089252070802
D_min(d=30,q=72) = -0.242466474121626914440942909243204089252070802   exp = 0.784690054561067457641304329790188236903110120
D(d=30) - D(d=26) = -1.008e-48
claimed interval: [-0.242466474121626914440943029, -0.242466474121626914440942909]
D - lower = 1.198e-25   upper - D = 2.432e-28   inside? true
my exp(D) inside claimed rho interval? true
sampled sup marginal residual for d=18: rows 6.97e-18, cols 6.39e-17;  (21) gap <= ~50 eps^2 = 2.04e-31
```

Non-rigorous (see finding 1), but it confirms all 27 digits of both stated intervals.

### C6. The explicit-constant inequalities of §4.1–4.2 and §5.1 on simulated states (`c6_ineq.js`)

Non-uniform weights from g = 1 + 0.5·cos(2πx)·cos(2πy) (b = 0.5, B = 1.5). Conditional expectations are computed exactly from each state, at every step before the stop. Output for n = 400 (n = 200 is similar):

```
n=400: inequalities checked at 324 steps with E_k<=1/2
(9)  max relative error of identity Z = q^-1 sum D_i : 2.81e-14
(10) max |a_v-beta_v| / (4E_k/(n q_v))               : 1.1161   (must be <= 1)  [attained at k=0; over k>=1 only: 0.2621; E_0 is rounding noise]
     max pair probability / (2B/(n^2 q^3))           : 0.5000   (must be <= 1)
(11) max |E[Y'/Y]-1| / 8(12E/(nq)+(6B+4)/(n^2q^3))   : 0.0239   (must be <= 1)
(12) max |Delta D_v| / (72/(nq)+3B/(nq^2))           : 0.1367   (must be <= 1)
5.1  min P(add candidate)/(2b/9) for k<n/10          : 8.1842   (must be >= 1)
5.1  max E[loss]/(6N/(n gamma))                      : 0.1193   (must be <= 1)
```

All hold with room. The one ratio above 1, for (10), occurs only at k = 0, where E₀ = 0 exactly and both sides are floating-point rounding noise of size 10⁻¹⁶; from k = 1 on the largest ratio is 0.26.

### C7. Discretisation, duality identity, kernel identity, truncation and smoothing (`c7_misc.js`)

Abridged:

```
(a) n=800: n*max_s|lambda_s - Tg(s/n)| = 0.7500   (1/n)sum w log(nw) - int phi(g) = -3.38e-7   (1/n)sum phi(h_s) - int phi(1-Tg) = 3.81e-7
(b) identity (19): D - Phi(g) = 0.140375699865   int d(g,G) + int d(1-Tg,H) = 0.140375699865   difference 4.44e-16
(c) max|sum_k K(z-k) - 1| over 1000 random z = 0.00e+0;  max|T1 - K| = 0.00e+0
(d) truncation M=10: marginal error=4.0e-15  ||g-u||_1=0.86946 <= 4d=1.75354  max Tu=0.51983 <= max Tg + 3d/2 = 1.31687
    smoothing eps=0.0500: marginal error=3.2e-15  max|Tv - fbar|=0.02867 <= 3 B eps=1.5658  int phi(v)=0.00975 <= int phi(u)=0.12858
```

(6) is O(1/n) with a stable constant; (19) holds to rounding for arbitrary positive A, B, H; the Section 3 constructions keep exactly uniform marginals and satisfy the stated bounds, including for wrapped translates.

### C8. End-to-end test of the path-to-permutation count at small n (`c8_importance.js`)

Running the §4 process for all n steps, a(n)·n! = E[1{completes}/π]. A Monte Carlo estimate must reproduce a(n).

```
n=10: estimate of a(n) = 499972 +- 1327         exact a(n) = 500000      (deviation -0.02 standard errors)
n=12: estimate of a(n) = 40870750 +- 121690     exact a(n) = 40738880    (deviation 1.08 standard errors)
n=14: estimate of a(n) = 4591470237 +- 14998560 exact a(n) = 4572668112  (deviation 1.25 standard errors)
```
