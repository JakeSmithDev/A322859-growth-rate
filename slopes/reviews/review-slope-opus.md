# Referee report on Section 13.1 (general slopes, especially (u,v) = (1,1))

Referee: Opus, working alone. Material: the frozen copy in `slope-snapshot/`. I did not read any other review.

## 1. Verdict

**PASS WITH FIXES.** I found no fatal error. Every step of the argument in Section 13.1 that I checked goes through for general coprime (u,v) and for (1,1). The value exp(V_{1,1}) ≈ 0.655453185868347409 is correct: I re-verified the stored rational trial with my own exact code and got the same value from a separate discretisation. Two things must be fixed before anyone relies on this in public:

- The certificate for (1,1) cannot be reproduced from the snapshot. `rate_check.py` imports two modules that are not supplied.
- Its error bound (56d) rests on an equation "(21a)" and a "Section 6.6" that appear nowhere in the notes.

I reconstructed (21a), proved it and tested it (proof under F1), so the numbers stand. As delivered, though, claim 3 is asserted rather than shown. Section 13.1 itself is also a sketch ("the proof of … applies with …"). It is correct, but it has not been formalised: the Lean work covers only the base rule 2p(i) − i.

## 2. Findings

### F1 · needs repair · the (1,1) certificate is incomplete as delivered

**Where:** `notes/13c-rate-table.md`, "Check by panels" (bound (56d) and the sentence "Indeed (21a) holds for the new score …") and "Computing the bounds" ("The checker uses Section 6.6 on each panel"); `code/rate_check.py`, lines 10–11.

**What is wrong.**

(a) The bound (56d) is the whole basis for the printed intervals. It is linear in ε and centred on log w with w = 1/(A(1)B(1)). This is a "corner formula", not the quadratic primal–dual bound (21) of note 06. Its key ingredient, "(21a)", is not in the snapshot: `06-value.md` stops at Section 6.5 and equation (21). "Section 6.6", which describes how residual sup-norms are bounded, is also missing.

(b) `rate_check.py` does `from certify import add,rev,product,require,show,decimal` and `from edge import powers,bound_abs,log_near_one`. Neither module is in `slope-snapshot/code`. `edge.py` does not exist anywhere in the working folder. Running the checker fails at once with `ModuleNotFoundError: No module named 'certify'`. So the residual bounding (`bound_abs`) and the conversion from Chebyshev to power coefficients (`powers`) cannot be audited from the material.

**Repair.**

(i) Add the identity below, with its proof, as the missing (21a). I derived it myself, and it is correct for every (u,v).

Let A > 0 on [0,1], B > 0 on [0,1] and H > 0 on [−v,u] be continuous and piecewise smooth, with H(−v) = H(u) = 1. Put G = A(x)B(y)H(uy − vx), let R and C be its row and column integrals, S = H + T_{u,v}G, and a = log A, b = log B, h = log H. Then D from (18), with −3 replaced by −(u+v), satisfies

D = −log(A(1)B(1)) + (R(1)−1) + (C(1)−1) − (∫G − 1) − ∫₀¹ x a′(R−1) dx − ∫₀¹ y b′(C−1) dy − ∫_{−v}^{u} s h′(S−1) ds.

*Proof.* Integrate by parts three times:
- ∫a = a(1) − ∫x a′
- ∫b = b(1) − ∫y b′
- ∫(h − H) = [s(h − H)]_{−v}^{u} − ∫s(h′ − H′) = −(u+v) − ∫s(h′ − H′)

The −(u+v) cancels the mass constant. Next, the Euler identity: since x∂ₓs + y∂ᵧs = s, we have (x∂ₓ + y∂ᵧ)G = G(x a′ + y b′ + s h′). Integrating over the square gives

∫x a′R + ∫y b′C + ∫s h′·T G = R(1) + C(1) − 2∫G,

using ∫∫f(uy − vx)G = ∫f·TG. Finally substitute TG = S − H and h′H = H′.

Together with (19) and the repair of Section 6.3 (with ‖T_{u,v}‖∞ ≤ 1/u for u ≥ v), this gives exactly (56d).

(ii) Ship the helper modules, or make `rate_check.py` self-contained, and state the sup-norm method. My reproduction matches the printed residuals digit for digit, which suggests it is the ℓ¹ norm of exact Chebyshev coefficients.

**Status after my checks:**
- The identity holds to about 1e-16 for (u,v) = (1,1), (2,1), (3,2), (1,3), (5,3) with deliberately non-optimal factors.
- My exact verifier, written without the (56c) correlation formulas, reproduces the (1,1) residuals and gives an enclosure inside the printed one (computations C1 and C3).

### F2 · cosmetic · Section 13.1 states its constants for M = 1 only implicitly

**Where:** `13-slopes.md`, "Interior approximation", sentence "After mixing with positive weight δ … positive lower bounds depending on δ".

For (1,1) the constants differ from Section 3, but the argument still closes:
- the mixture with g₀ has g ≥ δ/2 and T g ≤ 1 − δ/6;
- truncation adds at most 2d to T;
- smoothing adds at most 2B(a + c) ≤ 4Bε.

The concavity step is unaffected, because g₀ is feasible and Φ(g₀) is finite. Stating these numbers would make the (1,1) case checkable line by line.

### F3 · cosmetic · inverting the permutation needs V_{u,v} = V_{v,u}, which is unstated and unnecessary

**Where:** same paragraph, "Exchange u,v if necessary by inverting the permutation … Use u = M."

The swap also needs the continuum identity T_{v,u}gᵀ(s) = T_{u,v}g(−s), which is true by substituting y = (vx − s)/u, but the notes do not state it. It is not needed anyway: T_{u,v}1 ≤ min(1/u, 1/v) = 1/M in either orientation. Delete the sentence or add the identity.

### F4 · cosmetic · small omissions in the upper bound

**Where:** "Upper bound" paragraph.

- Section 2 needs a valid permutation to exist so that the uniform law is defined. The reverse permutation works for every (u,v), since u(n+1−i) − vi is strictly decreasing, but 13.1 does not say so. For (1,1) the identity permutation is invalid.
- The ownership-distinctness argument ("owner of both would force i′ = i") needs v ≠ 0. That holds, but it deserves one line.

### F5 · cosmetic · the factor bounds in `rate-check.txt` are loose, but valid

For (1,1) the checker reports "H lower 0.058326723". The trial's true minimum is H(0) = 0.266732, and its true minima for A and B are 0.8036 and 1.8985. The ℓ¹-Chebyshev lower bound is valid, just crude. The same holds for the Markov-type log-slope bounds (32.8 printed against my exact-derivative bound of 29.2). This has no effect on the conclusion.

### F6 · not a defect, but a limit on what has been checked

- Section 13.1 is written as "the proof of … applies with …".
- The Lean formalisation covers the base argument for 2p(i) − i, from an earlier version of notes 01–05. Diffing against `proof-snapshot/` shows only wording and citation changes in 01–05 since then.
- Nothing specific to general (u,v) or to (1,1) has been machine-checked.
- I could not check whether the Lean version states the counting lemma (8) for abstract labels, as in note 04, or only for 2j − i. If only the latter, the (1,1) lower bound rests on the written proof of (8). I checked that proof's use of labels (see §3).

## 3. What I verified in full and what I only skimmed

**Verified in full**, line by line against the base notes and by independent derivation:

- **Theorem (53), statement.** T_{u,v}, the score interval [−v,u], the coefficient −1, and ∫T_{u,v}g = 1.
- **Upper bound.**
  - Label count |S_n| = (u+v)n. The real scores −v(n−1)…u(n−1) lie inside S_n.
  - (r−1)n auxiliary rows, with Σh_k = (r−1)n.
  - Auxiliary entropy a log a − Σφ(h) − a − log a! = −Σφ(h) + O(log n). The real-row term is unchanged, so the constant is −1.
  - Clock loss −a, and the error term O(√a) with m = 1/a.
  - Uniqueness of labels in rows and columns, and two distinct owners for a competing cell.
  - The D_n > 2 reduction (V_{u,v} ≥ Φ(1) > −1).
  - Cell kernel: the score of cell (i,j) is (k + (u−v)/2 + uU − vW)/n with centred uniforms, so the label-k weight is K_c(ns − k − (u−v)/2). Partition of unity, because given U the density is 1/v on an interval of length v. Jensen gives ∫φ(1 − Tg_n) ≤ n⁻¹Σφ(h_k). The support of T g_n is [−v,u].
- **Interior approximation.**
  - T_{u,v}1 ≤ 1/M.
  - g₀: marginals, range [1/2, 3/2], the product integral (1−s)((1−s)²/3 − s²), T_{1,1}g₀ = 5/6 − |s|/2 − |s|³/3, slack 1/6. Checked symbolically and numerically.
  - Concavity of the mixture.
  - Truncation repair ≤ d/u + d/v.
  - Shift formula T w_{a,c}(s) = Tw(s + va − uc).
  - Wrapping error 2B(a/u + c/v), from widths 2a and 2uc/v and the Jacobian 1/u.
  - Bounded union of supports.
- **Lower bound.**
  - Exactly one residue class of i (mod u) on each section, including u = 1, and mesh u/n.
  - λ_k = T_{u,v}g(k/n) + O(1/n), hence (7) on [−v,u].
  - Every hypothesis of (8): O(n) labels; uniqueness per row and column; b/n ≤ w ≤ B/n; exact unit marginals; λ ≤ 1 − γ.
  - Every place in Sections 4.1, 5.1 and 5.2 where labels enter: the one-triple property; the "each label occurs at most n times" count; the cross-label exclusions; the hazard bound 3/(nγ); boundedness of c^{(k)}.
- **Certificate for (1,1).**
  - Derivation of (56c) from the definitions.
  - Code correspondence of the R, C and S loops and of the panel indices k = v + j − i.
  - Denominators uFS³, vFS³ and uvFS³.
  - Joins and the endpoint conditions on H.
  - Derivation of (56d), including the reconstructed (21a), b = 1 + 3/u and the factor (u+v)b².
  - Enclosure w(1 ± 2L).

**Skimmed**, read but constants not re-derived:
- The concentration estimates (10)–(14) and (15)–(17) and the path count in Section 5.2. They are label-agnostic and lie inside the formalised base argument.
- Section 1: heuristics, the toroidal and queens tests, the citations.
- Notes 06.2–06.5 (the base certificate for (2,1), not used for (1,1)).
- `rate_project.py`, which generates trials and is not part of the proof.
- The (2,1) and other rows of the table. I only noted that the (2,1) row agrees with the independent 06 certificate to 40 digits.

**Out of scope or not done:** (54), Sections 13.2–13.3, Section 14, the Lean files, and computing new terms of A099152.

## 4. Computations

Scripts and raw outputs are in `review-slope-opus-scripts/`. Python 3.12 (`-I`) with NumPy 2.3.5; exact arithmetic uses `fractions` only.

### C1 · Independent exact verifier for the (1,1) trial

Script: `verify11.py`. It rebuilds R, C, S₀ and S₋₁ from the definitions of the row, column and score integrals, using bivariate substitution and exact integration, not the factorial correlations. It bounds sup-norms by the ℓ¹ norm of exact Chebyshev coefficients, and bounds log-derivatives from exact derivative polynomials.

```
joins: Hm(0)=1 True  H0(1)=1 True  Hm(1)==H0(0) True
masses equal exactly: True  mass-1 ~ 2.338232375839002e-31
sup|R-1| <= 4.699009e-31   sup|C-1| <= 4.699009e-31
sup|S0-1| <= 1.090746e-30  sup|Sm-1| <= 1.090746e-30
min A,B,H >= 0.764384025395638 1.8057727036678697 0.05832672359437681  m_G >= 0.0805085987
K_A,K_B,K_H <= 2.290858421118166 2.290858421118166 29.240615430441157
eps = 1.090746e-30  L = 3.766507e-29
w = 1/(A(1)B(1)) = 0.655453185868347409139322609173297953980424444
exp(V) in [ 0.655453185868347409139322609123922573116938599 , 0.655453185868347409139322609222673334843910290 ]
```

The residuals match the printed `rate-check.txt` values (4.699e-31 and 1.0907e-30). My interval lies inside the printed one, [0.65545318586834740913932260911750…, 0.65545318586834740913932260922909…].

### C2 · Independent value from a different discretisation

Script: `discrete11.py`. It uses an N×N midpoint grid with labels k = j − i and the trapezoid rule in s, solves by exact block-coordinate minimisation of the dual, then applies Richardson extrapolation in 1/N².

```
N= 1600 D=-0.422428491710044 primal=-0.422428491710044 Hmin=0.266732
3-pt N=100..400:  V~-0.42242839576832 exp=0.65545318586835
3-pt N=400..1600: V~-0.42242839576832 exp=0.65545318586835
```

This agrees with the certificate (V = −0.4224283957683213…) to about 13 digits. The primal and dual values agree at every N.

### C3 · Test of the reconstructed (21a)

Script: `identity21a.py`. It uses arbitrary smooth factors, so every residual term is of order 1.

```
(1,1) diff=4.16e-16  (2,1) diff=3.61e-16  (3,2) diff=-5.55e-17  (1,3) diff=1.94e-16  (5,3) diff=7.22e-16
```

A first run showed large differences for v ≥ 2. The cause was a bug in my own test: unsorted quadrature breakpoints. After sorting them, the results are as above.

### C4 · Floating-point evaluation of the trial

Script: `trialfloat.py`.

```
mass=1.0000000000000002  D=-0.4224283957683248  log w=-0.4224283957683215  primal Phi(G)=-0.4224283957683197
true min H = 0.266732 at s=0 ; min A=0.803625, min B=1.898475
```

### C5 · Quick numerical checks of the (1,1) steps

Script: `cheap.py`.

```
g0 marginal max dev 1.1e-16; T11 g0 vs 5/6-|s|/2-|s|^3/3: max err 1.2e-15, max T g0 = 0.833333 (slack 1/6)
density of (uU-vW) mod 1 within [0.994,1.008] for (1,1),(2,1),(3,2),(1,3),(5,3)  (partition of unity)
Phi_{1,1}(1) = -0.5, Phi_{2,1}(1) = -0.25 (matches note 01), Phi_{3,2}(1) = -0.1443
```

### C6 · Sanity check against A099152

Scripts: `terms.py` and `fit.py`. The two-step ratio sqrt(P_n/P_{n−2}) is 0.655936, 0.655917, 0.655894, 0.655836, 0.655796 for n = 18…22. P_n/ρⁿ with ρ = 0.6554531859 is 1.5684, 1.5695, 1.5705, 1.5713, 1.5721; it is still rising, but by less each step.

Least-squares fits of log Pₙ = nV + c + Σ d_k/n^k give exp(V) between 0.6486 and 0.6577, depending on the window and number of terms. With V fixed at the certified value, the fit residuals are at most 1.9e-4 (n ≥ 14), with C ≈ 1.58.

So the data are consistent with ρ = 0.65545. They cannot test it beyond about two digits, and nothing contradicts it.

### C7 · The supplied checker

```
python -I slope-snapshot/code/rate_check.py --only 1,1
ModuleNotFoundError: No module named 'certify'      (same without -I; edge.py is absent everywhere)
```

### C8 · Diff of notes 01–06 against `proof-snapshot/`

Notes 01–05 have only wording changes and added "CITED · Method" paragraphs; no mathematical change. Note 06 adds Sections 6.1 "Short analytic bounds" and 6.5, which are irrelevant to (1,1).
