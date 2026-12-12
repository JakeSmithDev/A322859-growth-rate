# Growth rates for general linear scoring rules, including OEIS A099152

Jacob Oakwood, 12 December 2026.

This folder extends the result of the main paper from the scoring rule 2p(i) - i to every rule u p(i) - v i, and in particular to p(i) - i, which is [OEIS A099152](https://oeis.org/A099152) (placements of n non-attacking semi-queens on an ordinary n x n board).

## Status: read this first

- **The proof and the computations were produced with AI systems** (OpenAI ChatGPT and Anthropic Claude), working for Jacob Oakwood.
- **No human specialist has read the argument.** Treat it as an unrefereed announcement with supporting material, not as a paper.
- **Two independent AI referees, each instructed to look for errors, reported no mathematical error** in the theorem, in the special step needed for p(i) - i, or in the numerical interval for that case. Both verdicts are "pass with fixes". Their reports are in [reviews/](reviews/). The fixes are listed under "Known gaps" below.
- **The case p(i) - i is formalized in Lean 4 with Mathlib** (added later on 12 December 2026): `main_theorem11` in [../lean/](../lean/) compiles with no `sorry` and depends only on the three standard axioms. The formalization was written by AI systems; a human should compare the Lean statement with the one below ([../lean/STATEMENT.md](../lean/STATEMENT.md), section "Slope 1"). What Lean does not cover: the statement for general (u, v), and the numerical values, which for this case are formalized only as far as -1/2 <= V_{1,1} <= -0.4085.
- **A self-contained paper on the case p(i) - i** is at [certXiv:2612.00063](https://certxiv.org/abs/certxiv:2612.00063) ("The exponential growth rate of semi-queens on an ordinary board", 12 December 2026). It was prepared by an AI assistant from the material in this folder. One AI system has since read it against the reviewed notes, the certificate and the Lean statement and found no discrepancy; it has not had independent referee passes of its own.
- **Prior work, as far as we know it.** Bowtell and Keevash (arXiv:2109.08083, Section 7.2) describe determining the number of semi-queen placements on the ordinary board as open, and suggest that Simkin's methods might improve the known bounds. A numerical estimate, count ≈ 1.59 · n! · 0.6555^n, was posted on 3 October 2026 at [pieceofdiy.com](https://pieceofdiy.com/queens/lab/semi_queen_constant); the rate proved here agrees with it. We know of no earlier proof of the rate, but no systematic literature search has been done, and the OEIS entry states no asymptotic.
- Corrections are welcome: please open an issue.

## Statement

Let u and v be positive integers with no common factor. Let P_n(u,v) be the fraction of permutations p of {1, ..., n} for which the numbers u p(i) - v i are pairwise distinct.

For a density g on the unit square (extended by zero outside it) put

$$(T_{u,v}g)(s)=\frac1u\int_0^1 g\Bigl(x,\frac{s+vx}{u}\Bigr)\thinspace dx,\qquad -v\le s\le u,$$

$$\Phi_{u,v}(g)=-\iint g\log g\thinspace dx\thinspace dy-1-\int_{-v}^{u}\bigl(1-T_{u,v}g\bigr)\log\bigl(1-T_{u,v}g\bigr)\thinspace ds,$$

and let $V_{u,v}$ be the supremum of $\Phi_{u,v}(g)$ over nonnegative densities g whose two coordinate marginals both equal 1 and which satisfy $T_{u,v}g\le 1$ almost everywhere. Logs are natural and $0\log 0=0$.

**Theorem.** For every such pair (u, v),

$$\lim_{n\to\infty}\frac1n\log P_n(u,v)=V_{u,v}.$$

For (u, v) = (2, 1) this is Theorem 1.1 of the main paper. The counts for (u, v) and (v, u) are equal (replace p by its inverse), and changing the sign of one coefficient does not change the count (reverse the order of the positions), so the theorem covers every rule a p(i) + b i with nonzero integers a, b after dividing out a common factor.

**The case p(i) - i (OEIS A099152).** Writing a(n) for the number of permutations of {1, ..., n} with all p(i) - i distinct, the limit of (a(n)/n!)^(1/n) exists and equals rho = exp(V_{1,1}), with

    0.65545318586834740913932260911750 < rho < 0.65545318586834740913932260922910

so rho = 0.655453185868347409139322609...

## What is not claimed

- Any formula of the form a(n) ~ C n! rho^n, any constant C, or any bound for a particular n. The theorem block at the top of `notes/13-slopes.md` also asserts such a formula (its equation (54)) and refers to a Section 14. Neither was reviewed, and neither is claimed here.
- Sections 13.2 and 13.3 of `notes/13-slopes.md`, which were not reviewed.
- A new method. The argument is the one in the main paper, which follows Simkin's variational scheme for the n-queens problem (arXiv:2107.13460) with Luria's entropy bound. Simkin's closing remarks suggest that the method could plausibly apply to the semi-queens variant.

## How the proof differs from the main paper

The proof is Section 13.1 of [notes/13-slopes.md](notes/13-slopes.md). It is written as a list of changes to Sections 2 to 5 of the main argument (the `notes/` folder at the top of this repository):

- **Upper bound.** There are (u + v) n score labels, of which n are used, so the entropy argument uses (u + v - 1) n auxiliary rows instead of 2n. The smoothing kernel comes from u U - v W instead of 2U - W.
- **Interior approximation.** For max(u, v) at least 2, mixing with the uniform density leaves spare room on every score line, as in the main paper. For p(i) - i it does not: the uniform density fills the central score line completely. The proof mixes instead with

  $$g_0(x,y)=1-\tfrac12(2x-1)(2y-1),\qquad (T_{1,1}g_0)(s)=\tfrac56-\tfrac{|s|}2-\tfrac{|s|^3}3\le\tfrac56 ,$$

  which has both marginals equal to 1 and leaves at least 1/6 of every score line free.
- **Lower bound.** The counting lemma of the main argument is stated for an abstract labelling of the cells: no label repeats in a row or a column, there are O(n) labels, and the target weights are bounded above and below with spare room on every label. Both referees checked that its proof uses nothing else about the labels.

## Numerical values

`certificate/code/rate_check.py` verifies, in exact rational arithmetic, a stored trial solution for each pair and prints an enclosure of exp(V_{u,v}). The digits below are those on which the two ends of each enclosure agree, cut to 20 places.

| (u, v) | exp(V) | | (u, v) | exp(V) |
|---|---|---|---|---|
| (1, 1) | 0.65545318586834740913 | | (7, 4) | 0.94176720984985721655 |
| (2, 1) | 0.78469005456106745764 | | (7, 5) | 0.94530447172647787597 |
| (3, 1) | 0.84799534524118890395 | | (7, 6) | 0.94880719272028596989 |
| (3, 2) | 0.86850075101116983927 | | (8, 1) | 0.93948239469129138891 |
| (4, 1) | 0.88309662006112155892 | | (8, 3) | 0.94485574972666035694 |
| (4, 3) | 0.90546449050999042316 | | (8, 5) | 0.95024972883400212771 |
| (5, 1) | 0.90513440386537312079 | | (8, 7) | 0.95560543817489364549 |
| (5, 2) | 0.91216887147483708486 | | (9, 1) | 0.94600779094805541970 |
| (5, 3) | 0.91923544567426872057 | | (9, 2) | 0.94811997120129060785 |
| (5, 4) | 0.92624877130048962544 | | (9, 4) | 0.95235558285687382167 |
| (6, 1) | 0.92021277275552913228 | | (9, 5) | 0.95447835052503537829 |
| (6, 5) | 0.93955857778520156457 | | (9, 7) | 0.95871491286129569802 |
| (7, 1) | 0.93116732618619223878 | | (9, 8) | 0.96081226910491374504 |
| (7, 2) | 0.93469077193701581260 | | (10, 1) | 0.95126444040028721491 |
| (7, 3) | 0.93822477109069908060 | | (10, 3) | 0.95467836721101142129 |
| | | | (10, 7) | 0.96152884969983678561 |
| | | | (10, 9) | 0.96492743185665990089 |

How far each value has been checked:

- **(1, 1):** each referee wrote an exact-arithmetic checker of their own, sharing no code with the one here, and reproduced the enclosure. Each also solved the optimisation problem from scratch in floating point and got the same value to 13 or more digits.
- **(2, 1):** agrees with the separate certificate of the main paper to 40 digits.
- **All other pairs:** the checker here was re-run and reproduces the recorded output exactly, and one referee checked its formulas against the definitions. No independent recomputation was done.

To re-run (Python 3.9 or newer, standard library only, about 15 seconds):

    python slopes/certificate/code/rate_check.py slopes/certificate/data/rates.json

The output should equal `certificate/data/rate-check.txt`. Add `--only 1,1` for a single pair.

## Consistency with the published terms of A099152

With P_n = a(n)/n! from the 23 published terms, the two-step ratio sqrt(P_n / P_(n-2)) is 0.65594, 0.65592, 0.65589, 0.65584, 0.65580 for n = 18, ..., 22, decreasing slowly toward the claimed 0.65545. One referee estimates that the terms support the value to about four digits and no further. The same referee also tested, for every n from 2 to 12 by complete enumeration, two inequalities that the upper-bound proof asserts for every n; both held.

## Known gaps

1. **Presentation.** Section 13.1 is a list of changes to another proof. Several routine restatements are left to the reader (the constants after mixing with g_0, the existence of a valid permutation, a lower-order error term for the auxiliary rows). The referees checked each one and list them. A self-contained write-up of the p(i) - i case now exists as the certXiv paper named above; there is none for general (u, v).
2. **Material given to the referees.** The copy handed to the referees left out two helper modules of the checker (`certify.py`, `edge.py`) and the note containing an identity the error bound relies on (`notes/06b-corner.md`, equation (21a)). That was an omission in the hand-off, not in the original material, and the files are included here. Both referees worked around it independently: each re-derived the identity and proved it, and each wrote a separate checker. `certificate/data/rerun-output.txt` is the output of a later re-run with the complete file set; it equals the recorded output.
3. **No machine check** of the statement for general (u, v) or of any numerical value beyond the coarse bounds above, and no human referee. Only the limit statement for p(i) - i (and for 2p(i) - i) is formalized.

## Contents

| Path | What it is |
|---|---|
| `notes/13-slopes.md` | The proof (Section 13.1 only is claimed). Unedited, as the referees read it. |
| `notes/13c-rate-table.md` | How the numerical enclosures are obtained. Unedited, as the referees read it. |
| `notes/06b-corner.md` | The identity (21a) used by the error bound. Not seen by the referees, who re-derived it. |
| `certificate/code/` | `rate_check.py` (the exact verifier), its helpers `certify.py` and `edge.py`, and `rate_project.py` (generator of trial solutions; not part of the proof). |
| `certificate/data/rates.json` | The stored rational trial solutions. |
| `certificate/data/rate-check.txt` | Output recorded by the author of the certificate. |
| `certificate/data/rerun-output.txt` | Output of an independent re-run. |
| `reviews/` | The two referee reports and the scripts the referees wrote. The reports call this material `slope-snapshot/`. |
| `data/A099152-terms.txt` | The published terms a(0), ..., a(22) of A099152. |
