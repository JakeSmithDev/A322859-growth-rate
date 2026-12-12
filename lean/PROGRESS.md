# Progress log: Lean formalization of the A322859 growth rate

Toolchain: Lean 4.36.0, Mathlib v4.36.0. Build with `lake build` (the file
`A322859/Audit.lean` prints the axioms each key theorem depends on).

Last updated: 12 December 2026, end of the overnight session.

## Status summary

| Milestone | State | `sorry` count |
|---|---|---|
| 1. Statement, pinned values, well-posedness | done | 0 |
| 2. Upper bound `limsup (1/n) log P_n ≤ V` | done | 0 |
| 3. Lower bound `liminf (1/n) log P_n ≥ V` | done | 0 |
| 4a. `Phi(1) = -1/4` | done | 0 |
| 4b. Numerical enclosure of V (notes, Section 6) | partial: `-1/4 ≤ V ≤ -0.2376` only | 0 |

The whole project (39 files, about 15,100 lines) builds from scratch with no `sorry`, no
`axiom` and no `native_decide`. After deleting all project build outputs, `lake build` reports

    'A322859.main_theorem' depends on axioms: [propext, Classical.choice, Quot.sound]

and the same three axioms for every other theorem listed in `A322859/Audit.lean`
(`a_eq_count`, `a_zero` ... `a_eight`, `a_pos`, `isLUB_V`, `Phi_uniformDensity`,
`neg_quarter_le_V`, `V_le_decimal`, `upper_bound`, `exists_goodTarget`, `tendsto_board`,
`tendsto_score`, `counting_lemma`, `lower_bound`).

`A322859/Defs.lean` has not changed since the first commit (milestone 1), so the statement
proved is the one described in `STATEMENT.md`.

## What still needs a human

- **The statement.** Lean checks the proof, not that the statement is the intended one. Read
  `A322859/Defs.lean` and the statement of `main_theorem` in `A322859/Statement.lean`
  against `STATEMENT.md`.
- **The numerical value of V.** Only `-1/4 ≤ V ≤ -0.2376` is formalized. The value
  `V ≈ -0.242466474` and the 27-digit enclosure of the notes (Section 6.4) are NOT formally
  verified here: the certificate files (`data/witness.json`, `code/certify.py`) are not in this
  project.
- Two remarks in `STATEMENT.md` are argued in prose and not formalized: the 0-based / 1-based
  reindexing (the checked values a(0..8) are the evidence), and the equivalence of "marginals
  equal to 1 almost everywhere" with "for every x".

## Milestone 1: statement (done)

- `A322859/Defs.lean`: `score`, `a`, `P`, `xlogx`, `unitSquare`, `T`, `Feasible`,
  `FiniteEntropy`, `Phi`, `PhiValues`, `V`.
- `A322859/Statement.lean`: `main_theorem`, proved from `upper_bound` and `lower_bound`.
- `A322859/Values.lean`: `a_eq_count` (the definition equals a backtracking counter, for all
  n) and `a_zero` ... `a_eight` (1, 1, 2, 4, 14, 52, 256, 1396, 9064) by `decide +kernel`.
- `A322859/WellPosed.lean`: `a_pos`, `P_pos`, `feasible_uniformDensity`,
  `PhiValues_nonempty`, `Phi_le_three`, `PhiValues_bddAbove`, `isLUB_V`.
- `STATEMENT.md`: plain-language explanation of every definition.

## Milestone 2: upper bound (done)

Main theorem: `upper_bound` in `A322859/UpperBound.lean`:
`∀ ε > 0, ∀ᶠ n in atTop, Real.log (P n) / n ≤ V + ε`.

| File | Content (notes section) | Main theorems |
|---|---|---|
| `Upper/Basic.lean` | shared definitions | `validPerms`, `cellProb`, `labelWeight`, `expSum` |
| `Upper/Exposure.lean` | abstract exposure inequality (2.1, 2.2) | `subadditivity`, `exposure_inequality` |
| `Upper/CellProb.lean` | marginals of a random valid permutation | `cellProb_row_sum`, `cellProb_col_sum`, `labelWeight_cellProb_le_one` |
| `Upper/Discrete.lean` | exposure with `2n` auxiliary rows (2, 2.2) | `log_a_le`, `entropy_bound_discrete` |
| `Upper/Analysis.lean` | integrals and factorial bounds (2.1, 2.2) | `expSum_le`, `integral_log_sq_le`, `integral_log_lin_le`, `log_factorial_ge`, `entropy_le_of_max` |
| `Upper/Continuum.lean` | comparison with the continuum (2.3) | `discrete_value_le_V` |
| `UpperBound.lean` | assembly, inequalities (3) and (4) | `log_P_le`, `sum_rowMax_le`, `upper_bound` |

## Milestone 3: lower bound (done)

Main theorem: `lower_bound` in `A322859/LowerBound.lean`:
`∀ ε > 0, ∀ᶠ n in atTop, V - ε ≤ Real.log (P n) / n`.

| File | Content (notes section) | Main theorems |
|---|---|---|
| `Lower/Basic.lean` | shared definitions | `GoodTarget`, `cellWeight` |
| `Lower/Geometry.lean` | the operator `T` (1) | `measurable_T`, `integral_T`, `integral_abs_T_le`, `T_add_ae`, ... |
| `Lower/ApproxMix.lean` | mixing with the uniform density (3) | `exists_interior` |
| `Lower/ApproxTrunc.lean` | truncation with uniform marginals (3) | `exists_bounded` |
| `Lower/ApproxSmooth.lean` | smoothing by wrapped translates (3) | `exists_lipschitz` |
| `Lower/Approx.lean` | Section 3 lemma | `exists_goodTarget` |
| `Lower/DiscretizeBoard.lean` | fractional weights (3.1) | `cellWeight_lower/upper/row_sum/col_sum`, `tendsto_board` |
| `Lower/DiscretizeScore.lean` | estimate (6) and (7) (3.1) | `labelWeight_cellWeight_approx`, `labelWeight_cellWeight_le`, `tendsto_score` |
| `Lower/Process.lean` | finite processes, Azuma (13) (4.3) | `TreeProcess.azuma`, `prob_le_card_mul`, ... |
| `Lower/Tracking.lean` | abstract concentration (4.3, 5.1) | `TreeProcess.tracking`, `TreeProcess.linear_recursion` |
| `Lower/Greedy/Defs.lean` | the greedy process (4.1) | definitions only |
| `Lower/Greedy/Basic.lean` | identity (9), estimate (10) (4.1, 4.2) | `Z_bounds`, `taken_row/col/lbl`, `greedyP_le`, ... |
| `Lower/Greedy/DriftRow.lean`, `DriftCol.lean`, `DriftLbl.lean`, `DriftW.lean` | one-step estimates (11), (12) (4.2) | `drift_Drow`, `drift_Dcol`, `drift_Dlbl`, `drift_Wc` |
| `Lower/Greedy/Events.lean` | the tracking event (14) | `TrackOK` |
| `Lower/Greedy/ProbTrack.lean` | simultaneous concentration (14) (4.3) | `prob_track` |
| `Lower/Greedy/Cand.lean` | candidates, inequality (15) (5.1) | `cand_drift` |
| `Lower/Greedy/ProbCand.lean` | linearly many candidates (16) (5.1) | `prob_cand` |
| `Lower/Greedy/Switch.lean` | completion by switches (5.1) | `switch_count` |
| `Lower/Greedy/PathProb.lean` | path probability (5.2) | `log_pathProb_le`, `refC_le` |
| `Lower/Greedy/ProbPathsum.lean` | concentration of the path sum (17) (5.2) | `prob_pathsum` |
| `Lower/Counting.lean` | counting lemma (8) (5.2) | `counting_lemma` |
| `LowerBound.lean` | assembly (5.3) | `log_factorial_le`, `lower_bound` |

## Milestone 4: value of V (partial)

- `A322859/Value/Uniform.lean`: `T_uniformDensity` (explicit tent function),
  `Phi_uniformDensity : Phi uniformDensity = -1/4`, `neg_quarter_le_V : -1/4 ≤ V`.
- `A322859/Value/Dual.lean`: weak duality (Section 6.1) with the simplest dual pair
  (`A = 5/3`, `B = 1`, `H = 1/(1 + (5/3) K)`):
  `V_le_dual : V ≤ -3 + log (3/5) + (27/5) log (11/6)` and `V_le_decimal : V ≤ -0.2376`.
- Not done: the Galerkin certificate of Sections 6.2 to 6.4 and the sharp enclosure of V.
  Blocker: the rational witness and the verifier are not in this project. Next step: add
  `data/witness.json`, then formalize the repair inequality (21) and the polynomial range
  and series bounds of Section 6.4.

## Deviations from the written proof

All are reorganisations for the finite setting; none changes the statement.

- Section 2.2: the independent continuous clocks are replaced by independent clocks on a
  finite grid `{0, …, M-1}` with ties broken by a fixed order of the rows. The resulting
  Riemann sum is compared with the integral (`expSum_le`) and `M → ∞` is taken at the end
  (`entropy_bound_integral`).
- Section 2.2: the bound `∫₀¹ log(u² + m) du ≤ -2 + (3 + log 2)√m` is replaced by
  `≤ -2 + 5√m`, obtained from the explicit antiderivative.
- Section 3: in the smoothing step the vacancy integrals are compared on `[-1, 2]` directly
  (error `4θ` instead of `3θ`), and the truncation step uses `log(M+2) ≤ 2 log M`.
- Section 4: the process is not stopped. Its transition probabilities are `w_e Y_e / Z` in
  every state where this is a probability vector and uniform otherwise; the martingales are
  stopped instead, and the abstract lemma `tracking` propagates the condition "all degrees
  within 1/2" along the path. The Gronwall-type induction is inside `tracking`.
- Sections 4.3, 5.1, 5.2: the deviations `n^(-1/3)` and `n^(2/3)` used with Azuma are replaced
  in two places by deviations linear in `n` (`prob_cand`, `prob_pathsum`); the tracking bound
  `E_k ≤ n^(-1/4)` is as in the notes.
- Section 5.1: the count of completions is organised as an induction on the number `r` of
  missing cells (`sw_card_S_succ`) instead of an explicit iterated switch map; the undo
  argument is the one of the notes.

## Gaps or errors found in the written proof

None. No step of the written argument had to be repaired: the formal proof follows
Sections 2 to 5 with the reorganisations and changes of constants listed above. One minor
observation:

- In the estimates (12) the increment bounds hold for every cell, not only for cells of
  positive probability.
