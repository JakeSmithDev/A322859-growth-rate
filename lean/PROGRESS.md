# Progress log: Lean formalization of the growth rates of A322859 and A099152

Toolchain: Lean 4.36.0, Mathlib v4.36.0. Build with `lake build` (the file
`A322859/Audit.lean` prints the axioms each key theorem depends on). Do not use `lake clean`
(with this Lake version it also deletes the compiled Mathlib; restore with
`lake exe cache get`).

Last updated: 12 December 2026, after the slope-1 session.

## Status summary

| Theorem | State | `sorry` count |
|---|---|---|
| Rule `2p(i) - i` (A322859): `main_theorem`, `log (P n) / n → V` | done (statement unchanged) | 0 |
| Rule `p(i) - i` (A099152): `main_theorem11`, `log (P1 n) / n → V11` | done | 0 |

| Part | State |
|---|---|
| A322859, milestones 1 to 3 (statement, upper bound, lower bound) | done |
| A322859, 4a: `Phi(1) = -1/4` | done |
| A322859, 4b: numerical enclosure of V | partial: `-1/4 ≤ V ≤ -0.2376` only |
| A099152: statement, pinned values a1(0..8), well-posedness | done |
| A099152: upper bound `upper_bound11` | done |
| A099152: lower bound `lower_bound11` | done |
| A099152: `Phi11(1) = -1/2`, `-1/2 ≤ V11 ≤ -0.4085` | done |
| General coprime `(u, v)` (notes-slope, Section 13.1 in full) | not attempted |

The whole project (59 files under `A322859/`, about 21,200 lines) builds from scratch with no `sorry`, no
`axiom`, no `native_decide` and no `set_option`. After deleting all project build outputs,
`lake build` reports

    'A322859.main_theorem' depends on axioms: [propext, Classical.choice, Quot.sound]
    'A322859.main_theorem11' depends on axioms: [propext, Classical.choice, Quot.sound]

and the same three axioms for every other theorem listed in `A322859/Audit.lean` (47
theorems).

`A322859/Defs.lean` and `A322859/Statement.lean` have not changed since they were first
committed, so `main_theorem` is the statement described in `STATEMENT.md`. The slope-1
definitions are in their own file `A322859/Slope1/Defs.lean`.

## What still needs a human

- **The two statements.** Lean checks the proofs, not that the statements are the intended
  ones. Read `A322859/Defs.lean` + `A322859/Statement.lean` and `A322859/Slope1/Defs.lean` +
  `A322859/Slope1/Statement.lean` against `STATEMENT.md`.
- **The numerical values.** Only `-1/4 ≤ V ≤ -0.2376` and `-1/2 ≤ V11 ≤ -0.4085` are
  formalized. The values `V ≈ -0.242466474` (notes, Section 6) and `V11 ≈ -0.4224`
  (`e^{V11} ≈ 0.655453`, notes-slope, `13c-rate-table.md`) are NOT formally verified.
- Two remarks in `STATEMENT.md` are argued in prose and not formalized: the 0-based / 1-based
  reindexing (the checked values a(0..8), a1(0..8) are the evidence), and the equivalence of
  "marginals equal to 1 almost everywhere" with "for every x".
- No human has read the Lean code. It was written by Claude (a coordinator and parallel
  workers, one file each); the evidence that it is right is the Lean kernel check.

## Rule 2p(i) - i (A322859)

### Milestone 1: statement (done)

- `A322859/Defs.lean`: `score`, `a`, `P`, `xlogx`, `unitSquare`, `T`, `Feasible`,
  `FiniteEntropy`, `Phi`, `PhiValues`, `V`.
- `A322859/Statement.lean`: `main_theorem`, proved from `upper_bound` and `lower_bound`.
- `A322859/Values.lean`: `a_eq_count` (the definition equals a backtracking counter, for all
  n) and `a_zero` ... `a_eight` (1, 1, 2, 4, 14, 52, 256, 1396, 9064) by `decide +kernel`.
- `A322859/WellPosed.lean`: `a_pos`, `P_pos`, `feasible_uniformDensity`,
  `PhiValues_nonempty`, `Phi_le_three`, `PhiValues_bddAbove`, `isLUB_V`.
- `STATEMENT.md`: plain-language explanation of every definition.

### Milestone 2: upper bound (done)

Main theorem: `upper_bound` in `A322859/UpperBound.lean`:
`∀ ε > 0, ∀ᶠ n in atTop, Real.log (P n) / n ≤ V + ε`.

| File | Content (notes section) | Main theorems |
|---|---|---|
| `Upper/Basic.lean` | shared definitions | `validPerms`, `cellProb`, `labelWeight`, `expSum` |
| `Upper/Exposure.lean` | abstract exposure inequality (2.1, 2.2); rule-independent | `subadditivity`, `exposure_inequality` |
| `Upper/CellProb.lean` | marginals of a random valid permutation | `cellProb_row_sum`, `cellProb_col_sum`, `labelWeight_cellProb_le_one` |
| `Upper/Discrete.lean` | exposure with `2n` auxiliary rows (2, 2.2) | `log_a_le`, `entropy_bound_discrete` |
| `Upper/Analysis.lean` | integrals and factorial bounds (2.1, 2.2); rule-independent | `expSum_le`, `integral_log_sq_le`, `integral_log_lin_le`, `log_factorial_ge`, `entropy_le_of_max` |
| `Upper/Continuum.lean` | comparison with the continuum (2.3) | `discrete_value_le_V` |
| `UpperBound.lean` | assembly, inequalities (3) and (4) | `log_P_le`, `sum_rowMax_le`, `upper_bound` |

### Milestone 3: lower bound (done)

Main theorem: `lower_bound` in `A322859/LowerBound.lean`:
`∀ ε > 0, ∀ᶠ n in atTop, V - ε ≤ Real.log (P n) / n`.

| File | Content (notes section) | Main theorems |
|---|---|---|
| `Lower/Basic.lean` | shared definitions | `GoodTarget`, `BoardTarget`, `cellWeight` |
| `Lower/Geometry.lean` | the operator `T` (1) | `measurable_T`, `integral_T`, `integral_abs_T_le`, `T_add_ae`, ... |
| `Lower/ApproxMix.lean` | mixing with the uniform density (3) | `exists_interior` |
| `Lower/ApproxTrunc.lean` | truncation with uniform marginals (3) | `exists_bounded` |
| `Lower/ApproxSmooth.lean` | smoothing by wrapped translates (3) | `exists_lipschitz` |
| `Lower/Approx.lean` | Section 3 lemma | `exists_goodTarget` |
| `Lower/DiscretizeBoard.lean` | fractional weights (3.1); rule-independent (`BoardTarget`) | `cellWeight_lower/upper/row_sum/col_sum`, `tendsto_board` |
| `Lower/DiscretizeScore.lean` | estimate (6) and (7) (3.1) | `labelWeight_cellWeight_approx`, `labelWeight_cellWeight_le`, `tendsto_score` |
| `Lower/Process.lean` | finite processes, Azuma (13) (4.3); rule-independent | `TreeProcess.azuma`, `prob_le_card_mul`, ... |
| `Lower/Tracking.lean` | abstract concentration (4.3, 5.1); rule-independent | `TreeProcess.tracking`, `TreeProcess.linear_recursion` |
| `Lower/Greedy/Defs.lean` | label rules and the greedy process (4.1) | `LabelRule`, definitions |
| `Lower/Greedy/Basic.lean` | identity (9), estimate (10) (4.1, 4.2) | `Z_bounds`, `taken_row/col/lbl`, `greedyP_le`, ... |
| `Lower/Greedy/DriftRow.lean`, `DriftCol.lean`, `DriftLbl.lean`, `DriftW.lean` | one-step estimates (11), (12) (4.2) | `drift_Drow`, `drift_Dcol`, `drift_Dlbl`, `drift_Wc` |
| `Lower/Greedy/Events.lean` | the tracking event (14) | `TrackOK` |
| `Lower/Greedy/ProbTrack.lean` | simultaneous concentration (14) (4.3) | `prob_track` |
| `Lower/Greedy/Cand.lean` | candidates, inequality (15) (5.1) | `cand_drift` |
| `Lower/Greedy/ProbCand.lean` | linearly many candidates (16) (5.1) | `prob_cand` |
| `Lower/Greedy/Switch.lean` | completion by switches (5.1) | `switch_count` |
| `Lower/Greedy/PathProb.lean` | path probability (5.2) | `log_pathProb_le`, `refC_le` |
| `Lower/Greedy/ProbPathsum.lean` | concentration of the path sum (17) (5.2) | `prob_pathsum` |
| `Lower/Counting.lean` | counting lemma (8) (5.2), for every label rule | `counting_lemma_rule`, `rule21`, `counting_lemma` |
| `LowerBound.lean` | assembly (5.3) | `log_factorial_le`, `lower_bound` |

**Change in the slope-1 session: the counting lemma is now rule-independent.** The files in
`Lower/Greedy/` and `Lower/Counting.lean` used the label `2j - i` directly. They now work
with a class

    class LabelRule (n : ℕ) where
      lab : Fin n × Fin n → ℤ
      inj_right : ∀ i, Function.Injective fun j => lab (i, j)   -- distinct along each row
      inj_left  : ∀ j, Function.Injective fun i => lab (i, j)   -- distinct along each column
      mem_Icc   : ∀ e, lab e ∈ Finset.Icc (-(n : ℤ)) (2 * (n : ℤ) - 1)   -- at most 3n labels

and `counting_lemma_rule` proves inequality (8) for every such rule, with a threshold `N`
depending only on `b, B, γ, ε` (not on the rule). The proofs needed no new idea: the label
was unfolded in only five places, all of them injectivity along a row or a column or the range
of the labels. `counting_lemma` (same statement as before) is the instance `rule21`
(`lab (i, j) = 2j - i`), and `counting_lemma11` is the instance `rule11`
(`lab (i, j) = j - i`). The other change to existing files is `BoardTarget` in
`Lower/Basic.lean`: the lemmas of `Lower/DiscretizeBoard.lean` only use measurability,
nonnegativity, the marginals, the bounds and the Lipschitz property of the target, so they are
now stated for a `BoardTarget` and serve both rules.

### Milestone 4: value of V (partial)

- `A322859/Value/Uniform.lean`: `T_uniformDensity` (explicit tent function),
  `Phi_uniformDensity : Phi uniformDensity = -1/4`, `neg_quarter_le_V : -1/4 ≤ V`.
- `A322859/Value/Dual.lean`: weak duality (Section 6.1) with the simplest dual pair
  (`A = 5/3`, `B = 1`, `H = 1/(1 + (5/3) K)`):
  `V_le_dual : V ≤ -3 + log (3/5) + (27/5) log (11/6)` and `V_le_decimal : V ≤ -0.2376`.
- Not done: the Galerkin certificate of Sections 6.2 to 6.4 and the sharp enclosure of V.
  Blocker: the rational witness and the verifier are not in this project. Next step: add
  `data/witness.json`, then formalize the repair inequality (21) and the polynomial range
  and series bounds of Section 6.4.

## Rule p(i) - i (A099152): notes-slope, Section 13.1, case u = v = 1 (done)

Main theorem: `main_theorem11` in `A322859/Slope1/Statement.lean`:
`Tendsto (fun n => Real.log (P1 n) / n) atTop (𝓝 V11)`.

Route taken: the `(1, 1)` case is proved directly. Everything rule-independent is reused
(`Upper/Exposure.lean`, `Upper/Analysis.lean`, `Lower/Process.lean`, `Lower/Tracking.lean`,
`Lower/DiscretizeBoard.lean`, the whole of `Lower/Greedy/` and `counting_lemma_rule`, the
step-function lemmas of `Upper/Continuum.lean`, the generic backtracking counter of
`Values.lean`). The files that depend on the operator `T` were adapted to `T11`, each from its
`2p(i) - i` counterpart. The general coprime `(u, v)` statement was not attempted (see below).

| File | Content | Main theorems |
|---|---|---|
| `Slope1/Defs.lean` | definitions | `score1`, `a1`, `P1`, `T11`, `Feasible11`, `Phi11`, `PhiValues11`, `V11` |
| `Slope1/Statement.lean` | the theorem | `main_theorem11` |
| `Slope1/Values.lean` | pinned values | `a1_eq_count1`, `a1_zero` ... `a1_eight` (1, 1, 1, 3, 7, 23, 83, 405, 2113) by `decide +kernel` |
| `Slope1/WellPosed.lean` | well-posedness | `a1_pos`, `feasible11_uniformDensity`, `Phi11_le_two`, `isLUB_V11` |
| `Slope1/Value/Uniform.lean` | uniform test | `T11_uniformDensity`, `Phi11_uniformDensity : Phi11 uniformDensity = -1/2`, `neg_half_le_V11` |
| `Slope1/Value/Dual.lean` | weak duality, simplest dual pair (`A = 5/2`, `B = 1`) | `V11_le_dual`, `V11_le_decimal : V11 ≤ -0.4085` |
| `Slope1/Upper/Basic.lean`, `CellProb.lean` | marginals of a random valid permutation | `validPerms1`, `cellProb1`, `labelWeight1`, `labelWeight1_cellProb1_le_one` |
| `Slope1/Upper/Discrete.lean` | exposure with `n` auxiliary rows | `log_a1_le`, `entropy_bound_discrete1` |
| `Slope1/Upper/Continuum.lean` | comparison with the continuum, triangle kernel | `discrete_value_le_V11` |
| `Slope1/UpperBound.lean` | assembly | `log_P1_le`, `upper_bound11` |
| `Slope1/Lower/Basic.lean` | targets | `GoodTarget11`, `GoodTarget11.board` |
| `Slope1/Lower/Geometry.lean` | the operator `T11` | `measurable_T11`, `integral_T11`, `integral_abs_T11_le`, `T11_add_ae`, ... |
| `Slope1/Lower/ApproxMix.lean` | mixing with `g₀ = 1 - (1/2)(2x-1)(2y-1)` | `tiltDensity_bounds`, `T11_tiltDensity`, `T11_tiltDensity_le`, `feasible11_tiltDensity`, `exists_interior11` |
| `Slope1/Lower/ApproxTrunc.lean` | truncation with uniform marginals | `exists_bounded11` |
| `Slope1/Lower/ApproxSmooth.lean` | smoothing by wrapped translates | `exists_lipschitz11` |
| `Slope1/Lower/Approx.lean` | interior approximation | `exists_goodTarget11` |
| `Slope1/Lower/DiscretizeScore.lean` | label weights | `labelWeight1_cellWeight_approx`, `labelWeight1_cellWeight_le`, `tendsto_score11` |
| `Slope1/Lower/Counting.lean` | the rule `j - i` | `rule11`, `counting_lemma11` |
| `Slope1/LowerBound.lean` | assembly | `lower_bound11` |

### The points of Section 13.1 that differ from the 2p(i) - i case, as checked

Each item below is a claim of the notes that the formal proof depends on, with the theorem
that verifies it. All were confirmed; none needed repair.

1. **Labels and auxiliary rows.** `p(i) - i` takes values in `{-(n-1), …, n-1}`. With the
   label set `{-n, …, n-1}` (`2n` labels) there are `n` vacant labels and `n` auxiliary rows.
   The exposure inequality becomes
   `log a1(n) + log n! ≤ -∑ φ(p_ij) + n log n - ∑_k φ(1 - λ_k) + ∑_i expSum M (m_i) 2 + n expSum M (1/n) 1`
   (`entropy_bound_discrete1`): `(2n)!` becomes `n!`, `2n log(2n)` becomes `n log n`, and the
   bound on the marginal of an auxiliary row is `1/n`. Real rows are blocked by two other rows
   and auxiliary rows by one, as before. In the bookkeeping `log n! ≥ n log n - n` is used
   twice (`log_P1_le`), and the constant `-1` of the functional comes out as in the notes.
2. **The kernel.** The cell noise `U - W` has the triangle density `K(z) = max (1 - |z|) 0`.
   Its integer translates sum to `1` at every real `z`, with no shift
   (`Continuum1.sum_triKernel`), and
   `∫₀¹ 1_{cell i}(x) 1_{cell j}(s + x) dx = (1/n) K(n s - (j - i))`
   (`Continuum1.integral_cell_kernel1`). So `T11 g = ∑_k λ_k K(n s - k)` for the
   piecewise-constant density, and Jensen gives `discrete_value_le_V11`. The label `-n` of the
   summation range carries no weight and contributes `φ(1) = 0`.
3. **Interior approximation.** For slope 1 the uniform density has score density `1 - |s|`
   (`T11_uniformDensity`), equal to `1` at `s = 0`, so it gives no slack. For
   `g₀(x, y) = 1 - (1/2)(2x - 1)(2y - 1)` (`tiltDensity`):
   - `1/2 ≤ g₀ ≤ 3/2` on the unit square (`tiltDensity_bounds`);
   - both marginals are `1`, for every `x` and every `y` (`ApproxMix1.tiltDensity_marginal_fst/snd`);
   - `T11 g₀ (s) = 5/6 - |s|/2 - |s|³/3` for `|s| ≤ 1` (`T11_tiltDensity`), by direct
     integration on both sides of `0`;
   - `T11 g₀ ≤ 5/6` everywhere, slack `1/6` (`T11_tiltDensity_le`, `feasible11_tiltDensity`);
   - the concavity step: `(1 - t) Φ₁₁(g) + t Φ₁₁(g₀) ≤ Φ₁₁((1 - t) g + t g₀)`
     (`ApproxMix1.Phi11_mix_ge`), with `Φ₁₁(g₀) ≥ -2`; the mixture is `≥ t/2` and has
     `T11 ≤ 1 - t/6` almost everywhere.
   Truncation: the marginal repairs add at most `d + d` to the line integral
   (`ApproxTrunc1.T11_rowF_le`, `T11_colF_le`; the notes' `d/u + d/v`). Smoothing: a shift
   `(a, c)` moves the score density to `s + a - c`, and the wrapping error on a section is at
   most `2B(a + c)` (`ApproxSmooth1.T11_window_compare`; the notes' `2B(a/u + c/v)`), so
   `|T11 (smooth θ u) - fbar| ≤ 4Bθ`.
4. **Discretisation of the label weights for u = 1.** Every row meets the score line
   `j - i = k` in exactly one cell (no parity class), and for `x` in the strip of row `i` the
   point `(x, x + k/n)` lies on the diagonal of the closed cell `(i, i + k)`. Hence
   `|λ_k - T11 g (k/n)| ≤ 2L/n` with no endpoint error at all
   (`DiscretizeScore1.labelWeight1_approx_aux`), which is sharper than the `O(1/n)` endpoint
   errors allowed in the notes. The parity argument of the `2p(i) - i` file is not needed.
5. **The counting lemma.** The notes say that (8) only assumes `O(n)` labels, distinctness in
   each row and column, bounded positive weights on the `1/n` scale and positive label slack.
   This is now a theorem: `counting_lemma_rule` (see the change described under Milestone 3).

### Not done for general slopes

- **General coprime `(u, v)`** (the full statement (53)). The counting lemma is ready for it
  except for the label window: `LabelRule` fixes the window `[-n, 2n - 1]` (`3n` integers),
  which contains the labels `uj - vi` only for `u + v ≤ 3`; for larger `u + v` the window and
  the union bounds over labels have to be parametrized by `u + v`. The rest (kernel of
  `uU - vW`, the residue classes modulo `u` in the label weights, the exchange of `u` and `v`
  by inverting the permutation, the constants `1/u`, `1/v` in Section 3) would have to be
  redone with symbolic `u, v`; the existing files hard-code `2` and `1`. This was judged not
  cheap and was left out.
- The prefactor statement (54) and Sections 13.2 onwards.
- The numerical value of `V11`.

## Deviations from the written proof

All are reorganisations for the finite setting; none changes a statement. They apply to both
rules.

- Section 2.2: the independent continuous clocks are replaced by independent clocks on a
  finite grid `{0, …, M-1}` with ties broken by a fixed order of the rows. The resulting
  Riemann sum is compared with the integral (`expSum_le`) and `M → ∞` is taken at the end
  (`entropy_bound_integral`, `entropy_bound_integral1`).
- Section 2.2: the bound `∫₀¹ log(u² + m) du ≤ -2 + (3 + log 2)√m` is replaced by
  `≤ -2 + 5√m`, obtained from the explicit antiderivative.
- Section 3: in the smoothing step the vacancy integrals are compared on the score interval
  directly, and the truncation step uses `log(M+2) ≤ 2 log M`.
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
- Section 13.1 (slope 1): the mixture weight `t` is reported as `δ = t/3`, so that the three
  steps of the interior approximation have the same shape as for `2p(i) - i`
  (`δ ≤ g`, `T11 g ≤ 1 - δ/2`).

## Gaps or errors found in the written proof

None, in Sections 2 to 5 and in Section 13.1 for `u = v = 1`. No step of the written argument
had to be repaired. Observations:

- In the estimates (12) the increment bounds hold for every cell, not only for cells of
  positive probability.
- Section 13.1, lower bound, `u = 1`: the label weights have no endpoint error
  (`2L/n` exactly as described in item 4 above).
- Section 13.1 for general `(u, v)` was not checked beyond the case `u = v = 1`.
