import A322859.Slope1.Lower.Geometry
import A322859.Lower.DiscretizeBoard

/-!
Fractional weights on the finite board for the slope-1 rule (the analogue of
`A322859/Lower/DiscretizeScore.lean`; notes-slope, Section 13.1, "Lower bound"): the label
weights `λ_k = ∑_{j - i = k} w_ij` of a good slope-1 target satisfy
`λ_k = (T11 g)(k/n) + O(1/n)` uniformly in `k`, hence `λ_k ≤ 1 - η/2` for all large `n`, and
`(1/n) ∑_k φ(1 - λ_k) → ∫_{-1}^{1} φ(1 - T11 g)`.

For slope 1 the score line `y = x + k/n` meets the row `[i/n, (i+1)/n]` in the diagonal of the
single cell `(i, i + k)` (or outside the unit square, when `i + k ∉ {0, …, n-1}`), so no parity
argument is needed: the weight of that cell and the integral of `g` along that diagonal are both
`1/n` times an average of `g` over the cell.
-/

namespace A322859

open MeasureTheory Set Filter Topology

variable {g : ℝ × ℝ → ℝ} {b B η L : ℝ}

namespace DiscretizeScore1

open scoped Interval

/-! ### Basic facts about a good target -/

theorem B_pos (hg : GoodTarget11 g b B η L) : 0 < B := by
  have h0 : ((0 : ℝ), (0 : ℝ)) ∈ unitSquare := by simp [unitSquare]
  exact lt_of_lt_of_le hg.b_pos ((hg.lower _ h0).trans (hg.upper _ h0))

theorem L_nonneg (hg : GoodTarget11 g b B η L) : 0 ≤ L := board_L_nonneg hg.board

theorem g_nonneg (hg : GoodTarget11 g b B η L) (p : ℝ × ℝ) : 0 ≤ g p := hg.feasible.nonneg p

theorem g_le (hg : GoodTarget11 g b B η L) (p : ℝ × ℝ) : g p ≤ B := by
  by_cases hp : p ∈ unitSquare
  · exact hg.upper p hp
  · rw [hg.feasible.support p hp]
    exact (B_pos hg).le

theorem abs_g_le (hg : GoodTarget11 g b B η L) (p : ℝ × ℝ) : |g p| ≤ B := by
  rw [abs_of_nonneg (g_nonneg hg p)]
  exact g_le hg p

/-! ### The integrand of `T11 g` -/

theorem measurable_line (hg : GoodTarget11 g b B η L) (s : ℝ) :
    Measurable fun x : ℝ => g (x, s + x) :=
  hg.feasible.measurable.comp (measurable_id.prodMk (measurable_const.add measurable_id))

theorem intervalIntegrable_line (hg : GoodTarget11 g b B η L) (s a c : ℝ) :
    IntervalIntegrable (fun x : ℝ => g (x, s + x)) volume a c := by
  rw [intervalIntegrable_iff]
  refine Measure.integrableOn_of_bounded (M := B) ?_ (measurable_line hg s).aestronglyMeasurable
    (Eventually.of_forall fun x => ?_)
  · rw [uIoc]
    exact measure_Ioc_lt_top.ne
  · rw [Real.norm_eq_abs]
    exact abs_g_le hg _

/-- `T11 g s` as the sum of the integrals over the `n` rows `[i/n, (i+1)/n]`. -/
theorem T11_eq_sum (hg : GoodTarget11 g b B η L) {n : ℕ} (hn : 0 < n) (s : ℝ) :
    T11 g s = ∑ i ∈ Finset.range n,
      ∫ x in ((i : ℝ) / n)..((i : ℝ) / n + 1 / n), g (x, s + x) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h := intervalIntegral.sum_integral_adjacent_intervals
    (f := fun x : ℝ => g (x, s + x)) (μ := volume) (a := fun i : ℕ => (i : ℝ) / n) (n := n)
    (fun i _ => intervalIntegrable_line hg _ _ _)
  have e : ∀ i : ℕ, ((i : ℝ) + 1) / n = (i : ℝ) / n + 1 / n := fun i => add_div _ _ _
  simp only [Nat.cast_add, Nat.cast_one, e, Nat.cast_zero, zero_div, div_self hn'.ne'] at h
  unfold T11
  rw [h]

/-! ### One row of the board -/

/-- For `x` in the row `[i/n, (i+1)/n]` the point `(x, x + k/n)` of the score line lies in the
closed cell `(i, j)`, where `j = i + k`. -/
theorem line_mem_cell {n : ℕ} (k : ℤ) (i j : ℕ) (hj : (j : ℤ) - (i : ℤ) = k) {x : ℝ}
    (hx : x ∈ Icc ((i : ℝ) / n) ((i : ℝ) / n + 1 / n)) :
    (x, (k : ℝ) / n + x) ∈ board_cell n i j := by
  have hk : (k : ℝ) = (j : ℝ) - (i : ℝ) := by
    rw [← hj]
    push_cast
    ring
  have e1 : ((i : ℝ) + 1) / n = (i : ℝ) / n + 1 / n := add_div _ _ _
  have e2 : ((j : ℝ) + 1) / n = (j : ℝ) / n + 1 / n := add_div _ _ _
  have e3 : (k : ℝ) / n = (j : ℝ) / n - (i : ℝ) / n := by rw [hk, sub_div]
  obtain ⟨hx1, hx2⟩ := hx
  rw [board_cell, mem_prod, mem_Icc, mem_Icc]
  refine ⟨⟨hx1, ?_⟩, ⟨?_, ?_⟩⟩
  · rw [e1]
    exact hx2
  · change (j : ℝ) / n ≤ (k : ℝ) / n + x
    linarith
  · change (k : ℝ) / n + x ≤ ((j : ℝ) + 1) / n
    linarith

/-- The weight of the cell `(i, j)`, `j - i = k`, against the integral of `g` along the part of
the score line `y = x + k/n` in the row `i` (the diagonal of that cell). -/
theorem row_cell (hg : GoodTarget11 g b B η L) {n : ℕ} (hn : 0 < n) (k : ℤ) (i j : Fin n)
    (hj : ((j : ℕ) : ℤ) - ((i : ℕ) : ℤ) = k) :
    |cellWeight g n i j
      - ∫ x in (((i : ℕ) : ℝ) / n)..(((i : ℕ) : ℝ) / n + 1 / n), g (x, (k : ℝ) / n + x)|
      ≤ 2 * L / (n : ℝ) ^ 2 := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hE : (0 : ℝ) < 1 / n := by positivity
  have hle : ((i : ℕ) : ℝ) / n ≤ ((i : ℕ) : ℝ) / n + 1 / n := by linarith
  have hsub := board_cell_subset hn i.isLt j.isLt
  have hgint : IntegrableOn g (board_cell n i j) := (board_integrableOn hg.board).mono_set hsub
  have hA : (n : ℝ) * cellWeight g n i j = (n : ℝ) ^ 2 * ∫ p in board_cell n i j, g p := by
    rw [board_cellWeight_eq]
    ring
  have hclose : ∀ x ∈ Icc (((i : ℕ) : ℝ) / n) (((i : ℕ) : ℝ) / n + 1 / n),
      |g (x, (k : ℝ) / n + x) - (n : ℝ) * cellWeight g n i j| ≤ 2 * L / n := by
    intro x hx
    have hp := line_mem_cell k i j hj hx
    have h := board_cell_avg_bounds hn i j hgint
      (lo := g (x, (k : ℝ) / n + x) - 2 * L / n) (hi := g (x, (k : ℝ) / n + x) + 2 * L / n)
      (fun q hq => by
        have := abs_le.mp (board_cell_osc hg.board hn i.isLt j.isLt hp hq)
        linarith [this.1, this.2])
      (fun q hq => by
        have := abs_le.mp (board_cell_osc hg.board hn i.isLt j.isLt hp hq)
        linarith [this.1, this.2])
    rw [← hA] at h
    rw [abs_le]
    constructor <;> linarith [h.1, h.2]
  have hbound : ∀ x ∈ Ι (((i : ℕ) : ℝ) / n) (((i : ℕ) : ℝ) / n + 1 / n),
      ‖g (x, (k : ℝ) / n + x) - (n : ℝ) * cellWeight g n i j‖ ≤ 2 * L / n := by
    intro x hx
    rw [uIoc_of_le hle] at hx
    rw [Real.norm_eq_abs]
    exact hclose x ⟨hx.1.le, hx.2⟩
  have hI := intervalIntegral.norm_integral_le_of_norm_le_const hbound
  have e : 1 / (n : ℝ) * ((n : ℝ) * cellWeight g n i j) = cellWeight g n i j := by
    field_simp
  have hsubI : ∫ x in (((i : ℕ) : ℝ) / n)..(((i : ℕ) : ℝ) / n + 1 / n),
        (g (x, (k : ℝ) / n + x) - (n : ℝ) * cellWeight g n i j)
      = (∫ x in (((i : ℕ) : ℝ) / n)..(((i : ℕ) : ℝ) / n + 1 / n), g (x, (k : ℝ) / n + x))
        - cellWeight g n i j := by
    rw [intervalIntegral.integral_sub (intervalIntegrable_line hg _ _ _)
      intervalIntegrable_const, intervalIntegral.integral_const, smul_eq_mul,
      add_sub_cancel_left, e]
  rw [hsubI, Real.norm_eq_abs, add_sub_cancel_left, abs_of_pos hE] at hI
  rw [abs_sub_comm]
  refine hI.trans (le_of_eq ?_)
  field_simp

/-- If the row `i` has no cell with label `k`, the score line `y = x + k/n` is outside the unit
square above the interior of that row. -/
theorem row_empty (hg : GoodTarget11 g b B η L) {n : ℕ} (hn : 0 < n) (k : ℤ) (i : ℕ)
    (h : k + (i : ℤ) < 0 ∨ (n : ℤ) ≤ k + (i : ℤ)) :
    ∫ x in ((i : ℝ) / n)..((i : ℝ) / n + 1 / n), g (x, (k : ℝ) / n + x) = 0 := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hE : (0 : ℝ) < 1 / n := by positivity
  have hle : (i : ℝ) / n ≤ (i : ℝ) / n + 1 / n := by linarith
  rw [intervalIntegral.integral_of_le hle, integral_Ioc_eq_integral_Ioo]
  have heq : EqOn (fun x : ℝ => g (x, (k : ℝ) / n + x)) (fun _ => 0)
      (Ioo ((i : ℝ) / n) ((i : ℝ) / n + 1 / n)) := by
    intro x hx
    obtain ⟨hx1, hx2⟩ := hx
    apply hg.feasible.support
    rintro ⟨-, ⟨hy1, hy2⟩⟩
    simp only at hy1 hy2
    rcases h with h | h
    · have h0 : k + (i : ℤ) + 1 ≤ 0 := by omega
      have h' : (k : ℝ) + i + 1 ≤ 0 := by exact_mod_cast h0
      have h2 : (k : ℝ) / n + (i : ℝ) / n + 1 / n ≤ 0 := by
        rw [← add_div, ← add_div]
        exact div_nonpos_of_nonpos_of_nonneg h' hn'.le
      linarith
    · have h' : (n : ℝ) ≤ (k : ℝ) + i := by exact_mod_cast h
      have h2 : 1 ≤ (k : ℝ) / n + (i : ℝ) / n := by
        rw [← add_div, le_div_iff₀ hn', one_mul]
        exact h'
      linarith
  rw [setIntegral_congr_fun measurableSet_Ioo heq]
  simp

/-- The contribution of the row `i` to the label weight `λ_k` against the contribution of that
row to `T11 g (k/n)`. -/
theorem row_label (hg : GoodTarget11 g b B η L) {n : ℕ} (hn : 0 < n) (k : ℤ) (i : Fin n) :
    |(∑ j : Fin n, if ((j : ℕ) : ℤ) - ((i : ℕ) : ℤ) = k then cellWeight g n i j else 0)
      - ∫ x in (((i : ℕ) : ℝ) / n)..(((i : ℕ) : ℝ) / n + 1 / n), g (x, (k : ℝ) / n + x)|
      ≤ 2 * L / (n : ℝ) ^ 2 := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hL := L_nonneg hg
  by_cases hex : ∃ j : Fin n, ((j : ℕ) : ℤ) - ((i : ℕ) : ℤ) = k
  · obtain ⟨j0, hj0⟩ := hex
    have hsum : (∑ j : Fin n, if ((j : ℕ) : ℤ) - ((i : ℕ) : ℤ) = k
        then cellWeight g n i j else 0) = cellWeight g n i j0 := by
      rw [Finset.sum_eq_single j0]
      · simp [hj0]
      · intro j _ hne
        have hne' : ¬ (((j : ℕ) : ℤ) - ((i : ℕ) : ℤ) = k) := by
          intro h
          apply hne
          apply Fin.ext
          omega
        simp [hne']
      · intro h
        exact absurd (Finset.mem_univ _) h
    rw [hsum]
    exact row_cell hg hn k i j0 hj0
  · have hsum : (∑ j : Fin n, if ((j : ℕ) : ℤ) - ((i : ℕ) : ℤ) = k
        then cellWeight g n i j else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro j _
      have hne' : ¬ (((j : ℕ) : ℤ) - ((i : ℕ) : ℤ) = k) := fun h => hex ⟨j, h⟩
      simp [hne']
    have hcase : k + ((i : ℕ) : ℤ) < 0 ∨ (n : ℤ) ≤ k + ((i : ℕ) : ℤ) := by
      by_contra hcon
      apply hex
      refine ⟨⟨(k + ((i : ℕ) : ℤ)).toNat, by omega⟩, ?_⟩
      simp only
      omega
    rw [hsum, row_empty hg hn k i hcase, sub_zero, abs_zero]
    positivity

/-- Estimate (6) for slope 1 with an explicit constant. -/
theorem labelWeight1_approx_aux (hg : GoodTarget11 g b B η L) {n : ℕ} (hn : 0 < n) (k : ℤ) :
    |labelWeight1 (cellWeight g n) k - T11 g ((k : ℝ) / n)| ≤ 2 * L / n := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  set c : Fin n → ℝ := fun i =>
    ∑ j : Fin n, if ((j : ℕ) : ℤ) - ((i : ℕ) : ℤ) = k then cellWeight g n i j else 0 with hc
  set t : ℕ → ℝ := fun i =>
    ∫ x in ((i : ℝ) / n)..((i : ℝ) / n + 1 / n), g (x, (k : ℝ) / n + x) with ht
  have hlam : labelWeight1 (cellWeight g n) k = ∑ i : Fin n, c i := rfl
  have hT : T11 g ((k : ℝ) / n) = ∑ i : Fin n, t i := by
    rw [T11_eq_sum hg hn, Fin.sum_univ_eq_sum_range]
  rw [hlam, hT, ← Finset.sum_sub_distrib]
  calc |∑ i : Fin n, (c i - t i)| ≤ ∑ i : Fin n, |c i - t i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin n, 2 * L / (n : ℝ) ^ 2 := Finset.sum_le_sum fun i _ => row_label hg hn k i
    _ = 2 * L / n := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp

/-! ### Nonnegativity -/

theorem cellWeight_nonneg (hg : GoodTarget11 g b B η L) (n : ℕ) (i j : Fin n) :
    0 ≤ cellWeight g n i j := by
  unfold cellWeight
  exact mul_nonneg (Nat.cast_nonneg n) (integral_nonneg fun p => g_nonneg hg p)

theorem labelWeight1_nonneg (hg : GoodTarget11 g b B η L) (n : ℕ) (k : ℤ) :
    0 ≤ labelWeight1 (cellWeight g n) k := by
  unfold labelWeight1
  refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => ?_
  split_ifs
  · exact cellWeight_nonneg hg n i j
  · exact le_rfl

theorem T11_nonneg' (hg : GoodTarget11 g b B η L) (s : ℝ) : 0 ≤ T11 g s :=
  T11_nonneg hg.feasible.nonneg s

/-! ### `T11 g` is Lipschitz -/

theorem integral_indicator_le {a c : ℝ} (hac : a ≤ c) {M : ℝ} (hM : 0 ≤ M) :
    IntervalIntegrable ((Icc a c).indicator fun _ => M) volume 0 1 ∧
    ∫ x in (0 : ℝ)..1, (Icc a c).indicator (fun _ => M) x ≤ M * (c - a) := by
  have hint : Integrable ((Icc a c).indicator fun _ : ℝ => M) :=
    (integrable_indicator_iff measurableSet_Icc).mpr (integrableOn_const measure_Icc_lt_top.ne)
  refine ⟨hint.intervalIntegrable, ?_⟩
  rw [intervalIntegral.integral_of_le zero_le_one]
  refine (setIntegral_le_integral hint
    (Eventually.of_forall fun x => indicator_nonneg (fun _ _ => hM) x)).trans (le_of_eq ?_)
  rw [integral_indicator_const _ measurableSet_Icc, Real.volume_real_Icc_of_le hac, smul_eq_mul,
    mul_comm]

theorem T11_lip_aux (hg : GoodTarget11 g b B η L) {s s' : ℝ} (hss : s ≤ s') :
    |T11 g s - T11 g s'| ≤ (L + 2 * B) * (s' - s) := by
  have hL := L_nonneg hg
  have hB := (B_pos hg).le
  have hδ0 : 0 ≤ s' - s := sub_nonneg.mpr hss
  have hLδ : 0 ≤ L * (s' - s) := by positivity
  have hpt : ∀ x ∈ Ioc (0 : ℝ) 1, ‖g (x, s + x) - g (x, s' + x)‖
      ≤ L * (s' - s) + (Icc (1 - s') (1 - s)).indicator (fun _ => B) x
        + (Icc (-s') (-s)).indicator (fun _ => B) x := by
    intro x hx
    rw [Real.norm_eq_abs]
    have hx01 : x ∈ Icc (0 : ℝ) 1 := ⟨hx.1.le, hx.2⟩
    have hi1 : 0 ≤ (Icc (1 - s') (1 - s)).indicator (fun _ => B) x :=
      indicator_nonneg (fun _ _ => hB) x
    have hi2 : 0 ≤ (Icc (-s') (-s)).indicator (fun _ => B) x :=
      indicator_nonneg (fun _ _ => hB) x
    by_cases hp : (x, s + x) ∈ unitSquare
    · by_cases hp' : (x, s' + x) ∈ unitSquare
      · have h := hg.lipschitz _ hp _ hp'
        simp only [sub_self, abs_zero, zero_add] at h
        have e : |s + x - (s' + x)| = s' - s := by
          rw [abs_of_nonpos (by linarith)]
          ring
        rw [e] at h
        linarith
      · obtain ⟨-, ⟨hy1, hy2⟩⟩ := hp
        simp only at hy1 hy2
        have h1' : 1 < s' + x := by
          by_contra hcon
          exact hp' ⟨hx01, ⟨by linarith, not_lt.mp hcon⟩⟩
        have hx1 : x ∈ Icc (1 - s') (1 - s) := by
          constructor <;> linarith
        rw [hg.feasible.support _ hp', sub_zero, indicator_of_mem hx1]
        have := abs_g_le hg (x, s + x)
        linarith
    · by_cases hp' : (x, s' + x) ∈ unitSquare
      · obtain ⟨-, ⟨hy1, hy2⟩⟩ := hp'
        simp only at hy1 hy2
        have h1' : s + x < 0 := by
          by_contra hcon
          exact hp ⟨hx01, ⟨not_lt.mp hcon, by linarith⟩⟩
        have hx2 : x ∈ Icc (-s') (-s) := by
          constructor <;> linarith
        rw [hg.feasible.support _ hp, zero_sub, abs_neg, indicator_of_mem hx2]
        have := abs_g_le hg (x, s' + x)
        linarith
      · rw [hg.feasible.support _ hp, hg.feasible.support _ hp', sub_zero, abs_zero]
        linarith
  obtain ⟨i1, b1⟩ := integral_indicator_le (a := 1 - s') (c := 1 - s) (by linarith) hB
  obtain ⟨i2, b2⟩ := integral_indicator_le (a := -s') (c := -s) (by linarith) hB
  have i0 : IntervalIntegrable (fun _ : ℝ => L * (s' - s)) volume 0 1 :=
    intervalIntegrable_const
  have hInt := (i0.add i1).add i2
  have h1 := intervalIntegral.norm_integral_le_of_norm_le zero_le_one
    (Eventually.of_forall hpt) hInt
  have h2 : ∫ x in (0 : ℝ)..1, (L * (s' - s)
        + (Icc (1 - s') (1 - s)).indicator (fun _ => B) x
        + (Icc (-s') (-s)).indicator (fun _ => B) x)
      = L * (s' - s) + (∫ x in (0 : ℝ)..1, (Icc (1 - s') (1 - s)).indicator (fun _ => B) x)
        + ∫ x in (0 : ℝ)..1, (Icc (-s') (-s)).indicator (fun _ => B) x := by
    rw [intervalIntegral.integral_add (i0.add i1) i2, intervalIntegral.integral_add i0 i1,
      intervalIntegral.integral_const]
    simp
  have h3 : T11 g s - T11 g s' = ∫ x in (0 : ℝ)..1, (g (x, s + x) - g (x, s' + x)) := by
    unfold T11
    rw [intervalIntegral.integral_sub (intervalIntegrable_line hg _ _ _)
      (intervalIntegrable_line hg _ _ _)]
  rw [h3]
  rw [Real.norm_eq_abs, h2] at h1
  linarith

theorem T11_lip (hg : GoodTarget11 g b B η L) (s s' : ℝ) :
    |T11 g s - T11 g s'| ≤ (L + 2 * B) * |s - s'| := by
  rcases le_total s s' with h | h
  · rw [abs_sub_comm s s', abs_of_nonneg (sub_nonneg.mpr h)]
    exact T11_lip_aux hg h
  · rw [abs_sub_comm (T11 g s), abs_of_nonneg (sub_nonneg.mpr h)]
    exact T11_lip_aux hg h

/-! ### `xlogx` is Lipschitz away from `0` -/

theorem xlogx_lip_aux {a u v : ℝ} (ha : 0 < a) (hav : a ≤ v) (hvu : v ≤ u) (hu : u ≤ 1) :
    |xlogx u - xlogx v| ≤ (1 / a + |Real.log a|) * (u - v) := by
  have hv0 : 0 < v := ha.trans_le hav
  have hu0 : 0 < u := hv0.trans_le hvu
  have hd : 0 ≤ u - v := sub_nonneg.mpr hvu
  have h1 : 0 ≤ Real.log u - Real.log v := sub_nonneg.mpr (Real.log_le_log hv0 hvu)
  have h2 : Real.log u - Real.log v ≤ (u - v) / a := by
    have h := Real.log_le_sub_one_of_pos (div_pos hu0 hv0)
    rw [Real.log_div hu0.ne' hv0.ne'] at h
    calc Real.log u - Real.log v ≤ u / v - 1 := h
      _ = (u - v) / v := by field_simp
      _ ≤ (u - v) / a := div_le_div_of_nonneg_left hd ha hav
  have h3 : Real.log a ≤ Real.log v := Real.log_le_log ha hav
  have h4 : Real.log v ≤ 0 := Real.log_nonpos hv0.le (hvu.trans hu)
  have h5 : |Real.log a| = -Real.log a := abs_of_nonpos (h3.trans h4)
  have e : xlogx u - xlogx v = u * (Real.log u - Real.log v) + (u - v) * Real.log v := by
    unfold xlogx
    ring
  have h6 : u * (Real.log u - Real.log v) ≤ 1 * ((u - v) / a) :=
    mul_le_mul hu h2 h1 zero_le_one
  have h7 : 0 ≤ u * (Real.log u - Real.log v) := mul_nonneg hu0.le h1
  have h8 : (u - v) * Real.log a ≤ (u - v) * Real.log v := mul_le_mul_of_nonneg_left h3 hd
  have h9 : (u - v) * Real.log v ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hd h4
  have h10 : 0 ≤ (u - v) / a := div_nonneg hd ha.le
  have e2 : (1 / a + -Real.log a) * (u - v) = (u - v) / a + -((u - v) * Real.log a) := by ring
  rw [e, h5, e2, abs_le]
  constructor <;> linarith

theorem xlogx_lip {a u v : ℝ} (ha : 0 < a) (hu : u ∈ Icc a 1) (hv : v ∈ Icc a 1) :
    |xlogx u - xlogx v| ≤ (1 / a + |Real.log a|) * |u - v| := by
  rcases le_total v u with h | h
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    exact xlogx_lip_aux ha hv.1 h hu.2
  · rw [abs_sub_comm (xlogx u), abs_sub_comm u, abs_of_nonneg (sub_nonneg.mpr h)]
    exact xlogx_lip_aux ha hu.1 h hv.2

/-- Lipschitz constant of `xlogx` on `[η/2, 1]`. -/
noncomputable def Kx (η : ℝ) : ℝ := 1 / (η / 2) + |Real.log (η / 2)|

theorem Kx_nonneg (hη : 0 < η) : 0 ≤ Kx η := by
  unfold Kx
  positivity

/-! ### The vacancy function `s ↦ xlogx (1 - T11 g s)` -/

theorem F_lip (hg : GoodTarget11 g b B η L) (s s' : ℝ) :
    |xlogx (1 - T11 g s) - xlogx (1 - T11 g s')| ≤ Kx η * (L + 2 * B) * |s - s'| := by
  have hη := hg.η_pos
  have m1 : 1 - T11 g s ∈ Icc (η / 2) 1 :=
    ⟨by linarith [hg.slack s], by linarith [T11_nonneg' hg s]⟩
  have m2 : 1 - T11 g s' ∈ Icc (η / 2) 1 :=
    ⟨by linarith [hg.slack s'], by linarith [T11_nonneg' hg s']⟩
  have h1 : |xlogx (1 - T11 g s) - xlogx (1 - T11 g s')|
      ≤ Kx η * |(1 - T11 g s) - (1 - T11 g s')| :=
    xlogx_lip (half_pos hη) m1 m2
  have h2 := T11_lip hg s s'
  have e : |(1 - T11 g s) - (1 - T11 g s')| = |T11 g s - T11 g s'| := by
    rw [← abs_neg]
    congr 1
    ring
  rw [e] at h1
  calc |xlogx (1 - T11 g s) - xlogx (1 - T11 g s')| ≤ Kx η * |T11 g s - T11 g s'| := h1
    _ ≤ Kx η * ((L + 2 * B) * |s - s'|) := mul_le_mul_of_nonneg_left h2 (Kx_nonneg hη)
    _ = Kx η * (L + 2 * B) * |s - s'| := by ring

theorem F_continuous (hg : GoodTarget11 g b B η L) :
    Continuous fun s => xlogx (1 - T11 g s) := by
  have h : LipschitzWith (Real.toNNReal (Kx η * (L + 2 * B))) (fun s => xlogx (1 - T11 g s)) :=
    LipschitzWith.of_dist_le' fun s s' => by
      rw [Real.dist_eq, Real.dist_eq]
      exact F_lip hg s s'
  exact h.continuous

/-- One term of the Riemann sum for the score integral. -/
theorem score_term (hg : GoodTarget11 g b B η L) {n : ℕ} (hn : 0 < n) (k : ℤ)
    (hle : labelWeight1 (cellWeight g n) k ≤ 1 - η / 2) :
    |(1 / (n : ℝ)) * xlogx (1 - labelWeight1 (cellWeight g n) k)
      - ∫ s in ((k : ℝ) / n)..((k : ℝ) / n + 1 / n), xlogx (1 - T11 g s)|
      ≤ (Kx η * (2 * L) + Kx η * (L + 2 * B)) / (n : ℝ) ^ 2 := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hη := hg.η_pos
  have hK := Kx_nonneg hη
  have hL := L_nonneg hg
  have hB := (B_pos hg).le
  set lam := labelWeight1 (cellWeight g n) k with hlam
  have hlam0 : 0 ≤ lam := labelWeight1_nonneg hg n k
  have m1 : 1 - lam ∈ Icc (η / 2) 1 := ⟨by linarith, by linarith⟩
  have m2 : 1 - T11 g ((k : ℝ) / n) ∈ Icc (η / 2) 1 :=
    ⟨by linarith [hg.slack ((k : ℝ) / n)], by linarith [T11_nonneg' hg ((k : ℝ) / n)]⟩
  have h1 : |xlogx (1 - lam) - xlogx (1 - T11 g ((k : ℝ) / n))|
      ≤ Kx η * |(1 - lam) - (1 - T11 g ((k : ℝ) / n))| := xlogx_lip (half_pos hη) m1 m2
  have h2 := labelWeight1_approx_aux hg hn k
  have e : |(1 - lam) - (1 - T11 g ((k : ℝ) / n))| = |lam - T11 g ((k : ℝ) / n)| := by
    rw [← abs_neg]
    congr 1
    ring
  rw [e] at h1
  have h3 : |xlogx (1 - lam) - xlogx (1 - T11 g ((k : ℝ) / n))| ≤ Kx η * (2 * L / n) :=
    h1.trans (mul_le_mul_of_nonneg_left h2 hK)
  have hE : (0 : ℝ) < 1 / n := by positivity
  have hle' : (k : ℝ) / n ≤ (k : ℝ) / n + 1 / n := by linarith
  have hbound : ∀ s ∈ Ι ((k : ℝ) / n) ((k : ℝ) / n + 1 / n),
      ‖xlogx (1 - T11 g s) - xlogx (1 - T11 g ((k : ℝ) / n))‖
        ≤ Kx η * (L + 2 * B) * (1 / n) := by
    intro s hs
    rw [uIoc_of_le hle'] at hs
    rw [Real.norm_eq_abs]
    refine (F_lip hg s _).trans (mul_le_mul_of_nonneg_left ?_ (mul_nonneg hK (by linarith)))
    rw [abs_of_nonneg (by linarith [hs.1])]
    linarith [hs.2]
  have hI := intervalIntegral.norm_integral_le_of_norm_le_const hbound
  have hsub : ∫ s in ((k : ℝ) / n)..((k : ℝ) / n + 1 / n),
        (xlogx (1 - T11 g s) - xlogx (1 - T11 g ((k : ℝ) / n)))
      = (∫ s in ((k : ℝ) / n)..((k : ℝ) / n + 1 / n), xlogx (1 - T11 g s))
        - xlogx (1 - T11 g ((k : ℝ) / n)) * (1 / n) := by
    rw [intervalIntegral.integral_sub ((F_continuous hg).intervalIntegrable _ _)
      intervalIntegrable_const, intervalIntegral.integral_const, smul_eq_mul, add_sub_cancel_left]
    ring
  rw [hsub, Real.norm_eq_abs, add_sub_cancel_left, abs_of_pos hE] at hI
  have e2 : (1 / (n : ℝ)) * xlogx (1 - lam)
        - ∫ s in ((k : ℝ) / n)..((k : ℝ) / n + 1 / n), xlogx (1 - T11 g s)
      = (1 / (n : ℝ)) * (xlogx (1 - lam) - xlogx (1 - T11 g ((k : ℝ) / n)))
        - ((∫ s in ((k : ℝ) / n)..((k : ℝ) / n + 1 / n), xlogx (1 - T11 g s))
          - xlogx (1 - T11 g ((k : ℝ) / n)) * (1 / n)) := by ring
  have h3' : |(1 / (n : ℝ)) * (xlogx (1 - lam) - xlogx (1 - T11 g ((k : ℝ) / n)))|
      ≤ (1 / (n : ℝ)) * (Kx η * (2 * L / n)) := by
    rw [abs_mul, abs_of_pos hE]
    exact mul_le_mul_of_nonneg_left h3 hE.le
  have e3 : (Kx η * (2 * L) + Kx η * (L + 2 * B)) / (n : ℝ) ^ 2
      = (1 / (n : ℝ)) * (Kx η * (2 * L / n)) + Kx η * (L + 2 * B) * (1 / n) * (1 / n) := by
    field_simp
  rw [e2, e3]
  rw [abs_le] at h3' hI ⊢
  constructor <;> linarith

theorem sum_Icc_eq_sum_range (n : ℕ) (f : ℤ → ℝ) :
    ∑ k ∈ Finset.Icc (-(n : ℤ)) ((n : ℤ) - 1), f k
      = ∑ i ∈ Finset.range (2 * n), f ((i : ℤ) - n) := by
  refine Finset.sum_nbij' (fun k => (k + n).toNat) (fun i => (i : ℤ) - n) ?_ ?_ ?_ ?_ ?_
  · intro k hk
    simp only [Finset.mem_Icc] at hk
    simp only [Finset.mem_range]
    omega
  · intro i hi
    simp only [Finset.mem_range] at hi
    simp only [Finset.mem_Icc]
    omega
  · intro k hk
    simp only [Finset.mem_Icc] at hk
    omega
  · intro i hi
    omega
  · intro k hk
    simp only [Finset.mem_Icc] at hk
    congr 1
    omega

end DiscretizeScore1

/-- Estimate (6) for slope 1: `|λ_k - (T11 g)(k/n)| ≤ C/n` uniformly in the label `k`. -/
theorem labelWeight1_cellWeight_approx (hg : GoodTarget11 g b B η L) :
    ∃ C : ℝ, ∀ n : ℕ, 0 < n → ∀ k : ℤ,
      |labelWeight1 (cellWeight g n) k - T11 g ((k : ℝ) / n)| ≤ C / n :=
  ⟨2 * L, fun _ hn k => DiscretizeScore1.labelWeight1_approx_aux hg hn k⟩

/-- For all large `n` every slope-1 label weight is at most `1 - η/2`. -/
theorem labelWeight1_cellWeight_le (hg : GoodTarget11 g b B η L) :
    ∀ᶠ n : ℕ in atTop, ∀ k : ℤ, labelWeight1 (cellWeight g n) k ≤ 1 - η / 2 := by
  have h1 : ∀ᶠ n : ℕ in atTop, 2 * L / (n : ℝ) < η / 2 :=
    (tendsto_const_div_atTop_nhds_zero_nat (2 * L)).eventually_lt_const
      (half_pos hg.η_pos)
  filter_upwards [h1, eventually_gt_atTop 0] with n hn hpos k
  have h2 := DiscretizeScore1.labelWeight1_approx_aux hg hpos k
  have h3 := hg.slack ((k : ℝ) / n)
  have h4 := (abs_le.mp h2).2
  linarith

/-- `(1/n) ∑_k φ(1 - λ_k) → ∫_{-1}^{1} φ(1 - T11 g)`. -/
theorem tendsto_score11 (hg : GoodTarget11 g b B η L) :
    Tendsto (fun n : ℕ => (1 / (n : ℝ)) *
        ∑ k ∈ Finset.Icc (-(n : ℤ)) ((n : ℤ) - 1),
          xlogx (1 - labelWeight1 (cellWeight g n) k))
      atTop (𝓝 (∫ s in (-1 : ℝ)..1, xlogx (1 - T11 g s))) := by
  set K : ℝ := DiscretizeScore1.Kx η * (2 * L) + DiscretizeScore1.Kx η * (L + 2 * B) with hK
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hlim : Tendsto (fun n : ℕ => 2 * K / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_div_atTop_nhds_zero_nat (2 * K)
  refine squeeze_zero' (Eventually.of_forall fun n => norm_nonneg _) ?_ hlim
  filter_upwards [labelWeight1_cellWeight_le hg, eventually_gt_atTop 0] with n hle hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hsplit : ∫ s in (-1 : ℝ)..1, xlogx (1 - T11 g s)
      = ∑ k ∈ Finset.Icc (-(n : ℤ)) ((n : ℤ) - 1),
        ∫ s in ((k : ℝ) / n)..((k : ℝ) / n + 1 / n), xlogx (1 - T11 g s) := by
    rw [DiscretizeScore1.sum_Icc_eq_sum_range]
    have h := intervalIntegral.sum_integral_adjacent_intervals
      (f := fun s => xlogx (1 - T11 g s)) (μ := volume)
      (a := fun i : ℕ => ((i : ℝ) - n) / n) (n := 2 * n)
      (fun i _ => (DiscretizeScore1.F_continuous hg).intervalIntegrable _ _)
    have e0 : (((0 : ℕ) : ℝ) - n) / n = -1 := by
      field_simp
      simp
    have e1 : (((2 * n : ℕ) : ℝ) - n) / n = 1 := by
      push_cast
      rw [div_eq_one_iff_eq hn'.ne']
      ring
    simp only [e0, e1] at h
    rw [← h]
    refine Finset.sum_congr rfl fun i _ => ?_
    have ea : (((i : ℤ) - (n : ℤ) : ℤ) : ℝ) / n = ((i : ℝ) - n) / n := by
      push_cast
      ring
    have eb : (((i : ℤ) - (n : ℤ) : ℤ) : ℝ) / n + 1 / n = (((i + 1 : ℕ) : ℝ) - n) / n := by
      push_cast
      ring
    rw [eb, ea]
  rw [hsplit, Finset.mul_sum, ← Finset.sum_sub_distrib, Real.norm_eq_abs]
  calc |∑ k ∈ Finset.Icc (-(n : ℤ)) ((n : ℤ) - 1),
          ((1 / (n : ℝ)) * xlogx (1 - labelWeight1 (cellWeight g n) k)
            - ∫ s in ((k : ℝ) / n)..((k : ℝ) / n + 1 / n), xlogx (1 - T11 g s))|
      ≤ ∑ k ∈ Finset.Icc (-(n : ℤ)) ((n : ℤ) - 1),
          |(1 / (n : ℝ)) * xlogx (1 - labelWeight1 (cellWeight g n) k)
            - ∫ s in ((k : ℝ) / n)..((k : ℝ) / n + 1 / n), xlogx (1 - T11 g s)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _k ∈ Finset.Icc (-(n : ℤ)) ((n : ℤ) - 1), K / (n : ℝ) ^ 2 :=
        Finset.sum_le_sum fun k _ => DiscretizeScore1.score_term hg hn k (hle k)
    _ = 2 * K / n := by
        rw [Finset.sum_const, Int.card_Icc, nsmul_eq_mul]
        have hc : ((n : ℤ) - 1 + 1 - -(n : ℤ)).toNat = 2 * n := by omega
        rw [hc]
        push_cast
        field_simp

end A322859
