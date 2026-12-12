import A322859.Lower.Basic

/-!
Fractional weights on the finite board, part 1 (notes, Section 3.1): the weights
`w_ij = n ∫_{cell} g` of a good target have row and column sums `1`, satisfy
`b/n ≤ w_ij ≤ B/n`, and their discrete entropy converges to `∫∫ g log g` (first half of (7)).
-/

namespace A322859

open MeasureTheory Set Filter Topology

variable {g : ℝ × ℝ → ℝ} {b B η L : ℝ}

/-! ### The cells of the grid -/

/-- The cell `(i, j)` of the `n × n` grid on the unit square. -/
noncomputable def board_cell (n i j : ℕ) : Set (ℝ × ℝ) :=
  Icc ((i : ℝ) / n) (((i : ℝ) + 1) / n) ×ˢ Icc ((j : ℝ) / n) (((j : ℝ) + 1) / n)

theorem board_cellWeight_eq (g : ℝ × ℝ → ℝ) (n : ℕ) (i j : Fin n) :
    cellWeight g n i j = (n : ℝ) * ∫ p in board_cell n i j, g p := rfl

theorem board_measurableSet_cell (n i j : ℕ) : MeasurableSet (board_cell n i j) :=
  measurableSet_Icc.prod measurableSet_Icc

theorem board_Icc_subset {n : ℕ} (hn : 0 < n) {i : ℕ} (hi : i < n) :
    Icc ((i : ℝ) / n) (((i : ℝ) + 1) / n) ⊆ Icc (0 : ℝ) 1 := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hi' : (i : ℝ) + 1 ≤ n := by exact_mod_cast hi
  refine Icc_subset_Icc (by positivity) ?_
  rw [div_le_one hn']
  exact hi'

theorem board_cell_subset {n : ℕ} (hn : 0 < n) {i j : ℕ} (hi : i < n) (hj : j < n) :
    board_cell n i j ⊆ unitSquare :=
  prod_mono (board_Icc_subset hn hi) (board_Icc_subset hn hj)

theorem board_volume_real_Icc (n k : ℕ) :
    volume.real (Icc ((k : ℝ) / n) (((k : ℝ) + 1) / n)) = 1 / n := by
  have h : (k : ℝ) / n ≤ ((k : ℝ) + 1) / n := by
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg n)
    linarith
  rw [Real.volume_real_Icc_of_le h]
  ring

theorem board_volume_real_cell (n i j : ℕ) :
    volume.real (board_cell n i j) = 1 / (n : ℝ) ^ 2 := by
  unfold board_cell
  rw [Measure.volume_eq_prod, measureReal_prod_prod, board_volume_real_Icc, board_volume_real_Icc]
  ring

theorem board_volume_cell_ne_top (n i j : ℕ) : volume (board_cell n i j) ≠ ⊤ := by
  unfold board_cell
  rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, Real.volume_Icc]
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top

/-- A function between `lo` and `hi` on a cell has cell average between `lo` and `hi`. -/
theorem board_cell_avg_bounds {n : ℕ} (hn : 0 < n) (i j : ℕ) {f : ℝ × ℝ → ℝ}
    (hf : IntegrableOn f (board_cell n i j)) {lo hi : ℝ}
    (hlo : ∀ q ∈ board_cell n i j, lo ≤ f q) (hhi : ∀ q ∈ board_cell n i j, f q ≤ hi) :
    lo ≤ (n : ℝ) ^ 2 * ∫ p in board_cell n i j, f p ∧
      (n : ℝ) ^ 2 * ∫ p in board_cell n i j, f p ≤ hi := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hn2 : (0 : ℝ) < (n : ℝ) ^ 2 := by positivity
  have hconst : ∀ c : ℝ, ∫ _p in board_cell n i j, c = c / (n : ℝ) ^ 2 := by
    intro c
    rw [setIntegral_const, board_volume_real_cell, smul_eq_mul]
    ring
  have hci : ∀ c : ℝ, IntegrableOn (fun _ => c) (board_cell n i j) := fun c =>
    integrableOn_const (board_volume_cell_ne_top n i j)
  have h1 := setIntegral_mono_on (hci lo) hf (board_measurableSet_cell n i j) hlo
  have h2 := setIntegral_mono_on hf (hci hi) (board_measurableSet_cell n i j) hhi
  rw [hconst] at h1 h2
  constructor
  · have := mul_le_mul_of_nonneg_left h1 hn2.le
    rwa [mul_div_cancel₀ _ hn2.ne'] at this
  · have := mul_le_mul_of_nonneg_left h2 hn2.le
    rwa [mul_div_cancel₀ _ hn2.ne'] at this

/-! ### Integrability -/

theorem board_integrableOn_unitSquare {f : ℝ × ℝ → ℝ} (hf : Measurable f) {C : ℝ}
    (hC : ∀ p ∈ unitSquare, |f p| ≤ C) : IntegrableOn f unitSquare := by
  refine IntegrableOn.of_bound (by simp [volume_unitSquare]) hf.aestronglyMeasurable C ?_
  exact ae_restrict_of_forall_mem measurableSet_unitSquare fun p hp => by
    rw [Real.norm_eq_abs]
    exact hC p hp

theorem board_integrableOn (hg : GoodTarget g b B η L) : IntegrableOn g unitSquare :=
  board_integrableOn_unitSquare hg.feasible.measurable (C := B) fun p hp => by
    rw [abs_of_nonneg (hg.feasible.nonneg p)]
    exact hg.upper p hp

theorem board_abs_log_le {b B x : ℝ} (hb : 0 < b) (hx : x ∈ Icc b B) :
    |Real.log x| ≤ |Real.log b| + |Real.log B| := by
  have hx0 : 0 < x := hb.trans_le hx.1
  have h1 : Real.log b ≤ Real.log x := Real.log_le_log hb hx.1
  have h2 : Real.log x ≤ Real.log B := Real.log_le_log hx0 hx.2
  have h3 := neg_abs_le (Real.log b)
  have h4 := le_abs_self (Real.log B)
  have h5 := abs_nonneg (Real.log b)
  have h6 := abs_nonneg (Real.log B)
  rw [abs_le]
  constructor <;> linarith

theorem board_integrableOn_xlogx (hg : GoodTarget g b B η L) :
    IntegrableOn (fun p => xlogx (g p)) unitSquare := by
  have hmeas : Measurable fun p => xlogx (g p) :=
    hg.feasible.measurable.mul (Real.measurable_log.comp hg.feasible.measurable)
  refine board_integrableOn_unitSquare hmeas (C := B * (|Real.log b| + |Real.log B|))
    fun p hp => ?_
  have h1 := hg.lower p hp
  have h2 := hg.upper p hp
  have h3 := board_abs_log_le hg.b_pos (x := g p) ⟨h1, h2⟩
  have h0 : 0 ≤ g p := hg.feasible.nonneg p
  show |g p * Real.log (g p)| ≤ _
  rw [abs_mul, abs_of_nonneg h0]
  exact mul_le_mul h2 h3 (abs_nonneg _) (h0.trans h2)

/-! ### Bounds on the weights -/

theorem board_avg_mem (hg : GoodTarget g b B η L) {n : ℕ} (hn : 0 < n) (i j : Fin n) :
    (n : ℝ) * cellWeight g n i j ∈ Icc b B := by
  have hsub := board_cell_subset hn i.isLt j.isLt
  have h := board_cell_avg_bounds hn i j ((board_integrableOn hg).mono_set hsub)
    (fun q hq => hg.lower q (hsub hq)) (fun q hq => hg.upper q (hsub hq))
  have e : (n : ℝ) * cellWeight g n i j = (n : ℝ) ^ 2 * ∫ p in board_cell n i j, g p := by
    rw [board_cellWeight_eq]
    ring
  rw [e]
  exact h

theorem cellWeight_lower (hg : GoodTarget g b B η L) {n : ℕ} (hn : 0 < n) (i j : Fin n) :
    b / n ≤ cellWeight g n i j := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [div_le_iff₀ hn', mul_comm]
  exact (board_avg_mem hg hn i j).1

theorem cellWeight_upper (hg : GoodTarget g b B η L) {n : ℕ} (hn : 0 < n) (i j : Fin n) :
    cellWeight g n i j ≤ B / n := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [le_div_iff₀ hn', mul_comm]
  exact (board_avg_mem hg hn i j).2

/-! ### Additivity of the integral over the grid -/

theorem board_null_right (A : Set ℝ) (c : ℝ) : volume (A ×ˢ ({c} : Set ℝ)) = 0 := by
  rw [Measure.volume_eq_prod, Measure.prod_prod]
  simp

theorem board_null_left (A : Set ℝ) (c : ℝ) : volume (({c} : Set ℝ) ×ˢ A) = 0 := by
  rw [Measure.volume_eq_prod, Measure.prod_prod]
  simp

theorem board_sum_range_snd (f : ℝ × ℝ → ℝ) {A : Set ℝ} (hA : MeasurableSet A) {n : ℕ}
    (hn : 0 < n) (hf : IntegrableOn f (A ×ˢ Icc (0 : ℝ) 1)) (m : ℕ) (hm : m ≤ n) :
    ∑ j ∈ Finset.range m, ∫ p in A ×ˢ Icc ((j : ℝ) / n) (((j : ℝ) + 1) / n), f p =
      ∫ p in A ×ˢ Icc (0 : ℝ) ((m : ℝ) / n), f p := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  induction m with
  | zero =>
    rw [Finset.sum_range_zero]
    symm
    apply setIntegral_measure_zero
    simp only [Nat.cast_zero, zero_div, Icc_self]
    exact board_null_right A 0
  | succ m ih =>
    have hm' : (m : ℝ) + 1 ≤ n := by exact_mod_cast hm
    have h0 : (0 : ℝ) ≤ (m : ℝ) / n := by positivity
    have h1 : (m : ℝ) / n ≤ ((m : ℝ) + 1) / n := by
      apply div_le_div_of_nonneg_right _ hn'.le
      linarith
    have h2 : ((m : ℝ) + 1) / n ≤ 1 := by
      rw [div_le_one hn']
      exact hm'
    rw [Finset.sum_range_succ, ih (Nat.le_of_succ_le hm)]
    have hU : A ×ˢ Icc (0 : ℝ) ((m : ℝ) / n) ∪ A ×ˢ Icc ((m : ℝ) / n) (((m : ℝ) + 1) / n) =
        A ×ˢ Icc (0 : ℝ) (((m + 1 : ℕ) : ℝ) / n) := by
      rw [← prod_union, Icc_union_Icc_eq_Icc h0 h1, Nat.cast_succ]
    rw [← hU]
    symm
    refine setIntegral_union₀ ?_ (hA.prod measurableSet_Icc).nullMeasurableSet ?_ ?_
    · rw [AEDisjoint, ← prod_inter, Icc_inter_Icc_eq_singleton h0 h1]
      exact board_null_right A _
    · exact hf.mono_set (prod_mono subset_rfl (Icc_subset_Icc le_rfl (h1.trans h2)))
    · exact hf.mono_set (prod_mono subset_rfl (Icc_subset_Icc h0 h2))

theorem board_sum_snd (f : ℝ × ℝ → ℝ) {A : Set ℝ} (hA : MeasurableSet A) {n : ℕ} (hn : 0 < n)
    (hf : IntegrableOn f (A ×ˢ Icc (0 : ℝ) 1)) :
    ∑ j : Fin n, ∫ p in A ×ˢ Icc (((j : ℕ) : ℝ) / n) ((((j : ℕ) : ℝ) + 1) / n), f p =
      ∫ p in A ×ˢ Icc (0 : ℝ) 1, f p := by
  have hn' : (n : ℝ) ≠ 0 := by positivity
  rw [Fin.sum_univ_eq_sum_range
      (fun j : ℕ => ∫ p in A ×ˢ Icc ((j : ℝ) / n) (((j : ℝ) + 1) / n), f p) n,
    board_sum_range_snd f hA hn hf n le_rfl, div_self hn']

theorem board_sum_range_fst (f : ℝ × ℝ → ℝ) {A : Set ℝ} (hA : MeasurableSet A) {n : ℕ}
    (hn : 0 < n) (hf : IntegrableOn f (Icc (0 : ℝ) 1 ×ˢ A)) (m : ℕ) (hm : m ≤ n) :
    ∑ i ∈ Finset.range m, ∫ p in Icc ((i : ℝ) / n) (((i : ℝ) + 1) / n) ×ˢ A, f p =
      ∫ p in Icc (0 : ℝ) ((m : ℝ) / n) ×ˢ A, f p := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  induction m with
  | zero =>
    rw [Finset.sum_range_zero]
    symm
    apply setIntegral_measure_zero
    simp only [Nat.cast_zero, zero_div, Icc_self]
    exact board_null_left A 0
  | succ m ih =>
    have hm' : (m : ℝ) + 1 ≤ n := by exact_mod_cast hm
    have h0 : (0 : ℝ) ≤ (m : ℝ) / n := by positivity
    have h1 : (m : ℝ) / n ≤ ((m : ℝ) + 1) / n := by
      apply div_le_div_of_nonneg_right _ hn'.le
      linarith
    have h2 : ((m : ℝ) + 1) / n ≤ 1 := by
      rw [div_le_one hn']
      exact hm'
    rw [Finset.sum_range_succ, ih (Nat.le_of_succ_le hm)]
    have hU : Icc (0 : ℝ) ((m : ℝ) / n) ×ˢ A ∪ Icc ((m : ℝ) / n) (((m : ℝ) + 1) / n) ×ˢ A =
        Icc (0 : ℝ) (((m + 1 : ℕ) : ℝ) / n) ×ˢ A := by
      rw [← union_prod, Icc_union_Icc_eq_Icc h0 h1, Nat.cast_succ]
    rw [← hU]
    symm
    refine setIntegral_union₀ ?_ (measurableSet_Icc.prod hA).nullMeasurableSet ?_ ?_
    · rw [AEDisjoint, ← inter_prod, Icc_inter_Icc_eq_singleton h0 h1]
      exact board_null_left A _
    · exact hf.mono_set (prod_mono (Icc_subset_Icc le_rfl (h1.trans h2)) subset_rfl)
    · exact hf.mono_set (prod_mono (Icc_subset_Icc h0 h2) subset_rfl)

theorem board_sum_fst (f : ℝ × ℝ → ℝ) {A : Set ℝ} (hA : MeasurableSet A) {n : ℕ} (hn : 0 < n)
    (hf : IntegrableOn f (Icc (0 : ℝ) 1 ×ˢ A)) :
    ∑ i : Fin n, ∫ p in Icc (((i : ℕ) : ℝ) / n) ((((i : ℕ) : ℝ) + 1) / n) ×ˢ A, f p =
      ∫ p in Icc (0 : ℝ) 1 ×ˢ A, f p := by
  have hn' : (n : ℝ) ≠ 0 := by positivity
  rw [Fin.sum_univ_eq_sum_range
      (fun i : ℕ => ∫ p in Icc ((i : ℝ) / n) (((i : ℝ) + 1) / n) ×ˢ A, f p) n,
    board_sum_range_fst f hA hn hf n le_rfl, div_self hn']

/-- The integral over the unit square is the sum of the integrals over the cells. -/
theorem board_grid_sum {f : ℝ × ℝ → ℝ} (hf : IntegrableOn f unitSquare) {n : ℕ} (hn : 0 < n) :
    ∑ i : Fin n, ∑ j : Fin n, ∫ p in board_cell n i j, f p = ∫ p in unitSquare, f p := by
  have h1 : ∀ i : Fin n, ∑ j : Fin n, ∫ p in board_cell n i j, f p =
      ∫ p in Icc (((i : ℕ) : ℝ) / n) ((((i : ℕ) : ℝ) + 1) / n) ×ˢ Icc (0 : ℝ) 1, f p := by
    intro i
    exact board_sum_snd f measurableSet_Icc hn
      (hf.mono_set (prod_mono (board_Icc_subset hn i.isLt) subset_rfl))
  rw [Finset.sum_congr rfl fun i _ => h1 i]
  exact board_sum_fst f measurableSet_Icc hn hf

/-! ### Row and column sums -/

theorem board_strip_fst (hg : GoodTarget g b B η L) {s : Set ℝ} (hs : MeasurableSet s)
    (hsub : s ⊆ Icc (0 : ℝ) 1) : ∫ p in s ×ˢ Icc (0 : ℝ) 1, g p = volume.real s := by
  have hint : IntegrableOn g (s ×ˢ Icc (0 : ℝ) 1) :=
    (board_integrableOn hg).mono_set (prod_mono hsub subset_rfl)
  have h1 : ∫ p in s ×ˢ Icc (0 : ℝ) 1, g p = ∫ x in s, ∫ y in Icc (0 : ℝ) 1, g (x, y) :=
    setIntegral_prod g hint
  have h2 : ∫ x in s, ∫ y in Icc (0 : ℝ) 1, g (x, y) = ∫ _x in s, (1 : ℝ) := by
    refine setIntegral_congr_ae hs ?_
    filter_upwards [hg.feasible.marginal_fst] with x hx hxs
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
    exact hx (hsub hxs)
  rw [h1, h2, setIntegral_const, smul_eq_mul, mul_one]

theorem board_strip_snd (hg : GoodTarget g b B η L) {s : Set ℝ} (hs : MeasurableSet s)
    (hsub : s ⊆ Icc (0 : ℝ) 1) : ∫ p in Icc (0 : ℝ) 1 ×ˢ s, g p = volume.real s := by
  have hint : IntegrableOn g (Icc (0 : ℝ) 1 ×ˢ s) :=
    (board_integrableOn hg).mono_set (prod_mono subset_rfl hsub)
  have h0 : ∫ p in Icc (0 : ℝ) 1 ×ˢ s, g p = ∫ z in s ×ˢ Icc (0 : ℝ) 1, g z.swap :=
    (setIntegral_prod_swap (μ := volume) (ν := volume) (Icc (0 : ℝ) 1) s g).symm
  have h1 : ∫ z in s ×ˢ Icc (0 : ℝ) 1, g z.swap = ∫ y in s, ∫ x in Icc (0 : ℝ) 1, g (x, y) :=
    setIntegral_prod (fun z : ℝ × ℝ => g z.swap) hint.swap
  have h2 : ∫ y in s, ∫ x in Icc (0 : ℝ) 1, g (x, y) = ∫ _y in s, (1 : ℝ) := by
    refine setIntegral_congr_ae hs ?_
    filter_upwards [hg.feasible.marginal_snd] with y hy hys
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
    exact hy (hsub hys)
  rw [h0, h1, h2, setIntegral_const, smul_eq_mul, mul_one]

theorem cellWeight_row_sum (hg : GoodTarget g b B η L) {n : ℕ} (hn : 0 < n) (i : Fin n) :
    ∑ j, cellWeight g n i j = 1 := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hsub := board_Icc_subset hn i.isLt
  have hint : IntegrableOn g
      (Icc (((i : ℕ) : ℝ) / n) ((((i : ℕ) : ℝ) + 1) / n) ×ˢ Icc (0 : ℝ) 1) :=
    (board_integrableOn hg).mono_set (prod_mono hsub subset_rfl)
  simp only [cellWeight]
  rw [← Finset.mul_sum, board_sum_snd g measurableSet_Icc hn hint,
    board_strip_fst hg measurableSet_Icc hsub, board_volume_real_Icc]
  exact mul_one_div_cancel hn'.ne'

theorem cellWeight_col_sum (hg : GoodTarget g b B η L) {n : ℕ} (hn : 0 < n) (j : Fin n) :
    ∑ i, cellWeight g n i j = 1 := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hsub := board_Icc_subset hn j.isLt
  have hint : IntegrableOn g
      (Icc (0 : ℝ) 1 ×ˢ Icc (((j : ℕ) : ℝ) / n) ((((j : ℕ) : ℝ) + 1) / n)) :=
    (board_integrableOn hg).mono_set (prod_mono subset_rfl hsub)
  simp only [cellWeight]
  rw [← Finset.mul_sum, board_sum_fst g measurableSet_Icc hn hint,
    board_strip_snd hg measurableSet_Icc hsub, board_volume_real_Icc]
  exact mul_one_div_cancel hn'.ne'

/-! ### Convergence of the discrete entropy -/

/-- `xlogx` is Lipschitz on `[b, B]` when `b > 0`. -/
theorem board_xlogx_lipschitz {b B : ℝ} (hb : 0 < b) {u v : ℝ} (hu : u ∈ Icc b B)
    (hv : v ∈ Icc b B) :
    |xlogx u - xlogx v| ≤ (1 + |Real.log b| + |Real.log B|) * |u - v| := by
  have hbound : ∀ x ∈ Icc b B, ‖Real.log x + 1‖ ≤ 1 + |Real.log b| + |Real.log B| := by
    intro x hx
    have h := abs_le.mp (board_abs_log_le hb hx)
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> linarith [h.1, h.2, abs_nonneg (Real.log b), abs_nonneg (Real.log B)]
  have key := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := xlogx)
    (f' := fun x => Real.log x + 1) (s := Icc b B)
    (fun x hx => (Real.hasDerivAt_mul_log (ne_of_gt (hb.trans_le hx.1))).hasDerivWithinAt)
    hbound (convex_Icc b B) hv hu
  rwa [Real.norm_eq_abs, Real.norm_eq_abs] at key

theorem board_L_nonneg (hg : GoodTarget g b B η L) : 0 ≤ L := by
  have h := hg.lipschitz (0, 0) (by simp [unitSquare]) (1, 0) (by simp [unitSquare])
  have h0 := abs_nonneg (g (0, 0) - g (1, 0))
  norm_num at h
  linarith

theorem board_cell_osc (hg : GoodTarget g b B η L) {n : ℕ} (hn : 0 < n) {i j : ℕ} (hi : i < n)
    (hj : j < n) {p q : ℝ × ℝ} (hp : p ∈ board_cell n i j) (hq : q ∈ board_cell n i j) :
    |g p - g q| ≤ 2 * L / n := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hsub := board_cell_subset hn hi hj
  have hL := board_L_nonneg hg
  have h := hg.lipschitz p (hsub hp) q (hsub hq)
  have hd : ∀ k : ℕ, ∀ x ∈ Icc ((k : ℝ) / n) (((k : ℝ) + 1) / n),
      ∀ y ∈ Icc ((k : ℝ) / n) (((k : ℝ) + 1) / n), |x - y| ≤ 1 / n := by
    intro k x hx y hy
    have e : ((k : ℝ) + 1) / n = (k : ℝ) / n + 1 / n := by ring
    rw [e] at hx hy
    rw [abs_le]
    constructor <;> linarith [hx.1, hx.2, hy.1, hy.2]
  have h1 := hd i p.1 (mem_prod.mp hp).1 q.1 (mem_prod.mp hq).1
  have h2 := hd j p.2 (mem_prod.mp hp).2 q.2 (mem_prod.mp hq).2
  calc |g p - g q| ≤ L * (|p.1 - q.1| + |p.2 - q.2|) := h
    _ ≤ L * (1 / n + 1 / n) := by gcongr
    _ = 2 * L / n := by ring

theorem board_cell_bound (hg : GoodTarget g b B η L) {n : ℕ} (hn : 0 < n) (i j : Fin n) :
    |1 / (n : ℝ) ^ 2 * xlogx ((n : ℝ) * cellWeight g n i j) -
        ∫ p in board_cell n i j, xlogx (g p)| ≤
      2 * (1 + |Real.log b| + |Real.log B|) * L / (n : ℝ) ^ 3 := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hn2 : (0 : ℝ) < (n : ℝ) ^ 2 := by positivity
  have hK0 : 0 ≤ 1 + |Real.log b| + |Real.log B| := by positivity
  have hsub := board_cell_subset hn i.isLt j.isLt
  have hgint : IntegrableOn g (board_cell n i j) := (board_integrableOn hg).mono_set hsub
  have hA : (n : ℝ) * cellWeight g n i j = (n : ℝ) ^ 2 * ∫ p in board_cell n i j, g p := by
    rw [board_cellWeight_eq]
    ring
  have hAmem := board_avg_mem hg hn i j
  have hclose : ∀ p ∈ board_cell n i j,
      |(n : ℝ) * cellWeight g n i j - g p| ≤ 2 * L / n := by
    intro p hp
    have h := board_cell_avg_bounds hn i j hgint (lo := g p - 2 * L / n) (hi := g p + 2 * L / n)
      (fun q hq => by
        have := abs_le.mp (board_cell_osc hg hn i.isLt j.isLt hp hq)
        linarith [this.1, this.2])
      (fun q hq => by
        have := abs_le.mp (board_cell_osc hg hn i.isLt j.isLt hp hq)
        linarith [this.1, this.2])
    rw [← hA] at h
    rw [abs_le]
    constructor <;> linarith [h.1, h.2]
  have hx : ∀ p ∈ board_cell n i j,
      |xlogx ((n : ℝ) * cellWeight g n i j) - xlogx (g p)| ≤
        (1 + |Real.log b| + |Real.log B|) * (2 * L / n) := by
    intro p hp
    refine (board_xlogx_lipschitz hg.b_pos hAmem
      ⟨hg.lower p (hsub hp), hg.upper p (hsub hp)⟩).trans ?_
    exact mul_le_mul_of_nonneg_left (hclose p hp) hK0
  have hhint : IntegrableOn (fun p => xlogx (g p)) (board_cell n i j) :=
    (board_integrableOn_xlogx hg).mono_set hsub
  have h := board_cell_avg_bounds hn i j hhint
    (lo := xlogx ((n : ℝ) * cellWeight g n i j) - (1 + |Real.log b| + |Real.log B|) * (2 * L / n))
    (hi := xlogx ((n : ℝ) * cellWeight g n i j) + (1 + |Real.log b| + |Real.log B|) * (2 * L / n))
    (fun q hq => by
      have := abs_le.mp (hx q hq)
      linarith [this.1, this.2])
    (fun q hq => by
      have := abs_le.mp (hx q hq)
      linarith [this.1, this.2])
  have e1 : 1 / (n : ℝ) ^ 2 * xlogx ((n : ℝ) * cellWeight g n i j) -
        ∫ p in board_cell n i j, xlogx (g p) =
      (xlogx ((n : ℝ) * cellWeight g n i j) -
        (n : ℝ) ^ 2 * ∫ p in board_cell n i j, xlogx (g p)) / (n : ℝ) ^ 2 := by
    field_simp
  have e2 : 2 * (1 + |Real.log b| + |Real.log B|) * L / (n : ℝ) ^ 3 =
      (1 + |Real.log b| + |Real.log B|) * (2 * L / n) / (n : ℝ) ^ 2 := by
    field_simp
  rw [e1, e2, abs_div, abs_of_pos hn2]
  apply div_le_div_of_nonneg_right _ hn2.le
  rw [abs_le]
  constructor <;> linarith [h.1, h.2]

theorem board_main_bound (hg : GoodTarget g b B η L) {n : ℕ} (hn : 0 < n) :
    |(1 / (n : ℝ)) * ∑ i : Fin n, ∑ j : Fin n,
        cellWeight g n i j * Real.log ((n : ℝ) * cellWeight g n i j) -
      ∫ p in unitSquare, xlogx (g p)| ≤ 2 * (1 + |Real.log b| + |Real.log B|) * L / n := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have e1 : (1 / (n : ℝ)) * ∑ i : Fin n, ∑ j : Fin n,
        cellWeight g n i j * Real.log ((n : ℝ) * cellWeight g n i j) =
      ∑ i : Fin n, ∑ j : Fin n, 1 / (n : ℝ) ^ 2 * xlogx ((n : ℝ) * cellWeight g n i j) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    unfold xlogx
    field_simp
  have e2 : (∑ i : Fin n, ∑ j : Fin n, 1 / (n : ℝ) ^ 2 * xlogx ((n : ℝ) * cellWeight g n i j)) -
        ∫ p in unitSquare, xlogx (g p) =
      ∑ i : Fin n, ∑ j : Fin n, (1 / (n : ℝ) ^ 2 * xlogx ((n : ℝ) * cellWeight g n i j) -
        ∫ p in board_cell n i j, xlogx (g p)) := by
    rw [← board_grid_sum (board_integrableOn_xlogx hg) hn, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_sub_distrib]
  rw [e1, e2]
  calc |∑ i : Fin n, ∑ j : Fin n, (1 / (n : ℝ) ^ 2 * xlogx ((n : ℝ) * cellWeight g n i j) -
          ∫ p in board_cell n i j, xlogx (g p))|
      ≤ ∑ _i : Fin n, ∑ _j : Fin n,
          2 * (1 + |Real.log b| + |Real.log B|) * L / (n : ℝ) ^ 3 := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
        exact board_cell_bound hg hn i j
    _ = 2 * (1 + |Real.log b| + |Real.log B|) * L / n := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp

/-- First half of (7): `(1/n) ∑_e w_e log (n w_e) → ∫∫ g log g`. -/
theorem tendsto_board (hg : GoodTarget g b B η L) :
    Tendsto (fun n : ℕ => (1 / (n : ℝ)) *
        ∑ i : Fin n, ∑ j : Fin n, cellWeight g n i j * Real.log ((n : ℝ) * cellWeight g n i j))
      atTop (𝓝 (∫ p in unitSquare, xlogx (g p))) := by
  rw [← tendsto_sub_nhds_zero_iff]
  refine squeeze_zero_norm'
    (a := fun n : ℕ => 2 * (1 + |Real.log b| + |Real.log B|) * L / (n : ℝ)) ?_
    (tendsto_const_div_atTop_nhds_zero_nat _)
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [Real.norm_eq_abs]
  exact board_main_bound hg hn

end A322859
