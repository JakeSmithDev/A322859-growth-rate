import A322859.Lower.Basic

/-!
Fractional weights on the finite board, part 2 (notes, Section 3.1): the label weights
`λ_s = ∑_{2j - i = s} w_ij` of a good target satisfy `λ_s = (T g)(s/n) + O(1/n)` uniformly in
`s` (estimate (6)), hence `λ_s ≤ 1 - η/2` for all large `n`, and
`(1/n) ∑_s φ(1 - λ_s) → ∫_{-1}^{2} φ(1 - T g)` (second half of (7)).
-/

namespace A322859

open MeasureTheory Set Filter Topology
open scoped Interval

variable {g : ℝ × ℝ → ℝ} {b B η L : ℝ}

namespace DiscretizeScore

/-! ### Basic facts about a good target -/

theorem B_pos (hg : GoodTarget g b B η L) : 0 < B := by
  have h0 : ((0 : ℝ), (0 : ℝ)) ∈ unitSquare := by simp [unitSquare]
  exact lt_of_lt_of_le hg.b_pos ((hg.lower _ h0).trans (hg.upper _ h0))

theorem L_nonneg (hg : GoodTarget g b B η L) : 0 ≤ L := by
  have h0 : ((0 : ℝ), (0 : ℝ)) ∈ unitSquare := by simp [unitSquare]
  have h1 : ((1 : ℝ), (0 : ℝ)) ∈ unitSquare := by simp [unitSquare]
  have h := hg.lipschitz _ h0 _ h1
  norm_num at h
  linarith [abs_nonneg (g (0, 0) - g (1, 0))]

theorem g_nonneg (hg : GoodTarget g b B η L) (p : ℝ × ℝ) : 0 ≤ g p := hg.feasible.nonneg p

theorem g_le (hg : GoodTarget g b B η L) (p : ℝ × ℝ) : g p ≤ B := by
  by_cases hp : p ∈ unitSquare
  · exact hg.upper p hp
  · rw [hg.feasible.support p hp]
    exact (B_pos hg).le

theorem abs_g_le (hg : GoodTarget g b B η L) (p : ℝ × ℝ) : |g p| ≤ B := by
  rw [abs_of_nonneg (g_nonneg hg p)]
  exact g_le hg p

/-! ### Cells -/

theorem volume_cell {n : ℕ} (hn : 0 < n) (i j : ℕ) :
    volume (Icc ((i : ℝ) / n) (((i : ℝ) + 1) / n) ×ˢ Icc ((j : ℝ) / n) (((j : ℝ) + 1) / n))
      = ENNReal.ofReal (1 / (n : ℝ)) * ENNReal.ofReal (1 / (n : ℝ)) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h1 : ((i : ℝ) + 1) / n - (i : ℝ) / n = 1 / n := by field_simp; ring
  have h2 : ((j : ℝ) + 1) / n - (j : ℝ) / n = 1 / n := by field_simp; ring
  rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, Real.volume_Icc, h1, h2]

theorem volume_real_cell {n : ℕ} (hn : 0 < n) (i j : ℕ) :
    volume.real (Icc ((i : ℝ) / n) (((i : ℝ) + 1) / n) ×ˢ Icc ((j : ℝ) / n) (((j : ℝ) + 1) / n))
      = 1 / (n : ℝ) ^ 2 := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [Measure.real, volume_cell hn, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
  field_simp

theorem cell_subset {n : ℕ} (hn : 0 < n) {i j : ℕ} (hi : i < n) (hj : j < n) :
    Icc ((i : ℝ) / n) (((i : ℝ) + 1) / n) ×ˢ Icc ((j : ℝ) / n) (((j : ℝ) + 1) / n)
      ⊆ unitSquare := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hi' : (i : ℝ) + 1 ≤ n := by exact_mod_cast hi
  have hj' : (j : ℝ) + 1 ≤ n := by exact_mod_cast hj
  have hi0 : (0 : ℝ) ≤ i := by positivity
  have hj0 : (0 : ℝ) ≤ j := by positivity
  rintro ⟨x, y⟩ ⟨⟨hx1, hx2⟩, ⟨hy1, hy2⟩⟩
  simp only at hx1 hx2 hy1 hy2
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · exact le_trans (by positivity) hx1
  · exact hx2.trans ((div_le_one hn').mpr hi')
  · exact le_trans (by positivity) hy1
  · exact hy2.trans ((div_le_one hn').mpr hj')

theorem integrableOn_of_finite (hg : GoodTarget g b B η L) {s : Set (ℝ × ℝ)}
    (hs : volume s ≠ ⊤) : IntegrableOn g s :=
  Measure.integrableOn_of_bounded hs hg.feasible.measurable.aestronglyMeasurable
    (Eventually.of_forall fun p => by
      rw [Real.norm_eq_abs]
      exact abs_g_le hg p)

/-- The cell weight is `g(q)/n` up to `2L/n²`, for the corner `q` of the cell. -/
theorem cellWeight_approx (hg : GoodTarget g b B η L) {n : ℕ} (hn : 0 < n) (i j : Fin n) :
    |cellWeight g n i j - g (((i : ℕ) : ℝ) / n, ((j : ℕ) : ℝ) / n) / n| ≤ 2 * L / (n : ℝ) ^ 2 := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  set c : Set (ℝ × ℝ) := Icc (((i : ℕ) : ℝ) / n) ((((i : ℕ) : ℝ) + 1) / n) ×ˢ
      Icc (((j : ℕ) : ℝ) / n) ((((j : ℕ) : ℝ) + 1) / n) with hc
  set q : ℝ × ℝ := (((i : ℕ) : ℝ) / n, ((j : ℕ) : ℝ) / n) with hq
  have hvol : volume.real c = 1 / (n : ℝ) ^ 2 := volume_real_cell hn i j
  have hfin : volume c < ⊤ := by
    rw [hc, volume_cell hn]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
  have hsub : c ⊆ unitSquare := cell_subset hn i.2 j.2
  have hqc : q ∈ c := by
    refine ⟨⟨le_rfl, ?_⟩, ⟨le_rfl, ?_⟩⟩
    · exact div_le_div_of_nonneg_right (by linarith) hn'.le
    · exact div_le_div_of_nonneg_right (by linarith) hn'.le
  have hint : IntegrableOn g c := integrableOn_of_finite hg hfin.ne
  have hbound : ∀ p ∈ c, ‖g p - g q‖ ≤ L * (2 / n) := by
    intro p hp
    have h := hg.lipschitz p (hsub hp) q (hsub hqc)
    obtain ⟨⟨hx1, hx2⟩, ⟨hy1, hy2⟩⟩ := hp
    have e1 : |p.1 - q.1| ≤ 1 / n := by
      rw [abs_of_nonneg (by simpa [hq] using hx1)]
      have : ((((i : ℕ) : ℝ) + 1) / n) - ((i : ℕ) : ℝ) / n = 1 / n := by field_simp; ring
      simp only [hq]
      linarith
    have e2 : |p.2 - q.2| ≤ 1 / n := by
      rw [abs_of_nonneg (by simpa [hq] using hy1)]
      have : ((((j : ℕ) : ℝ) + 1) / n) - ((j : ℕ) : ℝ) / n = 1 / n := by field_simp; ring
      simp only [hq]
      linarith
    rw [Real.norm_eq_abs]
    refine h.trans (mul_le_mul_of_nonneg_left ?_ (L_nonneg hg))
    have : (2 : ℝ) / n = 1 / n + 1 / n := by ring
    linarith
  have h1 := norm_setIntegral_le_of_norm_le_const hfin hbound
  have h2 : ∫ p in c, (g p - g q) = (∫ p in c, g p) - g q * (1 / (n : ℝ) ^ 2) := by
    rw [integral_sub hint (integrableOn_const hfin.ne), setIntegral_const, hvol, smul_eq_mul]
    ring
  have h3 : cellWeight g n i j - g q / n = n * ∫ p in c, (g p - g q) := by
    rw [h2]
    have hcw : cellWeight g n i j = n * ∫ p in c, g p := rfl
    rw [hcw]
    field_simp
  rw [h3, abs_mul, abs_of_pos hn']
  rw [Real.norm_eq_abs, hvol] at h1
  calc (n : ℝ) * |∫ p in c, (g p - g q)| ≤ n * (L * (2 / n) * (1 / (n : ℝ) ^ 2)) :=
        mul_le_mul_of_nonneg_left h1 hn'.le
    _ = 2 * L / (n : ℝ) ^ 2 := by field_simp

/-! ### The integrand of `T g` -/

theorem measurable_line (hg : GoodTarget g b B η L) (s : ℝ) :
    Measurable fun x : ℝ => g (x, (s + x) / 2) :=
  hg.feasible.measurable.comp
    (measurable_id.prodMk ((measurable_const.add measurable_id).div_const 2))

theorem intervalIntegrable_line (hg : GoodTarget g b B η L) (s a c : ℝ) :
    IntervalIntegrable (fun x : ℝ => g (x, (s + x) / 2)) volume a c := by
  rw [intervalIntegrable_iff]
  refine Measure.integrableOn_of_bounded (M := B) ?_ (measurable_line hg s).aestronglyMeasurable
    (Eventually.of_forall fun x => ?_)
  · rw [uIoc]
    exact measure_Ioc_lt_top.ne
  · rw [Real.norm_eq_abs]
    exact abs_g_le hg _

theorem T_eq_sum (hg : GoodTarget g b B η L) {n : ℕ} (hn : 0 < n) (s : ℝ) :
    T g s = (1 / 2) * ∑ i ∈ Finset.range n,
      ∫ x in ((i : ℝ) / n)..((i : ℝ) / n + 1 / n), g (x, (s + x) / 2) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h := intervalIntegral.sum_integral_adjacent_intervals
    (f := fun x : ℝ => g (x, (s + x) / 2)) (μ := volume) (a := fun i : ℕ => (i : ℝ) / n) (n := n)
    (fun i _ => intervalIntegrable_line hg _ _ _)
  have e : ∀ i : ℕ, ((i : ℝ) + 1) / n = (i : ℝ) / n + 1 / n := fun i => add_div _ _ _
  simp only [Nat.cast_add, Nat.cast_one, e, Nat.cast_zero, zero_div, div_self hn'.ne'] at h
  unfold T
  rw [h]

/-! ### The values of `g` along the line `y = (k/n + x)/2` -/

/-- `hval g n k i`: the value of `g` at the point of the line `y = (k/n + x)/2` above `x = i/n`
when the segment of that line above `[i/n, (i+1)/n]` lies in the unit square, and `0` otherwise. -/
noncomputable def hval (g : ℝ × ℝ → ℝ) (n : ℕ) (k : ℤ) (i : ℕ) : ℝ :=
  if 0 ≤ k + (i : ℤ) ∧ k + (i : ℤ) + 1 ≤ 2 * (n : ℤ) then
    g ((i : ℝ) / n, ((k : ℝ) / n + (i : ℝ) / n) / 2) else 0

theorem abs_hval_le (hg : GoodTarget g b B η L) (n : ℕ) (k : ℤ) (i : ℕ) :
    |hval g n k i| ≤ B := by
  unfold hval
  split_ifs
  · exact abs_g_le hg _
  · rw [abs_zero]
    exact (B_pos hg).le

theorem line_cast {n : ℕ} (hn : 0 < n) (k : ℤ) (i : ℕ) :
    (0 ≤ k + (i : ℤ) → 0 ≤ (k : ℝ) / n + (i : ℝ) / n) ∧
    (k + (i : ℤ) + 1 ≤ 2 * (n : ℤ) → (k : ℝ) / n + (i : ℝ) / n + 1 / n ≤ 2) ∧
    (k + (i : ℤ) + 1 ≤ 0 → (k : ℝ) / n + (i : ℝ) / n + 1 / n ≤ 0) ∧
    (2 * (n : ℤ) ≤ k + (i : ℤ) → 2 ≤ (k : ℝ) / n + (i : ℝ) / n) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · have h' : (0 : ℝ) ≤ (k : ℝ) + i := by exact_mod_cast h
    rw [← add_div]
    exact div_nonneg h' hn'.le
  · have h' : (k : ℝ) + i + 1 ≤ 2 * n := by exact_mod_cast h
    rw [← add_div, ← add_div, div_le_iff₀ hn']
    exact h'
  · have h' : (k : ℝ) + i + 1 ≤ 0 := by exact_mod_cast h
    rw [← add_div, ← add_div]
    exact div_nonpos_of_nonpos_of_nonneg h' hn'.le
  · have h' : 2 * (n : ℝ) ≤ (k : ℝ) + i := by exact_mod_cast h
    rw [← add_div, le_div_iff₀ hn']
    exact h'

/-- The integral of the integrand of `T g (k/n)` over the column `[i/n, (i+1)/n]`. -/
theorem column_approx (hg : GoodTarget g b B η L) {n : ℕ} (hn : 0 < n) (k : ℤ) {i : ℕ}
    (hi : i < n) :
    |(∫ x in ((i : ℝ) / n)..((i : ℝ) / n + 1 / n), g (x, ((k : ℝ) / n + x) / 2))
      - hval g n k i / n| ≤ 3 * L / (2 * (n : ℝ) ^ 2) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hL := L_nonneg hg
  have hE : (0 : ℝ) < 1 / n := by positivity
  have hI0 : (0 : ℝ) ≤ (i : ℝ) / n := by positivity
  have hI1 : (i : ℝ) / n + 1 / n ≤ 1 := by
    rw [← add_div, div_le_one hn']
    exact_mod_cast hi
  have hle : (i : ℝ) / n ≤ (i : ℝ) / n + 1 / n := by linarith
  obtain ⟨c1, c2, c3, c4⟩ := line_cast hn k i
  unfold hval
  split_ifs with h
  · obtain ⟨h1, h2⟩ := h
    have hA0 := c1 h1
    have hA1 := c2 h2
    set q : ℝ × ℝ := ((i : ℝ) / n, ((k : ℝ) / n + (i : ℝ) / n) / 2) with hq
    have hqs : q ∈ unitSquare := by
      refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> simp only [hq] <;> linarith
    have hbound : ∀ x ∈ Ι ((i : ℝ) / n) ((i : ℝ) / n + 1 / n),
        ‖g (x, ((k : ℝ) / n + x) / 2) - g q‖ ≤ L * (3 / 2 * (1 / n)) := by
      intro x hx
      rw [uIoc_of_le hle] at hx
      obtain ⟨hx1, hx2⟩ := hx
      have hps : (x, ((k : ℝ) / n + x) / 2) ∈ unitSquare := by
        refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> simp only <;> linarith
      have h := hg.lipschitz _ hps q hqs
      rw [Real.norm_eq_abs]
      refine h.trans (mul_le_mul_of_nonneg_left ?_ hL)
      simp only [hq]
      rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
      linarith
    have hI := intervalIntegral.norm_integral_le_of_norm_le_const hbound
    have hsub : ∫ x in ((i : ℝ) / n)..((i : ℝ) / n + 1 / n),
          (g (x, ((k : ℝ) / n + x) / 2) - g q)
        = (∫ x in ((i : ℝ) / n)..((i : ℝ) / n + 1 / n), g (x, ((k : ℝ) / n + x) / 2))
          - g q / n := by
      rw [intervalIntegral.integral_sub (intervalIntegrable_line hg _ _ _)
        intervalIntegrable_const, intervalIntegral.integral_const, smul_eq_mul]
      ring
    rw [← hsub, ← Real.norm_eq_abs]
    refine hI.trans (le_of_eq ?_)
    rw [add_sub_cancel_left, abs_of_pos hE]
    field_simp
  · have hz : ∫ x in ((i : ℝ) / n)..((i : ℝ) / n + 1 / n),
        g (x, ((k : ℝ) / n + x) / 2) = 0 := by
      rw [intervalIntegral.integral_of_le hle, integral_Ioc_eq_integral_Ioo]
      have heq : EqOn (fun x : ℝ => g (x, ((k : ℝ) / n + x) / 2)) (fun _ => 0)
          (Ioo ((i : ℝ) / n) ((i : ℝ) / n + 1 / n)) := by
        intro x hx
        obtain ⟨hx1, hx2⟩ := hx
        apply hg.feasible.support
        rintro ⟨-, ⟨hy1, hy2⟩⟩
        simp only at hy1 hy2
        by_cases h0 : 0 ≤ k + (i : ℤ)
        · have h2 : 2 * (n : ℤ) ≤ k + (i : ℤ) := by
            by_contra hcon
            exact h ⟨h0, by omega⟩
          have := c4 h2
          linarith
        · have := c3 (by omega)
          linarith
      rw [setIntegral_congr_fun measurableSet_Ioo heq]
      simp
    rw [hz]
    simp only [zero_div, sub_zero, abs_zero]
    positivity

/-! ### Alternating sums -/

theorem alt_sum_identity (ε h : ℕ → ℝ) (hε : ∀ i, ε (i + 1) = -ε i) (m : ℕ) :
    2 * ∑ i ∈ Finset.range (m + 1), ε i * h i
      = ε 0 * h 0 + ε m * h m + ∑ i ∈ Finset.range m, ε i * (h i - h (i + 1)) := by
  induction m with
  | zero =>
    simp
    ring
  | succ m ih =>
    rw [Finset.sum_range_succ, mul_add, ih,
      Finset.sum_range_succ (fun i => ε i * (h i - h (i + 1))), hε m]
    ring

theorem abs_alt_sum_le (ε h : ℕ → ℝ) (hε : ∀ i, ε (i + 1) = -ε i) (hε1 : ∀ i, |ε i| ≤ 1)
    (m : ℕ) :
    |∑ i ∈ Finset.range (m + 1), ε i * h i|
      ≤ (|h 0| + |h m| + ∑ i ∈ Finset.range m, |h i - h (i + 1)|) / 2 := by
  have key := alt_sum_identity ε h hε m
  have h1 : |ε 0 * h 0| ≤ |h 0| := by
    rw [abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (hε1 0)
  have h2 : |ε m * h m| ≤ |h m| := by
    rw [abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (hε1 m)
  have h3 : |∑ i ∈ Finset.range m, ε i * (h i - h (i + 1))|
      ≤ ∑ i ∈ Finset.range m, |h i - h (i + 1)| := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (hε1 i)
  rw [abs_le] at h1 h2 h3 ⊢
  constructor <;> linarith

/-- The parity sign `(-1)^(k+i)`. -/
noncomputable def sgn (k : ℤ) (i : ℕ) : ℝ := if Even (k + (i : ℤ)) then 1 else -1

theorem sgn_succ (k : ℤ) (i : ℕ) : sgn k (i + 1) = -sgn k i := by
  unfold sgn
  have h1 : Even (k + ((i + 1 : ℕ) : ℤ)) ↔ ¬ Even (k + (i : ℤ)) := by
    push_cast
    rw [← add_assoc, Int.even_add_one]
  by_cases h : Even (k + (i : ℤ))
  · rw [ite_eq_left h, ite_eq_right (by rw [h1]; exact not_not.mpr h)]
  · rw [ite_eq_right h, ite_eq_left (h1.mpr h)]
    norm_num

theorem abs_sgn_le (k : ℤ) (i : ℕ) : |sgn k i| ≤ 1 := by
  unfold sgn
  split_ifs <;> simp

/-- Indicator of `0 ≤ k + i`. -/
noncomputable def stepLo (k : ℤ) (i : ℕ) : ℝ := if 0 ≤ k + (i : ℤ) then 1 else 0

/-- Indicator of `2n ≤ k + i`. -/
noncomputable def stepHi (n : ℕ) (k : ℤ) (i : ℕ) : ℝ := if 2 * (n : ℤ) ≤ k + (i : ℤ) then 1 else 0

theorem stepLo_mem (k : ℤ) (i : ℕ) : 0 ≤ stepLo k i ∧ stepLo k i ≤ 1 := by
  unfold stepLo
  split_ifs <;> norm_num

theorem stepHi_mem (n : ℕ) (k : ℤ) (i : ℕ) : 0 ≤ stepHi n k i ∧ stepHi n k i ≤ 1 := by
  unfold stepHi
  split_ifs <;> norm_num

theorem stepLo_mono (k : ℤ) (i : ℕ) : stepLo k i ≤ stepLo k (i + 1) := by
  unfold stepLo
  split_ifs with h1 h2 h2
  · exact le_rfl
  · exact absurd (by push_cast; omega) h2
  · norm_num
  · exact le_rfl

theorem stepHi_mono (n : ℕ) (k : ℤ) (i : ℕ) : stepHi n k i ≤ stepHi n k (i + 1) := by
  unfold stepHi
  split_ifs with h1 h2 h2
  · exact le_rfl
  · exact absurd (by push_cast; omega) h2
  · norm_num
  · exact le_rfl

theorem hval_diff (hg : GoodTarget g b B η L) {n : ℕ} (hn : 0 < n) (k : ℤ) {i : ℕ}
    (hi : i + 1 < n) :
    |hval g n k i - hval g n k (i + 1)| ≤ 3 * L / (2 * n)
      + B * (stepLo k (i + 1) - stepLo k i) + B * (stepHi n k (i + 1) - stepHi n k i) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hL := L_nonneg hg
  have hB := (B_pos hg).le
  have hLn : 0 ≤ 3 * L / (2 * n) := by positivity
  have hlo := mul_nonneg hB (sub_nonneg.mpr (stepLo_mono k i))
  have hhi := mul_nonneg hB (sub_nonneg.mpr (stepHi_mono n k i))
  have hcast : (((i + 1 : ℕ) : ℝ)) / n = (i : ℝ) / n + 1 / n := by
    push_cast
    ring
  have hI0 : (0 : ℝ) ≤ (i : ℝ) / n := by positivity
  have hE : (0 : ℝ) < 1 / n := by positivity
  have hI1 : (i : ℝ) / n + 1 / n ≤ 1 := by
    rw [← add_div, div_le_one hn']
    exact_mod_cast hi.le
  obtain ⟨c1, c2, -, -⟩ := line_cast hn k i
  by_cases hc1 : 0 ≤ k + (i : ℤ) ∧ k + (i : ℤ) + 1 ≤ 2 * (n : ℤ)
  · have hA0 := c1 hc1.1
    have hA1 := c2 hc1.2
    by_cases hc2 : 0 ≤ k + ((i + 1 : ℕ) : ℤ) ∧ k + ((i + 1 : ℕ) : ℤ) + 1 ≤ 2 * (n : ℤ)
    · rw [hval, hval, ite_eq_left hc1, ite_eq_left hc2, hcast]
      have hp : ((i : ℝ) / n, ((k : ℝ) / n + (i : ℝ) / n) / 2) ∈ unitSquare := by
        refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> simp only <;> linarith
      have hp' : ((i : ℝ) / n + 1 / n, ((k : ℝ) / n + ((i : ℝ) / n + 1 / n)) / 2)
          ∈ unitSquare := by
        refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> simp only <;> linarith
      have h := hg.lipschitz _ hp _ hp'
      simp only at h
      have e1 : |(i : ℝ) / n - ((i : ℝ) / n + 1 / n)| = 1 / n := by
        rw [abs_of_nonpos (by linarith)]
        ring
      have e2 : |((k : ℝ) / n + (i : ℝ) / n) / 2 - ((k : ℝ) / n + ((i : ℝ) / n + 1 / n)) / 2|
          = 1 / n / 2 := by
        rw [abs_of_nonpos (by linarith)]
        ring
      rw [e1, e2] at h
      have e : L * (1 / (n : ℝ) + 1 / n / 2) = 3 * L / (2 * n) := by
        field_simp
        ring
      rw [e] at h
      linarith
    · rw [hval, hval, ite_eq_left hc1, ite_eq_right hc2, sub_zero]
      have e1 : stepHi n k (i + 1) = 1 := by
        unfold stepHi
        rw [ite_eq_left (by push_cast at hc2 ⊢; omega)]
      have e2 : stepHi n k i = 0 := by
        unfold stepHi
        rw [ite_eq_right (by omega)]
      rw [e1, e2]
      have := abs_g_le hg ((i : ℝ) / n, ((k : ℝ) / n + (i : ℝ) / n) / 2)
      linarith
  · by_cases hc2 : 0 ≤ k + ((i + 1 : ℕ) : ℤ) ∧ k + ((i + 1 : ℕ) : ℤ) + 1 ≤ 2 * (n : ℤ)
    · rw [hval, hval, ite_eq_right hc1, ite_eq_left hc2, zero_sub, abs_neg]
      have e1 : stepLo k (i + 1) = 1 := by
        unfold stepLo
        rw [ite_eq_left hc2.1]
      have e2 : stepLo k i = 0 := by
        unfold stepLo
        rw [ite_eq_right (by push_cast at hc2; omega)]
      rw [e1, e2]
      have := abs_g_le hg ((((i + 1 : ℕ) : ℝ)) / n, ((k : ℝ) / n + ((i + 1 : ℕ) : ℝ) / n) / 2)
      linarith
    · rw [hval, hval, ite_eq_right hc1, ite_eq_right hc2, sub_zero, abs_zero]
      linarith

theorem alt_hval_sum (hg : GoodTarget g b B η L) {n : ℕ} (hn : 0 < n) (k : ℤ) :
    |∑ i ∈ Finset.range n, sgn k i * hval g n k i| ≤ 2 * B + 3 * L / 4 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hL := L_nonneg hg
  have hB := (B_pos hg).le
  have h := abs_alt_sum_le (sgn k) (hval g (m + 1) k) (sgn_succ k) (abs_sgn_le k) m
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hsum : ∑ i ∈ Finset.range m, |hval g (m + 1) k i - hval g (m + 1) k (i + 1)|
      ≤ 3 * L / 2 + 2 * B := by
    calc ∑ i ∈ Finset.range m, |hval g (m + 1) k i - hval g (m + 1) k (i + 1)|
        ≤ ∑ i ∈ Finset.range m, (3 * L / (2 * ((m + 1 : ℕ) : ℝ))
            + B * (stepLo k (i + 1) - stepLo k i)
            + B * (stepHi (m + 1) k (i + 1) - stepHi (m + 1) k i)) :=
          Finset.sum_le_sum fun i hi => hval_diff hg hn k (by
            have := Finset.mem_range.mp hi
            omega)
      _ = m * (3 * L / (2 * ((m + 1 : ℕ) : ℝ))) + B * (stepLo k m - stepLo k 0)
            + B * (stepHi (m + 1) k m - stepHi (m + 1) k 0) := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
            ← Finset.mul_sum, Finset.sum_range_sub, Finset.sum_range_sub, Finset.sum_const,
            Finset.card_range, nsmul_eq_mul]
      _ ≤ 3 * L / 2 + 2 * B := by
          have a1 : (m : ℝ) * (3 * L / (2 * ((m + 1 : ℕ) : ℝ))) ≤ 3 * L / 2 := by
            push_cast
            rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
            nlinarith [mul_nonneg hL hm]
          have a2 : B * (stepLo k m - stepLo k 0) ≤ B := by
            have := stepLo_mem k m
            have := stepLo_mem k 0
            nlinarith
          have a3 : B * (stepHi (m + 1) k m - stepHi (m + 1) k 0) ≤ B := by
            have := stepHi_mem (m + 1) k m
            have := stepHi_mem (m + 1) k 0
            nlinarith
          linarith
  have h0 := abs_hval_le hg (m + 1) k 0
  have hm' := abs_hval_le hg (m + 1) k m
  linarith

/-- The contribution of column `i` to the label weight `λ_k`. -/
theorem column_label (hg : GoodTarget g b B η L) {n : ℕ} (hn : 0 < n) (k : ℤ) (i : Fin n) :
    |(∑ j : Fin n, if 2 * ((j : ℕ) : ℤ) - ((i : ℕ) : ℤ) = k then cellWeight g n i j else 0)
      - (1 + sgn k i) / 2 * hval g n k i / n| ≤ 2 * L / (n : ℝ) ^ 2 := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hL := L_nonneg hg
  by_cases hex : ∃ j : Fin n, 2 * ((j : ℕ) : ℤ) - ((i : ℕ) : ℤ) = k
  · obtain ⟨j0, hj0⟩ := hex
    have hsum : (∑ j : Fin n, if 2 * ((j : ℕ) : ℤ) - ((i : ℕ) : ℤ) = k
        then cellWeight g n i j else 0) = cellWeight g n i j0 := by
      rw [Finset.sum_eq_single j0]
      · simp [hj0]
      · intro j _ hne
        have hne' : ¬ (2 * ((j : ℕ) : ℤ) - ((i : ℕ) : ℤ) = k) := by
          intro h
          apply hne
          apply Fin.ext
          omega
        simp [hne']
      · intro h
        exact absurd (Finset.mem_univ _) h
    have hs : sgn k i = 1 := by
      unfold sgn
      have hev : Even (k + ((i : ℕ) : ℤ)) := ⟨((j0 : ℕ) : ℤ), by omega⟩
      simp [hev]
    have hj0n := j0.2
    have hh : hval g n k i = g (((i : ℕ) : ℝ) / n, ((j0 : ℕ) : ℝ) / n) := by
      unfold hval
      have hc : 0 ≤ k + ((i : ℕ) : ℤ) ∧ k + ((i : ℕ) : ℤ) + 1 ≤ 2 * (n : ℤ) := by omega
      rw [ite_eq_left hc]
      have hk : (k : ℝ) = 2 * ((j0 : ℕ) : ℝ) - ((i : ℕ) : ℝ) := by
        rw [← hj0]
        push_cast
        ring
      have hy : ((k : ℝ) / n + ((i : ℕ) : ℝ) / n) / 2 = ((j0 : ℕ) : ℝ) / n := by
        rw [hk]
        field_simp
        ring
      rw [hy]
    rw [hsum, hs, hh]
    have h := cellWeight_approx hg hn i j0
    have e : (1 + 1 : ℝ) / 2 * g (((i : ℕ) : ℝ) / n, ((j0 : ℕ) : ℝ) / n) / n
        = g (((i : ℕ) : ℝ) / n, ((j0 : ℕ) : ℝ) / n) / n := by ring
    rw [e]
    exact h
  · have hsum : (∑ j : Fin n, if 2 * ((j : ℕ) : ℤ) - ((i : ℕ) : ℤ) = k
        then cellWeight g n i j else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro j _
      have hne' : ¬ (2 * ((j : ℕ) : ℤ) - ((i : ℕ) : ℤ) = k) := fun h => hex ⟨j, h⟩
      simp [hne']
    have hz : (1 + sgn k i) / 2 * hval g n k i = 0 := by
      by_cases hev : Even (k + ((i : ℕ) : ℤ))
      · have h0 : hval g n k i = 0 := by
          unfold hval
          have hc : ¬ (0 ≤ k + ((i : ℕ) : ℤ) ∧ k + ((i : ℕ) : ℤ) + 1 ≤ 2 * (n : ℤ)) := by
            rintro ⟨h1, h2⟩
            obtain ⟨r, hr⟩ := hev
            apply hex
            refine ⟨⟨r.toNat, by omega⟩, ?_⟩
            simp only
            omega
          rw [ite_eq_right hc]
        rw [h0, mul_zero]
      · have hs : sgn k i = -1 := by
          unfold sgn
          simp [hev]
        rw [hs]
        ring
    rw [hsum, hz, zero_div, sub_zero, abs_zero]
    positivity

/-- Estimate (6) with an explicit constant. -/
theorem labelWeight_approx_aux (hg : GoodTarget g b B η L) {n : ℕ} (hn : 0 < n) (k : ℤ) :
    |labelWeight (cellWeight g n) k - T g ((k : ℝ) / n)| ≤ (B + 4 * L) / n := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hL := L_nonneg hg
  have hB := (B_pos hg).le
  set c : Fin n → ℝ := fun i =>
    ∑ j : Fin n, if 2 * ((j : ℕ) : ℤ) - ((i : ℕ) : ℤ) = k then cellWeight g n i j else 0 with hc
  set t : ℕ → ℝ := fun i =>
    ∫ x in ((i : ℝ) / n)..((i : ℝ) / n + 1 / n), g (x, ((k : ℝ) / n + x) / 2) with ht
  have hlam : labelWeight (cellWeight g n) k = ∑ i : Fin n, c i := rfl
  have hT : T g ((k : ℝ) / n) = (1 / 2) * ∑ i : Fin n, t i := by
    rw [T_eq_sum hg hn, Fin.sum_univ_eq_sum_range]
  have hident : labelWeight (cellWeight g n) k - T g ((k : ℝ) / n)
      = (∑ i : Fin n, (c i - (1 + sgn k i) / 2 * hval g n k i / n))
        + (1 / (2 * n)) * (∑ i ∈ Finset.range n, sgn k i * hval g n k i)
        - (1 / 2) * ∑ i : Fin n, (t i - hval g n k i / n) := by
    rw [hlam, hT, ← Fin.sum_univ_eq_sum_range (fun i => sgn k i * hval g n k i),
      Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
      ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    field_simp
    ring
  have h1 : |∑ i : Fin n, (c i - (1 + sgn k i) / 2 * hval g n k i / n)| ≤ 2 * L / n := by
    calc |∑ i : Fin n, (c i - (1 + sgn k i) / 2 * hval g n k i / n)|
        ≤ ∑ i : Fin n, |c i - (1 + sgn k i) / 2 * hval g n k i / n| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin n, 2 * L / (n : ℝ) ^ 2 :=
          Finset.sum_le_sum fun i _ => column_label hg hn k i
      _ = 2 * L / n := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          field_simp
  have h2 : |(1 / (2 * (n : ℝ))) * (∑ i ∈ Finset.range n, sgn k i * hval g n k i)|
      ≤ (1 / (2 * n)) * (2 * B + 3 * L / 4) := by
    rw [abs_mul, abs_of_pos (by positivity)]
    exact mul_le_mul_of_nonneg_left (alt_hval_sum hg hn k) (by positivity)
  have h3 : |(1 / 2 : ℝ) * ∑ i : Fin n, (t i - hval g n k i / n)|
      ≤ (1 / 2) * (3 * L / (2 * n)) := by
    rw [abs_mul, abs_of_pos (by norm_num)]
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    calc |∑ i : Fin n, (t i - hval g n k i / n)|
        ≤ ∑ i : Fin n, |t i - hval g n k i / n| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin n, 3 * L / (2 * (n : ℝ) ^ 2) :=
          Finset.sum_le_sum fun i _ => column_approx hg hn k i.2
      _ = 3 * L / (2 * n) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          field_simp
  have hLu : 0 ≤ L * (1 / (n : ℝ)) := by positivity
  have e1 : 2 * L / n = 2 * (L * (1 / (n : ℝ))) := by ring
  have e2 : (1 / (2 * (n : ℝ))) * (2 * B + 3 * L / 4)
      = B * (1 / (n : ℝ)) + 3 / 8 * (L * (1 / (n : ℝ))) := by
    field_simp
    ring
  have e3 : (1 / 2 : ℝ) * (3 * L / (2 * n)) = 3 / 4 * (L * (1 / (n : ℝ))) := by
    field_simp
    ring
  have e4 : (B + 4 * L) / n = B * (1 / (n : ℝ)) + 4 * (L * (1 / (n : ℝ))) := by ring
  rw [e1] at h1
  rw [e2] at h2
  rw [e3] at h3
  rw [hident, e4]
  rw [abs_le] at h1 h2 h3 ⊢
  constructor <;> linarith

/-! ### Nonnegativity -/

theorem cellWeight_nonneg (hg : GoodTarget g b B η L) (n : ℕ) (i j : Fin n) :
    0 ≤ cellWeight g n i j := by
  unfold cellWeight
  exact mul_nonneg (Nat.cast_nonneg n) (integral_nonneg fun p => g_nonneg hg p)

theorem labelWeight_nonneg (hg : GoodTarget g b B η L) (n : ℕ) (k : ℤ) :
    0 ≤ labelWeight (cellWeight g n) k := by
  unfold labelWeight
  refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => ?_
  split_ifs
  · exact cellWeight_nonneg hg n i j
  · exact le_rfl

theorem T_nonneg (hg : GoodTarget g b B η L) (s : ℝ) : 0 ≤ T g s := by
  unfold T
  exact mul_nonneg (by norm_num)
    (intervalIntegral.integral_nonneg zero_le_one fun x _ => g_nonneg hg _)

/-! ### `T g` is Lipschitz -/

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

theorem T_lip_aux (hg : GoodTarget g b B η L) {s s' : ℝ} (hss : s ≤ s') :
    |T g s - T g s'| ≤ (L / 4 + B) * (s' - s) := by
  have hL := L_nonneg hg
  have hB := (B_pos hg).le
  have hδ0 : 0 ≤ s' - s := sub_nonneg.mpr hss
  have hLδ : 0 ≤ L * ((s' - s) / 2) := by positivity
  have hpt : ∀ x ∈ Ioc (0 : ℝ) 1, ‖g (x, (s + x) / 2) - g (x, (s' + x) / 2)‖
      ≤ L * ((s' - s) / 2) + (Icc (2 - s') (2 - s)).indicator (fun _ => B) x
        + (Icc (-s') (-s)).indicator (fun _ => B) x := by
    intro x hx
    rw [Real.norm_eq_abs]
    have hx01 : x ∈ Icc (0 : ℝ) 1 := ⟨hx.1.le, hx.2⟩
    have hi1 : 0 ≤ (Icc (2 - s') (2 - s)).indicator (fun _ => B) x :=
      indicator_nonneg (fun _ _ => hB) x
    have hi2 : 0 ≤ (Icc (-s') (-s)).indicator (fun _ => B) x :=
      indicator_nonneg (fun _ _ => hB) x
    by_cases hp : (x, (s + x) / 2) ∈ unitSquare
    · by_cases hp' : (x, (s' + x) / 2) ∈ unitSquare
      · have h := hg.lipschitz _ hp _ hp'
        simp only [sub_self, abs_zero, zero_add] at h
        have e : |(s + x) / 2 - (s' + x) / 2| = (s' - s) / 2 := by
          rw [abs_of_nonpos (by linarith)]
          ring
        rw [e] at h
        linarith
      · obtain ⟨-, ⟨hy1, hy2⟩⟩ := hp
        simp only at hy1 hy2
        have h1' : 1 < (s' + x) / 2 := by
          by_contra hcon
          exact hp' ⟨hx01, ⟨by linarith, not_lt.mp hcon⟩⟩
        have hx1 : x ∈ Icc (2 - s') (2 - s) := by
          constructor <;> linarith
        rw [hg.feasible.support _ hp', sub_zero, indicator_of_mem hx1]
        have := abs_g_le hg (x, (s + x) / 2)
        linarith
    · by_cases hp' : (x, (s' + x) / 2) ∈ unitSquare
      · obtain ⟨-, ⟨hy1, hy2⟩⟩ := hp'
        simp only at hy1 hy2
        have h1' : (s + x) / 2 < 0 := by
          by_contra hcon
          exact hp ⟨hx01, ⟨not_lt.mp hcon, by linarith⟩⟩
        have hx2 : x ∈ Icc (-s') (-s) := by
          constructor <;> linarith
        rw [hg.feasible.support _ hp, zero_sub, abs_neg, indicator_of_mem hx2]
        have := abs_g_le hg (x, (s' + x) / 2)
        linarith
      · rw [hg.feasible.support _ hp, hg.feasible.support _ hp', sub_zero, abs_zero]
        linarith
  obtain ⟨i1, b1⟩ := integral_indicator_le (a := 2 - s') (c := 2 - s) (by linarith) hB
  obtain ⟨i2, b2⟩ := integral_indicator_le (a := -s') (c := -s) (by linarith) hB
  have i0 : IntervalIntegrable (fun _ : ℝ => L * ((s' - s) / 2)) volume 0 1 :=
    intervalIntegrable_const
  have hInt := (i0.add i1).add i2
  have h1 := intervalIntegral.norm_integral_le_of_norm_le zero_le_one
    (Eventually.of_forall hpt) hInt
  have h2 : ∫ x in (0 : ℝ)..1, (L * ((s' - s) / 2)
        + (Icc (2 - s') (2 - s)).indicator (fun _ => B) x
        + (Icc (-s') (-s)).indicator (fun _ => B) x)
      = L * ((s' - s) / 2) + (∫ x in (0 : ℝ)..1, (Icc (2 - s') (2 - s)).indicator (fun _ => B) x)
        + ∫ x in (0 : ℝ)..1, (Icc (-s') (-s)).indicator (fun _ => B) x := by
    rw [intervalIntegral.integral_add (i0.add i1) i2, intervalIntegral.integral_add i0 i1,
      intervalIntegral.integral_const]
    simp
  have h3 : T g s - T g s'
      = (1 / 2) * ∫ x in (0 : ℝ)..1, (g (x, (s + x) / 2) - g (x, (s' + x) / 2)) := by
    unfold T
    rw [intervalIntegral.integral_sub (intervalIntegrable_line hg _ _ _)
      (intervalIntegrable_line hg _ _ _)]
    ring
  rw [h3, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  rw [Real.norm_eq_abs, h2] at h1
  linarith

theorem T_lip (hg : GoodTarget g b B η L) (s s' : ℝ) :
    |T g s - T g s'| ≤ (L / 4 + B) * |s - s'| := by
  rcases le_total s s' with h | h
  · rw [abs_sub_comm s s', abs_of_nonneg (sub_nonneg.mpr h)]
    exact T_lip_aux hg h
  · rw [abs_sub_comm (T g s), abs_of_nonneg (sub_nonneg.mpr h)]
    exact T_lip_aux hg h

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

/-! ### The vacancy function `s ↦ xlogx (1 - T g s)` -/

theorem F_lip (hg : GoodTarget g b B η L) (s s' : ℝ) :
    |xlogx (1 - T g s) - xlogx (1 - T g s')| ≤ Kx η * (L / 4 + B) * |s - s'| := by
  have hη := hg.η_pos
  have m1 : 1 - T g s ∈ Icc (η / 2) 1 :=
    ⟨by linarith [hg.slack s], by linarith [T_nonneg hg s]⟩
  have m2 : 1 - T g s' ∈ Icc (η / 2) 1 :=
    ⟨by linarith [hg.slack s'], by linarith [T_nonneg hg s']⟩
  have h1 : |xlogx (1 - T g s) - xlogx (1 - T g s')| ≤ Kx η * |(1 - T g s) - (1 - T g s')| :=
    xlogx_lip (half_pos hη) m1 m2
  have h2 := T_lip hg s s'
  have e : |(1 - T g s) - (1 - T g s')| = |T g s - T g s'| := by
    rw [← abs_neg]
    congr 1
    ring
  rw [e] at h1
  calc |xlogx (1 - T g s) - xlogx (1 - T g s')| ≤ Kx η * |T g s - T g s'| := h1
    _ ≤ Kx η * ((L / 4 + B) * |s - s'|) := mul_le_mul_of_nonneg_left h2 (Kx_nonneg hη)
    _ = Kx η * (L / 4 + B) * |s - s'| := by ring

theorem F_continuous (hg : GoodTarget g b B η L) :
    Continuous fun s => xlogx (1 - T g s) := by
  have h : LipschitzWith (Real.toNNReal (Kx η * (L / 4 + B))) (fun s => xlogx (1 - T g s)) :=
    LipschitzWith.of_dist_le' fun s s' => by
      rw [Real.dist_eq, Real.dist_eq]
      exact F_lip hg s s'
  exact h.continuous

/-- One term of the Riemann sum for the score integral. -/
theorem score_term (hg : GoodTarget g b B η L) {n : ℕ} (hn : 0 < n) (k : ℤ)
    (hle : labelWeight (cellWeight g n) k ≤ 1 - η / 2) :
    |(1 / (n : ℝ)) * xlogx (1 - labelWeight (cellWeight g n) k)
      - ∫ s in ((k : ℝ) / n)..((k : ℝ) / n + 1 / n), xlogx (1 - T g s)|
      ≤ (Kx η * (B + 4 * L) + Kx η * (L / 4 + B)) / (n : ℝ) ^ 2 := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hη := hg.η_pos
  have hK := Kx_nonneg hη
  have hL := L_nonneg hg
  have hB := (B_pos hg).le
  set lam := labelWeight (cellWeight g n) k with hlam
  have hlam0 : 0 ≤ lam := labelWeight_nonneg hg n k
  have m1 : 1 - lam ∈ Icc (η / 2) 1 := ⟨by linarith, by linarith⟩
  have m2 : 1 - T g ((k : ℝ) / n) ∈ Icc (η / 2) 1 :=
    ⟨by linarith [hg.slack ((k : ℝ) / n)], by linarith [T_nonneg hg ((k : ℝ) / n)]⟩
  have h1 : |xlogx (1 - lam) - xlogx (1 - T g ((k : ℝ) / n))|
      ≤ Kx η * |(1 - lam) - (1 - T g ((k : ℝ) / n))| := xlogx_lip (half_pos hη) m1 m2
  have h2 := labelWeight_approx_aux hg hn k
  have e : |(1 - lam) - (1 - T g ((k : ℝ) / n))| = |lam - T g ((k : ℝ) / n)| := by
    rw [← abs_neg]
    congr 1
    ring
  rw [e] at h1
  have h3 : |xlogx (1 - lam) - xlogx (1 - T g ((k : ℝ) / n))| ≤ Kx η * ((B + 4 * L) / n) :=
    h1.trans (mul_le_mul_of_nonneg_left h2 hK)
  have hE : (0 : ℝ) < 1 / n := by positivity
  have hle' : (k : ℝ) / n ≤ (k : ℝ) / n + 1 / n := by linarith
  have hbound : ∀ s ∈ Ι ((k : ℝ) / n) ((k : ℝ) / n + 1 / n),
      ‖xlogx (1 - T g s) - xlogx (1 - T g ((k : ℝ) / n))‖ ≤ Kx η * (L / 4 + B) * (1 / n) := by
    intro s hs
    rw [uIoc_of_le hle'] at hs
    rw [Real.norm_eq_abs]
    refine (F_lip hg s _).trans (mul_le_mul_of_nonneg_left ?_ (mul_nonneg hK (by linarith)))
    rw [abs_of_nonneg (by linarith [hs.1])]
    linarith [hs.2]
  have hI := intervalIntegral.norm_integral_le_of_norm_le_const hbound
  have hsub : ∫ s in ((k : ℝ) / n)..((k : ℝ) / n + 1 / n),
        (xlogx (1 - T g s) - xlogx (1 - T g ((k : ℝ) / n)))
      = (∫ s in ((k : ℝ) / n)..((k : ℝ) / n + 1 / n), xlogx (1 - T g s))
        - xlogx (1 - T g ((k : ℝ) / n)) * (1 / n) := by
    rw [intervalIntegral.integral_sub ((F_continuous hg).intervalIntegrable _ _)
      intervalIntegrable_const, intervalIntegral.integral_const, smul_eq_mul, add_sub_cancel_left]
    ring
  rw [hsub, Real.norm_eq_abs, add_sub_cancel_left, abs_of_pos hE] at hI
  have e2 : (1 / (n : ℝ)) * xlogx (1 - lam)
        - ∫ s in ((k : ℝ) / n)..((k : ℝ) / n + 1 / n), xlogx (1 - T g s)
      = (1 / (n : ℝ)) * (xlogx (1 - lam) - xlogx (1 - T g ((k : ℝ) / n)))
        - ((∫ s in ((k : ℝ) / n)..((k : ℝ) / n + 1 / n), xlogx (1 - T g s))
          - xlogx (1 - T g ((k : ℝ) / n)) * (1 / n)) := by ring
  have h3' : |(1 / (n : ℝ)) * (xlogx (1 - lam) - xlogx (1 - T g ((k : ℝ) / n)))|
      ≤ (1 / (n : ℝ)) * (Kx η * ((B + 4 * L) / n)) := by
    rw [abs_mul, abs_of_pos hE]
    exact mul_le_mul_of_nonneg_left h3 hE.le
  have e3 : (Kx η * (B + 4 * L) + Kx η * (L / 4 + B)) / (n : ℝ) ^ 2
      = (1 / (n : ℝ)) * (Kx η * ((B + 4 * L) / n)) + Kx η * (L / 4 + B) * (1 / n) * (1 / n) := by
    field_simp
  rw [e2, e3]
  rw [abs_le] at h3' hI ⊢
  constructor <;> linarith

theorem sum_Icc_eq_sum_range (n : ℕ) (f : ℤ → ℝ) :
    ∑ k ∈ Finset.Icc (-(n : ℤ)) (2 * (n : ℤ) - 1), f k
      = ∑ i ∈ Finset.range (3 * n), f ((i : ℤ) - n) := by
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

end DiscretizeScore

/-- Estimate (6): `|λ_s - (T g)(s/n)| ≤ C/n` uniformly in the label `s`. -/
theorem labelWeight_cellWeight_approx (hg : GoodTarget g b B η L) :
    ∃ C : ℝ, ∀ n : ℕ, 0 < n → ∀ k : ℤ,
      |labelWeight (cellWeight g n) k - T g ((k : ℝ) / n)| ≤ C / n :=
  ⟨B + 4 * L, fun _ hn k => DiscretizeScore.labelWeight_approx_aux hg hn k⟩

/-- For all large `n` every label weight is at most `1 - η/2`. -/
theorem labelWeight_cellWeight_le (hg : GoodTarget g b B η L) :
    ∀ᶠ n : ℕ in atTop, ∀ k : ℤ, labelWeight (cellWeight g n) k ≤ 1 - η / 2 := by
  have h1 : ∀ᶠ n : ℕ in atTop, (B + 4 * L) / (n : ℝ) < η / 2 :=
    (tendsto_const_div_atTop_nhds_zero_nat (B + 4 * L)).eventually_lt_const
      (half_pos hg.η_pos)
  filter_upwards [h1, eventually_gt_atTop 0] with n hn hpos k
  have h2 := DiscretizeScore.labelWeight_approx_aux hg hpos k
  have h3 := hg.slack ((k : ℝ) / n)
  have h4 := (abs_le.mp h2).2
  linarith

/-- Second half of (7): `(1/n) ∑_s φ(1 - λ_s) → ∫_{-1}^{2} φ(1 - T g)`. -/
theorem tendsto_score (hg : GoodTarget g b B η L) :
    Tendsto (fun n : ℕ => (1 / (n : ℝ)) *
        ∑ k ∈ Finset.Icc (-(n : ℤ)) (2 * (n : ℤ) - 1), xlogx (1 - labelWeight (cellWeight g n) k))
      atTop (𝓝 (∫ s in (-1 : ℝ)..2, xlogx (1 - T g s))) := by
  set K : ℝ := DiscretizeScore.Kx η * (B + 4 * L) + DiscretizeScore.Kx η * (L / 4 + B) with hK
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hlim : Tendsto (fun n : ℕ => 3 * K / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_div_atTop_nhds_zero_nat (3 * K)
  refine squeeze_zero' (Eventually.of_forall fun n => norm_nonneg _) ?_ hlim
  filter_upwards [labelWeight_cellWeight_le hg, eventually_gt_atTop 0] with n hle hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hsplit : ∫ s in (-1 : ℝ)..2, xlogx (1 - T g s)
      = ∑ k ∈ Finset.Icc (-(n : ℤ)) (2 * (n : ℤ) - 1),
        ∫ s in ((k : ℝ) / n)..((k : ℝ) / n + 1 / n), xlogx (1 - T g s) := by
    rw [DiscretizeScore.sum_Icc_eq_sum_range]
    have h := intervalIntegral.sum_integral_adjacent_intervals
      (f := fun s => xlogx (1 - T g s)) (μ := volume)
      (a := fun i : ℕ => ((i : ℝ) - n) / n) (n := 3 * n)
      (fun i _ => (DiscretizeScore.F_continuous hg).intervalIntegrable _ _)
    have e0 : (((0 : ℕ) : ℝ) - n) / n = -1 := by
      field_simp
      simp
    have e1 : (((3 * n : ℕ) : ℝ) - n) / n = 2 := by
      push_cast
      field_simp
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
  calc |∑ k ∈ Finset.Icc (-(n : ℤ)) (2 * (n : ℤ) - 1),
          ((1 / (n : ℝ)) * xlogx (1 - labelWeight (cellWeight g n) k)
            - ∫ s in ((k : ℝ) / n)..((k : ℝ) / n + 1 / n), xlogx (1 - T g s))|
      ≤ ∑ k ∈ Finset.Icc (-(n : ℤ)) (2 * (n : ℤ) - 1),
          |(1 / (n : ℝ)) * xlogx (1 - labelWeight (cellWeight g n) k)
            - ∫ s in ((k : ℝ) / n)..((k : ℝ) / n + 1 / n), xlogx (1 - T g s)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _k ∈ Finset.Icc (-(n : ℤ)) (2 * (n : ℤ) - 1), K / (n : ℝ) ^ 2 :=
        Finset.sum_le_sum fun k _ => DiscretizeScore.score_term hg hn k (hle k)
    _ = 3 * K / n := by
        rw [Finset.sum_const, Int.card_Icc, nsmul_eq_mul]
        have hc : (2 * (n : ℤ) - 1 + 1 - -(n : ℤ)).toNat = 3 * n := by omega
        rw [hc]
        push_cast
        field_simp

end A322859
