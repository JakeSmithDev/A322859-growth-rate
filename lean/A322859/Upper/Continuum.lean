import A322859.Upper.Basic

/-!
The exact comparison with the continuum (notes, Section 2.3).

Given an `n × n` matrix `p` with nonnegative entries, all row and column sums equal to `1`
and all label weights at most `1`, the piecewise-constant density `g = n * p i j` on the cell
`[i/n, (i+1)/n) × [j/n, (j+1)/n)` is feasible, has finite entropy, and

    Φ(g) ≥ -(1/n) ∑_{ij} p_ij log (n p_ij) - 1 - (1/n) ∑_k φ(1 - λ_k).

Consequently the right-hand side is at most `V`.

Outline of the proof (all auxiliary declarations are in the namespace `A322859.Continuum`):

* `scoreKernel` is the kernel `K`; `sum_scoreKernel` is the partition of unity
  `∑_k K(z - k) = 1` and `integral_scoreKernel` says that `K` has total mass `1`.
* `cellInd`, `stepFun`: step functions on the grid of mesh `1/n`; `integral_stepFun`,
  `integral_stepFun_fst/snd` and `T_stepFun` compute their board integral, marginals and score
  density.
* `cellDensity p` is the density `g`.  `T_cellDensity` shows
  `T g s = ∑_k λ_k K(n s - k)`, hence `1 - T g s = ∑_k K(n s - k) (1 - λ_k)`
  (`one_sub_T_cellDensity`); this gives feasibility (`feasible_cellDensity`) and, by Jensen's
  inequality and integration, the bound on the score term (`integral_score_le`).
-/

namespace A322859

open Finset MeasureTheory

/-! The auxiliary definitions and lemmas live in the namespace `A322859.Continuum`, so that
their names cannot clash with helper lemmas of the other files of the upper bound. -/
namespace Continuum

/-! ### The score kernel `K` -/

/-- The score kernel of a unit cell: `K z` is half the length of `[0,1) ∩ [-z, 2 - z)`.
Explicitly `K z = (1 + z)/2` on `[-1,0]`, `1/2` on `[0,1]`, `(2 - z)/2` on `[1,2]` and `0`
elsewhere. -/
noncomputable def scoreKernel (z : ℝ) : ℝ :=
  (1 / 2) * max (min 1 (2 - z) - max 0 (-z)) 0

theorem scoreKernel_nonneg (z : ℝ) : 0 ≤ scoreKernel z := by
  unfold scoreKernel
  have := le_max_right (min 1 (2 - z) - max 0 (-z)) 0
  linarith

theorem scoreKernel_of_le_neg_one {z : ℝ} (hz : z ≤ -1) : scoreKernel z = 0 := by
  unfold scoreKernel
  rw [min_eq_left (show (1 : ℝ) ≤ 2 - z by linarith), max_eq_right (show (0 : ℝ) ≤ -z by linarith),
    max_eq_right (show (1 : ℝ) - -z ≤ 0 by linarith)]
  ring

theorem scoreKernel_of_neg_one_zero {z : ℝ} (hz : -1 ≤ z) (hz' : z ≤ 0) :
    scoreKernel z = (1 + z) / 2 := by
  unfold scoreKernel
  rw [min_eq_left (show (1 : ℝ) ≤ 2 - z by linarith), max_eq_right (show (0 : ℝ) ≤ -z by linarith),
    max_eq_left (show (0 : ℝ) ≤ 1 - -z by linarith)]
  ring

theorem scoreKernel_of_zero_one {z : ℝ} (hz : 0 ≤ z) (hz' : z ≤ 1) : scoreKernel z = 1 / 2 := by
  unfold scoreKernel
  rw [min_eq_left (show (1 : ℝ) ≤ 2 - z by linarith), max_eq_left (show -z ≤ (0 : ℝ) by linarith),
    max_eq_left (show (0 : ℝ) ≤ 1 - 0 by norm_num)]
  ring

theorem scoreKernel_of_one_two {z : ℝ} (hz : 1 ≤ z) (hz' : z ≤ 2) :
    scoreKernel z = (2 - z) / 2 := by
  unfold scoreKernel
  rw [min_eq_right (show 2 - z ≤ (1 : ℝ) by linarith), max_eq_left (show -z ≤ (0 : ℝ) by linarith),
    max_eq_left (show (0 : ℝ) ≤ 2 - z - 0 by linarith)]
  ring

theorem scoreKernel_of_two_le {z : ℝ} (hz : 2 ≤ z) : scoreKernel z = 0 := by
  unfold scoreKernel
  rw [min_eq_right (show 2 - z ≤ (1 : ℝ) by linarith), max_eq_left (show -z ≤ (0 : ℝ) by linarith),
    max_eq_right (show 2 - z - 0 ≤ (0 : ℝ) by linarith)]
  ring

theorem continuous_scoreKernel : Continuous scoreKernel := by
  unfold scoreKernel
  fun_prop

/-- Partition of unity: the integer translates of `K` sum to `1`. -/
theorem sum_scoreKernel (z : ℝ) (S : Finset ℤ) (h0 : ⌊z⌋ - 1 ∈ S) (h1 : ⌊z⌋ ∈ S)
    (h2 : ⌊z⌋ + 1 ∈ S) : ∑ k ∈ S, scoreKernel (z - k) = 1 := by
  have hm1 : (⌊z⌋ : ℝ) ≤ z := Int.floor_le z
  have hm2 : z < ⌊z⌋ + 1 := Int.lt_floor_add_one z
  have hsub : ({⌊z⌋ - 1, ⌊z⌋, ⌊z⌋ + 1} : Finset ℤ) ⊆ S := by
    intro k hk
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    rcases hk with rfl | rfl | rfl <;> assumption
  rw [← Finset.sum_subset hsub]
  · rw [Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_singleton]; omega),
      Finset.sum_insert (by simp only [Finset.mem_singleton]; omega), Finset.sum_singleton]
    rw [scoreKernel_of_one_two (by push_cast; linarith) (by push_cast; linarith),
      scoreKernel_of_zero_one (by linarith) (by linarith),
      scoreKernel_of_neg_one_zero (by push_cast; linarith) (by push_cast; linarith)]
    push_cast
    ring
  · intro k _ hk
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
    have hcase : k ≤ ⌊z⌋ - 2 ∨ ⌊z⌋ + 2 ≤ k := by omega
    rcases hcase with h | h
    · apply scoreKernel_of_two_le
      have : (k : ℝ) ≤ ⌊z⌋ - 2 := by exact_mod_cast h
      linarith
    · apply scoreKernel_of_le_neg_one
      have : (⌊z⌋ : ℝ) + 2 ≤ k := by exact_mod_cast h
      linarith

/-- The kernel has total mass `1`. -/
theorem integral_scoreKernel {A B : ℝ} (hA : A ≤ -1) (hB : 2 ≤ B) :
    ∫ z in A..B, scoreKernel z = 1 := by
  have hint : ∀ a b : ℝ, IntervalIntegrable scoreKernel volume a b := fun a b =>
    continuous_scoreKernel.intervalIntegrable a b
  have s1 := intervalIntegral.integral_add_adjacent_intervals (hint A (-1)) (hint (-1) B)
  have s2 := intervalIntegral.integral_add_adjacent_intervals (hint (-1) 0) (hint 0 B)
  have s3 := intervalIntegral.integral_add_adjacent_intervals (hint 0 1) (hint 1 B)
  have s4 := intervalIntegral.integral_add_adjacent_intervals (hint 1 2) (hint 2 B)
  have e1 : ∫ z in A..(-1), scoreKernel z = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ))]
    · simp
    · intro z hz
      rw [Set.uIcc_of_le hA] at hz
      exact scoreKernel_of_le_neg_one hz.2
  have e5 : ∫ z in (2 : ℝ)..B, scoreKernel z = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ))]
    · simp
    · intro z hz
      rw [Set.uIcc_of_le hB] at hz
      exact scoreKernel_of_two_le hz.1
  have e3 : ∫ z in (0 : ℝ)..1, scoreKernel z = 1 / 2 := by
    rw [intervalIntegral.integral_congr (g := fun _ => (1 / 2 : ℝ))]
    · simp
    · intro z hz
      rw [Set.uIcc_of_le zero_le_one] at hz
      exact scoreKernel_of_zero_one hz.1 hz.2
  have e2 : ∫ z in (-1 : ℝ)..0, scoreKernel z = 1 / 4 := by
    rw [intervalIntegral.integral_congr (g := fun z => (1 / 2 : ℝ) + (1 / 2) * z)]
    · have hadd := intervalIntegral.integral_add (μ := volume) (a := (-1 : ℝ)) (b := 0)
        (f := fun _ => (1 / 2 : ℝ)) (g := fun z => (1 / 2 : ℝ) * z) intervalIntegrable_const
        ((continuous_const.mul continuous_id).intervalIntegrable _ _)
      rw [hadd, intervalIntegral.integral_const_mul, integral_id]
      simp
      norm_num
    · intro z hz
      rw [Set.uIcc_of_le (by norm_num)] at hz
      simp only
      rw [scoreKernel_of_neg_one_zero hz.1 hz.2]
      ring
  have e4 : ∫ z in (1 : ℝ)..2, scoreKernel z = 1 / 4 := by
    rw [intervalIntegral.integral_congr (g := fun z => (1 : ℝ) + (-1 / 2) * z)]
    · have hadd := intervalIntegral.integral_add (μ := volume) (a := (1 : ℝ)) (b := 2)
        (f := fun _ => (1 : ℝ)) (g := fun z => (-1 / 2 : ℝ) * z) intervalIntegrable_const
        ((continuous_const.mul continuous_id).intervalIntegrable _ _)
      rw [hadd, intervalIntegral.integral_const_mul, integral_id]
      simp
      norm_num
    · intro z hz
      rw [Set.uIcc_of_le (by norm_num)] at hz
      simp only
      rw [scoreKernel_of_one_two hz.1 hz.2]
      ring
  linarith

/-! ### Cell indicators -/

/-- The indicator function of the `i`-th cell `[i/n, (i+1)/n)` of `[0,1)`. -/
noncomputable def cellInd (n i : ℕ) (x : ℝ) : ℝ :=
  (Set.Ico ((i : ℝ) / n) (((i : ℝ) + 1) / n)).indicator (fun _ => (1 : ℝ)) x

theorem cellInd_nonneg (n i : ℕ) (x : ℝ) : 0 ≤ cellInd n i x := by
  unfold cellInd
  rw [Set.indicator_apply]
  split_ifs <;> norm_num

theorem cellInd_le_one (n i : ℕ) (x : ℝ) : cellInd n i x ≤ 1 := by
  unfold cellInd
  rw [Set.indicator_apply]
  split_ifs <;> norm_num

theorem abs_cellInd_le_one (n i : ℕ) (x : ℝ) : |cellInd n i x| ≤ 1 := by
  rw [abs_of_nonneg (cellInd_nonneg n i x)]
  exact cellInd_le_one n i x

theorem measurable_cellInd (n i : ℕ) : Measurable (cellInd n i) :=
  measurable_const.indicator measurableSet_Ico

theorem cellInd_eq_zero_of_notMem {n : ℕ} (hn : 0 < n) {x : ℝ} (hx : x ∉ Set.Ico (0 : ℝ) 1)
    (i : Fin n) : cellInd n i x = 0 := by
  unfold cellInd
  apply Set.indicator_of_notMem
  intro h
  apply hx
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hi : ((i : ℕ) : ℝ) + 1 ≤ n := by exact_mod_cast i.2
  constructor
  · exact le_trans (by positivity) h.1
  · calc x < (((i : ℕ) : ℝ) + 1) / n := h.2
      _ ≤ 1 := by rw [div_le_one hn']; exact hi

theorem cellInd_of_mem {n : ℕ} (hn : 0 < n) {x : ℝ} (hx : x ∈ Set.Ico (0 : ℝ) 1) :
    ∃ i₀ : Fin n, ∀ i : Fin n, cellInd n i x = if i = i₀ then 1 else 0 := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hnx : 0 ≤ (n : ℝ) * x := mul_nonneg hn'.le hx.1
  have hlt : ⌊(n : ℝ) * x⌋₊ < n := by
    rw [Nat.floor_lt hnx]
    nlinarith [hx.2]
  refine ⟨⟨⌊(n : ℝ) * x⌋₊, hlt⟩, fun i => ?_⟩
  have h1 := Nat.floor_le hnx
  have h2 := Nat.lt_floor_add_one ((n : ℝ) * x)
  unfold cellInd
  by_cases h : i = ⟨⌊(n : ℝ) * x⌋₊, hlt⟩
  · rw [ite_eq_left h, Set.indicator_of_mem]
    rw [h]
    constructor
    · rw [div_le_iff₀ hn']
      simp only
      linarith
    · rw [lt_div_iff₀ hn']
      simp only
      linarith
  · rw [ite_eq_right h, Set.indicator_of_notMem]
    rintro ⟨h3, h4⟩
    apply h
    apply Fin.ext
    simp only
    symm
    rw [Nat.floor_eq_iff hnx]
    rw [div_le_iff₀ hn'] at h3
    rw [lt_div_iff₀ hn'] at h4
    constructor <;> linarith

/-- Interval integral of the indicator of a half-open interval. -/
theorem integral_indicator_Ico_one {a b c d : ℝ} (hcd : c ≤ d) :
    ∫ x in c..d, (Set.Ico a b).indicator (fun _ => (1 : ℝ)) x = max (min d b - max c a) 0 := by
  rw [intervalIntegral.integral_of_le hcd, ← integral_Ico_eq_integral_Ioc,
    setIntegral_indicator measurableSet_Ico, Set.Ico_inter_Ico, setIntegral_const,
    Measure.real, Real.volume_Ico, ENNReal.toReal_ofReal', smul_eq_mul, mul_one]

theorem intervalIntegrable_indicator_Ico_one (a b c d : ℝ) :
    IntervalIntegrable ((Set.Ico a b).indicator (fun _ => (1 : ℝ))) volume c d := by
  rw [intervalIntegrable_iff]
  exact (intervalIntegrable_iff.mp intervalIntegrable_const).indicator measurableSet_Ico

theorem intervalIntegrable_cellInd (n i : ℕ) (c d : ℝ) :
    IntervalIntegrable (cellInd n i) volume c d :=
  intervalIntegrable_indicator_Ico_one _ _ c d

theorem integral_cellInd {n : ℕ} (hn : 0 < n) (i : Fin n) :
    ∫ x in (0 : ℝ)..1, cellInd n i x = 1 / n := by
  unfold cellInd
  rw [integral_indicator_Ico_one zero_le_one]
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hi : ((i : ℕ) : ℝ) + 1 ≤ n := by exact_mod_cast i.2
  rw [min_eq_right ((div_le_one hn').mpr hi),
    max_eq_right (show (0 : ℝ) ≤ ((i : ℕ) : ℝ) / n by positivity),
    show (((i : ℕ) : ℝ) + 1) / n - ((i : ℕ) : ℝ) / n = 1 / n by ring,
    max_eq_left (show (0 : ℝ) ≤ 1 / n by positivity)]

/-! ### Step functions on the unit square -/

/-- The step function with value `c i j` on the cell `[i/n,(i+1)/n) × [j/n,(j+1)/n)` and `0`
outside `[0,1)²`. -/
noncomputable def stepFun {n : ℕ} (c : Fin n → Fin n → ℝ) (q : ℝ × ℝ) : ℝ :=
  ∑ ij : Fin n × Fin n, c ij.1 ij.2 * (cellInd n ij.1 q.1 * cellInd n ij.2 q.2)

theorem stepFun_eq_zero {n : ℕ} (hn : 0 < n) (c : Fin n → Fin n → ℝ) {q : ℝ × ℝ}
    (hq : q.1 ∉ Set.Ico (0 : ℝ) 1 ∨ q.2 ∉ Set.Ico (0 : ℝ) 1) : stepFun c q = 0 := by
  unfold stepFun
  apply Finset.sum_eq_zero
  intro ij _
  rcases hq with h | h
  · rw [cellInd_eq_zero_of_notMem hn h]
    ring
  · rw [cellInd_eq_zero_of_notMem hn h]
    ring

theorem stepFun_eq_of_mem {n : ℕ} (hn : 0 < n) {q : ℝ × ℝ} (h1 : q.1 ∈ Set.Ico (0 : ℝ) 1)
    (h2 : q.2 ∈ Set.Ico (0 : ℝ) 1) :
    ∃ i j : Fin n, ∀ c : Fin n → Fin n → ℝ, stepFun c q = c i j := by
  obtain ⟨i₀, hi⟩ := cellInd_of_mem hn h1
  obtain ⟨j₀, hj⟩ := cellInd_of_mem hn h2
  refine ⟨i₀, j₀, fun c => ?_⟩
  unfold stepFun
  rw [Finset.sum_eq_single (i₀, j₀)]
  · simp [hi, hj]
  · rintro ⟨i, j⟩ _ hne
    rw [hi, hj]
    by_cases h : i = i₀
    · have : j ≠ j₀ := by
        rintro rfl
        exact hne (by rw [h])
      simp [this]
    · simp [h]
  · intro h
    exact absurd (Finset.mem_univ _) h

theorem comp_stepFun {n : ℕ} (hn : 0 < n) (f : ℝ → ℝ) (hf : f 0 = 0) (c : Fin n → Fin n → ℝ)
    (q : ℝ × ℝ) : f (stepFun c q) = stepFun (fun i j => f (c i j)) q := by
  by_cases h1 : q.1 ∈ Set.Ico (0 : ℝ) 1
  · by_cases h2 : q.2 ∈ Set.Ico (0 : ℝ) 1
    · obtain ⟨i, j, h⟩ := stepFun_eq_of_mem hn h1 h2
      rw [h, h]
    · rw [stepFun_eq_zero hn c (Or.inr h2), stepFun_eq_zero hn _ (Or.inr h2), hf]
  · rw [stepFun_eq_zero hn c (Or.inl h1), stepFun_eq_zero hn _ (Or.inl h1), hf]

theorem stepFun_nonneg {n : ℕ} (c : Fin n → Fin n → ℝ) (hc : ∀ i j, 0 ≤ c i j) (q : ℝ × ℝ) :
    0 ≤ stepFun c q := by
  unfold stepFun
  exact Finset.sum_nonneg fun ij _ =>
    mul_nonneg (hc _ _) (mul_nonneg (cellInd_nonneg _ _ _) (cellInd_nonneg _ _ _))

theorem measurable_cell_term (n : ℕ) (a : ℝ) (i j : ℕ) :
    Measurable fun q : ℝ × ℝ => a * (cellInd n i q.1 * cellInd n j q.2) :=
  measurable_const.mul (((measurable_cellInd n i).comp measurable_fst).mul
    ((measurable_cellInd n j).comp measurable_snd))

theorem measurable_stepFun {n : ℕ} (c : Fin n → Fin n → ℝ) : Measurable (stepFun c) := by
  unfold stepFun
  exact Finset.measurable_sum _ fun ij _ => measurable_cell_term n _ _ _

theorem stepFun_support {n : ℕ} (hn : 0 < n) (c : Fin n → Fin n → ℝ) (q : ℝ × ℝ)
    (hq : q ∉ unitSquare) : stepFun c q = 0 := by
  apply stepFun_eq_zero hn
  by_contra hcon
  rw [not_or, not_not, not_not] at hcon
  apply hq
  exact ⟨⟨hcon.1.1, hcon.1.2.le⟩, ⟨hcon.2.1, hcon.2.2.le⟩⟩

theorem integrableOn_cell_term (n : ℕ) (a : ℝ) (i j : ℕ) :
    IntegrableOn (fun q : ℝ × ℝ => a * (cellInd n i q.1 * cellInd n j q.2)) unitSquare := by
  refine Measure.integrableOn_of_bounded (M := |a|) (by simp [volume_unitSquare])
    (measurable_cell_term n a i j).aestronglyMeasurable (Filter.Eventually.of_forall fun q => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_mul]
  have h1 := abs_cellInd_le_one n i q.1
  have h2 := abs_cellInd_le_one n j q.2
  calc |a| * (|cellInd n i q.1| * |cellInd n j q.2|) ≤ |a| * (1 * 1) := by gcongr
    _ = |a| := by ring

theorem integrableOn_stepFun {n : ℕ} (c : Fin n → Fin n → ℝ) :
    IntegrableOn (stepFun c) unitSquare := by
  unfold stepFun
  exact integrable_finsetSum _ fun ij _ => integrableOn_cell_term n _ _ _

/-- The integral of a step function over the unit square. -/
theorem integral_stepFun {n : ℕ} (hn : 0 < n) (c : Fin n → Fin n → ℝ) :
    ∫ q in unitSquare, stepFun c q =
      ∑ ij : Fin n × Fin n, c ij.1 ij.2 * ((1 / (n : ℝ)) * (1 / (n : ℝ))) := by
  unfold stepFun
  rw [integral_finsetSum _ fun ij _ => integrableOn_cell_term n _ _ _]
  refine Finset.sum_congr rfl fun ij _ => ?_
  rw [integral_const_mul]
  congr 1
  unfold unitSquare
  rw [Measure.volume_eq_prod, setIntegral_prod_mul, integral_Icc_eq_integral_Ioc,
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
    ← intervalIntegral.integral_of_le zero_le_one, integral_cellInd hn, integral_cellInd hn]

/-! ### Marginals of a step function -/

theorem integral_stepFun_snd {n : ℕ} (hn : 0 < n) (c : Fin n → Fin n → ℝ) (x : ℝ) :
    ∫ y in (0 : ℝ)..1, stepFun c (x, y) =
      ∑ ij : Fin n × Fin n, c ij.1 ij.2 * cellInd n ij.1 x * (1 / (n : ℝ)) := by
  unfold stepFun
  rw [intervalIntegral.integral_finsetSum]
  · refine Finset.sum_congr rfl fun ij _ => ?_
    simp only
    rw [← integral_cellInd hn ij.2, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun y _ => ?_
    ring
  · intro ij _
    simp only
    exact ((intervalIntegrable_cellInd n ij.2 0 1).const_mul _).const_mul _

theorem integral_stepFun_fst {n : ℕ} (hn : 0 < n) (c : Fin n → Fin n → ℝ) (y : ℝ) :
    ∫ x in (0 : ℝ)..1, stepFun c (x, y) =
      ∑ ij : Fin n × Fin n, c ij.1 ij.2 * cellInd n ij.2 y * (1 / (n : ℝ)) := by
  unfold stepFun
  rw [intervalIntegral.integral_finsetSum]
  · refine Finset.sum_congr rfl fun ij _ => ?_
    simp only
    rw [← integral_cellInd hn ij.1, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun x _ => ?_
    ring
  · intro ij _
    simp only
    exact ((intervalIntegrable_cellInd n ij.1 0 1).mul_const _).const_mul _

/-! ### The score density of a step function -/

theorem cellInd_mul_cellInd (n i j : ℕ) (s x : ℝ) :
    cellInd n i x * cellInd n j ((s + x) / 2) =
      (Set.Ico (max ((i : ℝ) / n) (2 * ((j : ℝ) / n) - s))
        (min (((i : ℝ) + 1) / n) (2 * (((j : ℝ) + 1) / n) - s))).indicator
          (fun _ => (1 : ℝ)) x := by
  unfold cellInd
  simp only [Set.indicator_apply, Set.mem_Ico, max_le_iff, lt_min_iff]
  by_cases hA : (i : ℝ) / n ≤ x ∧ x < ((i : ℝ) + 1) / n
  · by_cases hB : (j : ℝ) / n ≤ (s + x) / 2 ∧ (s + x) / 2 < ((j : ℝ) + 1) / n
    · have hC : ((i : ℝ) / n ≤ x ∧ 2 * ((j : ℝ) / n) - s ≤ x) ∧
          x < ((i : ℝ) + 1) / n ∧ x < 2 * (((j : ℝ) + 1) / n) - s :=
        ⟨⟨hA.1, by linarith [hB.1]⟩, hA.2, by linarith [hB.2]⟩
      rw [ite_eq_left hA, ite_eq_left hB, ite_eq_left hC, mul_one]
    · have hC : ¬(((i : ℝ) / n ≤ x ∧ 2 * ((j : ℝ) / n) - s ≤ x) ∧
          x < ((i : ℝ) + 1) / n ∧ x < 2 * (((j : ℝ) + 1) / n) - s) := by
        rintro ⟨⟨_, h1⟩, _, h2⟩
        exact hB ⟨by linarith, by linarith⟩
      rw [ite_eq_left hA, ite_eq_right hB, ite_eq_right hC, mul_zero]
  · have hC : ¬(((i : ℝ) / n ≤ x ∧ 2 * ((j : ℝ) / n) - s ≤ x) ∧
        x < ((i : ℝ) + 1) / n ∧ x < 2 * (((j : ℝ) + 1) / n) - s) := by
      rintro ⟨⟨h1, _⟩, h2, _⟩
      exact hA ⟨h1, h2⟩
    rw [ite_eq_right hA, ite_eq_right hC, zero_mul]

theorem kernel_aux (a w d : ℝ) (ha : 0 ≤ a) (hw : 0 ≤ w) (haw : a + w ≤ 1) :
    max (min 1 (min (a + w) (a + d * w + 2 * w)) - max 0 (max a (a + d * w))) 0 =
      w * max (min 1 (2 + d) - max 0 d) 0 := by
  have h1 : min 1 (min (a + w) (a + d * w + 2 * w)) = a + w * min 1 (2 + d) := by
    rcases le_total 1 (2 + d) with h | h
    · have := mul_nonneg hw (sub_nonneg.mpr h)
      rw [min_eq_left h, min_eq_left (show a + w ≤ a + d * w + 2 * w by linarith),
        min_eq_right haw]
      ring
    · have := mul_nonneg hw (sub_nonneg.mpr h)
      rw [min_eq_right h, min_eq_right (show a + d * w + 2 * w ≤ a + w by linarith),
        min_eq_right (show a + d * w + 2 * w ≤ 1 by linarith)]
      ring
  have h2 : max 0 (max a (a + d * w)) = a + w * max 0 d := by
    rcases le_total 0 d with h | h
    · have := mul_nonneg hw h
      rw [max_eq_right h, max_eq_right (show a ≤ a + d * w by linarith),
        max_eq_right (show 0 ≤ a + d * w by linarith)]
      ring
    · have := mul_nonneg hw (sub_nonneg.mpr h)
      rw [max_eq_left h, max_eq_left (show a + d * w ≤ a by linarith), max_eq_right ha]
      ring
  rw [h1, h2,
    show a + w * min 1 (2 + d) - (a + w * max 0 d) = w * (min 1 (2 + d) - max 0 d) by ring,
    mul_max_of_nonneg _ _ hw, mul_zero]

/-- The score kernel of the cell `(i, j)`. -/
theorem integral_cell_kernel {n : ℕ} (hn : 0 < n) (i j : Fin n) (s : ℝ) :
    ∫ x in (0 : ℝ)..1, cellInd n i x * cellInd n j ((s + x) / 2) =
      2 / (n : ℝ) *
        scoreKernel ((n : ℝ) * s - ((2 * ((j : ℕ) : ℤ) - ((i : ℕ) : ℤ) : ℤ) : ℝ)) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hi : ((i : ℕ) : ℝ) + 1 ≤ n := by exact_mod_cast i.2
  rw [show (fun x => cellInd n i x * cellInd n j ((s + x) / 2)) = _ from
    funext (cellInd_mul_cellInd n i j s), integral_indicator_Ico_one zero_le_one]
  have e1 : (((i : ℕ) : ℝ) + 1) / n = ((i : ℕ) : ℝ) / n + 1 / n := by ring
  have e2 : 2 * ((((j : ℕ) : ℝ) + 1) / n) - s =
      ((i : ℕ) : ℝ) / n + (2 * ((j : ℕ) : ℝ) - ((i : ℕ) : ℝ) - n * s) * (1 / n) + 2 * (1 / n) := by
    field_simp
    ring
  have e3 : 2 * (((j : ℕ) : ℝ) / n) - s =
      ((i : ℕ) : ℝ) / n + (2 * ((j : ℕ) : ℝ) - ((i : ℕ) : ℝ) - n * s) * (1 / n) := by
    field_simp
    ring
  have key := kernel_aux (((i : ℕ) : ℝ) / n) (1 / n) (2 * ((j : ℕ) : ℝ) - ((i : ℕ) : ℝ) - n * s)
    (by positivity) (by positivity) (by rw [← e1, div_le_one hn']; exact hi)
  rw [e1, e2, e3, key]
  unfold scoreKernel
  have e4 : (n : ℝ) * s - ((2 * ((j : ℕ) : ℤ) - ((i : ℕ) : ℤ) : ℤ) : ℝ) =
      -(2 * ((j : ℕ) : ℝ) - ((i : ℕ) : ℝ) - n * s) := by
    push_cast
    ring
  rw [e4, sub_neg_eq_add, neg_neg]
  ring

theorem T_stepFun {n : ℕ} (hn : 0 < n) (c : Fin n → Fin n → ℝ) (s : ℝ) :
    T (stepFun c) s = ∑ ij : Fin n × Fin n, c ij.1 ij.2 * (1 / (n : ℝ)) *
      scoreKernel ((n : ℝ) * s - ((2 * ((ij.2 : ℕ) : ℤ) - ((ij.1 : ℕ) : ℤ) : ℤ) : ℝ)) := by
  unfold T stepFun
  rw [intervalIntegral.integral_finsetSum, Finset.mul_sum]
  · refine Finset.sum_congr rfl fun ij _ => ?_
    simp only
    rw [intervalIntegral.integral_const_mul, integral_cell_kernel hn]
    ring
  · intro ij _
    simp only
    refine IntervalIntegrable.const_mul ?_ _
    rw [show (fun x => cellInd n ij.1 x * cellInd n ij.2 ((s + x) / 2)) = _ from
      funext (cellInd_mul_cellInd n ij.1 ij.2 s)]
    exact intervalIntegrable_indicator_Ico_one _ _ _ _

/-! ### Label weights -/

theorem labelWeight_nonneg {n : ℕ} (p : Fin n → Fin n → ℝ) (hp : ∀ i j, 0 ≤ p i j) (k : ℤ) :
    0 ≤ labelWeight p k := by
  unfold labelWeight
  refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => ?_
  split_ifs
  · exact hp i j
  · exact le_rfl

theorem labelWeight_eq_zero {n : ℕ} (p : Fin n → Fin n → ℝ) {k : ℤ}
    (hk : k ≤ -(n : ℤ) ∨ 2 * (n : ℤ) - 1 ≤ k) : labelWeight p k = 0 := by
  unfold labelWeight
  refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
  rw [ite_eq_right]
  have := i.2
  have := j.2
  omega

theorem sum_labelWeight_mul {n : ℕ} (p : Fin n → Fin n → ℝ) (S : Finset ℤ)
    (hS : ∀ i j : Fin n, 2 * ((j : ℕ) : ℤ) - ((i : ℕ) : ℤ) ∈ S) (F : ℤ → ℝ) :
    ∑ k ∈ S, labelWeight p k * F k =
      ∑ ij : Fin n × Fin n, p ij.1 ij.2 * F (2 * ((ij.2 : ℕ) : ℤ) - ((ij.1 : ℕ) : ℤ)) := by
  unfold labelWeight
  rw [Fintype.sum_prod_type]
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp_rw [ite_mul, zero_mul]
  rw [Finset.sum_ite_eq, ite_eq_left (hS i j)]

/-! ### The density attached to a matrix -/

/-- The piecewise-constant density with value `n * p i j` on the cell
`[i/n,(i+1)/n) × [j/n,(j+1)/n)`. -/
noncomputable def cellDensity {n : ℕ} (p : Fin n → Fin n → ℝ) : ℝ × ℝ → ℝ :=
  stepFun fun i j => (n : ℝ) * p i j

theorem marginal_fst_cellDensity {n : ℕ} (hn : 0 < n) (p : Fin n → Fin n → ℝ)
    (hrow : ∀ i, ∑ j, p i j = 1) {x : ℝ} (hx : x ∈ Set.Ico (0 : ℝ) 1) :
    ∫ y in (0 : ℝ)..1, cellDensity p (x, y) = 1 := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  unfold cellDensity
  rw [integral_stepFun_snd hn]
  obtain ⟨i₀, hi⟩ := cellInd_of_mem hn hx
  rw [Fintype.sum_prod_type, Finset.sum_eq_single i₀]
  · refine (Finset.sum_congr rfl fun j _ => ?_).trans (hrow i₀)
    simp only [hi, ↓reduceIte]
    field_simp
  · intro i _ hne
    refine Finset.sum_eq_zero fun j _ => ?_
    simp only [hi, hne, ↓reduceIte]
    ring
  · intro h
    exact absurd (Finset.mem_univ _) h

theorem marginal_snd_cellDensity {n : ℕ} (hn : 0 < n) (p : Fin n → Fin n → ℝ)
    (hcol : ∀ j, ∑ i, p i j = 1) {y : ℝ} (hy : y ∈ Set.Ico (0 : ℝ) 1) :
    ∫ x in (0 : ℝ)..1, cellDensity p (x, y) = 1 := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  unfold cellDensity
  rw [integral_stepFun_fst hn]
  obtain ⟨j₀, hj⟩ := cellInd_of_mem hn hy
  rw [Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_eq_single j₀]
  · refine (Finset.sum_congr rfl fun i _ => ?_).trans (hcol j₀)
    simp only [hj, ↓reduceIte]
    field_simp
  · intro j _ hne
    refine Finset.sum_eq_zero fun i _ => ?_
    simp only [hj, hne, ↓reduceIte]
    ring
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- The score density of `cellDensity p` is the label weights interpolated by the kernel. -/
theorem T_cellDensity {n : ℕ} (hn : 0 < n) (p : Fin n → Fin n → ℝ) (s : ℝ) (S : Finset ℤ)
    (hS : ∀ i j : Fin n, 2 * ((j : ℕ) : ℤ) - ((i : ℕ) : ℤ) ∈ S) :
    T (cellDensity p) s = ∑ k ∈ S, labelWeight p k * scoreKernel ((n : ℝ) * s - k) := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  unfold cellDensity
  rw [T_stepFun hn, sum_labelWeight_mul p S hS (fun k => scoreKernel ((n : ℝ) * s - k))]
  refine Finset.sum_congr rfl fun ij _ => ?_
  rw [show (n : ℝ) * p ij.1 ij.2 * (1 / (n : ℝ)) = p ij.1 ij.2 by field_simp]

theorem one_sub_T_cellDensity {n : ℕ} (hn : 0 < n) (p : Fin n → Fin n → ℝ) (s : ℝ)
    (S : Finset ℤ) (hS : ∀ i j : Fin n, 2 * ((j : ℕ) : ℤ) - ((i : ℕ) : ℤ) ∈ S)
    (h0 : ⌊(n : ℝ) * s⌋ - 1 ∈ S) (h1 : ⌊(n : ℝ) * s⌋ ∈ S) (h2 : ⌊(n : ℝ) * s⌋ + 1 ∈ S) :
    1 - T (cellDensity p) s =
      ∑ k ∈ S, scoreKernel ((n : ℝ) * s - k) * (1 - labelWeight p k) := by
  rw [T_cellDensity hn p s S hS]
  simp_rw [mul_sub, mul_one]
  rw [Finset.sum_sub_distrib, sum_scoreKernel _ S h0 h1 h2]
  congr 1
  exact Finset.sum_congr rfl fun k _ => mul_comm _ _

theorem T_cellDensity_le_one {n : ℕ} (hn : 0 < n) (p : Fin n → Fin n → ℝ)
    (hcap : ∀ k : ℤ, labelWeight p k ≤ 1) (s : ℝ) : T (cellDensity p) s ≤ 1 := by
  obtain ⟨S, hSdef⟩ : ∃ S : Finset ℤ, S = Finset.Icc (min (-(n : ℤ)) (⌊(n : ℝ) * s⌋ - 1))
      (max (2 * (n : ℤ)) (⌊(n : ℝ) * s⌋ + 1)) := ⟨_, rfl⟩
  have hS : ∀ i j : Fin n, 2 * ((j : ℕ) : ℤ) - ((i : ℕ) : ℤ) ∈ S := by
    intro i j
    have := i.2
    have := j.2
    rw [hSdef, Finset.mem_Icc]
    omega
  have key := one_sub_T_cellDensity hn p s S hS
    (by rw [hSdef, Finset.mem_Icc]; omega) (by rw [hSdef, Finset.mem_Icc]; omega)
    (by rw [hSdef, Finset.mem_Icc]; omega)
  have : 0 ≤ 1 - T (cellDensity p) s := by
    rw [key]
    exact Finset.sum_nonneg fun k _ =>
      mul_nonneg (scoreKernel_nonneg _) (sub_nonneg.mpr (hcap k))
  linarith

theorem feasible_cellDensity {n : ℕ} (hn : 0 < n) (p : Fin n → Fin n → ℝ)
    (hp : ∀ i j, 0 ≤ p i j) (hrow : ∀ i, ∑ j, p i j = 1) (hcol : ∀ j, ∑ i, p i j = 1)
    (hcap : ∀ k : ℤ, labelWeight p k ≤ 1) : Feasible (cellDensity p) where
  measurable := measurable_stepFun _
  nonneg := stepFun_nonneg _ fun i j => mul_nonneg (Nat.cast_nonneg n) (hp i j)
  support := stepFun_support hn _
  marginal_fst := by
    have h : ({1} : Set ℝ)ᶜ ∈ ae (volume : Measure ℝ) :=
      compl_mem_ae_iff.mpr Real.volume_singleton
    filter_upwards [h] with x hx hx01
    exact marginal_fst_cellDensity hn p hrow ⟨hx01.1, lt_of_le_of_ne hx01.2 hx⟩
  marginal_snd := by
    have h : ({1} : Set ℝ)ᶜ ∈ ae (volume : Measure ℝ) :=
      compl_mem_ae_iff.mpr Real.volume_singleton
    filter_upwards [h] with y hy hy01
    exact marginal_snd_cellDensity hn p hcol ⟨hy01.1, lt_of_le_of_ne hy01.2 hy⟩
  capacity := Filter.Eventually.of_forall fun s => T_cellDensity_le_one hn p hcap s

/-! ### Entropy of the density -/

theorem xlogx_cellDensity {n : ℕ} (hn : 0 < n) (p : Fin n → Fin n → ℝ) (q : ℝ × ℝ) :
    xlogx (cellDensity p q) = stepFun (fun i j => xlogx ((n : ℝ) * p i j)) q :=
  comp_stepFun hn xlogx xlogx_zero _ q

theorem finiteEntropy_cellDensity {n : ℕ} (hn : 0 < n) (p : Fin n → Fin n → ℝ) :
    FiniteEntropy (cellDensity p) := by
  unfold FiniteEntropy
  rw [show (fun q => xlogx (cellDensity p q)) = stepFun (fun i j => xlogx ((n : ℝ) * p i j)) from
    funext (xlogx_cellDensity hn p)]
  exact integrableOn_stepFun _

theorem integral_xlogx_cellDensity {n : ℕ} (hn : 0 < n) (p : Fin n → Fin n → ℝ) :
    ∫ q in unitSquare, xlogx (cellDensity p q) =
      (1 / (n : ℝ)) * ∑ i, ∑ j, p i j * Real.log ((n : ℝ) * p i j) := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  rw [show (fun q => xlogx (cellDensity p q)) = stepFun (fun i j => xlogx ((n : ℝ) * p i j)) from
    funext (xlogx_cellDensity hn p)]
  rw [integral_stepFun hn, Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [xlogx]
  field_simp

/-! ### The score term -/

theorem integral_scoreKernel_comp {n : ℕ} (hn : 0 < n) {k : ℤ} (hk1 : -(n : ℤ) + 1 ≤ k)
    (hk2 : k ≤ 2 * (n : ℤ) - 2) :
    ∫ s in (-1 : ℝ)..2, scoreKernel ((n : ℝ) * s - k) = 1 / n := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have h1 : -(n : ℝ) + 1 ≤ k := by exact_mod_cast hk1
  have h2 : (k : ℝ) ≤ 2 * n - 2 := by exact_mod_cast hk2
  rw [intervalIntegral.integral_comp_mul_sub scoreKernel hn' (k : ℝ),
    integral_scoreKernel (A := (n : ℝ) * (-1) - k) (B := (n : ℝ) * 2 - k) (by linarith)
      (by linarith)]
  simp

theorem integral_score_le {n : ℕ} (hn : 0 < n) (p : Fin n → Fin n → ℝ)
    (hcap : ∀ k : ℤ, labelWeight p k ≤ 1) :
    ∫ s in (-1 : ℝ)..2, xlogx (1 - T (cellDensity p) s) ≤
      (1 / (n : ℝ)) *
        ∑ k ∈ Finset.Icc (-(n : ℤ)) (2 * (n : ℤ) - 1), xlogx (1 - labelWeight p k) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  obtain ⟨S, hSdef⟩ : ∃ S : Finset ℤ, S = Finset.Icc (-(n : ℤ) - 1) (2 * (n : ℤ) + 1) :=
    ⟨_, rfl⟩
  have hS : ∀ i j : Fin n, 2 * ((j : ℕ) : ℤ) - ((i : ℕ) : ℤ) ∈ S := by
    intro i j
    have := i.2
    have := j.2
    rw [hSdef, Finset.mem_Icc]
    omega
  have hfloor : ∀ s ∈ Set.Icc (-1 : ℝ) 2,
      -(n : ℤ) ≤ ⌊(n : ℝ) * s⌋ ∧ ⌊(n : ℝ) * s⌋ ≤ 2 * (n : ℤ) := by
    intro s hs
    constructor
    · rw [Int.le_floor]
      push_cast
      nlinarith [mul_nonneg hn'.le (show (0 : ℝ) ≤ s + 1 by linarith [hs.1])]
    · have h1 := Int.floor_le ((n : ℝ) * s)
      have h2 : (n : ℝ) * s ≤ 2 * n := by
        nlinarith [mul_nonneg hn'.le (show (0 : ℝ) ≤ 2 - s by linarith [hs.2])]
      have h3 : (⌊(n : ℝ) * s⌋ : ℝ) ≤ ((2 * (n : ℤ) : ℤ) : ℝ) := by
        push_cast
        linarith
      exact_mod_cast h3
  have hmem : ∀ s ∈ Set.Icc (-1 : ℝ) 2,
      ⌊(n : ℝ) * s⌋ - 1 ∈ S ∧ ⌊(n : ℝ) * s⌋ ∈ S ∧ ⌊(n : ℝ) * s⌋ + 1 ∈ S := by
    intro s hs
    obtain ⟨h1, h2⟩ := hfloor s hs
    rw [hSdef, Finset.mem_Icc, Finset.mem_Icc, Finset.mem_Icc]
    omega
  have hform : ∀ s ∈ Set.Icc (-1 : ℝ) 2, 1 - T (cellDensity p) s =
      ∑ k ∈ S, scoreKernel ((n : ℝ) * s - k) * (1 - labelWeight p k) := by
    intro s hs
    obtain ⟨h0, h1, h2⟩ := hmem s hs
    exact one_sub_T_cellDensity hn p s S hS h0 h1 h2
  have hjensen : ∀ s ∈ Set.Icc (-1 : ℝ) 2,
      xlogx (∑ k ∈ S, scoreKernel ((n : ℝ) * s - k) * (1 - labelWeight p k)) ≤
        ∑ k ∈ S, scoreKernel ((n : ℝ) * s - k) * xlogx (1 - labelWeight p k) := by
    intro s hs
    obtain ⟨h0, h1, h2⟩ := hmem s hs
    exact Real.convexOn_mul_log.map_sum_le (t := S)
      (w := fun k => scoreKernel ((n : ℝ) * s - k)) (p := fun k => 1 - labelWeight p k)
      (fun k _ => scoreKernel_nonneg _) (sum_scoreKernel _ S h0 h1 h2)
      (fun k _ => Set.mem_Ici.mpr (sub_nonneg.mpr (hcap k)))
  have hcontK : ∀ k : ℤ, Continuous fun s : ℝ => scoreKernel ((n : ℝ) * s - k) := fun k =>
    continuous_scoreKernel.comp (by fun_prop)
  have hcont1 : Continuous fun s : ℝ =>
      xlogx (∑ k ∈ S, scoreKernel ((n : ℝ) * s - k) * (1 - labelWeight p k)) := by
    have hx : Continuous xlogx := Real.continuous_mul_log
    exact hx.comp (continuous_finsetSum _ fun k _ => (hcontK k).mul continuous_const)
  have hcont2 : Continuous fun s : ℝ =>
      ∑ k ∈ S, scoreKernel ((n : ℝ) * s - k) * xlogx (1 - labelWeight p k) :=
    continuous_finsetSum _ fun k _ => (hcontK k).mul continuous_const
  calc ∫ s in (-1 : ℝ)..2, xlogx (1 - T (cellDensity p) s)
      = ∫ s in (-1 : ℝ)..2,
          xlogx (∑ k ∈ S, scoreKernel ((n : ℝ) * s - k) * (1 - labelWeight p k)) := by
        refine intervalIntegral.integral_congr fun s hs => ?_
        rw [Set.uIcc_of_le (by norm_num)] at hs
        rw [hform s hs]
    _ ≤ ∫ s in (-1 : ℝ)..2,
          ∑ k ∈ S, scoreKernel ((n : ℝ) * s - k) * xlogx (1 - labelWeight p k) :=
        intervalIntegral.integral_mono_on (by norm_num) (hcont1.intervalIntegrable _ _)
          (hcont2.intervalIntegrable _ _) hjensen
    _ = ∑ k ∈ S, (∫ s in (-1 : ℝ)..2, scoreKernel ((n : ℝ) * s - k)) *
          xlogx (1 - labelWeight p k) := by
        rw [intervalIntegral.integral_finsetSum]
        · refine Finset.sum_congr rfl fun k _ => ?_
          rw [intervalIntegral.integral_mul_const]
        · intro k _
          exact ((hcontK k).mul continuous_const).intervalIntegrable _ _
    _ = ∑ k ∈ S, (1 / (n : ℝ)) * xlogx (1 - labelWeight p k) := by
        refine Finset.sum_congr rfl fun k _ => ?_
        by_cases hk : -(n : ℤ) + 1 ≤ k ∧ k ≤ 2 * (n : ℤ) - 2
        · rw [integral_scoreKernel_comp hn hk.1 hk.2]
        · have h0 : labelWeight p k = 0 := labelWeight_eq_zero p (by omega)
          rw [h0, sub_zero, xlogx_one, mul_zero, mul_zero]
    _ = (1 / (n : ℝ)) *
          ∑ k ∈ Finset.Icc (-(n : ℤ)) (2 * (n : ℤ) - 1), xlogx (1 - labelWeight p k) := by
        rw [← Finset.mul_sum]
        congr 1
        symm
        apply Finset.sum_subset
        · intro k hk
          rw [Finset.mem_Icc] at hk
          rw [hSdef, Finset.mem_Icc]
          omega
        · intro k _ hk
          rw [Finset.mem_Icc] at hk
          have h0 : labelWeight p k = 0 := labelWeight_eq_zero p (by omega)
          rw [h0, sub_zero, xlogx_one]

end Continuum

/-- The discrete functional of a doubly stochastic matrix with label capacities is at most
`V`. -/
theorem discrete_value_le_V {n : ℕ} (hn : 0 < n) (p : Fin n → Fin n → ℝ)
    (hp : ∀ i j, 0 ≤ p i j) (hrow : ∀ i, ∑ j, p i j = 1) (hcol : ∀ j, ∑ i, p i j = 1)
    (hcap : ∀ k : ℤ, labelWeight p k ≤ 1) :
    -((1 / (n : ℝ)) * ∑ i, ∑ j, p i j * Real.log ((n : ℝ) * p i j)) - 1
        - (1 / (n : ℝ)) *
          ∑ k ∈ Finset.Icc (-(n : ℤ)) (2 * (n : ℤ) - 1), xlogx (1 - labelWeight p k) ≤ V := by
  have hPhi := Phi_le_V (Continuum.feasible_cellDensity hn p hp hrow hcol hcap)
    (Continuum.finiteEntropy_cellDensity hn p)
  have hboard := Continuum.integral_xlogx_cellDensity hn p
  have hscore := Continuum.integral_score_le hn p hcap
  unfold Phi at hPhi
  rw [hboard] at hPhi
  linarith

end A322859
