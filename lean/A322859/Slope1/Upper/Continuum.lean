import A322859.Slope1.Upper.Basic
import A322859.Upper.Continuum

/-!
The exact comparison with the continuum for the slope-1 rule (the analogue of
`A322859/Upper/Continuum.lean`; notes-slope, Section 13.1, "Upper bound").

Given an `n × n` matrix `p` with nonnegative entries, all row and column sums equal to `1`
and all slope-1 label weights at most `1`, the piecewise-constant density `g = n * p i j` on
the cell `[i/n, (i+1)/n) × [j/n, (j+1)/n)` is feasible for `T11`, has finite entropy, and

    Φ₁₁(g) ≥ -(1/n) ∑_{ij} p_ij log (n p_ij) - 1 - (1/n) ∑_k φ(1 - λ_k).

Consequently the right-hand side is at most `V11`.

Outline of the proof.  The rule-independent part (cell indicators, step functions, the density
`cellDensity p`, its marginals and its entropy) is reused from the namespace
`A322859.Continuum` of `A322859/Upper/Continuum.lean`.  The slope-1 part is in the namespace
`A322859.Continuum1`:

* `triKernel` is the triangle kernel `K z = (1 - |z|)⁺`; `sum_triKernel` is the partition of
  unity `∑_k K(z - k) = 1` (valid for every real `z`, without any shift) and
  `integral_triKernel` says that `K` has total mass `1`.
* `T11_stepFun` computes the slope-1 score density of a step function, and `T11_cellDensity`
  shows `T11 g s = ∑_k λ_k K(n s - k)`, hence `1 - T11 g s = ∑_k K(n s - k) (1 - λ_k)`
  (`one_sub_T11_cellDensity`); this gives feasibility (`feasible11_cellDensity`) and, by
  Jensen's inequality and integration, the bound on the score term (`integral_score_le1`).
-/

namespace A322859

open Finset MeasureTheory

/-! The auxiliary definitions and lemmas live in the namespace `A322859.Continuum1`, so that
their names cannot clash with helper lemmas of the other files. -/
namespace Continuum1

open Continuum

/-! ### The score kernel `K` -/

/-- The slope-1 score kernel of a unit cell: the triangle `K z = (1 - |z|)⁺`, i.e. the length
of `[0,1) ∩ [-z, 1 - z)`. -/
noncomputable def triKernel (z : ℝ) : ℝ :=
  max (1 - |z|) 0

theorem triKernel_nonneg (z : ℝ) : 0 ≤ triKernel z :=
  le_max_right _ _

theorem triKernel_of_le_neg_one {z : ℝ} (hz : z ≤ -1) : triKernel z = 0 := by
  unfold triKernel
  rw [abs_of_nonpos (show z ≤ 0 by linarith), max_eq_right (show 1 - -z ≤ (0 : ℝ) by linarith)]

theorem triKernel_of_neg_one_zero {z : ℝ} (hz : -1 ≤ z) (hz' : z ≤ 0) :
    triKernel z = 1 + z := by
  unfold triKernel
  rw [abs_of_nonpos hz', max_eq_left (show (0 : ℝ) ≤ 1 - -z by linarith)]
  ring

theorem triKernel_of_zero_one {z : ℝ} (hz : 0 ≤ z) (hz' : z ≤ 1) : triKernel z = 1 - z := by
  unfold triKernel
  rw [abs_of_nonneg hz, max_eq_left (show (0 : ℝ) ≤ 1 - z by linarith)]

theorem triKernel_of_one_le {z : ℝ} (hz : 1 ≤ z) : triKernel z = 0 := by
  unfold triKernel
  rw [abs_of_nonneg (show (0 : ℝ) ≤ z by linarith), max_eq_right (show 1 - z ≤ (0 : ℝ) by linarith)]

theorem triKernel_neg (z : ℝ) : triKernel (-z) = triKernel z := by
  unfold triKernel
  rw [abs_neg]

theorem continuous_triKernel : Continuous triKernel := by
  unfold triKernel
  exact (continuous_const.sub continuous_abs).max continuous_const

/-- Partition of unity: the integer translates of `K` sum to `1` at every real point. -/
theorem sum_triKernel (z : ℝ) (S : Finset ℤ) (h1 : ⌊z⌋ ∈ S) (h2 : ⌊z⌋ + 1 ∈ S) :
    ∑ k ∈ S, triKernel (z - k) = 1 := by
  have hm1 : (⌊z⌋ : ℝ) ≤ z := Int.floor_le z
  have hm2 : z < ⌊z⌋ + 1 := Int.lt_floor_add_one z
  have hsub : ({⌊z⌋, ⌊z⌋ + 1} : Finset ℤ) ⊆ S := by
    intro k hk
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    rcases hk with rfl | rfl <;> assumption
  rw [← Finset.sum_subset hsub]
  · rw [Finset.sum_insert (by simp only [Finset.mem_singleton]; omega), Finset.sum_singleton]
    rw [triKernel_of_zero_one (by linarith) (by linarith),
      triKernel_of_neg_one_zero (by push_cast; linarith) (by push_cast; linarith)]
    push_cast
    ring
  · intro k _ hk
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
    have hcase : k ≤ ⌊z⌋ - 1 ∨ ⌊z⌋ + 2 ≤ k := by omega
    rcases hcase with h | h
    · apply triKernel_of_one_le
      have : (k : ℝ) ≤ ⌊z⌋ - 1 := by exact_mod_cast h
      linarith
    · apply triKernel_of_le_neg_one
      have : (⌊z⌋ : ℝ) + 2 ≤ k := by exact_mod_cast h
      linarith

/-- The kernel has total mass `1`. -/
theorem integral_triKernel {A B : ℝ} (hA : A ≤ -1) (hB : 1 ≤ B) :
    ∫ z in A..B, triKernel z = 1 := by
  have hint : ∀ a b : ℝ, IntervalIntegrable triKernel volume a b := fun a b =>
    continuous_triKernel.intervalIntegrable a b
  have s1 := intervalIntegral.integral_add_adjacent_intervals (hint A (-1)) (hint (-1) B)
  have s2 := intervalIntegral.integral_add_adjacent_intervals (hint (-1) 0) (hint 0 B)
  have s3 := intervalIntegral.integral_add_adjacent_intervals (hint 0 1) (hint 1 B)
  have e1 : ∫ z in A..(-1), triKernel z = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ))]
    · simp
    · intro z hz
      rw [Set.uIcc_of_le hA] at hz
      exact triKernel_of_le_neg_one hz.2
  have e4 : ∫ z in (1 : ℝ)..B, triKernel z = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ))]
    · simp
    · intro z hz
      rw [Set.uIcc_of_le hB] at hz
      exact triKernel_of_one_le hz.1
  have e2 : ∫ z in (-1 : ℝ)..0, triKernel z = 1 / 2 := by
    rw [intervalIntegral.integral_congr (g := fun z => (1 : ℝ) + (1 : ℝ) * z)]
    · have hadd := intervalIntegral.integral_add (μ := volume) (a := (-1 : ℝ)) (b := 0)
        (f := fun _ => (1 : ℝ)) (g := fun z => (1 : ℝ) * z) intervalIntegrable_const
        ((continuous_const.mul continuous_id).intervalIntegrable _ _)
      rw [hadd, intervalIntegral.integral_const_mul, integral_id, intervalIntegral.integral_const]
      norm_num
    · intro z hz
      rw [Set.uIcc_of_le (by norm_num)] at hz
      simp only
      rw [triKernel_of_neg_one_zero hz.1 hz.2]
      ring
  have e3 : ∫ z in (0 : ℝ)..1, triKernel z = 1 / 2 := by
    rw [intervalIntegral.integral_congr (g := fun z => (1 : ℝ) + (-1 : ℝ) * z)]
    · have hadd := intervalIntegral.integral_add (μ := volume) (a := (0 : ℝ)) (b := 1)
        (f := fun _ => (1 : ℝ)) (g := fun z => (-1 : ℝ) * z) intervalIntegrable_const
        ((continuous_const.mul continuous_id).intervalIntegrable _ _)
      rw [hadd, intervalIntegral.integral_const_mul, integral_id, intervalIntegral.integral_const]
      norm_num
    · intro z hz
      rw [Set.uIcc_of_le zero_le_one] at hz
      simp only
      rw [triKernel_of_zero_one hz.1 hz.2]
      ring
  linarith

/-! ### The score density of a step function -/

theorem cellInd_mul_cellInd1 (n i j : ℕ) (s x : ℝ) :
    cellInd n i x * cellInd n j (s + x) =
      (Set.Ico (max ((i : ℝ) / n) ((j : ℝ) / n - s))
        (min (((i : ℝ) + 1) / n) (((j : ℝ) + 1) / n - s))).indicator
          (fun _ => (1 : ℝ)) x := by
  unfold cellInd
  simp only [Set.indicator_apply, Set.mem_Ico, max_le_iff, lt_min_iff]
  by_cases hA : (i : ℝ) / n ≤ x ∧ x < ((i : ℝ) + 1) / n
  · by_cases hB : (j : ℝ) / n ≤ s + x ∧ s + x < ((j : ℝ) + 1) / n
    · have hC : ((i : ℝ) / n ≤ x ∧ (j : ℝ) / n - s ≤ x) ∧
          x < ((i : ℝ) + 1) / n ∧ x < ((j : ℝ) + 1) / n - s :=
        ⟨⟨hA.1, by linarith [hB.1]⟩, hA.2, by linarith [hB.2]⟩
      rw [ite_eq_left hA, ite_eq_left hB, ite_eq_left hC, mul_one]
    · have hC : ¬(((i : ℝ) / n ≤ x ∧ (j : ℝ) / n - s ≤ x) ∧
          x < ((i : ℝ) + 1) / n ∧ x < ((j : ℝ) + 1) / n - s) := by
        rintro ⟨⟨_, h1⟩, _, h2⟩
        exact hB ⟨by linarith, by linarith⟩
      rw [ite_eq_left hA, ite_eq_right hB, ite_eq_right hC, mul_zero]
  · have hC : ¬(((i : ℝ) / n ≤ x ∧ (j : ℝ) / n - s ≤ x) ∧
        x < ((i : ℝ) + 1) / n ∧ x < ((j : ℝ) + 1) / n - s) := by
      rintro ⟨⟨h1, _⟩, h2, _⟩
      exact hA ⟨h1, h2⟩
    rw [ite_eq_right hA, ite_eq_right hC, zero_mul]

theorem kernel_aux1 (a w d : ℝ) (ha : 0 ≤ a) (hw : 0 ≤ w) (haw : a + w ≤ 1) :
    max (min 1 (min (a + w) (a + d * w + w)) - max 0 (max a (a + d * w))) 0 =
      w * max (1 - |d|) 0 := by
  have h1 : min 1 (min (a + w) (a + d * w + w)) = a + w * min 1 (1 + d) := by
    rcases le_total 0 d with h | h
    · have := mul_nonneg hw h
      rw [min_eq_left (show (1 : ℝ) ≤ 1 + d by linarith),
        min_eq_left (show a + w ≤ a + d * w + w by linarith), min_eq_right haw]
      ring
    · have := mul_nonneg hw (neg_nonneg.mpr h)
      rw [min_eq_right (show 1 + d ≤ (1 : ℝ) by linarith),
        min_eq_right (show a + d * w + w ≤ a + w by linarith),
        min_eq_right (show a + d * w + w ≤ 1 by linarith)]
      ring
  have h2 : max 0 (max a (a + d * w)) = a + w * max 0 d := by
    rcases le_total 0 d with h | h
    · have := mul_nonneg hw h
      rw [max_eq_right h, max_eq_right (show a ≤ a + d * w by linarith),
        max_eq_right (show 0 ≤ a + d * w by linarith)]
      ring
    · have := mul_nonneg hw (neg_nonneg.mpr h)
      rw [max_eq_left h, max_eq_left (show a + d * w ≤ a by linarith), max_eq_right ha]
      ring
  have h3 : min 1 (1 + d) - max 0 d = 1 - |d| := by
    rcases le_total 0 d with h | h
    · rw [min_eq_left (show (1 : ℝ) ≤ 1 + d by linarith), max_eq_right h, abs_of_nonneg h]
    · rw [min_eq_right (show 1 + d ≤ (1 : ℝ) by linarith), max_eq_left h, abs_of_nonpos h]
      ring
  rw [h1, h2,
    show a + w * min 1 (1 + d) - (a + w * max 0 d) = w * (min 1 (1 + d) - max 0 d) by ring,
    h3, mul_max_of_nonneg _ _ hw, mul_zero]

/-- The slope-1 score kernel of the cell `(i, j)`. -/
theorem integral_cell_kernel1 {n : ℕ} (hn : 0 < n) (i j : Fin n) (s : ℝ) :
    ∫ x in (0 : ℝ)..1, cellInd n i x * cellInd n j (s + x) =
      1 / (n : ℝ) *
        triKernel ((n : ℝ) * s - ((((j : ℕ) : ℤ) - ((i : ℕ) : ℤ) : ℤ) : ℝ)) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hi : ((i : ℕ) : ℝ) + 1 ≤ n := by exact_mod_cast i.2
  rw [show (fun x => cellInd n i x * cellInd n j (s + x)) = _ from
    funext (cellInd_mul_cellInd1 n i j s), integral_indicator_Ico_one zero_le_one]
  have e1 : (((i : ℕ) : ℝ) + 1) / n = ((i : ℕ) : ℝ) / n + 1 / n := by ring
  have e2 : (((j : ℕ) : ℝ) + 1) / n - s =
      ((i : ℕ) : ℝ) / n + (((j : ℕ) : ℝ) - ((i : ℕ) : ℝ) - n * s) * (1 / n) + 1 / n := by
    field_simp
    ring
  have e3 : ((j : ℕ) : ℝ) / n - s =
      ((i : ℕ) : ℝ) / n + (((j : ℕ) : ℝ) - ((i : ℕ) : ℝ) - n * s) * (1 / n) := by
    field_simp
    ring
  have key := kernel_aux1 (((i : ℕ) : ℝ) / n) (1 / n) (((j : ℕ) : ℝ) - ((i : ℕ) : ℝ) - n * s)
    (by positivity) (by positivity) (by rw [← e1, div_le_one hn']; exact hi)
  have e4 : (n : ℝ) * s - ((((j : ℕ) : ℤ) - ((i : ℕ) : ℤ) : ℤ) : ℝ) =
      -(((j : ℕ) : ℝ) - ((i : ℕ) : ℝ) - n * s) := by
    push_cast
    ring
  rw [e1, e2, e3, key, e4, triKernel_neg]
  rfl

theorem T11_stepFun {n : ℕ} (hn : 0 < n) (c : Fin n → Fin n → ℝ) (s : ℝ) :
    T11 (stepFun c) s = ∑ ij : Fin n × Fin n, c ij.1 ij.2 * (1 / (n : ℝ)) *
      triKernel ((n : ℝ) * s - ((((ij.2 : ℕ) : ℤ) - ((ij.1 : ℕ) : ℤ) : ℤ) : ℝ)) := by
  unfold T11 stepFun
  rw [intervalIntegral.integral_finsetSum]
  · refine Finset.sum_congr rfl fun ij _ => ?_
    simp only
    rw [intervalIntegral.integral_const_mul, integral_cell_kernel1 hn]
    ring
  · intro ij _
    simp only
    refine IntervalIntegrable.const_mul ?_ _
    rw [show (fun x => cellInd n ij.1 x * cellInd n ij.2 (s + x)) = _ from
      funext (cellInd_mul_cellInd1 n ij.1 ij.2 s)]
    exact intervalIntegrable_indicator_Ico_one _ _ _ _

/-! ### Label weights -/

theorem labelWeight1_nonneg {n : ℕ} (p : Fin n → Fin n → ℝ) (hp : ∀ i j, 0 ≤ p i j) (k : ℤ) :
    0 ≤ labelWeight1 p k := by
  unfold labelWeight1
  refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => ?_
  split_ifs
  · exact hp i j
  · exact le_rfl

/-- The slope-1 labels of an `n × n` board lie in `[-(n-1), n-1]`. -/
theorem labelWeight1_eq_zero {n : ℕ} (p : Fin n → Fin n → ℝ) {k : ℤ}
    (hk : k ≤ -(n : ℤ) ∨ (n : ℤ) ≤ k) : labelWeight1 p k = 0 := by
  unfold labelWeight1
  refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
  rw [ite_eq_right]
  have := i.2
  have := j.2
  omega

theorem sum_labelWeight1_mul {n : ℕ} (p : Fin n → Fin n → ℝ) (S : Finset ℤ)
    (hS : ∀ i j : Fin n, ((j : ℕ) : ℤ) - ((i : ℕ) : ℤ) ∈ S) (F : ℤ → ℝ) :
    ∑ k ∈ S, labelWeight1 p k * F k =
      ∑ ij : Fin n × Fin n, p ij.1 ij.2 * F (((ij.2 : ℕ) : ℤ) - ((ij.1 : ℕ) : ℤ)) := by
  unfold labelWeight1
  rw [Fintype.sum_prod_type]
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp_rw [ite_mul, zero_mul]
  rw [Finset.sum_ite_eq, ite_eq_left (hS i j)]

/-! ### The slope-1 score density of the density attached to a matrix -/

/-- The slope-1 score density of `cellDensity p` is the label weights interpolated by the
triangle kernel. -/
theorem T11_cellDensity {n : ℕ} (hn : 0 < n) (p : Fin n → Fin n → ℝ) (s : ℝ) (S : Finset ℤ)
    (hS : ∀ i j : Fin n, ((j : ℕ) : ℤ) - ((i : ℕ) : ℤ) ∈ S) :
    T11 (cellDensity p) s = ∑ k ∈ S, labelWeight1 p k * triKernel ((n : ℝ) * s - k) := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  unfold cellDensity
  rw [T11_stepFun hn, sum_labelWeight1_mul p S hS (fun k => triKernel ((n : ℝ) * s - k))]
  refine Finset.sum_congr rfl fun ij _ => ?_
  rw [show (n : ℝ) * p ij.1 ij.2 * (1 / (n : ℝ)) = p ij.1 ij.2 by field_simp]

theorem one_sub_T11_cellDensity {n : ℕ} (hn : 0 < n) (p : Fin n → Fin n → ℝ) (s : ℝ)
    (S : Finset ℤ) (hS : ∀ i j : Fin n, ((j : ℕ) : ℤ) - ((i : ℕ) : ℤ) ∈ S)
    (h1 : ⌊(n : ℝ) * s⌋ ∈ S) (h2 : ⌊(n : ℝ) * s⌋ + 1 ∈ S) :
    1 - T11 (cellDensity p) s =
      ∑ k ∈ S, triKernel ((n : ℝ) * s - k) * (1 - labelWeight1 p k) := by
  rw [T11_cellDensity hn p s S hS]
  simp_rw [mul_sub, mul_one]
  rw [Finset.sum_sub_distrib, sum_triKernel _ S h1 h2]
  congr 1
  exact Finset.sum_congr rfl fun k _ => mul_comm _ _

theorem T11_cellDensity_le_one {n : ℕ} (hn : 0 < n) (p : Fin n → Fin n → ℝ)
    (hcap : ∀ k : ℤ, labelWeight1 p k ≤ 1) (s : ℝ) : T11 (cellDensity p) s ≤ 1 := by
  obtain ⟨S, hSdef⟩ : ∃ S : Finset ℤ, S = Finset.Icc (min (-(n : ℤ)) ⌊(n : ℝ) * s⌋)
      (max (n : ℤ) (⌊(n : ℝ) * s⌋ + 1)) := ⟨_, rfl⟩
  have hS : ∀ i j : Fin n, ((j : ℕ) : ℤ) - ((i : ℕ) : ℤ) ∈ S := by
    intro i j
    have := i.2
    have := j.2
    rw [hSdef, Finset.mem_Icc]
    omega
  have key := one_sub_T11_cellDensity hn p s S hS
    (by rw [hSdef, Finset.mem_Icc]; omega) (by rw [hSdef, Finset.mem_Icc]; omega)
  have : 0 ≤ 1 - T11 (cellDensity p) s := by
    rw [key]
    exact Finset.sum_nonneg fun k _ =>
      mul_nonneg (triKernel_nonneg _) (sub_nonneg.mpr (hcap k))
  linarith

theorem feasible11_cellDensity {n : ℕ} (hn : 0 < n) (p : Fin n → Fin n → ℝ)
    (hp : ∀ i j, 0 ≤ p i j) (hrow : ∀ i, ∑ j, p i j = 1) (hcol : ∀ j, ∑ i, p i j = 1)
    (hcap : ∀ k : ℤ, labelWeight1 p k ≤ 1) : Feasible11 (cellDensity p) where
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
  capacity := Filter.Eventually.of_forall fun s => T11_cellDensity_le_one hn p hcap s

/-! ### The score term -/

theorem integral_triKernel_comp {n : ℕ} (hn : 0 < n) {k : ℤ} (hk1 : -(n : ℤ) + 1 ≤ k)
    (hk2 : k ≤ (n : ℤ) - 1) :
    ∫ s in (-1 : ℝ)..1, triKernel ((n : ℝ) * s - k) = 1 / n := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have h1 : -(n : ℝ) + 1 ≤ k := by exact_mod_cast hk1
  have h2 : (k : ℝ) ≤ n - 1 := by exact_mod_cast hk2
  rw [intervalIntegral.integral_comp_mul_sub triKernel hn' (k : ℝ),
    integral_triKernel (A := (n : ℝ) * (-1) - k) (B := (n : ℝ) * 1 - k) (by linarith)
      (by linarith)]
  simp

theorem integral_score_le1 {n : ℕ} (hn : 0 < n) (p : Fin n → Fin n → ℝ)
    (hcap : ∀ k : ℤ, labelWeight1 p k ≤ 1) :
    ∫ s in (-1 : ℝ)..1, xlogx (1 - T11 (cellDensity p) s) ≤
      (1 / (n : ℝ)) *
        ∑ k ∈ Finset.Icc (-(n : ℤ)) ((n : ℤ) - 1), xlogx (1 - labelWeight1 p k) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  obtain ⟨S, hSdef⟩ : ∃ S : Finset ℤ, S = Finset.Icc (-(n : ℤ) - 1) ((n : ℤ) + 1) :=
    ⟨_, rfl⟩
  have hS : ∀ i j : Fin n, ((j : ℕ) : ℤ) - ((i : ℕ) : ℤ) ∈ S := by
    intro i j
    have := i.2
    have := j.2
    rw [hSdef, Finset.mem_Icc]
    omega
  have hfloor : ∀ s ∈ Set.Icc (-1 : ℝ) 1,
      -(n : ℤ) ≤ ⌊(n : ℝ) * s⌋ ∧ ⌊(n : ℝ) * s⌋ ≤ (n : ℤ) := by
    intro s hs
    constructor
    · rw [Int.le_floor]
      push_cast
      nlinarith [mul_nonneg hn'.le (show (0 : ℝ) ≤ s + 1 by linarith [hs.1])]
    · have h1 := Int.floor_le ((n : ℝ) * s)
      have h2 : (n : ℝ) * s ≤ n := by
        nlinarith [mul_nonneg hn'.le (show (0 : ℝ) ≤ 1 - s by linarith [hs.2])]
      have h3 : (⌊(n : ℝ) * s⌋ : ℝ) ≤ (((n : ℤ) : ℤ) : ℝ) := by
        push_cast
        linarith
      exact_mod_cast h3
  have hmem : ∀ s ∈ Set.Icc (-1 : ℝ) 1,
      ⌊(n : ℝ) * s⌋ ∈ S ∧ ⌊(n : ℝ) * s⌋ + 1 ∈ S := by
    intro s hs
    obtain ⟨h1, h2⟩ := hfloor s hs
    rw [hSdef, Finset.mem_Icc, Finset.mem_Icc]
    omega
  have hform : ∀ s ∈ Set.Icc (-1 : ℝ) 1, 1 - T11 (cellDensity p) s =
      ∑ k ∈ S, triKernel ((n : ℝ) * s - k) * (1 - labelWeight1 p k) := by
    intro s hs
    obtain ⟨h1, h2⟩ := hmem s hs
    exact one_sub_T11_cellDensity hn p s S hS h1 h2
  have hjensen : ∀ s ∈ Set.Icc (-1 : ℝ) 1,
      xlogx (∑ k ∈ S, triKernel ((n : ℝ) * s - k) * (1 - labelWeight1 p k)) ≤
        ∑ k ∈ S, triKernel ((n : ℝ) * s - k) * xlogx (1 - labelWeight1 p k) := by
    intro s hs
    obtain ⟨h1, h2⟩ := hmem s hs
    exact Real.convexOn_mul_log.map_sum_le (t := S)
      (w := fun k => triKernel ((n : ℝ) * s - k)) (p := fun k => 1 - labelWeight1 p k)
      (fun k _ => triKernel_nonneg _) (sum_triKernel _ S h1 h2)
      (fun k _ => Set.mem_Ici.mpr (sub_nonneg.mpr (hcap k)))
  have hcontK : ∀ k : ℤ, Continuous fun s : ℝ => triKernel ((n : ℝ) * s - k) := fun k =>
    continuous_triKernel.comp (by fun_prop)
  have hcont1 : Continuous fun s : ℝ =>
      xlogx (∑ k ∈ S, triKernel ((n : ℝ) * s - k) * (1 - labelWeight1 p k)) := by
    have hx : Continuous xlogx := Real.continuous_mul_log
    exact hx.comp (continuous_finsetSum _ fun k _ => (hcontK k).mul continuous_const)
  have hcont2 : Continuous fun s : ℝ =>
      ∑ k ∈ S, triKernel ((n : ℝ) * s - k) * xlogx (1 - labelWeight1 p k) :=
    continuous_finsetSum _ fun k _ => (hcontK k).mul continuous_const
  calc ∫ s in (-1 : ℝ)..1, xlogx (1 - T11 (cellDensity p) s)
      = ∫ s in (-1 : ℝ)..1,
          xlogx (∑ k ∈ S, triKernel ((n : ℝ) * s - k) * (1 - labelWeight1 p k)) := by
        refine intervalIntegral.integral_congr fun s hs => ?_
        rw [Set.uIcc_of_le (by norm_num)] at hs
        rw [hform s hs]
    _ ≤ ∫ s in (-1 : ℝ)..1,
          ∑ k ∈ S, triKernel ((n : ℝ) * s - k) * xlogx (1 - labelWeight1 p k) :=
        intervalIntegral.integral_mono_on (by norm_num) (hcont1.intervalIntegrable _ _)
          (hcont2.intervalIntegrable _ _) hjensen
    _ = ∑ k ∈ S, (∫ s in (-1 : ℝ)..1, triKernel ((n : ℝ) * s - k)) *
          xlogx (1 - labelWeight1 p k) := by
        rw [intervalIntegral.integral_finsetSum]
        · refine Finset.sum_congr rfl fun k _ => ?_
          rw [intervalIntegral.integral_mul_const]
        · intro k _
          exact ((hcontK k).mul continuous_const).intervalIntegrable _ _
    _ = ∑ k ∈ S, (1 / (n : ℝ)) * xlogx (1 - labelWeight1 p k) := by
        refine Finset.sum_congr rfl fun k _ => ?_
        by_cases hk : -(n : ℤ) + 1 ≤ k ∧ k ≤ (n : ℤ) - 1
        · rw [integral_triKernel_comp hn hk.1 hk.2]
        · have h0 : labelWeight1 p k = 0 := labelWeight1_eq_zero p (by omega)
          rw [h0, sub_zero, xlogx_one, mul_zero, mul_zero]
    _ = (1 / (n : ℝ)) *
          ∑ k ∈ Finset.Icc (-(n : ℤ)) ((n : ℤ) - 1), xlogx (1 - labelWeight1 p k) := by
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
          have h0 : labelWeight1 p k = 0 := labelWeight1_eq_zero p (by omega)
          rw [h0, sub_zero, xlogx_one]

end Continuum1

/-- The slope-1 discrete functional of a doubly stochastic matrix with label capacities is at
most `V11`. -/
theorem discrete_value_le_V11 {n : ℕ} (hn : 0 < n) (p : Fin n → Fin n → ℝ)
    (hp : ∀ i j, 0 ≤ p i j) (hrow : ∀ i, ∑ j, p i j = 1) (hcol : ∀ j, ∑ i, p i j = 1)
    (hcap : ∀ k : ℤ, labelWeight1 p k ≤ 1) :
    -((1 / (n : ℝ)) * ∑ i, ∑ j, p i j * Real.log ((n : ℝ) * p i j)) - 1
        - (1 / (n : ℝ)) *
          ∑ k ∈ Finset.Icc (-(n : ℤ)) ((n : ℤ) - 1), xlogx (1 - labelWeight1 p k) ≤ V11 := by
  have hPhi := Phi11_le_V11 (Continuum1.feasible11_cellDensity hn p hp hrow hcol hcap)
    (Continuum.finiteEntropy_cellDensity hn p)
  have hboard := Continuum.integral_xlogx_cellDensity hn p
  have hscore := Continuum1.integral_score_le1 hn p hcap
  unfold Phi11 at hPhi
  rw [hboard] at hPhi
  linarith

end A322859
