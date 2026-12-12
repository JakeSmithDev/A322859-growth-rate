import A322859.Defs

/-!
Well-posedness of the statement.

* `a_pos`, `P_pos`: `a n > 0`, so `log (P n)` is the logarithm of a positive number.
* `PhiValues_nonempty`, `PhiValues_bddAbove`, `isLUB_V`: the set of values of `Φ` is nonempty
  and bounded above, so that `V = sSup PhiValues` is a genuine least upper bound (in Lean the
  supremum of an empty or unbounded set of reals is the junk value `0`).
-/

open MeasureTheory Set

namespace A322859

/-! ### Positivity of `a n` -/

theorem score_one {n : ℕ} (i : Fin n) : score (1 : Equiv.Perm (Fin n)) i = (i : ℕ) := by
  simp only [score, Equiv.Perm.coe_one, id_eq]
  ring

theorem injective_score_one (n : ℕ) : Function.Injective (score (1 : Equiv.Perm (Fin n))) := by
  intro i j h
  rw [score_one, score_one] at h
  exact Fin.ext (by exact_mod_cast h)

theorem a_pos (n : ℕ) : 0 < a n := by
  unfold a
  have : Nonempty {p : Equiv.Perm (Fin n) // Function.Injective (score p)} :=
    ⟨⟨1, injective_score_one n⟩⟩
  exact Nat.card_pos

theorem P_pos (n : ℕ) : 0 < P n := by
  unfold P
  have h1 : (0 : ℝ) < a n := by exact_mod_cast a_pos n
  have h2 : (0 : ℝ) < n.factorial := by exact_mod_cast n.factorial_pos
  positivity

/-! ### Elementary facts about `xlogx` and the unit square -/

theorem xlogx_zero : xlogx 0 = 0 := by simp [xlogx]

theorem xlogx_one : xlogx 1 = 0 := by simp [xlogx]

/-- `w log w ≥ w - 1` for `w ≥ 0`. -/
theorem sub_one_le_xlogx {w : ℝ} (hw : 0 ≤ w) : w - 1 ≤ xlogx w := by
  rcases hw.eq_or_lt with rfl | hpos
  · simp [xlogx]
  · have h := Real.log_le_sub_one_of_pos (inv_pos.mpr hpos)
    rw [Real.log_inv] at h
    have h2 : -(w⁻¹ - 1) ≤ Real.log w := by linarith
    have h3 : w * (-(w⁻¹ - 1)) ≤ w * Real.log w := mul_le_mul_of_nonneg_left h2 hpos.le
    have h4 : w * (-(w⁻¹ - 1)) = w - 1 := by field_simp; ring
    unfold xlogx
    linarith

theorem neg_one_le_xlogx {w : ℝ} (hw : 0 ≤ w) : -1 ≤ xlogx w := by
  have := sub_one_le_xlogx hw
  linarith

theorem measurableSet_unitSquare : MeasurableSet unitSquare :=
  measurableSet_Icc.prod measurableSet_Icc

theorem volume_unitSquare : volume unitSquare = 1 := by
  unfold unitSquare
  rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc]
  simp

theorem volume_real_unitSquare : volume.real unitSquare = 1 := by
  simp [Measure.real, volume_unitSquare]

/-! ### The uniform density is feasible -/

/-- The uniform density on the unit square (extended by zero). -/
noncomputable def uniformDensity : ℝ × ℝ → ℝ :=
  unitSquare.indicator fun _ => 1

theorem uniformDensity_of_mem {p : ℝ × ℝ} (hp : p ∈ unitSquare) : uniformDensity p = 1 := by
  simp [uniformDensity, hp]

theorem uniformDensity_le_one (p : ℝ × ℝ) : uniformDensity p ≤ 1 := by
  unfold uniformDensity
  by_cases hp : p ∈ unitSquare <;> simp [hp]

theorem uniformDensity_nonneg (p : ℝ × ℝ) : 0 ≤ uniformDensity p := by
  unfold uniformDensity
  by_cases hp : p ∈ unitSquare <;> simp [hp]

theorem feasible_uniformDensity : Feasible uniformDensity where
  measurable := measurable_const.indicator measurableSet_unitSquare
  nonneg := uniformDensity_nonneg
  support p hp := by simp [uniformDensity, hp]
  marginal_fst := by
    refine Filter.Eventually.of_forall fun x hx => ?_
    have : ∫ y in (0 : ℝ)..1, uniformDensity (x, y) = ∫ _y in (0 : ℝ)..1, (1 : ℝ) := by
      refine intervalIntegral.integral_congr fun y hy => ?_
      rw [uIcc_of_le zero_le_one] at hy
      exact uniformDensity_of_mem ⟨hx, hy⟩
    rw [this]
    simp
  marginal_snd := by
    refine Filter.Eventually.of_forall fun y hy => ?_
    have : ∫ x in (0 : ℝ)..1, uniformDensity (x, y) = ∫ _x in (0 : ℝ)..1, (1 : ℝ) := by
      refine intervalIntegral.integral_congr fun x hx => ?_
      rw [uIcc_of_le zero_le_one] at hx
      exact uniformDensity_of_mem ⟨hx, hy⟩
    rw [this]
    simp
  capacity := by
    refine Filter.Eventually.of_forall fun s => ?_
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := 1) (C := 1)
      (f := fun x : ℝ => uniformDensity (x, (s + x) / 2))
      (fun x _ => by
        rw [Real.norm_eq_abs, abs_of_nonneg (uniformDensity_nonneg _)]
        exact uniformDensity_le_one _)
    rw [Real.norm_eq_abs] at h
    have h' := (abs_le.mp h).2
    unfold T
    norm_num at h' ⊢
    linarith

theorem finiteEntropy_uniformDensity : FiniteEntropy uniformDensity := by
  unfold FiniteEntropy
  have : (fun p => xlogx (uniformDensity p)) = fun _ => (0 : ℝ) := by
    funext p
    unfold uniformDensity
    by_cases hp : p ∈ unitSquare <;> simp [hp, xlogx]
  rw [this]
  exact integrableOn_zero

theorem PhiValues_nonempty : PhiValues.Nonempty :=
  ⟨Phi uniformDensity, uniformDensity, feasible_uniformDensity, finiteEntropy_uniformDensity, rfl⟩

/-! ### `Φ` is bounded above -/

/-- A crude upper bound: `Φ(g) ≤ 3` for every feasible `g` of finite entropy. -/
theorem Phi_le_three {g : ℝ × ℝ → ℝ} (hg : Feasible g) (hent : FiniteEntropy g) : Phi g ≤ 3 := by
  -- the board term
  have h1 : -1 ≤ ∫ p in unitSquare, xlogx (g p) := by
    have hconst : ∫ _p in unitSquare, (-1 : ℝ) = -1 := by
      rw [setIntegral_const, volume_real_unitSquare]
      simp
    rw [← hconst]
    exact setIntegral_mono_on (integrableOn_const (by simp [volume_unitSquare])) hent
      measurableSet_unitSquare fun p _ => neg_one_le_xlogx (hg.nonneg p)
  -- the score term
  have h2 : -3 ≤ ∫ s in (-1 : ℝ)..2, xlogx (1 - T g s) := by
    by_cases hint : IntervalIntegrable (fun s => xlogx (1 - T g s)) volume (-1) 2
    · have hconst : ∫ _s in (-1 : ℝ)..2, (-1 : ℝ) = -3 := by
        simp
        norm_num
      rw [← hconst]
      refine intervalIntegral.integral_mono_ae (by norm_num) intervalIntegrable_const hint ?_
      filter_upwards [hg.capacity] with s hs
      exact neg_one_le_xlogx (by linarith)
    · rw [intervalIntegral.integral_undef hint]
      norm_num
  unfold Phi
  linarith

theorem PhiValues_bddAbove : BddAbove PhiValues := by
  refine ⟨3, ?_⟩
  rintro v ⟨g, hg, hent, rfl⟩
  exact Phi_le_three hg hent

/-- `V` is the least upper bound of the values of `Φ`. -/
theorem isLUB_V : IsLUB PhiValues V :=
  isLUB_csSup PhiValues_nonempty PhiValues_bddAbove

theorem Phi_le_V {g : ℝ × ℝ → ℝ} (hg : Feasible g) (hent : FiniteEntropy g) : Phi g ≤ V :=
  isLUB_V.1 ⟨g, hg, hent, rfl⟩

end A322859
