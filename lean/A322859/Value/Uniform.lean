import A322859.WellPosed

/-!
The uniform test (notes, Section 1, "Uniform test"): for the uniform density `g = 1` on the unit
square, `T g = K` is the tent-shaped function `K(s) = (1+s)/2` on `[-1,0]`, `1/2` on `[0,1]`,
`(2-s)/2` on `[1,2]`, and `Φ(1) = -1/4`.  In particular `V ≥ -1/4`.

This pins the normalisation of `T` and `Phi` in `A322859/Defs.lean` against a value computed by
hand.
-/

namespace A322859

open MeasureTheory Set

/-- Along the line `y = (s + x)/2`, for `x ∈ [0,1]`, the uniform density is the indicator of the
interval `[-s, 2 - s]`. -/
theorem uniformDensity_line (s x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) :
    uniformDensity (x, (s + x) / 2) = (Icc (-s) (2 - s)).indicator (fun _ => (1 : ℝ)) x := by
  unfold uniformDensity unitSquare
  by_cases h : x ∈ Icc (-s) (2 - s)
  · rw [indicator_of_mem h, indicator_of_mem]
    obtain ⟨h1, h2⟩ := h
    refine ⟨hx, ?_, ?_⟩
    · show 0 ≤ (s + x) / 2
      linarith
    · show (s + x) / 2 ≤ 1
      linarith
  · rw [indicator_of_notMem h, indicator_of_notMem]
    rintro ⟨-, h1, h2⟩
    apply h
    change 0 ≤ (s + x) / 2 at h1
    change (s + x) / 2 ≤ 1 at h2
    constructor <;> linarith

/-- The score density of the uniform density: `K(s) = (1/2) * length ([0,1] ∩ [-s, 2-s])`. -/
theorem T_uniformDensity (s : ℝ) :
    T uniformDensity s = (1 / 2) * max 0 (min 1 (2 - s) - max 0 (-s)) := by
  unfold T
  congr 1
  rw [intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc,
    setIntegral_congr_fun measurableSet_Icc (fun x hx => uniformDensity_line s x hx),
    setIntegral_indicator measurableSet_Icc, Icc_inter_Icc, setIntegral_const,
    Real.volume_real_Icc]
  simp [max_comm]

/-! ### The value of `Φ` at the uniform density -/

theorem continuous_xlogx : Continuous xlogx :=
  Real.continuous_mul_log

theorem continuous_uniform_score :
    Continuous fun s : ℝ => xlogx (1 - T uniformDensity s) := by
  have h : T uniformDensity = fun s => (1 / 2) * max 0 (min 1 (2 - s) - max 0 (-s)) :=
    funext T_uniformDensity
  rw [h]
  exact continuous_xlogx.comp (by fun_prop)

/-- An antiderivative of `w * log w`. -/
theorem hasDerivAt_xlogx_antideriv (w : ℝ) (hw : w ≠ 0) :
    HasDerivAt (fun w : ℝ => w ^ 2 * Real.log w / 2 - w ^ 2 / 4) (w * Real.log w) w := by
  have h1 : HasDerivAt (fun w : ℝ => w ^ 2) (2 * w) w := by
    simpa using hasDerivAt_pow 2 w
  have h2 := Real.hasDerivAt_log hw
  have h3 := ((h1.mul h2).div_const 2).sub (h1.div_const 4)
  convert h3 using 1
  field_simp
  ring

theorem hasDerivAt_left (s : ℝ) (hs : s ≠ 1) :
    HasDerivAt
      (fun s : ℝ =>
        -2 * (((1 - s) / 2) ^ 2 * Real.log ((1 - s) / 2) / 2 - ((1 - s) / 2) ^ 2 / 4))
      (xlogx ((1 - s) / 2)) s := by
  have hw : (1 - s) / 2 ≠ 0 := by
    intro h
    apply hs
    linarith
  have hin : HasDerivAt (fun s : ℝ => (1 - s) / 2) (-1 / 2) s := by
    have := ((hasDerivAt_id s).const_sub 1).div_const 2
    simpa using this
  have h := ((hasDerivAt_xlogx_antideriv _ hw).comp s hin).const_mul (-2)
  convert h using 1
  · rfl
  · unfold xlogx
    ring

theorem hasDerivAt_right (s : ℝ) (hs : s ≠ 0) :
    HasDerivAt
      (fun s : ℝ => 2 * ((s / 2) ^ 2 * Real.log (s / 2) / 2 - (s / 2) ^ 2 / 4))
      (xlogx (s / 2)) s := by
  have hw : s / 2 ≠ 0 := by
    intro h
    apply hs
    linarith
  have hin : HasDerivAt (fun s : ℝ => s / 2) (1 / 2) s := by
    have := (hasDerivAt_id s).div_const 2
    simpa using this
  have h := ((hasDerivAt_xlogx_antideriv _ hw).comp s hin).const_mul 2
  convert h using 1
  · rfl
  · unfold xlogx
    ring

theorem log_half : Real.log (2⁻¹ : ℝ) = -Real.log 2 :=
  Real.log_inv 2

theorem integral_left :
    ∫ s in (-1 : ℝ)..0, xlogx (1 - T uniformDensity s) = Real.log 2 / 4 - 3 / 8 := by
  have hcongr : ∫ s in (-1 : ℝ)..0, xlogx (1 - T uniformDensity s)
      = ∫ s in (-1 : ℝ)..0, xlogx ((1 - s) / 2) := by
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [uIcc_of_le (by norm_num)] at hs
    obtain ⟨h1, h2⟩ := hs
    show xlogx (1 - T uniformDensity s) = xlogx ((1 - s) / 2)
    rw [T_uniformDensity, min_eq_left (by linarith), max_eq_right (by linarith : (0 : ℝ) ≤ -s),
      max_eq_right (by linarith)]
    congr 1
    ring
  rw [hcongr, intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s hs => hasDerivAt_left s ?_)
    ((continuous_xlogx.comp (by fun_prop)).intervalIntegrable _ _)]
  · have e1 : ((1 : ℝ) - 0) / 2 = 2⁻¹ := by norm_num
    have e2 : ((1 : ℝ) - -1) / 2 = 1 := by norm_num
    simp only [e1, e2, log_half, Real.log_one]
    ring
  · rw [uIcc_of_le (by norm_num)] at hs
    obtain ⟨h1, h2⟩ := hs
    linarith

theorem integral_middle :
    ∫ s in (0 : ℝ)..1, xlogx (1 - T uniformDensity s) = -Real.log 2 / 2 := by
  have hcongr : ∫ s in (0 : ℝ)..1, xlogx (1 - T uniformDensity s)
      = ∫ _s in (0 : ℝ)..1, xlogx 2⁻¹ := by
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [uIcc_of_le (by norm_num)] at hs
    obtain ⟨h1, h2⟩ := hs
    show xlogx (1 - T uniformDensity s) = xlogx 2⁻¹
    rw [T_uniformDensity, min_eq_left (by linarith), max_eq_left (by linarith : -s ≤ (0 : ℝ)),
      max_eq_right (by linarith)]
    congr 1
    norm_num
  rw [hcongr, intervalIntegral.integral_const]
  unfold xlogx
  rw [log_half]
  simp
  ring

theorem integral_right :
    ∫ s in (1 : ℝ)..2, xlogx (1 - T uniformDensity s) = Real.log 2 / 4 - 3 / 8 := by
  have hcongr : ∫ s in (1 : ℝ)..2, xlogx (1 - T uniformDensity s)
      = ∫ s in (1 : ℝ)..2, xlogx (s / 2) := by
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [uIcc_of_le (by norm_num)] at hs
    obtain ⟨h1, h2⟩ := hs
    show xlogx (1 - T uniformDensity s) = xlogx (s / 2)
    rw [T_uniformDensity, min_eq_right (by linarith), max_eq_left (by linarith : -s ≤ (0 : ℝ)),
      max_eq_right (by linarith)]
    congr 1
    ring
  rw [hcongr, intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s hs => hasDerivAt_right s ?_)
    ((continuous_xlogx.comp (by fun_prop)).intervalIntegrable _ _)]
  · have e1 : (2 : ℝ) / 2 = 1 := by norm_num
    have e2 : (1 : ℝ) / 2 = 2⁻¹ := by norm_num
    simp only [e1, e2, log_half, Real.log_one]
    ring
  · rw [uIcc_of_le (by norm_num)] at hs
    obtain ⟨h1, h2⟩ := hs
    linarith

/-- `Φ(1) = -1/4`. -/
theorem Phi_uniformDensity : Phi uniformDensity = -1 / 4 := by
  have hboard : ∫ p in unitSquare, xlogx (uniformDensity p) = 0 := by
    have : (fun p => xlogx (uniformDensity p)) = fun _ => (0 : ℝ) := by
      funext p
      unfold uniformDensity
      by_cases hp : p ∈ unitSquare <;> simp [hp, xlogx]
    rw [this]
    simp
  have hint : ∀ a b : ℝ,
      IntervalIntegrable (fun s : ℝ => xlogx (1 - T uniformDensity s)) volume a b :=
    fun a b => continuous_uniform_score.intervalIntegrable a b
  have hscore : ∫ s in (-1 : ℝ)..2, xlogx (1 - T uniformDensity s) = -3 / 4 := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hint (-1) 1) (hint 1 2),
      ← intervalIntegral.integral_add_adjacent_intervals (hint (-1) 0) (hint 0 1),
      integral_left, integral_middle, integral_right]
    ring
  unfold Phi
  rw [hboard, hscore]
  norm_num

/-- `V ≥ -1/4`. -/
theorem neg_quarter_le_V : -1 / 4 ≤ V := by
  rw [← Phi_uniformDensity]
  exact Phi_le_V feasible_uniformDensity finiteEntropy_uniformDensity

end A322859
