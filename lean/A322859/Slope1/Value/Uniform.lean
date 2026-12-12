import A322859.Slope1.WellPosed

/-!
The uniform test for the slope-1 functional (the analogue of `A322859/Value/Uniform.lean`):
`T11 1 (s) = max (1 - |s|) 0`, `Φ₁₁(1) = -1/2`, hence `V11 ≥ -1/2`.
-/

namespace A322859

open MeasureTheory Set

namespace Uniform1

/-- Along the line `y = s + x`, for `x ∈ [0,1]`, the uniform density is the indicator of the
interval `[-s, 1 - s]`. -/
theorem uniformDensity_line (s x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) :
    uniformDensity (x, s + x) = (Icc (-s) (1 - s)).indicator (fun _ => (1 : ℝ)) x := by
  unfold uniformDensity unitSquare
  by_cases h : x ∈ Icc (-s) (1 - s)
  · rw [indicator_of_mem h, indicator_of_mem]
    obtain ⟨h1, h2⟩ := h
    refine ⟨hx, ?_, ?_⟩
    · change 0 ≤ s + x
      linarith
    · change s + x ≤ 1
      linarith
  · rw [indicator_of_notMem h, indicator_of_notMem]
    rintro ⟨-, h1, h2⟩
    apply h
    change 0 ≤ s + x at h1
    change s + x ≤ 1 at h2
    constructor <;> linarith

end Uniform1

/-- The score density of the uniform density: `T11 1 (s) = length ([0,1] ∩ [-s, 1-s])`. -/
theorem T11_uniformDensity (s : ℝ) : T11 uniformDensity s = max (1 - |s|) 0 := by
  unfold T11
  rw [intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc,
    setIntegral_congr_fun measurableSet_Icc (fun x hx => Uniform1.uniformDensity_line s x hx),
    setIntegral_indicator measurableSet_Icc, Icc_inter_Icc, setIntegral_const,
    Real.volume_real_Icc, smul_eq_mul, mul_one]
  congr 1
  rcases le_total 0 s with h | h
  · rw [abs_of_nonneg h, min_eq_right (by linarith), max_eq_left (by linarith)]
    ring
  · rw [abs_of_nonpos h, min_eq_left (by linarith), max_eq_right (by linarith)]

namespace Uniform1

/-! ### The value of `Φ₁₁` at the uniform density -/

theorem continuous_xlogx1 : Continuous xlogx :=
  Real.continuous_mul_log

/-- An antiderivative of `w * log w`, away from `0`. -/
theorem hasDerivAt_antideriv (w : ℝ) (hw : w ≠ 0) :
    HasDerivAt (fun w : ℝ => w ^ 2 * Real.log w / 2 - w ^ 2 / 4) (xlogx w) w := by
  have h1 : HasDerivAt (fun w : ℝ => w ^ 2) (2 * w) w := by
    simpa using hasDerivAt_pow 2 w
  have h2 := Real.hasDerivAt_log hw
  have h3 := ((h1.mul h2).div_const 2).sub (h1.div_const 4)
  convert h3 using 1
  unfold xlogx
  field_simp
  ring

/-- The antiderivative is continuous on the whole line (in particular at the endpoint `0`). -/
theorem continuous_antideriv :
    Continuous (fun w : ℝ => w ^ 2 * Real.log w / 2 - w ^ 2 / 4) := by
  have h : (fun w : ℝ => w ^ 2 * Real.log w / 2 - w ^ 2 / 4)
      = fun w : ℝ => w * (w * Real.log w) / 2 - w ^ 2 / 4 := by
    funext w
    ring
  rw [h]
  have hc : Continuous fun w : ℝ => w * Real.log w := Real.continuous_mul_log
  fun_prop

/-- `∫₀¹ s log s ds = -1/4`. -/
theorem integral_xlogx_zero_one : ∫ s in (0 : ℝ)..1, xlogx s = -1 / 4 := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one
    continuous_antideriv.continuousOn (fun w hw => hasDerivAt_antideriv w hw.1.ne')
    (continuous_xlogx1.intervalIntegrable _ _)]
  norm_num

theorem integral_right :
    ∫ s in (0 : ℝ)..1, xlogx (1 - T11 uniformDensity s) = -1 / 4 := by
  have hcongr : ∫ s in (0 : ℝ)..1, xlogx (1 - T11 uniformDensity s)
      = ∫ s in (0 : ℝ)..1, xlogx s := by
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [uIcc_of_le (by norm_num)] at hs
    obtain ⟨h1, h2⟩ := hs
    rw [T11_uniformDensity, abs_of_nonneg h1, max_eq_left (by linarith)]
    congr 1
    ring
  rw [hcongr, integral_xlogx_zero_one]

theorem integral_left :
    ∫ s in (-1 : ℝ)..0, xlogx (1 - T11 uniformDensity s) = -1 / 4 := by
  have hcongr : ∫ s in (-1 : ℝ)..0, xlogx (1 - T11 uniformDensity s)
      = ∫ s in (-1 : ℝ)..0, xlogx (-s) := by
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [uIcc_of_le (by norm_num)] at hs
    obtain ⟨h1, h2⟩ := hs
    rw [T11_uniformDensity, abs_of_nonpos h2, max_eq_left (by linarith)]
    congr 1
    ring
  rw [hcongr, intervalIntegral.integral_comp_neg (fun s => xlogx s)]
  simpa using integral_xlogx_zero_one

theorem continuous_uniform_score :
    Continuous fun s : ℝ => xlogx (1 - T11 uniformDensity s) := by
  have h : T11 uniformDensity = fun s => max (1 - |s|) 0 := funext T11_uniformDensity
  rw [h]
  exact continuous_xlogx1.comp (by fun_prop)

end Uniform1

/-- `Φ₁₁(1) = -1/2`. -/
theorem Phi11_uniformDensity : Phi11 uniformDensity = -1 / 2 := by
  have hboard : ∫ p in unitSquare, xlogx (uniformDensity p) = 0 := by
    have : (fun p => xlogx (uniformDensity p)) = fun _ => (0 : ℝ) := by
      funext p
      unfold uniformDensity
      by_cases hp : p ∈ unitSquare <;> simp [hp, xlogx]
    rw [this]
    simp
  have hint : ∀ a b : ℝ,
      IntervalIntegrable (fun s : ℝ => xlogx (1 - T11 uniformDensity s)) volume a b :=
    fun a b => Uniform1.continuous_uniform_score.intervalIntegrable a b
  have hscore : ∫ s in (-1 : ℝ)..1, xlogx (1 - T11 uniformDensity s) = -1 / 2 := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hint (-1) 0) (hint 0 1),
      Uniform1.integral_left, Uniform1.integral_right]
    norm_num
  unfold Phi11
  rw [hboard, hscore]
  norm_num

/-- `V11 ≥ -1/2`. -/
theorem neg_half_le_V11 : -1 / 2 ≤ V11 := by
  rw [← Phi11_uniformDensity]
  exact Phi11_le_V11 feasible11_uniformDensity finiteEntropy_uniformDensity

end A322859
