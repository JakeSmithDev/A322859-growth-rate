import A322859.Slope1.Lower.Geometry

/-!
Slope-1 interior approximation, first step (the analogue of `A322859/Lower/ApproxMix.lean`;
notes-slope, Section 13.1, "Interior approximation").

For slope 1 the uniform density is not interior (its score density `1 - |s|` equals `1` at
`s = 0`), so mixing with it gives no slack.  One mixes instead with the profile

    g₀(x, y) = 1 - (1/2)(2x - 1)(2y - 1)        (`tiltDensity`),

which has both marginals `1`, satisfies `1/2 ≤ g₀ ≤ 3/2`, and has score density
`T11 g₀ (s) = 5/6 - |s|/2 - |s|³/3 ≤ 5/6`.
-/

namespace A322859

open MeasureTheory Set

/-- The profile `g₀(x, y) = 1 - (1/2)(2x - 1)(2y - 1)` on the unit square, extended by zero. -/
noncomputable def tiltDensity : ℝ × ℝ → ℝ :=
  unitSquare.indicator fun p => 1 - (1 / 2) * (2 * p.1 - 1) * (2 * p.2 - 1)

namespace ApproxMix1

theorem tiltDensity_of_mem {p : ℝ × ℝ} (hp : p ∈ unitSquare) :
    tiltDensity p = 1 - (1 / 2) * (2 * p.1 - 1) * (2 * p.2 - 1) :=
  Set.indicator_of_mem hp _

theorem tiltDensity_of_notMem {p : ℝ × ℝ} (hp : p ∉ unitSquare) : tiltDensity p = 0 :=
  Set.indicator_of_notMem hp _

end ApproxMix1

theorem tiltDensity_bounds {p : ℝ × ℝ} (hp : p ∈ unitSquare) :
    1 / 2 ≤ tiltDensity p ∧ tiltDensity p ≤ 3 / 2 := by
  rw [ApproxMix1.tiltDensity_of_mem hp]
  obtain ⟨⟨hx0, hx1⟩, ⟨hy0, hy1⟩⟩ := hp
  constructor
  · nlinarith [mul_nonneg hx0 (sub_nonneg.mpr hy1), mul_nonneg hy0 (sub_nonneg.mpr hx1)]
  · nlinarith [mul_nonneg hx0 hy0, mul_nonneg (sub_nonneg.mpr hx1) (sub_nonneg.mpr hy1)]

namespace ApproxMix1

/-! ### The score density of the profile -/

/-- An antiderivative of the integrand `x ↦ g₀(x, s + x)`. -/
theorem hasDerivAt_tilt_antideriv (s x : ℝ) :
    HasDerivAt
      (fun x : ℝ => x - (1 / 2) * (4 * x ^ 3 / 3 + (2 * s - 2) * x ^ 2 + (1 - 2 * s) * x))
      (1 - (1 / 2) * (2 * x - 1) * (2 * (s + x) - 1)) x := by
  have h1 : HasDerivAt (fun x : ℝ => x) 1 x := hasDerivAt_id' x
  have h2 : HasDerivAt (fun x : ℝ => x ^ 2) (2 * x) x := by simpa using hasDerivAt_pow 2 x
  have h3 : HasDerivAt (fun x : ℝ => x ^ 3) (3 * x ^ 2) x := by simpa using hasDerivAt_pow 3 x
  have h : HasDerivAt
      (fun x : ℝ => x - (1 / 2) * (4 * x ^ 3 / 3 + (2 * s - 2) * x ^ 2 + (1 - 2 * s) * x))
      (1 - (1 / 2) * (4 * (3 * x ^ 2) / 3 + (2 * s - 2) * (2 * x) + (1 - 2 * s) * 1)) x :=
    h1.sub (((((h3.const_mul 4).div_const 3).add (h2.const_mul (2 * s - 2))).add
      (h1.const_mul (1 - 2 * s))).const_mul (1 / 2))
  convert h using 1
  ring

/-- The polynomial integral behind `T11 tiltDensity`. -/
theorem integral_tilt_poly (s a b : ℝ) :
    ∫ x in a..b, (1 - (1 / 2) * (2 * x - 1) * (2 * (s + x) - 1)) =
      (b - (1 / 2) * (4 * b ^ 3 / 3 + (2 * s - 2) * b ^ 2 + (1 - 2 * s) * b)) -
        (a - (1 / 2) * (4 * a ^ 3 / 3 + (2 * s - 2) * a ^ 2 + (1 - 2 * s) * a)) :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hasDerivAt_tilt_antideriv s x)
    (Continuous.intervalIntegrable (by fun_prop) _ _)

/-- For `s ≥ 0` the section `x ↦ g₀(x, s + x)` lives on `(0, 1 - s]`. -/
theorem tilt_line_of_nonneg {s : ℝ} (hs0 : 0 ≤ s) {x : ℝ} (hx : x ∈ Ioc (0 : ℝ) 1) :
    tiltDensity (x, s + x) =
      (Ioc (0 : ℝ) (1 - s)).indicator
        (fun x => 1 - (1 / 2) * (2 * x - 1) * (2 * (s + x) - 1)) x := by
  by_cases h : x ≤ 1 - s
  · have hmem : (x, s + x) ∈ unitSquare :=
      ⟨⟨hx.1.le, hx.2⟩, ⟨by change 0 ≤ s + x; linarith [hx.1], by change s + x ≤ 1; linarith⟩⟩
    rw [tiltDensity_of_mem hmem,
      Set.indicator_of_mem (show x ∈ Ioc (0 : ℝ) (1 - s) from ⟨hx.1, h⟩)]
  · have hnot : (x, s + x) ∉ unitSquare := by
      rintro ⟨-, -, h2⟩
      change s + x ≤ 1 at h2
      exact h (by linarith)
    rw [tiltDensity_of_notMem hnot,
      Set.indicator_of_notMem (show x ∉ Ioc (0 : ℝ) (1 - s) from fun hmem => h hmem.2)]

/-- For `s < 0` the section `x ↦ g₀(x, s + x)` lives on `[-s, 1]`. -/
theorem tilt_line_of_neg {s : ℝ} (hs0 : s < 0) {x : ℝ} (hx : x ∈ Ioc (0 : ℝ) 1) :
    tiltDensity (x, s + x) =
      (Icc (-s) 1).indicator
        (fun x => 1 - (1 / 2) * (2 * x - 1) * (2 * (s + x) - 1)) x := by
  by_cases h : -s ≤ x
  · have hmem : (x, s + x) ∈ unitSquare :=
      ⟨⟨hx.1.le, hx.2⟩, ⟨by change 0 ≤ s + x; linarith, by change s + x ≤ 1; linarith [hx.2]⟩⟩
    rw [tiltDensity_of_mem hmem, Set.indicator_of_mem (show x ∈ Icc (-s) 1 from ⟨h, hx.2⟩)]
  · have hnot : (x, s + x) ∉ unitSquare := by
      rintro ⟨-, h1, -⟩
      change 0 ≤ s + x at h1
      exact h (by linarith)
    rw [tiltDensity_of_notMem hnot,
      Set.indicator_of_notMem (show x ∉ Icc (-s) 1 from fun hmem => h hmem.1)]

theorem T11_tiltDensity_of_nonneg {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    T11 tiltDensity s = 5 / 6 - s / 2 - s ^ 3 / 3 := by
  have h1 : ∫ x in Ioc (0 : ℝ) 1, tiltDensity (x, s + x) =
      ∫ x in Ioc (0 : ℝ) 1, (Ioc (0 : ℝ) (1 - s)).indicator
        (fun x => 1 - (1 / 2) * (2 * x - 1) * (2 * (s + x) - 1)) x :=
    setIntegral_congr_fun measurableSet_Ioc fun x hx => tilt_line_of_nonneg hs0 hx
  have h2 : Ioc (0 : ℝ) 1 ∩ Ioc (0 : ℝ) (1 - s) = Ioc (0 : ℝ) (1 - s) :=
    Set.inter_eq_right.mpr fun x hx => ⟨hx.1, by linarith [hx.2]⟩
  rw [Geometry11.T11_eq_setIntegral, h1, setIntegral_indicator measurableSet_Ioc, h2,
    ← intervalIntegral.integral_of_le (by linarith), integral_tilt_poly]
  ring

theorem T11_tiltDensity_of_neg {s : ℝ} (hs0 : s < 0) (hs1 : -1 ≤ s) :
    T11 tiltDensity s = 5 / 6 + s / 2 + s ^ 3 / 3 := by
  have h1 : ∫ x in Ioc (0 : ℝ) 1, tiltDensity (x, s + x) =
      ∫ x in Ioc (0 : ℝ) 1, (Icc (-s) 1).indicator
        (fun x => 1 - (1 / 2) * (2 * x - 1) * (2 * (s + x) - 1)) x :=
    setIntegral_congr_fun measurableSet_Ioc fun x hx => tilt_line_of_neg hs0 hx
  have h2 : Ioc (0 : ℝ) 1 ∩ Icc (-s) 1 = Icc (-s) 1 :=
    Set.inter_eq_right.mpr fun x hx => ⟨by linarith [hx.1], hx.2⟩
  rw [Geometry11.T11_eq_setIntegral, h1, setIntegral_indicator measurableSet_Icc, h2,
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith),
    integral_tilt_poly]
  ring

end ApproxMix1

/-- The score density of the profile: `T11 g₀ (s) = 5/6 - |s|/2 - |s|³/3` for `|s| ≤ 1`. -/
theorem T11_tiltDensity {s : ℝ} (hs : |s| ≤ 1) :
    T11 tiltDensity s = 5 / 6 - |s| / 2 - |s| ^ 3 / 3 := by
  obtain ⟨h1, h2⟩ := abs_le.mp hs
  rcases le_or_gt 0 s with h0 | h0
  · rw [abs_of_nonneg h0]
    exact ApproxMix1.T11_tiltDensity_of_nonneg h0 h2
  · rw [abs_of_neg h0, ApproxMix1.T11_tiltDensity_of_neg h0 h1]
    ring

/-- The profile has slack `1/6` in the capacity constraint. -/
theorem T11_tiltDensity_le (s : ℝ) : T11 tiltDensity s ≤ 5 / 6 := by
  by_cases hs : |s| ≤ 1
  · rw [T11_tiltDensity hs]
    have h1 := abs_nonneg s
    have h3 : 0 ≤ |s| ^ 3 := pow_nonneg h1 3
    linarith
  · have hnot : s ∉ Icc (-1 : ℝ) 1 := fun h => hs (abs_le.mpr h)
    rw [T11_eq_zero_of_notMem (fun p hp => ApproxMix1.tiltDensity_of_notMem hp) hnot]
    norm_num

namespace ApproxMix1

/-! ### Feasibility of the profile -/

theorem measurable_tiltDensity : Measurable tiltDensity :=
  Measurable.indicator (by fun_prop) measurableSet_unitSquare

theorem tiltDensity_nonneg (p : ℝ × ℝ) : 0 ≤ tiltDensity p := by
  by_cases hp : p ∈ unitSquare
  · linarith [(tiltDensity_bounds hp).1]
  · rw [tiltDensity_of_notMem hp]

theorem integral_one_sub_mul (c : ℝ) : ∫ u in (0 : ℝ)..1, (1 - c * (2 * u - 1)) = 1 := by
  have hderiv : ∀ u ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun u : ℝ => u - c * (u ^ 2 - u)) (1 - c * (2 * u - 1)) u := by
    intro u _
    have h1 : HasDerivAt (fun u : ℝ => u) 1 u := hasDerivAt_id' u
    have h2 : HasDerivAt (fun u : ℝ => u ^ 2) (2 * u) u := by simpa using hasDerivAt_pow 2 u
    exact h1.sub ((h2.sub h1).const_mul c)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  norm_num

/-- The first marginal of the profile is `1`. -/
theorem tiltDensity_marginal_fst {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    ∫ y in (0 : ℝ)..1, tiltDensity (x, y) = 1 := by
  have hcongr : ∫ y in (0 : ℝ)..1, tiltDensity (x, y) =
      ∫ y in (0 : ℝ)..1, (1 - (1 / 2) * (2 * x - 1) * (2 * y - 1)) := by
    refine intervalIntegral.integral_congr fun y hy => ?_
    rw [uIcc_of_le zero_le_one] at hy
    exact tiltDensity_of_mem ⟨hx, hy⟩
  rw [hcongr]
  exact integral_one_sub_mul ((1 / 2) * (2 * x - 1))

/-- The second marginal of the profile is `1`. -/
theorem tiltDensity_marginal_snd {y : ℝ} (hy : y ∈ Icc (0 : ℝ) 1) :
    ∫ x in (0 : ℝ)..1, tiltDensity (x, y) = 1 := by
  have hcongr : ∫ x in (0 : ℝ)..1, tiltDensity (x, y) =
      ∫ x in (0 : ℝ)..1, (1 - (1 / 2) * (2 * y - 1) * (2 * x - 1)) := by
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [uIcc_of_le zero_le_one] at hx
    rw [tiltDensity_of_mem (show (x, y) ∈ unitSquare from ⟨hx, hy⟩)]
    ring
  rw [hcongr]
  exact integral_one_sub_mul ((1 / 2) * (2 * y - 1))

end ApproxMix1

theorem feasible11_tiltDensity : Feasible11 tiltDensity := by
  exact
    { measurable := ApproxMix1.measurable_tiltDensity
      nonneg := ApproxMix1.tiltDensity_nonneg
      support := fun p hp => ApproxMix1.tiltDensity_of_notMem hp
      marginal_fst :=
        Filter.Eventually.of_forall fun x hx => ApproxMix1.tiltDensity_marginal_fst hx
      marginal_snd :=
        Filter.Eventually.of_forall fun y hy => ApproxMix1.tiltDensity_marginal_snd hy
      capacity :=
        Filter.Eventually.of_forall fun s => (T11_tiltDensity_le s).trans (by norm_num) }

namespace ApproxMix1

/-- The mixture of `g` with weight `t` of the profile `tiltDensity`. -/
noncomputable def mix (t : ℝ) (g : ℝ × ℝ → ℝ) : ℝ × ℝ → ℝ :=
  fun p => (1 - t) * g p + t * tiltDensity p

/-! ### Elementary facts about `xlogx` -/

theorem continuous_xlogx : Continuous xlogx :=
  Real.continuous_mul_log

theorem measurable_xlogx : Measurable xlogx :=
  continuous_xlogx.measurable

/-- Convexity of `xlogx` on `[0, ∞)`. -/
theorem xlogx_mix_le {a b t : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    xlogx ((1 - t) * a + t * b) ≤ (1 - t) * xlogx a + t * xlogx b := by
  have h := Real.convexOn_mul_log.2 (mem_Ici.mpr ha) (mem_Ici.mpr hb) (sub_nonneg.mpr ht1) ht0
    (by ring)
  simpa only [xlogx, smul_eq_mul] using h

theorem xlogx_nonpos {w : ℝ} (h0 : 0 ≤ w) (h1 : w ≤ 1) : xlogx w ≤ 0 :=
  Real.mul_log_nonpos h0 h1

theorem abs_xlogx_le_one {w : ℝ} (h0 : 0 ≤ w) (h1 : w ≤ 1) : |xlogx w| ≤ 1 := by
  rw [abs_le]
  exact ⟨neg_one_le_xlogx h0, (xlogx_nonpos h0 h1).trans zero_le_one⟩

/-- On the unit square `|g₀ log g₀| ≤ 1`, because `1/2 ≤ g₀ ≤ 3/2`. -/
theorem abs_xlogx_tiltDensity {p : ℝ × ℝ} (hp : p ∈ unitSquare) :
    |xlogx (tiltDensity p)| ≤ 1 := by
  obtain ⟨h1, h2⟩ := tiltDensity_bounds hp
  generalize tiltDensity p = w at h1 h2
  have hpos : 0 < w := by linarith
  have hlog : Real.log w ≤ w - 1 := Real.log_le_sub_one_of_pos hpos
  have hup : xlogx w ≤ w * (w - 1) := mul_le_mul_of_nonneg_left hlog hpos.le
  have hlow := sub_one_le_xlogx hpos.le
  rw [abs_le]
  constructor
  · linarith
  · nlinarith [mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr h2)]

/-! ### Pointwise properties of the mixture -/

theorem mix_measurable {t : ℝ} {g : ℝ × ℝ → ℝ} (hg : Feasible11 g) : Measurable (mix t g) := by
  unfold mix
  exact (hg.measurable.const_mul _).add (measurable_tiltDensity.const_mul _)

theorem mix_nonneg {t : ℝ} {g : ℝ × ℝ → ℝ} (hg : Feasible11 g) (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (p : ℝ × ℝ) : 0 ≤ mix t g p := by
  unfold mix
  exact add_nonneg (mul_nonneg (sub_nonneg.mpr ht1) (hg.nonneg p))
    (mul_nonneg ht0 (tiltDensity_nonneg p))

theorem mix_support {t : ℝ} {g : ℝ × ℝ → ℝ} (hg : Feasible11 g) (p : ℝ × ℝ)
    (hp : p ∉ unitSquare) : mix t g p = 0 := by
  unfold mix
  rw [hg.support p hp, tiltDensity_of_notMem hp]
  ring

theorem le_mix {t : ℝ} {g : ℝ × ℝ → ℝ} (hg : Feasible11 g) (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (p : ℝ × ℝ) (hp : p ∈ unitSquare) : t / 2 ≤ mix t g p := by
  unfold mix
  have h1 := mul_nonneg (sub_nonneg.mpr ht1) (hg.nonneg p)
  have h2 : t * (1 / 2) ≤ t * tiltDensity p :=
    mul_le_mul_of_nonneg_left (tiltDensity_bounds hp).1 ht0
  linarith

/-! ### Marginals of the mixture -/

theorem mix_marginal_fst {t : ℝ} {g : ℝ × ℝ → ℝ} (hg : Feasible11 g) :
    ∀ᵐ x : ℝ, x ∈ Icc (0 : ℝ) 1 → ∫ y in (0 : ℝ)..1, mix t g (x, y) = 1 := by
  filter_upwards [hg.marginal_fst] with x hx hx01
  have h1 := hx hx01
  have h0 := tiltDensity_marginal_fst hx01
  have hint : IntervalIntegrable (fun y => g (x, y)) volume 0 1 := by
    by_contra hni
    rw [intervalIntegral.integral_undef hni] at h1
    exact zero_ne_one h1
  have hint0 : IntervalIntegrable (fun y => tiltDensity (x, y)) volume 0 1 := by
    by_contra hni
    rw [intervalIntegral.integral_undef hni] at h0
    exact zero_ne_one h0
  have hcongr : ∫ y in (0 : ℝ)..1, mix t g (x, y)
      = ∫ y in (0 : ℝ)..1, ((1 - t) * g (x, y) + t * tiltDensity (x, y)) := rfl
  rw [hcongr, intervalIntegral.integral_add (hint.const_mul _) (hint0.const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, h1, h0]
  ring

theorem mix_marginal_snd {t : ℝ} {g : ℝ × ℝ → ℝ} (hg : Feasible11 g) :
    ∀ᵐ y : ℝ, y ∈ Icc (0 : ℝ) 1 → ∫ x in (0 : ℝ)..1, mix t g (x, y) = 1 := by
  filter_upwards [hg.marginal_snd] with y hy hy01
  have h1 := hy hy01
  have h0 := tiltDensity_marginal_snd hy01
  have hint : IntervalIntegrable (fun x => g (x, y)) volume 0 1 := by
    by_contra hni
    rw [intervalIntegral.integral_undef hni] at h1
    exact zero_ne_one h1
  have hint0 : IntervalIntegrable (fun x => tiltDensity (x, y)) volume 0 1 := by
    by_contra hni
    rw [intervalIntegral.integral_undef hni] at h0
    exact zero_ne_one h0
  have hcongr : ∫ x in (0 : ℝ)..1, mix t g (x, y)
      = ∫ x in (0 : ℝ)..1, ((1 - t) * g (x, y) + t * tiltDensity (x, y)) := rfl
  rw [hcongr, intervalIntegral.integral_add (hint.const_mul _) (hint0.const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, h1, h0]
  ring

/-! ### The score density of the mixture -/

theorem T11_mix_ae {t : ℝ} {g : ℝ × ℝ → ℝ} (hg : Feasible11 g) :
    ∀ᵐ s : ℝ, T11 (mix t g) s = (1 - t) * T11 g s + t * T11 tiltDensity s := by
  have hu := feasible11_tiltDensity
  have h := T11_add_ae (f := fun p => (1 - t) * g p) (g := fun p => t * tiltDensity p)
    (hg.measurable.const_mul _) (fun p hp => by simp [hg.support p hp])
    (Integrable.const_mul hg.integrableOn _) (hu.measurable.const_mul _)
    (fun p hp => by simp [hu.support p hp]) (Integrable.const_mul hu.integrableOn _)
  filter_upwards [h] with s hs
  rw [← T11_const_mul, ← T11_const_mul]
  exact hs

theorem T11_mix_le {t : ℝ} {g : ℝ × ℝ → ℝ} (hg : Feasible11 g) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    ∀ᵐ s : ℝ, T11 (mix t g) s ≤ 1 - t / 6 := by
  filter_upwards [T11_mix_ae (t := t) hg, hg.capacity] with s hs hcap
  rw [hs]
  have h1 : (1 - t) * T11 g s ≤ (1 - t) * 1 :=
    mul_le_mul_of_nonneg_left hcap (sub_nonneg.mpr ht1)
  have h2 : t * T11 tiltDensity s ≤ t * (5 / 6) :=
    mul_le_mul_of_nonneg_left (T11_tiltDensity_le s) ht0
  linarith

theorem feasible_mix {t : ℝ} {g : ℝ × ℝ → ℝ} (hg : Feasible11 g) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    Feasible11 (mix t g) where
  measurable := mix_measurable hg
  nonneg := mix_nonneg hg ht0 ht1
  support := mix_support hg
  marginal_fst := mix_marginal_fst hg
  marginal_snd := mix_marginal_snd hg
  capacity := by
    filter_upwards [T11_mix_le hg ht0 ht1] with s hs
    linarith

/-! ### The board term -/

theorem xlogx_mix_le_board {t : ℝ} {g : ℝ × ℝ → ℝ} (hg : Feasible11 g) (ht0 : 0 ≤ t)
    (ht1 : t ≤ 1) (p : ℝ × ℝ) :
    xlogx (mix t g p) ≤ (1 - t) * xlogx (g p) + t * xlogx (tiltDensity p) :=
  xlogx_mix_le (hg.nonneg p) (tiltDensity_nonneg p) ht0 ht1

theorem finiteEntropy_tiltDensity : FiniteEntropy tiltDensity := by
  unfold FiniteEntropy
  refine Measure.integrableOn_of_bounded (M := 1) (by simp [volume_unitSquare])
    (measurable_xlogx.comp measurable_tiltDensity).aestronglyMeasurable ?_
  refine ae_restrict_of_forall_mem measurableSet_unitSquare fun p hp => ?_
  rw [Real.norm_eq_abs]
  exact abs_xlogx_tiltDensity hp

theorem finiteEntropy_mix {t : ℝ} {g : ℝ × ℝ → ℝ} (hg : Feasible11 g) (hent : FiniteEntropy g)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) : FiniteEntropy (mix t g) := by
  unfold FiniteEntropy IntegrableOn at *
  have hfin : IsFiniteMeasure (volume.restrict unitSquare) :=
    ⟨by simp [volume_unitSquare]⟩
  have hbound : Integrable (fun p => 1 + |xlogx (g p)|) (volume.restrict unitSquare) :=
    (integrable_const 1).add hent.abs
  refine hbound.mono' (measurable_xlogx.comp (mix_measurable hg)).aestronglyMeasurable ?_
  refine ae_restrict_of_forall_mem measurableSet_unitSquare fun p hp => ?_
  rw [Real.norm_eq_abs, abs_le]
  have h1 := xlogx_mix_le_board hg ht0 ht1 p
  have h2 := neg_one_le_xlogx (mix_nonneg hg ht0 ht1 p)
  have h3 : (1 - t) * xlogx (g p) ≤ |xlogx (g p)| :=
    calc (1 - t) * xlogx (g p) ≤ |(1 - t) * xlogx (g p)| := le_abs_self _
      _ = (1 - t) * |xlogx (g p)| := by rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr ht1)]
      _ ≤ 1 * |xlogx (g p)| := mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
      _ = |xlogx (g p)| := one_mul _
  have h4 : t * xlogx (tiltDensity p) ≤ 1 := by
    have h5 := (abs_le.mp (abs_xlogx_tiltDensity hp)).2
    have h6 : t * xlogx (tiltDensity p) ≤ t * 1 := mul_le_mul_of_nonneg_left h5 ht0
    linarith
  constructor <;> linarith [abs_nonneg (xlogx (g p))]

theorem board_mix_le {t : ℝ} {g : ℝ × ℝ → ℝ} (hg : Feasible11 g) (hent : FiniteEntropy g)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    ∫ p in unitSquare, xlogx (mix t g p) ≤
      (1 - t) * (∫ p in unitSquare, xlogx (g p)) +
        t * ∫ p in unitSquare, xlogx (tiltDensity p) := by
  have h0 : IntegrableOn (fun p => xlogx (g p)) unitSquare := hent
  have h1 : IntegrableOn (fun p => xlogx (tiltDensity p)) unitSquare := finiteEntropy_tiltDensity
  have hsum : ∫ p in unitSquare, ((1 - t) * xlogx (g p) + t * xlogx (tiltDensity p)) =
      (1 - t) * (∫ p in unitSquare, xlogx (g p)) +
        t * ∫ p in unitSquare, xlogx (tiltDensity p) := by
    rw [integral_add (Integrable.const_mul h0 _) (Integrable.const_mul h1 _),
      integral_const_mul, integral_const_mul]
  rw [← hsum]
  exact setIntegral_mono_on (finiteEntropy_mix hg hent ht0 ht1)
    ((Integrable.const_mul h0 _).add (Integrable.const_mul h1 _))
    measurableSet_unitSquare fun p _ => xlogx_mix_le_board hg ht0 ht1 p

/-- The board term of the profile is at most `1`. -/
theorem board_tiltDensity_le : ∫ p in unitSquare, xlogx (tiltDensity p) ≤ 1 := by
  have hconst : ∫ _p in unitSquare, (1 : ℝ) = 1 := by
    rw [setIntegral_const, volume_real_unitSquare]
    simp
  calc ∫ p in unitSquare, xlogx (tiltDensity p)
      ≤ ∫ _p in unitSquare, (1 : ℝ) :=
        setIntegral_mono_on finiteEntropy_tiltDensity
          (integrableOn_const (by simp [volume_unitSquare]))
          measurableSet_unitSquare fun p hp => (abs_le.mp (abs_xlogx_tiltDensity hp)).2
    _ = 1 := hconst

/-! ### The score term -/

theorem intervalIntegrable_score {g : ℝ × ℝ → ℝ} (hg : Feasible11 g) :
    IntervalIntegrable (fun s => xlogx (1 - T11 g s)) volume (-1) 1 := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)]
  refine Measure.integrableOn_of_bounded (M := 1) measure_Ioc_lt_top.ne
    (measurable_xlogx.comp
      (measurable_const.sub (measurable_T11 hg.measurable))).aestronglyMeasurable ?_
  refine ae_restrict_of_ae ?_
  filter_upwards [hg.capacity] with s hs
  rw [Real.norm_eq_abs]
  exact abs_xlogx_le_one (by linarith) (by linarith [T11_nonneg hg.nonneg s])

theorem score_mix_le {t : ℝ} {g : ℝ × ℝ → ℝ} (hg : Feasible11 g) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    ∫ s in (-1 : ℝ)..1, xlogx (1 - T11 (mix t g) s) ≤
      (1 - t) * (∫ s in (-1 : ℝ)..1, xlogx (1 - T11 g s)) +
        t * ∫ s in (-1 : ℝ)..1, xlogx (1 - T11 tiltDensity s) := by
  have h0 := intervalIntegrable_score hg
  have h1 := intervalIntegrable_score feasible11_tiltDensity
  have hm := intervalIntegrable_score (feasible_mix hg ht0 ht1)
  calc ∫ s in (-1 : ℝ)..1, xlogx (1 - T11 (mix t g) s)
      ≤ ∫ s in (-1 : ℝ)..1,
          ((1 - t) * xlogx (1 - T11 g s) + t * xlogx (1 - T11 tiltDensity s)) := by
        refine intervalIntegral.integral_mono_ae (by norm_num) hm
          ((h0.const_mul _).add (h1.const_mul _)) ?_
        filter_upwards [T11_mix_ae (t := t) hg, hg.capacity] with s hs hcap
        have hu := T11_tiltDensity_le s
        have e : 1 - T11 (mix t g) s
            = (1 - t) * (1 - T11 g s) + t * (1 - T11 tiltDensity s) := by
          rw [hs]
          ring
        rw [e]
        exact xlogx_mix_le (by linarith) (by linarith) ht0 ht1
    _ = (1 - t) * (∫ s in (-1 : ℝ)..1, xlogx (1 - T11 g s)) +
          t * ∫ s in (-1 : ℝ)..1, xlogx (1 - T11 tiltDensity s) := by
        rw [intervalIntegral.integral_add (h0.const_mul _) (h1.const_mul _),
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]

/-- The score term of the profile is nonpositive, because `0 ≤ 1 - T11 g₀ ≤ 1`. -/
theorem score_tiltDensity_le : ∫ s in (-1 : ℝ)..1, xlogx (1 - T11 tiltDensity s) ≤ 0 := by
  calc ∫ s in (-1 : ℝ)..1, xlogx (1 - T11 tiltDensity s)
      ≤ ∫ _s in (-1 : ℝ)..1, (0 : ℝ) := by
        refine intervalIntegral.integral_mono_ae (by norm_num)
          (intervalIntegrable_score feasible11_tiltDensity) intervalIntegrable_const ?_
        refine Filter.Eventually.of_forall fun s => ?_
        exact xlogx_nonpos (by linarith [T11_tiltDensity_le s])
          (by linarith [T11_nonneg tiltDensity_nonneg s])
    _ = 0 := by simp

/-! ### Concavity of `Φ₁₁` along the mixture -/

/-- Concavity of `Φ₁₁` along the segment from `g` to the profile. -/
theorem Phi11_mix_ge {t : ℝ} {g : ℝ × ℝ → ℝ} (hg : Feasible11 g) (hent : FiniteEntropy g)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (1 - t) * Phi11 g + t * Phi11 tiltDensity ≤ Phi11 (mix t g) := by
  have hb := board_mix_le hg hent ht0 ht1
  have hs := score_mix_le hg ht0 ht1
  unfold Phi11
  linarith

/-- A crude lower bound for the value of the profile. -/
theorem Phi11_tiltDensity_ge : -2 ≤ Phi11 tiltDensity := by
  have hb := board_tiltDensity_le
  have hs := score_tiltDensity_le
  unfold Phi11
  linarith

end ApproxMix1

/-- Mixing with the profile `g₀`: the supremum `V11` is approached by feasible densities of
finite entropy that are bounded below by `δ > 0` on the unit square and satisfy
`T11 g ≤ 1 - δ/2` almost everywhere. -/
theorem exists_interior11 (ε : ℝ) (hε : 0 < ε) :
    ∃ (g : ℝ × ℝ → ℝ) (δ : ℝ), 0 < δ ∧ δ ≤ 1 ∧ Feasible11 g ∧ FiniteEntropy g ∧
      (∀ p ∈ unitSquare, δ ≤ g p) ∧ (∀ᵐ s : ℝ, T11 g s ≤ 1 - δ / 2) ∧ V11 - ε ≤ Phi11 g := by
  obtain ⟨v, ⟨g, hg, hent, rfl⟩, hv⟩ := exists_lt_of_lt_csSup PhiValues11_nonempty
    (show V11 - ε / 2 < sSup PhiValues11 by
      change V11 - ε / 2 < V11
      linarith)
  have ht0 : (0 : ℝ) < min 1 (ε / 12) := lt_min one_pos (by linarith)
  have ht1 : min 1 (ε / 12) ≤ 1 := min_le_left _ _
  have htε : min 1 (ε / 12) ≤ ε / 12 := min_le_right _ _
  generalize min 1 (ε / 12) = t at ht0 ht1 htε
  refine ⟨ApproxMix1.mix t g, t / 3, by linarith, by linarith,
    ApproxMix1.feasible_mix hg ht0.le ht1, ApproxMix1.finiteEntropy_mix hg hent ht0.le ht1,
    fun p hp => ?_, ?_, ?_⟩
  · have h := ApproxMix1.le_mix hg ht0.le ht1 p hp
    linarith
  · filter_upwards [ApproxMix1.T11_mix_le hg ht0.le ht1] with s hs
    linarith
  · have h1 := ApproxMix1.Phi11_mix_ge hg hent ht0.le ht1
    have h2 := Phi11_le_two hg hent
    have h3 : t * Phi11 g ≤ t * 2 := mul_le_mul_of_nonneg_left h2 ht0.le
    have h4 : t * (-2) ≤ t * Phi11 tiltDensity :=
      mul_le_mul_of_nonneg_left ApproxMix1.Phi11_tiltDensity_ge ht0.le
    linarith

end A322859
