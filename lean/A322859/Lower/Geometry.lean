import A322859.Lower.Basic

/-!
Basic facts about the score-density operator `T` (notes, Section 1, "Geometry").

`(T g)(s) = (1/2) ∫₀¹ g(x, (s+x)/2) dx`.  For `g` measurable, integrable on the unit square and
zero outside it:

* `measurable_T`: `T g` is measurable.
* `T_eq_zero_of_notMem`: `T g` vanishes outside `[-1, 2]`.
* `ae_intervalIntegrable_section`: for almost every `s` the section `x ↦ g(x, (s+x)/2)` is
  integrable on `[0,1]`.
* `integrable_T`, `integral_T`, `integral_abs_T_le`: `T g` is integrable, `∫ T g = ∫∫ g`, and
  `‖T g‖₁ ≤ ‖g‖₁` (change of variables `s = 2y - x`).
* `T_add_ae`, `T_const_mul`: linearity (additivity holds for almost every `s`).
* `abs_T_le`: `|T g| ≤ B/2` when `|g| ≤ B`.
* `Feasible.integrableOn`, `Feasible.integral_eq_one`: a feasible density is integrable on the
  unit square with integral `1`.
-/

namespace A322859

open MeasureTheory Set

namespace Geometry

/-- The sheared integrand `(s, x) ↦ g (x, (s + x) / 2)` is measurable. -/
theorem measurable_shear {g : ℝ × ℝ → ℝ} (hg : Measurable g) :
    Measurable (fun p : ℝ × ℝ => g (p.2, (p.1 + p.2) / 2)) :=
  hg.comp (measurable_snd.prodMk ((measurable_fst.add measurable_snd).div_const 2))

/-- One-variable substitution `y = (s + x) / 2`. -/
theorem integral_comp_shear (f : ℝ → ℝ) (x : ℝ) :
    ∫ s : ℝ, f ((s + x) / 2) = 2 * ∫ y, f y := by
  have h1 : ∫ s : ℝ, f ((s + x) / 2) = ∫ s : ℝ, f (s / 2) :=
    integral_add_right_eq_self (fun s => f (s / 2)) x
  rw [h1, Measure.integral_comp_div f 2]
  simp

theorem integrable_comp_shear {f : ℝ → ℝ} (hf : Integrable f) (x : ℝ) :
    Integrable (fun s : ℝ => f ((s + x) / 2)) :=
  (hf.comp_div two_ne_zero).comp_add_right x

/-- If `g` is integrable on the plane, so is the sheared integrand `(s, x) ↦ g (x, (s + x) / 2)`. -/
theorem integrable_shear {g : ℝ × ℝ → ℝ} (hg : Measurable g)
    (hint : Integrable g ((volume : Measure ℝ).prod (volume : Measure ℝ))) :
    Integrable (fun p : ℝ × ℝ => g (p.2, (p.1 + p.2) / 2))
      ((volume : Measure ℝ).prod (volume : Measure ℝ)) := by
  rw [integrable_prod_iff' (measurable_shear hg).aestronglyMeasurable]
  constructor
  · filter_upwards [hint.prod_right_ae] with x hx
    exact integrable_comp_shear hx x
  · have h := hint.integral_norm_prod_left
    have heq : (fun x : ℝ => ∫ s : ℝ, ‖g (x, (s + x) / 2)‖) = fun x => 2 * ∫ y, ‖g (x, y)‖ := by
      funext x
      exact integral_comp_shear (fun y => ‖g (x, y)‖) x
    rw [heq]
    exact h.const_mul 2

/-- The change of variables `s = 2 y - x`. -/
theorem integral_shear {g : ℝ × ℝ → ℝ} (hg : Measurable g)
    (hint : Integrable g ((volume : Measure ℝ).prod (volume : Measure ℝ))) :
    ∫ s : ℝ, ∫ x : ℝ, g (x, (s + x) / 2) =
      2 * ∫ p, g p ∂((volume : Measure ℝ).prod (volume : Measure ℝ)) := by
  have hF := integrable_shear hg hint
  rw [integral_prod _ hint, ← integral_const_mul,
    integral_integral_swap (f := fun s x => g (x, (s + x) / 2)) hF]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  exact integral_comp_shear (fun y => g (x, y)) x

/-- `T g` as a set integral over `Ioc 0 1`. -/
theorem T_eq_setIntegral (g : ℝ × ℝ → ℝ) (s : ℝ) :
    T g s = (1 / 2) * ∫ x in Ioc (0 : ℝ) 1, g (x, (s + x) / 2) := by
  unfold T
  rw [intervalIntegral.integral_of_le zero_le_one]

/-- For `g` vanishing outside the unit square, `T g` is an integral over the whole line. -/
theorem T_eq_integral {g : ℝ × ℝ → ℝ} (hsupp : ∀ p, p ∉ unitSquare → g p = 0) (s : ℝ) :
    T g s = (1 / 2) * ∫ x : ℝ, g (x, (s + x) / 2) := by
  rw [T_eq_setIntegral, ← integral_Icc_eq_integral_Ioc,
    setIntegral_eq_integral_of_forall_compl_eq_zero]
  intro x hx
  apply hsupp
  intro h
  exact hx (Set.mem_prod.mp h).1

/-- A function integrable on the unit square and vanishing outside it is integrable. -/
theorem integrable_of_support {g : ℝ × ℝ → ℝ} (hsupp : ∀ p, p ∉ unitSquare → g p = 0)
    (hint : IntegrableOn g unitSquare) :
    Integrable g ((volume : Measure ℝ).prod (volume : Measure ℝ)) :=
  hint.integrable_of_forall_notMem_eq_zero hsupp

/-- For a feasible density, almost every vertical section over `[0,1]` is integrable with
integral `1`. -/
theorem ae_section {g : ℝ × ℝ → ℝ} (hg : Feasible g) :
    ∀ᵐ x ∂(volume.restrict (Icc (0 : ℝ) 1)),
      Integrable (fun y => g (x, y)) (volume.restrict (Icc (0 : ℝ) 1)) ∧
        ∫ y in Icc (0 : ℝ) 1, g (x, y) = 1 := by
  rw [ae_restrict_iff' measurableSet_Icc]
  filter_upwards [hg.marginal_fst] with x hx hmem
  have h1 := hx hmem
  have hii : IntervalIntegrable (fun y => g (x, y)) volume 0 1 := by
    by_contra hni
    rw [intervalIntegral.integral_undef hni] at h1
    exact zero_ne_one h1
  constructor
  · exact (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mp hii
  · rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
    exact h1

end Geometry

theorem measurable_T {g : ℝ × ℝ → ℝ} (hg : Measurable g) : Measurable (T g) := by
  have h : StronglyMeasurable fun s : ℝ =>
      ∫ x, g (x, (s + x) / 2) ∂(volume.restrict (Ioc (0 : ℝ) 1)) :=
    (Geometry.measurable_shear hg).stronglyMeasurable.integral_prod_right'
  have heq : T g = fun s => (1 / 2) * ∫ x in Ioc (0 : ℝ) 1, g (x, (s + x) / 2) :=
    funext (Geometry.T_eq_setIntegral g)
  rw [heq]
  exact h.measurable.const_mul (1 / 2)

theorem T_eq_zero_of_notMem {g : ℝ × ℝ → ℝ} (hsupp : ∀ p, p ∉ unitSquare → g p = 0) {s : ℝ}
    (hs : s ∉ Icc (-1 : ℝ) 2) : T g s = 0 := by
  rw [Geometry.T_eq_setIntegral]
  have h0 : ∫ x in Ioc (0 : ℝ) 1, g (x, (s + x) / 2) = ∫ _x in Ioc (0 : ℝ) 1, (0 : ℝ) := by
    refine setIntegral_congr_fun measurableSet_Ioc fun x hx => ?_
    apply hsupp
    intro h
    have h2 := (Set.mem_prod.mp h).2
    simp only [Set.mem_Icc, Set.mem_Ioc] at h2 hx
    apply hs
    constructor <;> linarith [h2.1, h2.2, hx.1, hx.2]
  rw [h0]
  simp

theorem T_const_mul (c : ℝ) (g : ℝ × ℝ → ℝ) (s : ℝ) :
    T (fun p => c * g p) s = c * T g s := by
  unfold T
  rw [intervalIntegral.integral_const_mul]
  ring

theorem T_nonneg {g : ℝ × ℝ → ℝ} (h : ∀ p, 0 ≤ g p) (s : ℝ) : 0 ≤ T g s := by
  unfold T
  have h1 : 0 ≤ ∫ x in (0 : ℝ)..1, g (x, (s + x) / 2) :=
    intervalIntegral.integral_nonneg zero_le_one fun x _ => h _
  positivity

theorem abs_T_le {g : ℝ × ℝ → ℝ} {B : ℝ} (hB : ∀ p, |g p| ≤ B) (s : ℝ) : |T g s| ≤ B / 2 := by
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := 1) (C := B)
    (f := fun x : ℝ => g (x, (s + x) / 2))
    (fun x _ => by rw [Real.norm_eq_abs]; exact hB _)
  rw [Real.norm_eq_abs] at h
  unfold T
  rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  norm_num at h
  linarith

theorem ae_intervalIntegrable_section {g : ℝ × ℝ → ℝ} (hg : Measurable g)
    (hsupp : ∀ p, p ∉ unitSquare → g p = 0) (hint : IntegrableOn g unitSquare) :
    ∀ᵐ s : ℝ, IntervalIntegrable (fun x => g (x, (s + x) / 2)) volume 0 1 := by
  have hF := Geometry.integrable_shear hg (Geometry.integrable_of_support hsupp hint)
  filter_upwards [hF.prod_right_ae] with s hs
  exact hs.intervalIntegrable

theorem T_add_ae {f g : ℝ × ℝ → ℝ} (hf : Measurable f) (hfsupp : ∀ p, p ∉ unitSquare → f p = 0)
    (hfint : IntegrableOn f unitSquare) (hg : Measurable g)
    (hgsupp : ∀ p, p ∉ unitSquare → g p = 0) (hgint : IntegrableOn g unitSquare) :
    ∀ᵐ s : ℝ, T (fun p => f p + g p) s = T f s + T g s := by
  filter_upwards [ae_intervalIntegrable_section hf hfsupp hfint,
    ae_intervalIntegrable_section hg hgsupp hgint] with s h1 h2
  unfold T
  rw [intervalIntegral.integral_add h1 h2]
  ring

theorem integrable_T {g : ℝ × ℝ → ℝ} (hg : Measurable g)
    (hsupp : ∀ p, p ∉ unitSquare → g p = 0) (hint : IntegrableOn g unitSquare) :
    Integrable (T g) := by
  have hF := Geometry.integrable_shear hg (Geometry.integrable_of_support hsupp hint)
  have heq : T g = fun s => (1 / 2) * ∫ x : ℝ, g (x, (s + x) / 2) :=
    funext (Geometry.T_eq_integral hsupp)
  rw [heq]
  exact hF.integral_prod_left.const_mul (1 / 2)

theorem integral_T {g : ℝ × ℝ → ℝ} (hg : Measurable g)
    (hsupp : ∀ p, p ∉ unitSquare → g p = 0) (hint : IntegrableOn g unitSquare) :
    ∫ s, T g s = ∫ p in unitSquare, g p := by
  have hG := Geometry.integrable_of_support hsupp hint
  have heq : T g = fun s => (1 / 2) * ∫ x : ℝ, g (x, (s + x) / 2) :=
    funext (Geometry.T_eq_integral hsupp)
  have h1 : ∫ p in unitSquare, g p = ∫ p, g p ∂((volume : Measure ℝ).prod (volume : Measure ℝ)) :=
    setIntegral_eq_integral_of_forall_compl_eq_zero hsupp
  rw [heq, integral_const_mul, Geometry.integral_shear hg hG, h1]
  ring

theorem integral_abs_T_le {g : ℝ × ℝ → ℝ} (hg : Measurable g)
    (hsupp : ∀ p, p ∉ unitSquare → g p = 0) (hint : IntegrableOn g unitSquare) :
    ∫ s, |T g s| ≤ ∫ p in unitSquare, |g p| := by
  have habs_meas : Measurable (fun p => |g p|) := continuous_abs.measurable.comp hg
  have habs_supp : ∀ p, p ∉ unitSquare → |g p| = 0 := fun p hp => by rw [hsupp p hp, abs_zero]
  have habs_int : IntegrableOn (fun p => |g p|) unitSquare := hint.abs
  rw [← integral_T habs_meas habs_supp habs_int]
  refine integral_mono (integrable_T hg hsupp hint).abs
    (integrable_T habs_meas habs_supp habs_int) fun s => ?_
  show |T g s| ≤ T (fun p => |g p|) s
  unfold T
  rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  exact mul_le_mul_of_nonneg_left
    (intervalIntegral.abs_integral_le_integral_abs zero_le_one) (by norm_num)

theorem Feasible.integrableOn {g : ℝ × ℝ → ℝ} (hg : Feasible g) : IntegrableOn g unitSquare := by
  have key := Geometry.ae_section hg
  have hgoal : Integrable g
      ((volume.restrict (Icc (0 : ℝ) 1)).prod (volume.restrict (Icc (0 : ℝ) 1))) := by
    rw [integrable_prod_iff hg.measurable.aestronglyMeasurable]
    constructor
    · filter_upwards [key] with x hx using hx.1
    · have hae : (fun x => ∫ y in Icc (0 : ℝ) 1, ‖g (x, y)‖)
          =ᵐ[volume.restrict (Icc (0 : ℝ) 1)] fun _ => (1 : ℝ) := by
        filter_upwards [key] with x hx
        simp only [Real.norm_eq_abs, abs_of_nonneg (hg.nonneg _)]
        exact hx.2
      exact (integrable_const (1 : ℝ)).congr hae.symm
  rw [Measure.prod_restrict] at hgoal
  exact hgoal

theorem Feasible.integral_eq_one {g : ℝ × ℝ → ℝ} (hg : Feasible g) :
    ∫ p in unitSquare, g p = 1 := by
  have hint : IntegrableOn g (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)
      ((volume : Measure ℝ).prod (volume : Measure ℝ)) := hg.integrableOn
  have h1 : ∫ p in unitSquare, g p =
      ∫ x in Icc (0 : ℝ) 1, ∫ y in Icc (0 : ℝ) 1, g (x, y) :=
    setIntegral_prod g hint
  have h2 : ∫ x in Icc (0 : ℝ) 1, ∫ y in Icc (0 : ℝ) 1, g (x, y) =
      ∫ _x in Icc (0 : ℝ) 1, (1 : ℝ) :=
    integral_congr_ae (by filter_upwards [Geometry.ae_section hg] with x hx using hx.2)
  rw [h1, h2]
  simp

end A322859
