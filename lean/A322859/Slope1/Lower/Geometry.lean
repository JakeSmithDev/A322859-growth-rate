import A322859.Slope1.Lower.Basic

/-!
Basic facts about the slope-1 score-density operator `T11` (the analogue of
`A322859/Lower/Geometry.lean`).

`(T11 g)(s) = ∫₀¹ g(x, s + x) dx`.  For `g` measurable, integrable on the unit square and zero
outside it:

* `measurable_T11`: `T11 g` is measurable.
* `T11_eq_zero_of_notMem`: `T11 g` vanishes outside `[-1, 1]`.
* `ae_intervalIntegrable_section11`: for almost every `s` the section `x ↦ g(x, s + x)` is
  integrable on `[0,1]`.
* `integrable_T11`, `integral_T11`, `integral_abs_T11_le`: `T11 g` is integrable,
  `∫ T11 g = ∫∫ g`, and `‖T11 g‖₁ ≤ ‖g‖₁` (change of variables `s = y - x`).
* `T11_add_ae`, `T11_const_mul`: linearity (additivity holds for almost every `s`).
* `abs_T11_le`: `|T11 g| ≤ B` when `|g| ≤ B`.
* `Feasible11.integrableOn`, `Feasible11.integral_eq_one`: a feasible density is integrable on
  the unit square with integral `1`.
-/

namespace A322859

open MeasureTheory Set

namespace Geometry11

/-- The sheared integrand `(s, x) ↦ g (x, s + x)` is measurable. -/
theorem measurable_shear {g : ℝ × ℝ → ℝ} (hg : Measurable g) :
    Measurable (fun p : ℝ × ℝ => g (p.2, p.1 + p.2)) :=
  hg.comp (measurable_snd.prodMk (measurable_fst.add measurable_snd))

/-- One-variable substitution `y = s + x`. -/
theorem integral_comp_shear (f : ℝ → ℝ) (x : ℝ) :
    ∫ s : ℝ, f (s + x) = ∫ y, f y :=
  integral_add_right_eq_self f x

theorem integrable_comp_shear {f : ℝ → ℝ} (hf : Integrable f) (x : ℝ) :
    Integrable (fun s : ℝ => f (s + x)) :=
  hf.comp_add_right x

/-- If `g` is integrable on the plane, so is the sheared integrand `(s, x) ↦ g (x, s + x)`. -/
theorem integrable_shear {g : ℝ × ℝ → ℝ} (hg : Measurable g)
    (hint : Integrable g ((volume : Measure ℝ).prod (volume : Measure ℝ))) :
    Integrable (fun p : ℝ × ℝ => g (p.2, p.1 + p.2))
      ((volume : Measure ℝ).prod (volume : Measure ℝ)) := by
  rw [integrable_prod_iff' (measurable_shear hg).aestronglyMeasurable]
  constructor
  · filter_upwards [hint.prod_right_ae] with x hx
    exact integrable_comp_shear hx x
  · have h := hint.integral_norm_prod_left
    have heq : (fun x : ℝ => ∫ s : ℝ, ‖g (x, s + x)‖) = fun x => ∫ y, ‖g (x, y)‖ := by
      funext x
      exact integral_comp_shear (fun y => ‖g (x, y)‖) x
    rw [heq]
    exact h

/-- The change of variables `s = y - x`. -/
theorem integral_shear {g : ℝ × ℝ → ℝ} (hg : Measurable g)
    (hint : Integrable g ((volume : Measure ℝ).prod (volume : Measure ℝ))) :
    ∫ s : ℝ, ∫ x : ℝ, g (x, s + x) =
      ∫ p, g p ∂((volume : Measure ℝ).prod (volume : Measure ℝ)) := by
  have hF := integrable_shear hg hint
  rw [integral_prod _ hint,
    integral_integral_swap (f := fun s x => g (x, s + x)) hF]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  exact integral_comp_shear (fun y => g (x, y)) x

/-- `T11 g` as a set integral over `Ioc 0 1`. -/
theorem T11_eq_setIntegral (g : ℝ × ℝ → ℝ) (s : ℝ) :
    T11 g s = ∫ x in Ioc (0 : ℝ) 1, g (x, s + x) := by
  unfold T11
  rw [intervalIntegral.integral_of_le zero_le_one]

/-- For `g` vanishing outside the unit square, `T11 g` is an integral over the whole line. -/
theorem T11_eq_integral {g : ℝ × ℝ → ℝ} (hsupp : ∀ p, p ∉ unitSquare → g p = 0) (s : ℝ) :
    T11 g s = ∫ x : ℝ, g (x, s + x) := by
  rw [T11_eq_setIntegral, ← integral_Icc_eq_integral_Ioc,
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
theorem ae_section {g : ℝ × ℝ → ℝ} (hg : Feasible11 g) :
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

end Geometry11

theorem measurable_T11 {g : ℝ × ℝ → ℝ} (hg : Measurable g) : Measurable (T11 g) := by
  have h : StronglyMeasurable fun s : ℝ =>
      ∫ x, g (x, s + x) ∂(volume.restrict (Ioc (0 : ℝ) 1)) :=
    (Geometry11.measurable_shear hg).stronglyMeasurable.integral_prod_right'
  have heq : T11 g = fun s => ∫ x in Ioc (0 : ℝ) 1, g (x, s + x) :=
    funext (Geometry11.T11_eq_setIntegral g)
  rw [heq]
  exact h.measurable

theorem T11_eq_zero_of_notMem {g : ℝ × ℝ → ℝ} (hsupp : ∀ p, p ∉ unitSquare → g p = 0) {s : ℝ}
    (hs : s ∉ Icc (-1 : ℝ) 1) : T11 g s = 0 := by
  rw [Geometry11.T11_eq_setIntegral]
  have h0 : ∫ x in Ioc (0 : ℝ) 1, g (x, s + x) = ∫ _x in Ioc (0 : ℝ) 1, (0 : ℝ) := by
    refine setIntegral_congr_fun measurableSet_Ioc fun x hx => ?_
    apply hsupp
    intro h
    have h2 := (Set.mem_prod.mp h).2
    simp only [Set.mem_Icc, Set.mem_Ioc] at h2 hx
    apply hs
    constructor <;> linarith [h2.1, h2.2, hx.1, hx.2]
  rw [h0]
  simp

theorem T11_const_mul (c : ℝ) (g : ℝ × ℝ → ℝ) (s : ℝ) :
    T11 (fun p => c * g p) s = c * T11 g s := by
  unfold T11
  rw [intervalIntegral.integral_const_mul]

theorem T11_nonneg {g : ℝ × ℝ → ℝ} (h : ∀ p, 0 ≤ g p) (s : ℝ) : 0 ≤ T11 g s := by
  unfold T11
  exact intervalIntegral.integral_nonneg zero_le_one fun x _ => h _

theorem abs_T11_le {g : ℝ × ℝ → ℝ} {B : ℝ} (hB : ∀ p, |g p| ≤ B) (s : ℝ) : |T11 g s| ≤ B := by
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := 1) (C := B)
    (f := fun x : ℝ => g (x, s + x))
    (fun x _ => by rw [Real.norm_eq_abs]; exact hB _)
  rw [Real.norm_eq_abs] at h
  unfold T11
  norm_num at h
  linarith

theorem ae_intervalIntegrable_section11 {g : ℝ × ℝ → ℝ} (hg : Measurable g)
    (hsupp : ∀ p, p ∉ unitSquare → g p = 0) (hint : IntegrableOn g unitSquare) :
    ∀ᵐ s : ℝ, IntervalIntegrable (fun x => g (x, s + x)) volume 0 1 := by
  have hF := Geometry11.integrable_shear hg (Geometry11.integrable_of_support hsupp hint)
  filter_upwards [hF.prod_right_ae] with s hs
  exact hs.intervalIntegrable

theorem T11_add_ae {f g : ℝ × ℝ → ℝ} (hf : Measurable f)
    (hfsupp : ∀ p, p ∉ unitSquare → f p = 0)
    (hfint : IntegrableOn f unitSquare) (hg : Measurable g)
    (hgsupp : ∀ p, p ∉ unitSquare → g p = 0) (hgint : IntegrableOn g unitSquare) :
    ∀ᵐ s : ℝ, T11 (fun p => f p + g p) s = T11 f s + T11 g s := by
  filter_upwards [ae_intervalIntegrable_section11 hf hfsupp hfint,
    ae_intervalIntegrable_section11 hg hgsupp hgint] with s h1 h2
  unfold T11
  rw [intervalIntegral.integral_add h1 h2]

theorem integrable_T11 {g : ℝ × ℝ → ℝ} (hg : Measurable g)
    (hsupp : ∀ p, p ∉ unitSquare → g p = 0) (hint : IntegrableOn g unitSquare) :
    Integrable (T11 g) := by
  have hF := Geometry11.integrable_shear hg (Geometry11.integrable_of_support hsupp hint)
  have heq : T11 g = fun s => ∫ x : ℝ, g (x, s + x) :=
    funext (Geometry11.T11_eq_integral hsupp)
  rw [heq]
  exact hF.integral_prod_left

theorem integral_T11 {g : ℝ × ℝ → ℝ} (hg : Measurable g)
    (hsupp : ∀ p, p ∉ unitSquare → g p = 0) (hint : IntegrableOn g unitSquare) :
    ∫ s, T11 g s = ∫ p in unitSquare, g p := by
  have hG := Geometry11.integrable_of_support hsupp hint
  have heq : T11 g = fun s => ∫ x : ℝ, g (x, s + x) :=
    funext (Geometry11.T11_eq_integral hsupp)
  have h1 : ∫ p in unitSquare, g p = ∫ p, g p ∂((volume : Measure ℝ).prod (volume : Measure ℝ)) :=
    setIntegral_eq_integral_of_forall_compl_eq_zero hsupp
  rw [heq, Geometry11.integral_shear hg hG, h1]

theorem integral_abs_T11_le {g : ℝ × ℝ → ℝ} (hg : Measurable g)
    (hsupp : ∀ p, p ∉ unitSquare → g p = 0) (hint : IntegrableOn g unitSquare) :
    ∫ s, |T11 g s| ≤ ∫ p in unitSquare, |g p| := by
  have habs_meas : Measurable (fun p => |g p|) := continuous_abs.measurable.comp hg
  have habs_supp : ∀ p, p ∉ unitSquare → |g p| = 0 := fun p hp => by rw [hsupp p hp, abs_zero]
  have habs_int : IntegrableOn (fun p => |g p|) unitSquare := hint.abs
  rw [← integral_T11 habs_meas habs_supp habs_int]
  refine integral_mono (integrable_T11 hg hsupp hint).abs
    (integrable_T11 habs_meas habs_supp habs_int) fun s => ?_
  change |T11 g s| ≤ T11 (fun p => |g p|) s
  unfold T11
  exact intervalIntegral.abs_integral_le_integral_abs zero_le_one

theorem Feasible11.integrableOn {g : ℝ × ℝ → ℝ} (hg : Feasible11 g) :
    IntegrableOn g unitSquare := by
  have key := Geometry11.ae_section hg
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

theorem Feasible11.integral_eq_one {g : ℝ × ℝ → ℝ} (hg : Feasible11 g) :
    ∫ p in unitSquare, g p = 1 := by
  have hint : IntegrableOn g (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)
      ((volume : Measure ℝ).prod (volume : Measure ℝ)) := hg.integrableOn
  have h1 : ∫ p in unitSquare, g p =
      ∫ x in Icc (0 : ℝ) 1, ∫ y in Icc (0 : ℝ) 1, g (x, y) :=
    setIntegral_prod g hint
  have h2 : ∫ x in Icc (0 : ℝ) 1, ∫ y in Icc (0 : ℝ) 1, g (x, y) =
      ∫ _x in Icc (0 : ℝ) 1, (1 : ℝ) :=
    integral_congr_ae (by filter_upwards [Geometry11.ae_section hg] with x hx using hx.2)
  rw [h1, h2]
  simp

end A322859
