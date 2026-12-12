import A322859.Lower.Geometry

/-!
Section 3 of the notes, second step: truncation with exactly uniform marginals.

A feasible density `g ≥ δ` of finite entropy with `T g ≤ 1 - δ/2` is replaced by a bounded
feasible density `u` with `δ/2 ≤ u ≤ B`, `T u ≤ 1 - δ/4`, losing at most `ε` in `Φ`.
(`u = min(g, M) + R(x) + C(y) - d` for large `M`, where `R`, `C` are the row and column
integrals of `g - min(g, M)` and `d` its total mass.)
-/

namespace A322859

open MeasureTheory Set

namespace ApproxTrunc

open Filter Topology

/-- Lebesgue measure restricted to `[0, 1]`. -/
local notation "μI" => Measure.restrict (volume : Measure ℝ) (Icc (0 : ℝ) 1)

/-! ### Generalities -/

theorem volume_restrict_unitSquare :
    (volume : Measure (ℝ × ℝ)).restrict unitSquare = (μI).prod (μI) := by
  unfold unitSquare
  rw [Measure.volume_eq_prod, Measure.prod_restrict]

theorem measureReal_univ : (μI).real univ = 1 := by
  rw [measureReal_restrict_apply_univ]
  simp [Measure.real]

theorem intervalIntegral_eq (f : ℝ → ℝ) : ∫ y in (0 : ℝ)..1, f y = ∫ y, f y ∂μI := by
  rw [intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc]

theorem intervalIntegrable01_iff (f : ℝ → ℝ) :
    IntervalIntegrable f volume 0 1 ↔ Integrable f μI := by
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one]
  rfl

theorem intervalIntegrable_of_bdd {f : ℝ → ℝ} (hf : Measurable f) {C : ℝ}
    (hC : ∀ x, |f x| ≤ C) (a b : ℝ) : IntervalIntegrable f volume a b := by
  rw [intervalIntegrable_iff]
  refine Measure.integrableOn_of_bounded (M := C) ?_ hf.aestronglyMeasurable
    (Filter.Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact hC x)
  rw [Set.uIoc]
  exact measure_Ioc_lt_top.ne

theorem integrable_of_bdd {f : ℝ → ℝ} (hf : Measurable f) {C : ℝ}
    (hC : ∀ x, |f x| ≤ C) : Integrable f μI :=
  (intervalIntegrable01_iff f).mp (intervalIntegrable_of_bdd hf hC 0 1)

theorem integrableOn_sq_of_bdd {f : ℝ × ℝ → ℝ} (hf : Measurable f) {C : ℝ}
    (hC : ∀ p ∈ unitSquare, |f p| ≤ C) : IntegrableOn f unitSquare := by
  refine Measure.integrableOn_of_bounded (M := C) ?_ hf.aestronglyMeasurable ?_
  · rw [volume_unitSquare]
    exact ENNReal.one_ne_top
  · exact (ae_restrict_iff' measurableSet_unitSquare).mpr
      (Filter.Eventually.of_forall fun p hp => by rw [Real.norm_eq_abs]; exact hC p hp)

theorem ae_integrable_row {f : ℝ × ℝ → ℝ} (hf : IntegrableOn f unitSquare) :
    ∀ᵐ x ∂μI, Integrable (fun y => f (x, y)) μI := by
  rw [IntegrableOn, volume_restrict_unitSquare] at hf
  exact hf.prod_right_ae

theorem ae_integrable_col {f : ℝ × ℝ → ℝ} (hf : IntegrableOn f unitSquare) :
    ∀ᵐ y ∂μI, Integrable (fun x => f (x, y)) μI := by
  rw [IntegrableOn, volume_restrict_unitSquare] at hf
  exact hf.prod_left_ae

theorem integral_five {A B C : ℝ → ℝ} (hA : Integrable A μI) (hB : Integrable B μI)
    (hC : Integrable C μI) (c d : ℝ) :
    ∫ y, (A y - B y + c + C y - d) ∂μI
      = ∫ y, A y ∂μI - ∫ y, B y ∂μI + c + ∫ y, C y ∂μI - d := by
  have h1 : Integrable (fun y => A y - B y) μI := hA.sub hB
  have h2 : Integrable (fun y => A y - B y + c) μI := h1.add (integrable_const _)
  have h3 : Integrable (fun y => A y - B y + c + C y) μI := h2.add hC
  rw [integral_sub h3 (integrable_const _), integral_add h2 hC,
    integral_add h1 (integrable_const _), integral_sub hA hB, integral_const, integral_const,
    measureReal_univ]
  simp

/-- The hypotheses needed for the `T`-lemmas of `Geometry.lean`. -/
structure Nice (f : ℝ × ℝ → ℝ) : Prop where
  meas : Measurable f
  supp : ∀ p, p ∉ unitSquare → f p = 0
  int : IntegrableOn f unitSquare

theorem Nice.add {f h : ℝ × ℝ → ℝ} (hf : Nice f) (hh : Nice h) : Nice (fun p => f p + h p) where
  meas := hf.meas.add hh.meas
  supp p hp := by rw [hf.supp p hp, hh.supp p hp, add_zero]
  int := hf.int.add hh.int

theorem Nice.const_mul {f : ℝ × ℝ → ℝ} (c : ℝ) (hf : Nice f) : Nice (fun p => c * f p) where
  meas := hf.meas.const_mul c
  supp p hp := by rw [hf.supp p hp, mul_zero]
  int := hf.int.const_mul c

theorem Nice.T_add {f h : ℝ × ℝ → ℝ} (hf : Nice f) (hh : Nice h) :
    ∀ᵐ s : ℝ, T (fun p => f p + h p) s = T f s + T h s :=
  T_add_ae hf.meas hf.supp hf.int hh.meas hh.supp hh.int

theorem nice_of_feasible {f : ℝ × ℝ → ℝ} (hf : Feasible f) : Nice f :=
  ⟨hf.measurable, hf.support, hf.integrableOn⟩

/-! ### `xlogx` -/

theorem measurable_xlogx : Measurable xlogx := by
  show Measurable (fun w : ℝ => w * Real.log w)
  exact measurable_id.mul Real.measurable_log

theorem abs_log_le {a b w : ℝ} (ha : 0 < a) (hw : w ∈ Icc a b) :
    |Real.log w| ≤ |Real.log a| + |Real.log b| := by
  have hw0 : 0 < w := lt_of_lt_of_le ha hw.1
  have h1 : Real.log a ≤ Real.log w := Real.log_le_log ha hw.1
  have h2 : Real.log w ≤ Real.log b := Real.log_le_log hw0 hw.2
  rw [abs_le]
  constructor
  · linarith [neg_abs_le (Real.log a), abs_nonneg (Real.log b)]
  · linarith [le_abs_self (Real.log b), abs_nonneg (Real.log a)]

theorem xlogx_lipschitz {a b : ℝ} (ha : 0 < a) {x y : ℝ} (hx : x ∈ Icc a b)
    (hy : y ∈ Icc a b) :
    |xlogx y - xlogx x| ≤ (1 + |Real.log a| + |Real.log b|) * |y - x| := by
  have h := (convex_Icc a b).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun w : ℝ => w * Real.log w) (f' := fun w => Real.log w + 1)
    (C := 1 + |Real.log a| + |Real.log b|)
    (fun w (hw : w ∈ Icc a b) =>
      (Real.hasDerivAt_mul_log (ne_of_gt (lt_of_lt_of_le ha hw.1))).hasDerivWithinAt)
    (fun w (hw : w ∈ Icc a b) => by
      rw [Real.norm_eq_abs]
      have := abs_log_le ha hw
      calc |Real.log w + 1| ≤ |Real.log w| + |(1 : ℝ)| := abs_add_le _ _
        _ ≤ 1 + |Real.log a| + |Real.log b| := by rw [abs_one]; linarith)
    hx hy
  simpa [Real.norm_eq_abs, xlogx] using h

theorem abs_xlogx_le {a b w : ℝ} (ha : 0 < a) (hw : w ∈ Icc a b) :
    |xlogx w| ≤ b * (|Real.log a| + |Real.log b|) := by
  have hw0 : 0 < w := lt_of_lt_of_le ha hw.1
  unfold xlogx
  rw [abs_mul, abs_of_pos hw0]
  exact mul_le_mul hw.2 (abs_log_le ha hw) (abs_nonneg _) (by linarith [hw.1, hw.2])

theorem abs_xlogx_le_one {w : ℝ} (h0 : 0 ≤ w) (h1 : w ≤ 1) : |xlogx w| ≤ 1 := by
  rw [abs_le]
  refine ⟨neg_one_le_xlogx h0, ?_⟩
  have : xlogx w ≤ 0 := mul_nonpos_of_nonneg_of_nonpos h0 (Real.log_nonpos h0 h1)
  linarith

/-! ### The truncation and its remainder -/

/-- The truncated density `min (g, M)`. -/
noncomputable def trunc (g : ℝ × ℝ → ℝ) (M : ℝ) (p : ℝ × ℝ) : ℝ := min (g p) M

/-- The removed part `g - min (g, M)`. -/
noncomputable def rem (g : ℝ × ℝ → ℝ) (M : ℝ) (p : ℝ × ℝ) : ℝ := g p - min (g p) M

/-- The total removed mass `d`. -/
noncomputable def mass (g : ℝ × ℝ → ℝ) (M : ℝ) : ℝ := ∫ p in unitSquare, rem g M p

/-- The row integral of the removed part, clipped to `[0, 1]`. -/
noncomputable def rowR (g : ℝ × ℝ → ℝ) (M : ℝ) (x : ℝ) : ℝ :=
  max 0 (min 1 (∫ y in (0 : ℝ)..1, rem g M (x, y)))

/-- The column integral of the removed part, clipped to `[0, 1]`. -/
noncomputable def colC (g : ℝ × ℝ → ℝ) (M : ℝ) (y : ℝ) : ℝ :=
  max 0 (min 1 (∫ x in (0 : ℝ)..1, rem g M (x, y)))

/-- `(x, y) ↦ R(x)` on the unit square, zero outside. -/
noncomputable def rowF (g : ℝ × ℝ → ℝ) (M : ℝ) (p : ℝ × ℝ) : ℝ :=
  unitSquare.indicator (fun q => rowR g M q.1) p

/-- `(x, y) ↦ C(y)` on the unit square, zero outside. -/
noncomputable def colF (g : ℝ × ℝ → ℝ) (M : ℝ) (p : ℝ × ℝ) : ℝ :=
  unitSquare.indicator (fun q => colC g M q.2) p

/-- The corrected truncation `u = min(g, M) + R(x) + C(y) - d` (zero outside the square). -/
noncomputable def uu (g : ℝ × ℝ → ℝ) (M : ℝ) (p : ℝ × ℝ) : ℝ :=
  trunc g M p + rowF g M p + colF g M p + (-mass g M) * uniformDensity p

variable {g : ℝ × ℝ → ℝ} {M : ℝ}

theorem rem_nonneg (g : ℝ × ℝ → ℝ) (M : ℝ) (p : ℝ × ℝ) : 0 ≤ rem g M p :=
  sub_nonneg.mpr (min_le_left _ _)

theorem rem_le (hg : ∀ p, 0 ≤ g p) (hM : 0 ≤ M) (p : ℝ × ℝ) : rem g M p ≤ g p := by
  have := le_min (hg p) hM
  unfold rem
  linarith

theorem trunc_add_rem (g : ℝ × ℝ → ℝ) (M : ℝ) (p : ℝ × ℝ) :
    trunc g M p + rem g M p = g p := by
  unfold trunc rem
  ring

theorem trunc_nonneg (hg : ∀ p, 0 ≤ g p) (hM : 0 ≤ M) (p : ℝ × ℝ) : 0 ≤ trunc g M p :=
  le_min (hg p) hM

theorem trunc_le_M (g : ℝ × ℝ → ℝ) (M : ℝ) (p : ℝ × ℝ) : trunc g M p ≤ M := min_le_right _ _

theorem trunc_le (g : ℝ × ℝ → ℝ) (M : ℝ) (p : ℝ × ℝ) : trunc g M p ≤ g p := min_le_left _ _

theorem nice_trunc (hg : Feasible g) (hM : 0 ≤ M) : Nice (trunc g M) where
  meas := hg.measurable.min measurable_const
  supp p hp := by
    unfold trunc
    rw [hg.support p hp]
    exact min_eq_left hM
  int := by
    refine Integrable.mono' hg.integrableOn
      (hg.measurable.min measurable_const).aestronglyMeasurable ?_
    refine Filter.Eventually.of_forall fun p => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (trunc_nonneg hg.nonneg hM p)]
    exact trunc_le g M p

theorem nice_rem (hg : Feasible g) (hM : 0 ≤ M) : Nice (rem g M) where
  meas := hg.measurable.sub (hg.measurable.min measurable_const)
  supp p hp := by
    unfold rem
    rw [hg.support p hp, min_eq_left hM, sub_zero]
  int := by
    refine Integrable.mono' hg.integrableOn
      (hg.measurable.sub (hg.measurable.min measurable_const)).aestronglyMeasurable ?_
    refine Filter.Eventually.of_forall fun p => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (rem_nonneg g M p)]
    exact rem_le hg.nonneg hM p

theorem mass_nonneg (g : ℝ × ℝ → ℝ) (M : ℝ) : 0 ≤ mass g M :=
  setIntegral_nonneg measurableSet_unitSquare (fun p _ => rem_nonneg g M p)

theorem rowR_nonneg (g : ℝ × ℝ → ℝ) (M : ℝ) (x : ℝ) : 0 ≤ rowR g M x := le_max_left _ _

theorem rowR_le_one (g : ℝ × ℝ → ℝ) (M : ℝ) (x : ℝ) : rowR g M x ≤ 1 :=
  max_le zero_le_one (min_le_left _ _)

theorem colC_nonneg (g : ℝ × ℝ → ℝ) (M : ℝ) (y : ℝ) : 0 ≤ colC g M y := le_max_left _ _

theorem colC_le_one (g : ℝ × ℝ → ℝ) (M : ℝ) (y : ℝ) : colC g M y ≤ 1 :=
  max_le zero_le_one (min_le_left _ _)

theorem measurable_rowR (hg : Measurable g) : Measurable (rowR g M) := by
  have hr : Measurable (rem g M) := hg.sub (hg.min measurable_const)
  have h : Measurable fun x : ℝ => ∫ y in (0 : ℝ)..1, rem g M (x, y) := by
    have e : (fun x : ℝ => ∫ y in (0 : ℝ)..1, rem g M (x, y))
        = fun x => ∫ y, rem g M (x, y) ∂μI := funext fun x => intervalIntegral_eq _
    rw [e]
    exact hr.stronglyMeasurable.integral_prod_right'.measurable
  exact measurable_const.max (measurable_const.min h)

theorem measurable_colC (hg : Measurable g) : Measurable (colC g M) := by
  have hr : Measurable (rem g M) := hg.sub (hg.min measurable_const)
  have h : Measurable fun y : ℝ => ∫ x in (0 : ℝ)..1, rem g M (x, y) := by
    have e : (fun y : ℝ => ∫ x in (0 : ℝ)..1, rem g M (x, y))
        = fun y => ∫ x, rem g M (x, y) ∂μI := funext fun y => intervalIntegral_eq _
    rw [e]
    exact hr.stronglyMeasurable.integral_prod_left'.measurable
  exact measurable_const.max (measurable_const.min h)

theorem integrable_rowR (hg : Measurable g) : Integrable (rowR g M) μI :=
  integrable_of_bdd (measurable_rowR hg) (C := 1) fun x => by
    rw [abs_of_nonneg (rowR_nonneg g M x)]
    exact rowR_le_one g M x

theorem integrable_colC (hg : Measurable g) : Integrable (colC g M) μI :=
  integrable_of_bdd (measurable_colC hg) (C := 1) fun y => by
    rw [abs_of_nonneg (colC_nonneg g M y)]
    exact colC_le_one g M y

/-! ### Row and column integrals of the remainder -/

theorem ae_rowraw_le_one (hg : Feasible g) (hM : 0 ≤ M) :
    ∀ᵐ x ∂μI, ∫ y in (0 : ℝ)..1, rem g M (x, y) ≤ 1 := by
  have h1 := ae_integrable_row hg.integrableOn
  have h2 := ae_integrable_row (nice_rem hg hM).int
  have h3 : ∀ᵐ x ∂μI, ∫ y in (0 : ℝ)..1, g (x, y) = 1 :=
    (ae_restrict_iff' measurableSet_Icc).mpr hg.marginal_fst
  filter_upwards [h1, h2, h3] with x hx1 hx2 hx3
  refine le_of_le_of_eq ?_ hx3
  exact intervalIntegral.integral_mono_on zero_le_one ((intervalIntegrable01_iff _).mpr hx2)
    ((intervalIntegrable01_iff _).mpr hx1) (fun y _ => rem_le hg.nonneg hM _)

theorem ae_colraw_le_one (hg : Feasible g) (hM : 0 ≤ M) :
    ∀ᵐ y ∂μI, ∫ x in (0 : ℝ)..1, rem g M (x, y) ≤ 1 := by
  have h1 := ae_integrable_col hg.integrableOn
  have h2 := ae_integrable_col (nice_rem hg hM).int
  have h3 : ∀ᵐ y ∂μI, ∫ x in (0 : ℝ)..1, g (x, y) = 1 :=
    (ae_restrict_iff' measurableSet_Icc).mpr hg.marginal_snd
  filter_upwards [h1, h2, h3] with y hy1 hy2 hy3
  refine le_of_le_of_eq ?_ hy3
  exact intervalIntegral.integral_mono_on zero_le_one ((intervalIntegrable01_iff _).mpr hy2)
    ((intervalIntegrable01_iff _).mpr hy1) (fun x _ => rem_le hg.nonneg hM _)

theorem ae_rowR_eq (hg : Feasible g) (hM : 0 ≤ M) :
    ∀ᵐ x ∂μI, rowR g M x = ∫ y in (0 : ℝ)..1, rem g M (x, y) := by
  filter_upwards [ae_rowraw_le_one hg hM] with x hx
  have h0 : 0 ≤ ∫ y in (0 : ℝ)..1, rem g M (x, y) :=
    intervalIntegral.integral_nonneg zero_le_one (fun y _ => rem_nonneg _ _ _)
  unfold rowR
  rw [min_eq_right hx, max_eq_right h0]

theorem ae_colC_eq (hg : Feasible g) (hM : 0 ≤ M) :
    ∀ᵐ y ∂μI, colC g M y = ∫ x in (0 : ℝ)..1, rem g M (x, y) := by
  filter_upwards [ae_colraw_le_one hg hM] with y hy
  have h0 : 0 ≤ ∫ x in (0 : ℝ)..1, rem g M (x, y) :=
    intervalIntegral.integral_nonneg zero_le_one (fun x _ => rem_nonneg _ _ _)
  unfold colC
  rw [min_eq_right hy, max_eq_right h0]

theorem integral_rowR (hg : Feasible g) (hM : 0 ≤ M) : ∫ x, rowR g M x ∂μI = mass g M := by
  have hint : Integrable (rem g M) ((μI).prod (μI)) := by
    rw [← volume_restrict_unitSquare]
    exact (nice_rem hg hM).int
  unfold mass
  rw [volume_restrict_unitSquare, integral_prod _ hint]
  refine integral_congr_ae ?_
  filter_upwards [ae_rowR_eq hg hM] with x hx
  rw [hx, intervalIntegral_eq]

theorem integral_colC (hg : Feasible g) (hM : 0 ≤ M) : ∫ y, colC g M y ∂μI = mass g M := by
  have hint : Integrable (rem g M) ((μI).prod (μI)) := by
    rw [← volume_restrict_unitSquare]
    exact (nice_rem hg hM).int
  unfold mass
  rw [volume_restrict_unitSquare, integral_prod_symm _ hint]
  refine integral_congr_ae ?_
  filter_upwards [ae_colC_eq hg hM] with y hy
  rw [hy, intervalIntegral_eq]

/-! ### The correction terms as functions on the plane -/

theorem rowF_of_mem {p : ℝ × ℝ} (hp : p ∈ unitSquare) : rowF g M p = rowR g M p.1 := by
  unfold rowF
  rw [Set.indicator_of_mem hp]

theorem rowF_of_notMem {p : ℝ × ℝ} (hp : p ∉ unitSquare) : rowF g M p = 0 := by
  unfold rowF
  rw [Set.indicator_of_notMem hp]

theorem colF_of_mem {p : ℝ × ℝ} (hp : p ∈ unitSquare) : colF g M p = colC g M p.2 := by
  unfold colF
  rw [Set.indicator_of_mem hp]

theorem colF_of_notMem {p : ℝ × ℝ} (hp : p ∉ unitSquare) : colF g M p = 0 := by
  unfold colF
  rw [Set.indicator_of_notMem hp]

theorem rowF_nonneg (g : ℝ × ℝ → ℝ) (M : ℝ) (p : ℝ × ℝ) : 0 ≤ rowF g M p := by
  by_cases hp : p ∈ unitSquare
  · rw [rowF_of_mem hp]
    exact rowR_nonneg g M _
  · rw [rowF_of_notMem hp]

theorem colF_nonneg (g : ℝ × ℝ → ℝ) (M : ℝ) (p : ℝ × ℝ) : 0 ≤ colF g M p := by
  by_cases hp : p ∈ unitSquare
  · rw [colF_of_mem hp]
    exact colC_nonneg g M _
  · rw [colF_of_notMem hp]

theorem rowF_le (g : ℝ × ℝ → ℝ) (M : ℝ) (p : ℝ × ℝ) : rowF g M p ≤ rowR g M p.1 := by
  by_cases hp : p ∈ unitSquare
  · rw [rowF_of_mem hp]
  · rw [rowF_of_notMem hp]
    exact rowR_nonneg g M _

theorem abs_rowF_le_one (g : ℝ × ℝ → ℝ) (M : ℝ) (p : ℝ × ℝ) : |rowF g M p| ≤ 1 := by
  rw [abs_of_nonneg (rowF_nonneg g M p)]
  exact (rowF_le g M p).trans (rowR_le_one g M _)

theorem abs_colF_le_one (g : ℝ × ℝ → ℝ) (M : ℝ) (p : ℝ × ℝ) : |colF g M p| ≤ 1 := by
  rw [abs_of_nonneg (colF_nonneg g M p)]
  by_cases hp : p ∈ unitSquare
  · rw [colF_of_mem hp]
    exact colC_le_one g M _
  · rw [colF_of_notMem hp]
    exact zero_le_one

theorem measurable_rowF (hg : Measurable g) : Measurable (rowF g M) :=
  ((measurable_rowR hg).comp measurable_fst).indicator measurableSet_unitSquare

theorem measurable_colF (hg : Measurable g) : Measurable (colF g M) :=
  ((measurable_colC hg).comp measurable_snd).indicator measurableSet_unitSquare

theorem nice_rowF (hg : Measurable g) : Nice (rowF g M) where
  meas := measurable_rowF hg
  supp _ hp := rowF_of_notMem hp
  int := integrableOn_sq_of_bdd (measurable_rowF hg) (C := 1) fun p _ => abs_rowF_le_one g M p

theorem nice_colF (hg : Measurable g) : Nice (colF g M) where
  meas := measurable_colF hg
  supp _ hp := colF_of_notMem hp
  int := integrableOn_sq_of_bdd (measurable_colF hg) (C := 1) fun p _ => abs_colF_le_one g M p

theorem uu_of_mem {x y : ℝ} (hp : (x, y) ∈ unitSquare) :
    uu g M (x, y) = trunc g M (x, y) + rowR g M x + colC g M y - mass g M := by
  unfold uu
  rw [rowF_of_mem hp, colF_of_mem hp, uniformDensity_of_mem hp]
  ring

theorem uu_of_notMem (hg : Feasible g) (hM : 0 ≤ M) {p : ℝ × ℝ} (hp : p ∉ unitSquare) :
    uu g M p = 0 := by
  unfold uu
  rw [(nice_trunc hg hM).supp p hp, rowF_of_notMem hp, colF_of_notMem hp,
    feasible_uniformDensity.support p hp]
  ring

theorem nice_uu (hg : Feasible g) (hM : 0 ≤ M) : Nice (uu g M) :=
  (((nice_trunc hg hM).add (nice_rowF hg.measurable)).add (nice_colF hg.measurable)).add
    ((nice_of_feasible feasible_uniformDensity).const_mul _)

/-! ### The marginals of `u` -/

theorem marginal_fst_uu (hg : Feasible g) (hM : 0 ≤ M) :
    ∀ᵐ x : ℝ, x ∈ Icc (0 : ℝ) 1 → ∫ y in (0 : ℝ)..1, uu g M (x, y) = 1 := by
  rw [← ae_restrict_iff' measurableSet_Icc]
  have h1 := ae_integrable_row hg.integrableOn
  have h2 := ae_integrable_row (nice_rem hg hM).int
  have h3 : ∀ᵐ x ∂μI, ∫ y in (0 : ℝ)..1, g (x, y) = 1 :=
    (ae_restrict_iff' measurableSet_Icc).mpr hg.marginal_fst
  filter_upwards [h1, h2, h3, ae_rowR_eq hg hM, ae_restrict_mem measurableSet_Icc]
    with x hx1 hx2 hx3 hx4 hx
  have e : ∫ y in (0 : ℝ)..1, uu g M (x, y) = ∫ y in (0 : ℝ)..1,
      (g (x, y) - rem g M (x, y) + rowR g M x + colC g M y - mass g M) := by
    refine intervalIntegral.integral_congr fun y hy => ?_
    rw [uIcc_of_le zero_le_one] at hy
    have hp : (x, y) ∈ unitSquare := ⟨hx, hy⟩
    show uu g M (x, y) = g (x, y) - rem g M (x, y) + rowR g M x + colC g M y - mass g M
    rw [uu_of_mem hp]
    linarith [trunc_add_rem g M (x, y)]
  have hx3' : ∫ y, g (x, y) ∂μI = 1 := by
    rw [← intervalIntegral_eq]
    exact hx3
  have hx4' : ∫ y, rem g M (x, y) ∂μI = rowR g M x := by
    rw [← intervalIntegral_eq]
    exact hx4.symm
  rw [e, intervalIntegral_eq, integral_five hx1 hx2 (integrable_colC hg.measurable), hx3', hx4',
    integral_colC hg hM]
  ring

theorem marginal_snd_uu (hg : Feasible g) (hM : 0 ≤ M) :
    ∀ᵐ y : ℝ, y ∈ Icc (0 : ℝ) 1 → ∫ x in (0 : ℝ)..1, uu g M (x, y) = 1 := by
  rw [← ae_restrict_iff' measurableSet_Icc]
  have h1 := ae_integrable_col hg.integrableOn
  have h2 := ae_integrable_col (nice_rem hg hM).int
  have h3 : ∀ᵐ y ∂μI, ∫ x in (0 : ℝ)..1, g (x, y) = 1 :=
    (ae_restrict_iff' measurableSet_Icc).mpr hg.marginal_snd
  filter_upwards [h1, h2, h3, ae_colC_eq hg hM, ae_restrict_mem measurableSet_Icc]
    with y hy1 hy2 hy3 hy4 hy
  have e : ∫ x in (0 : ℝ)..1, uu g M (x, y) = ∫ x in (0 : ℝ)..1,
      (g (x, y) - rem g M (x, y) + colC g M y + rowR g M x - mass g M) := by
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [uIcc_of_le zero_le_one] at hx
    have hp : (x, y) ∈ unitSquare := ⟨hx, hy⟩
    show uu g M (x, y) = g (x, y) - rem g M (x, y) + colC g M y + rowR g M x - mass g M
    rw [uu_of_mem hp]
    linarith [trunc_add_rem g M (x, y)]
  have hy3' : ∫ x, g (x, y) ∂μI = 1 := by
    rw [← intervalIntegral_eq]
    exact hy3
  have hy4' : ∫ x, rem g M (x, y) ∂μI = colC g M y := by
    rw [← intervalIntegral_eq]
    exact hy4.symm
  rw [e, intervalIntegral_eq, integral_five hy1 hy2 (integrable_rowR hg.measurable), hy3', hy4',
    integral_rowR hg hM]
  ring

/-! ### The capacity constraint for `u` -/

theorem ae_T_trunc_le (hg : Feasible g) (hM : 0 ≤ M) :
    ∀ᵐ s : ℝ, T (trunc g M) s ≤ T g s := by
  have h := (nice_trunc hg hM).T_add (nice_rem hg hM)
  have e : (fun p => trunc g M p + rem g M p) = g := funext (trunc_add_rem g M)
  rw [e] at h
  filter_upwards [h] with s hs
  have := T_nonneg (rem_nonneg g M) s
  linarith

theorem T_rowF_le (hg : Feasible g) (hM : 0 ≤ M) (s : ℝ) : T (rowF g M) s ≤ mass g M / 2 := by
  have h1 : ∫ x in (0 : ℝ)..1, rowF g M (x, (s + x) / 2) ≤ ∫ x in (0 : ℝ)..1, rowR g M x := by
    refine intervalIntegral.integral_mono_on zero_le_one ?_ ?_ ?_
    · exact intervalIntegrable_of_bdd
        ((measurable_rowF hg.measurable).comp
          (measurable_id.prodMk ((measurable_const.add measurable_id).div_const 2)))
        (C := 1) (fun x => abs_rowF_le_one g M _) 0 1
    · exact (intervalIntegrable01_iff _).mpr (integrable_rowR hg.measurable)
    · intro x _
      exact rowF_le g M _
  rw [intervalIntegral_eq (rowR g M), integral_rowR hg hM] at h1
  unfold T
  linarith

theorem T_colF_le (hg : Feasible g) (hM : 0 ≤ M) (s : ℝ) : T (colF g M) s ≤ mass g M := by
  have hmeas : Measurable ((Icc (0 : ℝ) 1).indicator (colC g M)) :=
    (measurable_colC hg.measurable).indicator measurableSet_Icc
  have hnn : ∀ y, 0 ≤ (Icc (0 : ℝ) 1).indicator (colC g M) y :=
    fun y => Set.indicator_nonneg (fun z _ => colC_nonneg g M z) y
  have hle1 : ∀ y, |(Icc (0 : ℝ) 1).indicator (colC g M) y| ≤ 1 := by
    intro y
    rw [abs_of_nonneg (hnn y)]
    by_cases hy : y ∈ Icc (0 : ℝ) 1
    · rw [Set.indicator_of_mem hy]
      exact colC_le_one g M y
    · rw [Set.indicator_of_notMem hy]
      exact zero_le_one
  have hint : Integrable ((Icc (0 : ℝ) 1).indicator (colC g M)) := by
    rw [integrable_indicator_iff measurableSet_Icc]
    exact integrable_colC hg.measurable
  have hI : ∫ y, (Icc (0 : ℝ) 1).indicator (colC g M) y = mass g M := by
    rw [integral_indicator measurableSet_Icc]
    exact integral_colC hg hM
  have h1 : ∫ x in (0 : ℝ)..1, colF g M (x, (s + x) / 2)
      ≤ ∫ x in (0 : ℝ)..1, (Icc (0 : ℝ) 1).indicator (colC g M) (s / 2 + x / 2) := by
    refine intervalIntegral.integral_mono_on zero_le_one ?_ ?_ ?_
    · exact intervalIntegrable_of_bdd
        ((measurable_colF hg.measurable).comp
          (measurable_id.prodMk ((measurable_const.add measurable_id).div_const 2)))
        (C := 1) (fun x => abs_colF_le_one g M _) 0 1
    · exact intervalIntegrable_of_bdd
        (hmeas.comp (measurable_const.add (measurable_id.div_const 2)))
        (C := 1) (fun x => hle1 _) 0 1
    · intro x _
      show colF g M (x, (s + x) / 2) ≤ (Icc (0 : ℝ) 1).indicator (colC g M) (s / 2 + x / 2)
      have e : s / 2 + x / 2 = (s + x) / 2 := by ring
      rw [e]
      by_cases hp : (x, (s + x) / 2) ∈ unitSquare
      · have hp2 : (s + x) / 2 ∈ Icc (0 : ℝ) 1 := hp.2
        have h5 : colF g M (x, (s + x) / 2) = colC g M ((s + x) / 2) := colF_of_mem hp
        have h6 : (Icc (0 : ℝ) 1).indicator (colC g M) ((s + x) / 2) = colC g M ((s + x) / 2) :=
          Set.indicator_of_mem hp2 _
        rw [h5, h6]
      · rw [colF_of_notMem hp]
        exact hnn _
  have h2 : ∫ x in (0 : ℝ)..1, (Icc (0 : ℝ) 1).indicator (colC g M) (s / 2 + x / 2)
      = 2 * ∫ y in (s / 2 + 0 / 2)..(s / 2 + 1 / 2), (Icc (0 : ℝ) 1).indicator (colC g M) y := by
    rw [intervalIntegral.integral_comp_add_div _ two_ne_zero (s / 2), smul_eq_mul]
  have h3 : ∫ y in (s / 2 + 0 / 2)..(s / 2 + 1 / 2), (Icc (0 : ℝ) 1).indicator (colC g M) y
      ≤ mass g M := by
    rw [intervalIntegral.integral_of_le (by linarith), ← hI]
    exact setIntegral_le_integral hint (Filter.Eventually.of_forall hnn)
  unfold T
  linarith

theorem ae_T_uu_le (hg : Feasible g) (hM : 0 ≤ M) :
    ∀ᵐ s : ℝ, T (uu g M) s ≤ T g s + 3 / 2 * mass g M := by
  have n1 := nice_trunc hg hM
  have n2 : Nice (rowF g M) := nice_rowF hg.measurable
  have n3 : Nice (colF g M) := nice_colF hg.measurable
  have n4 : Nice (fun p => (-mass g M) * uniformDensity p) :=
    (nice_of_feasible feasible_uniformDensity).const_mul _
  have a1 : ∀ᵐ s : ℝ, T (fun p => trunc g M p + rowF g M p) s
      = T (trunc g M) s + T (rowF g M) s := n1.T_add n2
  have a2 : ∀ᵐ s : ℝ, T (fun p => trunc g M p + rowF g M p + colF g M p) s
      = T (fun p => trunc g M p + rowF g M p) s + T (colF g M) s := (n1.add n2).T_add n3
  have a3 : ∀ᵐ s : ℝ, T (uu g M) s
      = T (fun p => trunc g M p + rowF g M p + colF g M p) s
        + T (fun p => (-mass g M) * uniformDensity p) s := ((n1.add n2).add n3).T_add n4
  filter_upwards [a1, a2, a3, ae_T_trunc_le hg hM] with s h1 h2 h3 h4
  have h5 := T_rowF_le hg hM s
  have h6 := T_colF_le hg hM s
  have h7 : T (fun p => (-mass g M) * uniformDensity p) s ≤ 0 := by
    rw [T_const_mul]
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (mass_nonneg g M))
      (T_nonneg uniformDensity_nonneg s)
  linarith

/-! ### The tail of the entropy integral -/

/-- `∫_{g > M} g log g` over the unit square. -/
noncomputable def tail (g : ℝ × ℝ → ℝ) (M : ℝ) : ℝ :=
  ∫ p in unitSquare, ({q : ℝ × ℝ | M < g q}).indicator (fun q => xlogx (g q)) p

theorem mass_mul_log_le (hg : Feasible g) (hent : FiniteEntropy g) (hM : 1 ≤ M) :
    mass g M * Real.log M ≤ tail g M := by
  have hM0 : 0 ≤ M := by linarith
  have hset : MeasurableSet {q : ℝ × ℝ | M < g q} :=
    measurableSet_lt measurable_const hg.measurable
  have hent' : IntegrableOn (fun p => xlogx (g p)) unitSquare := hent
  unfold mass tail
  rw [← integral_mul_const]
  refine setIntegral_mono_on ((nice_rem hg hM0).int.mul_const _) (hent'.indicator hset)
    measurableSet_unitSquare ?_
  intro p _
  show rem g M p * Real.log M ≤ ({q : ℝ × ℝ | M < g q}).indicator (fun q => xlogx (g q)) p
  by_cases h : M < g p
  · have hmem : p ∈ {q : ℝ × ℝ | M < g q} := h
    rw [Set.indicator_of_mem hmem]
    unfold rem xlogx
    rw [min_eq_right h.le]
    have hlog : Real.log M ≤ Real.log (g p) := Real.log_le_log (by linarith) h.le
    have hlog0 : 0 ≤ Real.log M := Real.log_nonneg hM
    exact mul_le_mul (by linarith) hlog hlog0 (by linarith)
  · have hmem : p ∉ {q : ℝ × ℝ | M < g q} := h
    rw [Set.indicator_of_notMem hmem]
    unfold rem
    rw [min_eq_left (not_lt.mp h)]
    simp

theorem tendsto_tail (hg : Feasible g) (hent : FiniteEntropy g) :
    Tendsto (fun n : ℕ => tail g n) atTop (𝓝 0) := by
  have hent' : IntegrableOn (fun p => xlogx (g p)) unitSquare := hent
  have h := tendsto_integral_of_dominated_convergence
    (μ := (volume : Measure (ℝ × ℝ)).restrict unitSquare)
    (F := fun (n : ℕ) p => ({q : ℝ × ℝ | (n : ℝ) < g q}).indicator (fun q => xlogx (g q)) p)
    (f := fun _ => (0 : ℝ)) (fun p => |xlogx (g p)|) ?_ ?_ ?_ ?_
  · simp only [integral_zero] at h
    exact h
  · intro n
    exact ((measurable_xlogx.comp hg.measurable).indicator
      (measurableSet_lt measurable_const hg.measurable)).aestronglyMeasurable
  · exact hent'.abs
  · intro n
    refine Filter.Eventually.of_forall fun p => ?_
    rw [Real.norm_eq_abs]
    by_cases h : (n : ℝ) < g p
    · have hmem : p ∈ {q : ℝ × ℝ | (n : ℝ) < g q} := h
      rw [Set.indicator_of_mem hmem]
    · have hmem : p ∉ {q : ℝ × ℝ | (n : ℝ) < g q} := h
      rw [Set.indicator_of_notMem hmem]
      simp
  · refine Filter.Eventually.of_forall fun p => ?_
    refine tendsto_const_nhds.congr' ?_
    obtain ⟨N, hN⟩ := exists_nat_ge (g p)
    filter_upwards [eventually_ge_atTop N] with n hn
    have hNn : (N : ℝ) ≤ n := by exact_mod_cast hn
    have hmem : p ∉ {q : ℝ × ℝ | (n : ℝ) < g q} := fun hlt => by
      have hlt' : (n : ℝ) < g p := hlt
      linarith
    rw [Set.indicator_of_notMem hmem]

/-! ### Pointwise bounds for `u` on the square -/

theorem uu_ge {δ : ℝ} (hlow : ∀ p ∈ unitSquare, δ ≤ g p) (hδM : δ ≤ M)
    (hd : mass g M ≤ δ / 2) {p : ℝ × ℝ} (hp : p ∈ unitSquare) : δ / 2 ≤ uu g M p := by
  obtain ⟨x, y⟩ := p
  rw [uu_of_mem hp]
  have h1 : δ ≤ trunc g M (x, y) := le_min (hlow _ hp) hδM
  linarith [rowR_nonneg g M x, colC_nonneg g M y]

theorem uu_le {p : ℝ × ℝ} (hp : p ∈ unitSquare) : uu g M p ≤ M + 2 := by
  obtain ⟨x, y⟩ := p
  rw [uu_of_mem hp]
  linarith [trunc_le_M g M (x, y), rowR_le_one g M x, colC_le_one g M y, mass_nonneg g M]

theorem xlogx_trunc_le (g : ℝ × ℝ → ℝ) (hM : 1 ≤ M) (p : ℝ × ℝ) :
    xlogx (trunc g M p) ≤ xlogx (g p) := by
  unfold trunc
  by_cases h : g p ≤ M
  · rw [min_eq_left h]
  · have h' : M ≤ g p := (not_le.mp h).le
    rw [min_eq_right h']
    unfold xlogx
    exact mul_le_mul h' (Real.log_le_log (by linarith) h') (Real.log_nonneg hM) (by linarith)

/-! ### `L¹` size of the correction -/

theorem integrableOn_corr (hg : Measurable g) :
    IntegrableOn (fun p : ℝ × ℝ => rowR g M p.1 + colC g M p.2 + mass g M) unitSquare := by
  refine integrableOn_sq_of_bdd (C := 1 + 1 + mass g M)
    ((((measurable_rowR hg).comp measurable_fst).add
      ((measurable_colC hg).comp measurable_snd)).add measurable_const) ?_
  intro p _
  rw [abs_of_nonneg (by linarith [rowR_nonneg g M p.1, colC_nonneg g M p.2, mass_nonneg g M])]
  linarith [rowR_le_one g M p.1, colC_le_one g M p.2]

theorem integral_corr (hg : Feasible g) (hM : 0 ≤ M) :
    ∫ p in unitSquare, (rowR g M p.1 + colC g M p.2 + mass g M) = 3 * mass g M := by
  have h1 : IntegrableOn (fun p : ℝ × ℝ => rowR g M p.1) unitSquare :=
    integrableOn_sq_of_bdd ((measurable_rowR hg.measurable).comp measurable_fst) (C := 1)
      (fun p _ => by rw [abs_of_nonneg (rowR_nonneg g M _)]; exact rowR_le_one g M _)
  have h2 : IntegrableOn (fun p : ℝ × ℝ => colC g M p.2) unitSquare :=
    integrableOn_sq_of_bdd ((measurable_colC hg.measurable).comp measurable_snd) (C := 1)
      (fun p _ => by rw [abs_of_nonneg (colC_nonneg g M _)]; exact colC_le_one g M _)
  have h12 : IntegrableOn (fun p : ℝ × ℝ => rowR g M p.1 + colC g M p.2) unitSquare :=
    h1.add h2
  have h3 : IntegrableOn (fun _ : ℝ × ℝ => mass g M) unitSquare :=
    integrableOn_const (by simp [volume_unitSquare])
  have e1 : ∫ p in unitSquare, rowR g M p.1 = mass g M := by
    rw [volume_restrict_unitSquare, integral_fun_fst (rowR g M), measureReal_univ, one_smul,
      integral_rowR hg hM]
  have e2 : ∫ p in unitSquare, colC g M p.2 = mass g M := by
    rw [volume_restrict_unitSquare, integral_fun_snd (colC g M), measureReal_univ, one_smul,
      integral_colC hg hM]
  have e3 : ∫ _p in unitSquare, mass g M = mass g M := by
    rw [setIntegral_const, volume_real_unitSquare, one_smul]
  rw [integral_add h12 h3, integral_add h1 h2, e1, e2, e3]
  ring

theorem dist_le (hg : Feasible g) (hM : 0 ≤ M) :
    ∫ p in unitSquare, |uu g M p - g p| ≤ 4 * mass g M := by
  have hw := integrableOn_corr (M := M) hg.measurable
  have hr := (nice_rem hg hM).int
  have hwr : IntegrableOn
      (fun p : ℝ × ℝ => rowR g M p.1 + colC g M p.2 + mass g M + rem g M p) unitSquare :=
    hw.add hr
  have habs : IntegrableOn (fun p => |uu g M p - g p|) unitSquare :=
    ((nice_uu hg hM).int.sub hg.integrableOn).abs
  calc ∫ p in unitSquare, |uu g M p - g p|
      ≤ ∫ p in unitSquare, (rowR g M p.1 + colC g M p.2 + mass g M + rem g M p) := by
        refine setIntegral_mono_on habs hwr measurableSet_unitSquare ?_
        rintro ⟨x, y⟩ hp
        show |uu g M (x, y) - g (x, y)| ≤ rowR g M x + colC g M y + mass g M + rem g M (x, y)
        rw [uu_of_mem hp, abs_le]
        have := trunc_add_rem g M (x, y)
        constructor <;>
          linarith [rowR_nonneg g M x, colC_nonneg g M y, mass_nonneg g M, rem_nonneg g M (x, y)]
    _ = 4 * mass g M := by
        rw [integral_add hw hr, integral_corr hg hM]
        show 3 * mass g M + mass g M = 4 * mass g M
        ring

/-! ### The board term -/

theorem board_le {δ : ℝ} (hδ : 0 < δ) (hg : Feasible g) (hent : FiniteEntropy g)
    (hlow : ∀ p ∈ unitSquare, δ ≤ g p) (hM : 1 ≤ M) (hδM : δ ≤ M) (hd : mass g M ≤ δ / 2) :
    ∫ p in unitSquare, xlogx (uu g M p)
      ≤ (∫ p in unitSquare, xlogx (g p))
        + (1 + |Real.log (δ / 2)| + |Real.log (M + 2)|) * (3 * mass g M) := by
  have hM0 : 0 ≤ M := by linarith
  have hδ2 : 0 < δ / 2 := by linarith
  have hK0 : 0 ≤ 1 + |Real.log (δ / 2)| + |Real.log (M + 2)| := by positivity
  have hwint := integrableOn_corr (M := M) hg.measurable
  have hent' : IntegrableOn (fun p => xlogx (g p)) unitSquare := hent
  have hpt : ∀ p ∈ unitSquare, xlogx (uu g M p) ≤ xlogx (g p)
      + (1 + |Real.log (δ / 2)| + |Real.log (M + 2)|)
        * (rowR g M p.1 + colC g M p.2 + mass g M) := by
    rintro ⟨x, y⟩ hp
    have hu1 : δ / 2 ≤ uu g M (x, y) := uu_ge hlow hδM hd hp
    have hu2 : uu g M (x, y) ≤ M + 2 := uu_le hp
    have ht1 : δ ≤ trunc g M (x, y) := le_min (hlow _ hp) hδM
    have ht2 : trunc g M (x, y) ≤ M := trunc_le_M g M _
    have hlip := xlogx_lipschitz hδ2 (x := trunc g M (x, y)) (y := uu g M (x, y)) (b := M + 2)
      ⟨by linarith, by linarith⟩ ⟨hu1, hu2⟩
    have hdiff : |uu g M (x, y) - trunc g M (x, y)| ≤ rowR g M x + colC g M y + mass g M := by
      rw [uu_of_mem hp, abs_le]
      constructor <;> linarith [rowR_nonneg g M x, colC_nonneg g M y, mass_nonneg g M]
    have h3 := xlogx_trunc_le g hM (x, y)
    have h4 := mul_le_mul_of_nonneg_left hdiff hK0
    have h5 := (abs_le.mp hlip).2
    show xlogx (uu g M (x, y)) ≤ xlogx (g (x, y))
      + (1 + |Real.log (δ / 2)| + |Real.log (M + 2)|) * (rowR g M x + colC g M y + mass g M)
    linarith
  have huint : IntegrableOn (fun p => xlogx (uu g M p)) unitSquare := by
    refine integrableOn_sq_of_bdd (measurable_xlogx.comp (nice_uu hg hM0).meas)
      (C := (M + 2) * (|Real.log (δ / 2)| + |Real.log (M + 2)|)) ?_
    intro p hp
    exact abs_xlogx_le hδ2 ⟨uu_ge hlow hδM hd hp, uu_le hp⟩
  calc ∫ p in unitSquare, xlogx (uu g M p)
      ≤ ∫ p in unitSquare, (xlogx (g p) + (1 + |Real.log (δ / 2)| + |Real.log (M + 2)|)
          * (rowR g M p.1 + colC g M p.2 + mass g M)) :=
        setIntegral_mono_on huint (hent'.add (hwint.const_mul _)) measurableSet_unitSquare hpt
    _ = (∫ p in unitSquare, xlogx (g p))
        + (1 + |Real.log (δ / 2)| + |Real.log (M + 2)|) * (3 * mass g M) := by
        rw [integral_add hent' (hwint.const_mul _), integral_const_mul, integral_corr hg hM0]

/-! ### The score term -/

theorem intervalIntegrable_score {f : ℝ × ℝ → ℝ} (hf : Feasible f) :
    IntervalIntegrable (fun s => xlogx (1 - T f s)) volume (-1) 2 := by
  rw [intervalIntegrable_iff]
  refine Measure.integrableOn_of_bounded (M := 1) ?_ ?_ ?_
  · rw [Set.uIoc]
    exact measure_Ioc_lt_top.ne
  · exact (measurable_xlogx.comp
      (measurable_const.sub (measurable_T hf.measurable))).aestronglyMeasurable
  · refine ae_restrict_of_ae ?_
    filter_upwards [hf.capacity] with s hs
    rw [Real.norm_eq_abs]
    exact abs_xlogx_le_one (by linarith) (by linarith [T_nonneg hf.nonneg s])

theorem score_le {f h : ℝ × ℝ → ℝ} (hf : Feasible f) (hh : Feasible h) {a : ℝ} (ha : 0 < a)
    (hfa : ∀ᵐ s : ℝ, T f s ≤ 1 - a) (hha : ∀ᵐ s : ℝ, T h s ≤ 1 - a) :
    ∫ s in (-1 : ℝ)..2, xlogx (1 - T h s)
      ≤ (∫ s in (-1 : ℝ)..2, xlogx (1 - T f s))
        + (1 + |Real.log a|) * ∫ p in unitSquare, |h p - f p| := by
  have nf := nice_of_feasible hf
  have nh := nice_of_feasible hh
  have hTf : Integrable (T f) := integrable_T nf.meas nf.supp nf.int
  have hTh : Integrable (T h) := integrable_T nh.meas nh.supp nh.int
  have hD : Integrable (fun s => |T h s - T f s|) := (hTh.sub hTf).abs
  have hK0 : 0 ≤ 1 + |Real.log a| := by positivity
  have hpt : ∀ᵐ s : ℝ, xlogx (1 - T h s)
      ≤ xlogx (1 - T f s) + (1 + |Real.log a|) * |T h s - T f s| := by
    filter_upwards [hfa, hha] with s h1 h2
    have h3 := T_nonneg hf.nonneg s
    have h4 := T_nonneg hh.nonneg s
    have hlip := xlogx_lipschitz ha (b := 1) (x := 1 - T f s) (y := 1 - T h s)
      ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
    rw [Real.log_one, abs_zero, add_zero] at hlip
    have e : (1 - T h s) - (1 - T f s) = -(T h s - T f s) := by ring
    rw [e, abs_neg] at hlip
    linarith [(abs_le.mp hlip).2]
  have hDi : IntervalIntegrable (fun s => (1 + |Real.log a|) * |T h s - T f s|) volume (-1) 2 :=
    (hD.const_mul (1 + |Real.log a|)).intervalIntegrable
  have h1 : ∫ s in (-1 : ℝ)..2, xlogx (1 - T h s)
      ≤ ∫ s in (-1 : ℝ)..2, (xlogx (1 - T f s) + (1 + |Real.log a|) * |T h s - T f s|) :=
    intervalIntegral.integral_mono_ae (by norm_num) (intervalIntegrable_score hh)
      ((intervalIntegrable_score hf).add hDi) hpt
  have h2 : ∫ s in (-1 : ℝ)..2, (xlogx (1 - T f s) + (1 + |Real.log a|) * |T h s - T f s|)
      = (∫ s in (-1 : ℝ)..2, xlogx (1 - T f s))
        + (1 + |Real.log a|) * ∫ s in (-1 : ℝ)..2, |T h s - T f s| := by
    rw [intervalIntegral.integral_add (intervalIntegrable_score hf) hDi,
      intervalIntegral.integral_const_mul]
  have h3 : ∫ s in (-1 : ℝ)..2, |T h s - T f s| ≤ ∫ s, |T h s - T f s| := by
    rw [intervalIntegral.integral_of_le (by norm_num)]
    exact setIntegral_le_integral hD (Filter.Eventually.of_forall fun s => abs_nonneg _)
  have nw : Nice (fun p => h p + (-1) * f p) := nh.add (nf.const_mul (-1))
  have h4 : ∫ s, |T h s - T f s| = ∫ s, |T (fun p => h p + (-1) * f p) s| := by
    refine integral_congr_ae ?_
    filter_upwards [nh.T_add (nf.const_mul (-1))] with s hs
    show |T h s - T f s| = |T (fun p => h p + (-1) * f p) s|
    rw [hs, T_const_mul]
    congr 1
    ring
  have h5 : ∫ s, |T (fun p => h p + (-1) * f p) s| ≤ ∫ p in unitSquare, |h p + (-1) * f p| :=
    integral_abs_T_le nw.meas nw.supp nw.int
  have h6 : (fun p => |h p + (-1) * f p|) = fun p => |h p - f p| := by
    funext p
    congr 1
    ring
  rw [h6] at h5
  have h7 := mul_le_mul_of_nonneg_left (h3.trans (h4.le.trans h5)) hK0
  linarith

/-! ### The statement for a fixed truncation level -/

theorem main_fixed {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hg : Feasible g) (hent : FiniteEntropy g)
    (hlow : ∀ p ∈ unitSquare, δ ≤ g p) (hcap : ∀ᵐ s : ℝ, T g s ≤ 1 - δ / 2) (hM : 1 ≤ M)
    (hd : mass g M ≤ δ / 6) :
    Feasible (uu g M) ∧ (∀ p ∈ unitSquare, δ / 2 ≤ uu g M p) ∧
      (∀ p ∈ unitSquare, uu g M p ≤ M + 2) ∧ (∀ᵐ s : ℝ, T (uu g M) s ≤ 1 - δ / 4) ∧
      Phi g - ((1 + |Real.log (δ / 2)| + |Real.log (M + 2)|) * (3 * mass g M)
        + (1 + |Real.log (δ / 4)|) * (4 * mass g M)) ≤ Phi (uu g M) := by
  have hM0 : 0 ≤ M := by linarith
  have hδM : δ ≤ M := by linarith
  have hd0 := mass_nonneg g M
  have hd2 : mass g M ≤ δ / 2 := by linarith
  have hge : ∀ p ∈ unitSquare, δ / 2 ≤ uu g M p := fun p hp => uu_ge hlow hδM hd2 hp
  have hcapu : ∀ᵐ s : ℝ, T (uu g M) s ≤ 1 - δ / 4 := by
    filter_upwards [ae_T_uu_le hg hM0, hcap] with s h1 h2
    linarith
  have hfeas : Feasible (uu g M) :=
    { measurable := (nice_uu hg hM0).meas
      nonneg := fun p => by
        by_cases hp : p ∈ unitSquare
        · linarith [hge p hp]
        · rw [uu_of_notMem hg hM0 hp]
      support := fun p hp => uu_of_notMem hg hM0 hp
      marginal_fst := marginal_fst_uu hg hM0
      marginal_snd := marginal_snd_uu hg hM0
      capacity := by
        filter_upwards [hcapu] with s hs
        linarith }
  refine ⟨hfeas, hge, fun p hp => uu_le hp, hcapu, ?_⟩
  have hb := board_le hδ hg hent hlow hM hδM hd2
  have hcap4 : ∀ᵐ s : ℝ, T g s ≤ 1 - δ / 4 := by
    filter_upwards [hcap] with s hs
    linarith
  have hs := score_le hg hfeas (a := δ / 4) (by linarith) hcap4 hcapu
  have hdist := dist_le hg hM0
  have hK : 0 ≤ 1 + |Real.log (δ / 4)| := by positivity
  have h8 := mul_le_mul_of_nonneg_left hdist hK
  unfold Phi
  linarith

end ApproxTrunc

theorem exists_bounded {g : ℝ × ℝ → ℝ} {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hg : Feasible g)
    (hent : FiniteEntropy g) (hlow : ∀ p ∈ unitSquare, δ ≤ g p)
    (hcap : ∀ᵐ s : ℝ, T g s ≤ 1 - δ / 2) (ε : ℝ) (hε : 0 < ε) :
    ∃ (u : ℝ × ℝ → ℝ) (B : ℝ), Feasible u ∧ (∀ p ∈ unitSquare, δ / 2 ≤ u p) ∧
      (∀ p ∈ unitSquare, u p ≤ B) ∧ (∀ᵐ s : ℝ, T u s ≤ 1 - δ / 4) ∧ Phi g - ε ≤ Phi u := by
  have hKc0 : 0 < 3 * (1 + |Real.log (δ / 2)|) + 6 + 4 * (1 + |Real.log (δ / 4)|) := by
    positivity
  have hη : 0 < min (ε / (3 * (1 + |Real.log (δ / 2)|) + 6 + 4 * (1 + |Real.log (δ / 4)|)))
      (δ / 6) := lt_min (div_pos hε hKc0) (by linarith)
  -- choose the truncation level `M = n` with a small entropy tail
  obtain ⟨n, hn1, hn3⟩ := (((ApproxTrunc.tendsto_tail hg hent).eventually_lt_const hη).and
    (Filter.eventually_ge_atTop 3)).exists
  have hM3 : (3 : ℝ) ≤ n := by exact_mod_cast hn3
  have hM1 : (1 : ℝ) ≤ n := by linarith
  have hlog1 : 1 ≤ Real.log n := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    linarith [Real.exp_one_lt_three]
  have hd0 := ApproxTrunc.mass_nonneg g n
  have he := ApproxTrunc.mass_mul_log_le hg hent hM1
  have he1 : ApproxTrunc.mass g n * Real.log n
      < ε / (3 * (1 + |Real.log (δ / 2)|) + 6 + 4 * (1 + |Real.log (δ / 4)|)) :=
    lt_of_le_of_lt he (lt_of_lt_of_le hn1 (min_le_left _ _))
  have he2 : ApproxTrunc.mass g n * Real.log n < δ / 6 :=
    lt_of_le_of_lt he (lt_of_lt_of_le hn1 (min_le_right _ _))
  have hd : ApproxTrunc.mass g n ≤ ApproxTrunc.mass g n * Real.log n := by
    have := mul_le_mul_of_nonneg_left hlog1 hd0
    linarith
  have hlog2 : Real.log ((n : ℝ) + 2) ≤ 2 * Real.log n := by
    have h : (n : ℝ) + 2 ≤ (n : ℝ) ^ 2 := by nlinarith
    calc Real.log ((n : ℝ) + 2) ≤ Real.log ((n : ℝ) ^ 2) := Real.log_le_log (by linarith) h
      _ = 2 * Real.log n := by
        rw [Real.log_pow]
        norm_num
  have hlog0 : 0 ≤ Real.log ((n : ℝ) + 2) := Real.log_nonneg (by linarith)
  obtain ⟨h1, h2, h3, h4, h5⟩ :=
    ApproxTrunc.main_fixed hδ hδ1 hg hent hlow hcap hM1 (by linarith)
  refine ⟨ApproxTrunc.uu g n, (n : ℝ) + 2, h1, h2, h3, h4, ?_⟩
  -- the loss in `Φ` is at most `ε`
  rw [abs_of_nonneg hlog0] at h5
  have a1 : ApproxTrunc.mass g n * Real.log ((n : ℝ) + 2)
      ≤ 2 * (ApproxTrunc.mass g n * Real.log n) := by
    have := mul_le_mul_of_nonneg_left hlog2 hd0
    linarith
  have a2 := mul_le_mul_of_nonneg_left hd (show 0 ≤ 1 + |Real.log (δ / 2)| by positivity)
  have a3 := mul_le_mul_of_nonneg_left hd (show 0 ≤ 1 + |Real.log (δ / 4)| by positivity)
  have a4 := (lt_div_iff₀ hKc0).mp he1
  linarith

end A322859
