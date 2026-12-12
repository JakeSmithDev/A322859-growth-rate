import A322859.Lower.Geometry
import A322859.Value.Uniform

/-!
A rigorous upper bound for `V` by weak duality (notes, Section 6.1), with the simplest dual
pair: `A(x) = γ`, `B(y) = 1`, `H(s) = 1 / (1 + γ K(s))`, where `K = T 1` is the score density of
the uniform density and `γ = 5/3`.

For every feasible `g` of finite entropy,

    Φ(g) ≤ -1 - log γ + ∫_{-1}^{2} log (1 + γ K(s)) ds = -3 - log γ + (4/γ + 3) log (1 + γ/2),

which for `γ = 5/3` is `-3 + log (3/5) + (27/5) log (11/6) ≈ -0.23769`.  Together with
`neg_quarter_le_V` this encloses `V` in `[-0.25, -0.2376]`.  (The sharp value
`V ≈ -0.242466` needs the higher-degree certificate of Section 6, which is not formalized.)
-/

namespace A322859

open MeasureTheory Set

namespace Dual

/-! ### The functions `K` and `H` -/

/-- The score density of the uniform density, in closed form. -/
noncomputable def K (s : ℝ) : ℝ :=
  (1 / 2) * max 0 (min 1 (2 - s) - max 0 (-s))

theorem T_uniformDensity_eq (s : ℝ) : T uniformDensity s = K s :=
  T_uniformDensity s

theorem continuous_K : Continuous K := by
  unfold K
  fun_prop

theorem K_nonneg (s : ℝ) : 0 ≤ K s := by
  unfold K
  have := le_max_left (0 : ℝ) (min 1 (2 - s) - max 0 (-s))
  linarith

theorem K_le (s : ℝ) : K s ≤ 1 / 2 := by
  unfold K
  have h1 : min 1 (2 - s) ≤ 1 := min_le_left _ _
  have h2 : (0 : ℝ) ≤ max 0 (-s) := le_max_left _ _
  have h3 : max 0 (min 1 (2 - s) - max 0 (-s)) ≤ 1 := max_le (by norm_num) (by linarith)
  linarith

theorem K_eq_zero {s : ℝ} (hs : s ∉ Icc (-1 : ℝ) 2) : K s = 0 := by
  rw [← T_uniformDensity_eq]
  exact T_eq_zero_of_notMem feasible_uniformDensity.support hs

theorem den_pos (s : ℝ) : 0 < 1 + 5 / 3 * K s := by
  have := K_nonneg s
  linarith

theorem continuous_den : Continuous fun s => 1 + 5 / 3 * K s :=
  continuous_const.add (continuous_const.mul continuous_K)

/-- The dual score multiplier `H = 1 / (1 + γ K)` with `γ = 5/3`. -/
noncomputable def H (s : ℝ) : ℝ :=
  1 / (1 + 5 / 3 * K s)

theorem H_pos (s : ℝ) : 0 < H s :=
  one_div_pos.mpr (den_pos s)

theorem H_le_one (s : ℝ) : H s ≤ 1 := by
  unfold H
  rw [div_le_one (den_pos s)]
  have := K_nonneg s
  linarith

theorem abs_H_le (s : ℝ) : |H s| ≤ 1 := by
  rw [abs_of_pos (H_pos s)]
  exact H_le_one s

theorem continuous_H : Continuous H := by
  unfold H
  exact continuous_const.div continuous_den fun s => (den_pos s).ne'

theorem H_mul (s : ℝ) : H s * (1 + 5 / 3 * K s) = 1 := by
  unfold H
  exact one_div_mul_cancel (den_pos s).ne'

theorem log_H (s : ℝ) : Real.log (H s) = -Real.log (1 + 5 / 3 * K s) := by
  unfold H
  rw [one_div, Real.log_inv]

theorem continuous_log_H : Continuous fun s => Real.log (H s) :=
  continuous_H.log fun s => (H_pos s).ne'

theorem abs_log_H_le (s : ℝ) : |Real.log (H s)| ≤ 1 := by
  rw [abs_le]
  constructor
  · rw [log_H]
    have h := Real.log_le_sub_one_of_pos (den_pos s)
    have := K_le s
    linarith
  · have h := Real.log_le_sub_one_of_pos (H_pos s)
    have := H_le_one s
    linarith

/-! ### The pointwise inequality -/

/-- `-u log u ≤ -u log v - u + v` for `u ≥ 0`, `v > 0`. -/
theorem neg_xlogx_le {u v : ℝ} (hu : 0 ≤ u) (hv : 0 < v) :
    -xlogx u ≤ -(u * Real.log v) - u + v := by
  rcases hu.eq_or_lt with rfl | hpos
  · simp [xlogx, hv.le]
  · have h := Real.log_le_sub_one_of_pos (div_pos hv hpos)
    rw [Real.log_div hv.ne' hpos.ne'] at h
    have h2 := mul_le_mul_of_nonneg_left h hpos.le
    have h3 : u * (v / u - 1) = v - u := by
      field_simp
    rw [h3, mul_sub] at h2
    unfold xlogx
    linarith

/-! ### The geometry identity -/

/-- A function of the score factors out of `T`. -/
theorem T_mul_comp (f : ℝ × ℝ → ℝ) (b : ℝ → ℝ) (s : ℝ) :
    T (fun p => f p * b (2 * p.2 - p.1)) s = b s * T f s := by
  unfold T
  show (1 / 2) * ∫ x in (0 : ℝ)..1, f (x, (s + x) / 2) * b (2 * ((s + x) / 2) - x) =
    b s * ((1 / 2) * ∫ x in (0 : ℝ)..1, f (x, (s + x) / 2))
  have h : ∀ x : ℝ, 2 * ((s + x) / 2) - x = s := fun x => by ring
  simp only [h]
  rw [intervalIntegral.integral_mul_const]
  ring

theorem measurable_score : Measurable fun p : ℝ × ℝ => 2 * p.2 - p.1 :=
  (measurable_snd.const_mul 2).sub measurable_fst

theorem integral_mul_comp {f : ℝ × ℝ → ℝ} {b : ℝ → ℝ} (hf : Measurable f)
    (hsupp : ∀ p, p ∉ unitSquare → f p = 0) (hint : IntegrableOn f unitSquare)
    (hb : Measurable b) {C : ℝ} (hC : ∀ s, |b s| ≤ C) :
    ∫ p in unitSquare, f p * b (2 * p.2 - p.1) = ∫ s, b s * T f s := by
  have hbm : Measurable fun p : ℝ × ℝ => b (2 * p.2 - p.1) := hb.comp measurable_score
  have hm : Measurable fun p : ℝ × ℝ => f p * b (2 * p.2 - p.1) := hf.mul hbm
  have hs : ∀ p : ℝ × ℝ, p ∉ unitSquare → f p * b (2 * p.2 - p.1) = 0 := fun p hp => by
    rw [hsupp p hp, zero_mul]
  have hi : IntegrableOn (fun p : ℝ × ℝ => f p * b (2 * p.2 - p.1)) unitSquare :=
    Integrable.mul_bdd (c := C) hint hbm.aestronglyMeasurable
      (Filter.Eventually.of_forall fun p => by rw [Real.norm_eq_abs]; exact hC _)
  rw [← integral_T hm hs hi]
  exact integral_congr_ae (Filter.Eventually.of_forall fun s => T_mul_comp f b s)

/-- Interval integrals over `[-1, 2]` of functions vanishing outside it. -/
theorem intervalIntegral_eq_integral {F : ℝ → ℝ} (hF : ∀ s, s ∉ Icc (-1 : ℝ) 2 → F s = 0) :
    ∫ s in (-1 : ℝ)..2, F s = ∫ s, F s := by
  rw [intervalIntegral.integral_of_le (by norm_num), ← integral_Icc_eq_integral_Ioc,
    setIntegral_eq_integral_of_forall_compl_eq_zero hF]

theorem integrable_log_H_mul_T {g : ℝ × ℝ → ℝ} (hg : Feasible g) :
    Integrable fun s => Real.log (H s) * T g s :=
  (integrable_T hg.measurable hg.support hg.integrableOn).bdd_mul (c := 1)
    continuous_log_H.aestronglyMeasurable
    (Filter.Eventually.of_forall fun s => by rw [Real.norm_eq_abs]; exact abs_log_H_le s)

/-! ### The board term -/

theorem board_le {g : ℝ × ℝ → ℝ} (hg : Feasible g) (hent : FiniteEntropy g) :
    -(∫ p in unitSquare, xlogx (g p)) ≤
      -Real.log (5 / 3) - (∫ s, Real.log (H s) * T g s) - 1 + 5 / 3 * ∫ s, H s * K s := by
  have hgi := hg.integrableOn
  have hu := feasible_uniformDensity
  have hlm : Measurable fun s => Real.log (H s) := continuous_log_H.measurable
  have hF2 : IntegrableOn (fun p : ℝ × ℝ => g p * Real.log (H (2 * p.2 - p.1))) unitSquare :=
    Integrable.mul_bdd (c := 1) hgi (hlm.comp measurable_score).aestronglyMeasurable
      (Filter.Eventually.of_forall fun p => by rw [Real.norm_eq_abs]; exact abs_log_H_le _)
  have hF3 : IntegrableOn (fun p : ℝ × ℝ => uniformDensity p * H (2 * p.2 - p.1)) unitSquare :=
    Integrable.mul_bdd (c := 1) hu.integrableOn
      (continuous_H.measurable.comp measurable_score).aestronglyMeasurable
      (Filter.Eventually.of_forall fun p => by rw [Real.norm_eq_abs]; exact abs_H_le _)
  have e2 : ∫ p in unitSquare, g p * Real.log (H (2 * p.2 - p.1)) =
      ∫ s, Real.log (H s) * T g s :=
    integral_mul_comp hg.measurable hg.support hgi hlm abs_log_H_le
  have e3 : ∫ p in unitSquare, uniformDensity p * H (2 * p.2 - p.1) = ∫ s, H s * K s := by
    rw [integral_mul_comp hu.measurable hu.support hu.integrableOn continuous_H.measurable
      abs_H_le]
    simp only [T_uniformDensity_eq]
  have hpt : ∀ p ∈ unitSquare, -xlogx (g p) ≤
      -Real.log (5 / 3) * g p - g p * Real.log (H (2 * p.2 - p.1)) - g p
        + 5 / 3 * (uniformDensity p * H (2 * p.2 - p.1)) := by
    intro p hp
    have hH := H_pos (2 * p.2 - p.1)
    have hv : 0 < 5 / 3 * H (2 * p.2 - p.1) := by positivity
    have h := neg_xlogx_le (hg.nonneg p) hv
    rw [Real.log_mul (by norm_num) hH.ne', mul_add] at h
    rw [uniformDensity_of_mem hp]
    linarith
  have hF1' : IntegrableOn (fun p : ℝ × ℝ => -Real.log (5 / 3) * g p) unitSquare :=
    hgi.const_mul _
  have hF3' : IntegrableOn
      (fun p : ℝ × ℝ => 5 / 3 * (uniformDensity p * H (2 * p.2 - p.1))) unitSquare :=
    hF3.const_mul _
  have hA : IntegrableOn
      (fun p : ℝ × ℝ => -Real.log (5 / 3) * g p - g p * Real.log (H (2 * p.2 - p.1)))
      unitSquare := hF1'.sub hF2
  have hB : IntegrableOn
      (fun p : ℝ × ℝ => -Real.log (5 / 3) * g p - g p * Real.log (H (2 * p.2 - p.1)) - g p)
      unitSquare := hA.sub hgi
  have hmono : ∫ p in unitSquare, -xlogx (g p) ≤
      ∫ p in unitSquare, (-Real.log (5 / 3) * g p - g p * Real.log (H (2 * p.2 - p.1)) - g p
        + 5 / 3 * (uniformDensity p * H (2 * p.2 - p.1))) :=
    setIntegral_mono_on hent.neg (hB.add hF3') measurableSet_unitSquare hpt
  rw [integral_neg, integral_add hB hF3', integral_sub hA hgi, integral_sub hF1' hF2,
    integral_const_mul, integral_const_mul, e2, e3, hg.integral_eq_one] at hmono
  linarith

/-! ### The score term -/

theorem intervalIntegrable_score {g : ℝ × ℝ → ℝ} (hg : Feasible g) :
    IntervalIntegrable (fun s => xlogx (1 - T g s)) volume (-1) 2 := by
  have hTm := measurable_T hg.measurable
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)]
  refine Measure.integrableOn_of_bounded (M := 1) measure_Ioc_lt_top.ne ?_ ?_
  · exact (continuous_xlogx.measurable.comp (measurable_const.sub hTm)).aestronglyMeasurable
  · refine ae_restrict_of_ae ?_
    filter_upwards [hg.capacity] with s hs
    have h0 := T_nonneg hg.nonneg s
    rw [Real.norm_eq_abs, abs_le]
    constructor
    · exact neg_one_le_xlogx (by linarith)
    · have hlog : Real.log (1 - T g s) ≤ 0 := Real.log_nonpos (by linarith) (by linarith)
      have hmul := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ 1 - T g s by linarith) hlog
      unfold xlogx
      linarith

theorem score_le {g : ℝ × ℝ → ℝ} (hg : Feasible g) :
    -(∫ s in (-1 : ℝ)..2, xlogx (1 - T g s)) ≤
      -(∫ s in (-1 : ℝ)..2, Real.log (H s)) + (∫ s, Real.log (H s) * T g s) - 2
        + ∫ s in (-1 : ℝ)..2, H s := by
  have hTi := integrable_T hg.measurable hg.support hg.integrableOn
  have hLT := integrable_log_H_mul_T hg
  have hsc := intervalIntegrable_score hg
  have hpt : (fun s => -xlogx (1 - T g s)) ≤ᵐ[volume]
      fun s => -Real.log (H s) + Real.log (H s) * T g s - 1 + T g s + H s := by
    filter_upwards [hg.capacity] with s hs
    have h := neg_xlogx_le (show 0 ≤ 1 - T g s by linarith) (H_pos s)
    have e : (1 - T g s) * Real.log (H s) = Real.log (H s) - Real.log (H s) * T g s := by ring
    rw [e] at h
    linarith
  have i1 : IntervalIntegrable (fun s => Real.log (H s)) volume (-1) 2 :=
    continuous_log_H.intervalIntegrable _ _
  have i1n : IntervalIntegrable (fun s => -Real.log (H s)) volume (-1) 2 := i1.neg
  have i2 : IntervalIntegrable (fun s => Real.log (H s) * T g s) volume (-1) 2 :=
    hLT.intervalIntegrable
  have i3 : IntervalIntegrable (fun _ : ℝ => (1 : ℝ)) volume (-1) 2 := intervalIntegrable_const
  have i4 : IntervalIntegrable (T g) volume (-1) 2 := hTi.intervalIntegrable
  have i5 : IntervalIntegrable H volume (-1) 2 := continuous_H.intervalIntegrable _ _
  have j1 : IntervalIntegrable (fun s => -Real.log (H s) + Real.log (H s) * T g s)
      volume (-1) 2 := i1n.add i2
  have j2 : IntervalIntegrable (fun s => -Real.log (H s) + Real.log (H s) * T g s - 1)
      volume (-1) 2 := j1.sub i3
  have j3 : IntervalIntegrable (fun s => -Real.log (H s) + Real.log (H s) * T g s - 1 + T g s)
      volume (-1) 2 := j2.add i4
  have hmono : ∫ s in (-1 : ℝ)..2, -xlogx (1 - T g s) ≤
      ∫ s in (-1 : ℝ)..2, (-Real.log (H s) + Real.log (H s) * T g s - 1 + T g s + H s) :=
    intervalIntegral.integral_mono_ae (by norm_num) hsc.neg (j3.add i5) hpt
  have E1 : ∫ s in (-1 : ℝ)..2, -xlogx (1 - T g s) = -∫ s in (-1 : ℝ)..2, xlogx (1 - T g s) :=
    intervalIntegral.integral_neg
  have E0 : ∫ s in (-1 : ℝ)..2, -Real.log (H s) = -∫ s in (-1 : ℝ)..2, Real.log (H s) :=
    intervalIntegral.integral_neg
  have Ec : ∫ _s in (-1 : ℝ)..2, (1 : ℝ) = 3 := by
    rw [intervalIntegral.integral_const]
    norm_num
  have c1 : ∫ s in (-1 : ℝ)..2, T g s = 1 := by
    rw [intervalIntegral_eq_integral (fun s hs => T_eq_zero_of_notMem hg.support hs),
      integral_T hg.measurable hg.support hg.integrableOn, hg.integral_eq_one]
  have c2 : ∫ s in (-1 : ℝ)..2, Real.log (H s) * T g s = ∫ s, Real.log (H s) * T g s :=
    intervalIntegral_eq_integral (fun s hs => by
      rw [T_eq_zero_of_notMem hg.support hs, mul_zero])
  rw [E1, intervalIntegral.integral_add j3 i5, intervalIntegral.integral_add j2 i4,
    intervalIntegral.integral_sub j1 i3, intervalIntegral.integral_add i1n i2, E0, Ec, c1, c2]
    at hmono
  linarith

/-! ### The explicit integral -/

theorem hasDerivAt_antideriv (t : ℝ) (ht : 0 < 1 + 5 / 6 * t) :
    HasDerivAt (fun t : ℝ => (6 / 5 + t) * Real.log (1 + 5 / 6 * t) - t)
      (Real.log (1 + 5 / 6 * t)) t := by
  have h1 : HasDerivAt (fun t : ℝ => 1 + 5 / 6 * t) (5 / 6) t := by
    simpa using ((hasDerivAt_id t).const_mul (5 / 6 : ℝ)).const_add 1
  have h2 : HasDerivAt (fun t : ℝ => Real.log (1 + 5 / 6 * t)) (5 / 6 / (1 + 5 / 6 * t)) t :=
    h1.log ht.ne'
  have h3 : HasDerivAt (fun t : ℝ => 6 / 5 + t) 1 t := (hasDerivAt_id t).const_add (6 / 5)
  have h4 := (h3.mul h2).sub (hasDerivAt_id t)
  convert h4 using 1
  · rfl
  · have e : (6 / 5 + t) * (5 / 6 / (1 + 5 / 6 * t)) = 1 := by
      rw [← mul_div_assoc, div_eq_one_iff_eq ht.ne']
      ring
    rw [e]
    ring

theorem integral_phi :
    ∫ t in (0 : ℝ)..1, Real.log (1 + 5 / 6 * t) = 11 / 5 * Real.log (11 / 6) - 1 := by
  have hpos : ∀ t ∈ uIcc (0 : ℝ) 1, 0 < 1 + 5 / 6 * t := by
    intro t ht
    rw [uIcc_of_le zero_le_one] at ht
    have := ht.1
    linarith
  have hcont : ContinuousOn (fun t : ℝ => Real.log (1 + 5 / 6 * t)) (uIcc (0 : ℝ) 1) :=
    ContinuousOn.log (by fun_prop) fun t ht => (hpos t ht).ne'
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t ht => hasDerivAt_antideriv t (hpos t ht)) hcont.intervalIntegrable]
  norm_num

theorem integral_log_left :
    ∫ s in (-1 : ℝ)..0, Real.log (1 + 5 / 3 * K s) = 11 / 5 * Real.log (11 / 6) - 1 := by
  have hcongr : ∫ s in (-1 : ℝ)..0, Real.log (1 + 5 / 3 * K s)
      = ∫ s in (-1 : ℝ)..0, (fun t : ℝ => Real.log (1 + 5 / 6 * t)) (1 + s) := by
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [uIcc_of_le (by norm_num)] at hs
    obtain ⟨h1, h2⟩ := hs
    show Real.log (1 + 5 / 3 * K s) = Real.log (1 + 5 / 6 * (1 + s))
    unfold K
    rw [min_eq_left (by linarith), max_eq_right (by linarith : (0 : ℝ) ≤ -s),
      max_eq_right (by linarith)]
    congr 1
    ring
  rw [hcongr, intervalIntegral.integral_comp_add_left (fun t : ℝ => Real.log (1 + 5 / 6 * t)) 1]
  have e1 : (1 : ℝ) + -1 = 0 := by norm_num
  have e2 : (1 : ℝ) + 0 = 1 := by norm_num
  rw [e1, e2]
  exact integral_phi

theorem integral_log_middle :
    ∫ s in (0 : ℝ)..1, Real.log (1 + 5 / 3 * K s) = Real.log (11 / 6) := by
  have hcongr : ∫ s in (0 : ℝ)..1, Real.log (1 + 5 / 3 * K s)
      = ∫ _s in (0 : ℝ)..1, Real.log (11 / 6) := by
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [uIcc_of_le (by norm_num)] at hs
    obtain ⟨h1, h2⟩ := hs
    show Real.log (1 + 5 / 3 * K s) = Real.log (11 / 6)
    unfold K
    rw [min_eq_left (by linarith), max_eq_left (by linarith : -s ≤ (0 : ℝ)),
      max_eq_right (by linarith)]
    congr 1
    norm_num
  rw [hcongr, intervalIntegral.integral_const]
  simp

theorem integral_log_right :
    ∫ s in (1 : ℝ)..2, Real.log (1 + 5 / 3 * K s) = 11 / 5 * Real.log (11 / 6) - 1 := by
  have hcongr : ∫ s in (1 : ℝ)..2, Real.log (1 + 5 / 3 * K s)
      = ∫ s in (1 : ℝ)..2, (fun t : ℝ => Real.log (1 + 5 / 6 * t)) (2 - s) := by
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [uIcc_of_le (by norm_num)] at hs
    obtain ⟨h1, h2⟩ := hs
    show Real.log (1 + 5 / 3 * K s) = Real.log (1 + 5 / 6 * (2 - s))
    unfold K
    rw [min_eq_right (by linarith), max_eq_left (by linarith : -s ≤ (0 : ℝ)),
      max_eq_right (by linarith)]
    congr 1
    ring
  rw [hcongr, intervalIntegral.integral_comp_sub_left (fun t : ℝ => Real.log (1 + 5 / 6 * t)) 2]
  have e1 : (2 : ℝ) - 2 = 0 := by norm_num
  have e2 : (2 : ℝ) - 1 = 1 := by norm_num
  rw [e1, e2]
  exact integral_phi

theorem continuous_log_den : Continuous fun s => Real.log (1 + 5 / 3 * K s) :=
  continuous_den.log fun s => (den_pos s).ne'

theorem integral_log :
    ∫ s in (-1 : ℝ)..2, Real.log (1 + 5 / 3 * K s) = 27 / 5 * Real.log (11 / 6) - 2 := by
  have hint : ∀ a b : ℝ,
      IntervalIntegrable (fun s => Real.log (1 + 5 / 3 * K s)) volume a b :=
    fun a b => continuous_log_den.intervalIntegrable a b
  rw [← intervalIntegral.integral_add_adjacent_intervals (hint (-1) 1) (hint 1 2),
    ← intervalIntegral.integral_add_adjacent_intervals (hint (-1) 0) (hint 0 1),
    integral_log_left, integral_log_middle, integral_log_right]
  ring

/-! ### Weak duality -/

/-- The one-dimensional part of the dual value. -/
theorem dual_integral :
    5 / 3 * (∫ s in (-1 : ℝ)..2, H s * K s) + (∫ s in (-1 : ℝ)..2, H s)
      - ∫ s in (-1 : ℝ)..2, Real.log (H s) = 1 + 27 / 5 * Real.log (11 / 6) := by
  have iHK : IntervalIntegrable (fun s => H s * K s) volume (-1) 2 :=
    (continuous_H.mul continuous_K).intervalIntegrable _ _
  have iHK' : IntervalIntegrable (fun s => 5 / 3 * (H s * K s)) volume (-1) 2 :=
    (continuous_const.mul (continuous_H.mul continuous_K)).intervalIntegrable _ _
  have iH : IntervalIntegrable H volume (-1) 2 := continuous_H.intervalIntegrable _ _
  have iL : IntervalIntegrable (fun s => Real.log (H s)) volume (-1) 2 :=
    continuous_log_H.intervalIntegrable _ _
  have iS : IntervalIntegrable (fun s => 5 / 3 * (H s * K s) + H s) volume (-1) 2 :=
    iHK'.add iH
  have i1 : IntervalIntegrable (fun _ : ℝ => (1 : ℝ)) volume (-1) 2 := intervalIntegrable_const
  have iD : IntervalIntegrable (fun s => Real.log (1 + 5 / 3 * K s)) volume (-1) 2 :=
    continuous_log_den.intervalIntegrable _ _
  have hcongr : ∫ s in (-1 : ℝ)..2, (5 / 3 * (H s * K s) + H s - Real.log (H s)) =
      ∫ s in (-1 : ℝ)..2, ((1 : ℝ) + Real.log (1 + 5 / 3 * K s)) := by
    refine intervalIntegral.integral_congr fun s _ => ?_
    show 5 / 3 * (H s * K s) + H s - Real.log (H s) = 1 + Real.log (1 + 5 / 3 * K s)
    rw [log_H]
    linear_combination H_mul s
  have Ec : ∫ _s in (-1 : ℝ)..2, (1 : ℝ) = 3 := by
    rw [intervalIntegral.integral_const]
    norm_num
  rw [intervalIntegral.integral_sub iS iL, intervalIntegral.integral_add iHK' iH,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_add i1 iD, Ec,
    integral_log] at hcongr
  linarith

/-- Weak duality for one feasible density. -/
theorem Phi_le {g : ℝ × ℝ → ℝ} (hg : Feasible g) (hent : FiniteEntropy g) :
    Phi g ≤ -3 + Real.log (3 / 5) + 27 / 5 * Real.log (11 / 6) := by
  have hb := board_le hg hent
  have hs := score_le hg
  have hHK : ∫ s, H s * K s = ∫ s in (-1 : ℝ)..2, H s * K s :=
    (intervalIntegral_eq_integral (fun s hs => by rw [K_eq_zero hs, mul_zero])).symm
  have hd := dual_integral
  have hlog : Real.log (3 / 5) = -Real.log (5 / 3) := by
    rw [← Real.log_inv]
    norm_num
  rw [hHK] at hb
  unfold Phi
  rw [hlog]
  linarith

/-! ### Numerics -/

theorem log_eleven_sixths_le : Real.log (11 / 6) ≤ 0.606137 := by
  rw [Real.log_le_iff_le_exp (by norm_num)]
  refine le_trans ?_ (Real.sum_le_exp_of_nonneg (by norm_num) 10)
  norm_num [Finset.sum_range_succ, Nat.factorial]

theorem log_three_fifths_le : Real.log (3 / 5) ≤ -0.510825 := by
  have h : Real.log (3 / 5) = -Real.log (5 / 3) := by
    rw [← Real.log_inv]
    norm_num
  rw [h, neg_le_neg_iff, Real.le_log_iff_exp_le (by norm_num)]
  refine le_trans (Real.exp_bound' (by norm_num) (by norm_num) (n := 9) (by norm_num)) ?_
  norm_num [Finset.sum_range_succ, Nat.factorial]

end Dual

/-- Weak duality with a constant dual pair: `V ≤ -3 + log (3/5) + (27/5) log (11/6)`. -/
theorem V_le_dual : V ≤ -3 + Real.log (3 / 5) + (27 / 5) * Real.log (11 / 6) := by
  refine csSup_le PhiValues_nonempty ?_
  rintro v ⟨g, hg, hent, rfl⟩
  exact Dual.Phi_le hg hent

/-- A decimal form of the bound. -/
theorem V_le_decimal : V ≤ -0.2376 := by
  have h1 := V_le_dual
  have h2 := Dual.log_eleven_sixths_le
  have h3 := Dual.log_three_fifths_le
  norm_num at h2 h3 ⊢
  linarith

end A322859
