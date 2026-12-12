import A322859.Lower.Geometry
import A322859.Value.Uniform

/-!
Section 3 of the notes, first step: mixing with the uniform density.

Starting from a feasible density of finite entropy whose value is within `ε/2` of `V`, mix it
with a small weight `δ` of the uniform density.  By concavity of `Φ` the value drops by at most
`O(δ)`, and the mixture satisfies `g ≥ δ` on the unit square and `T g ≤ 1 - δ/2`.
-/

namespace A322859

open MeasureTheory Set

namespace ApproxMix

/-- The mixture of `g₀` with weight `δ` of the uniform density. -/
noncomputable def mix (δ : ℝ) (g₀ : ℝ × ℝ → ℝ) : ℝ × ℝ → ℝ :=
  fun p => (1 - δ) * g₀ p + δ * uniformDensity p

/-! ### Elementary facts about `xlogx` -/

theorem measurable_xlogx : Measurable xlogx :=
  continuous_xlogx.measurable

/-- Convexity of `xlogx` on `[0, ∞)`. -/
theorem xlogx_mix_le {a b δ : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    xlogx ((1 - δ) * a + δ * b) ≤ (1 - δ) * xlogx a + δ * xlogx b := by
  have h := Real.convexOn_mul_log.2 (mem_Ici.mpr ha) (mem_Ici.mpr hb) (sub_nonneg.mpr hδ1) hδ0
    (by ring)
  simpa only [xlogx, smul_eq_mul] using h

theorem abs_xlogx_le_one {w : ℝ} (h0 : 0 ≤ w) (h1 : w ≤ 1) : |xlogx w| ≤ 1 := by
  rw [abs_le]
  exact ⟨neg_one_le_xlogx h0, (Real.mul_log_nonpos h0 h1).trans zero_le_one⟩

/-! ### The score density of the uniform density lies in `[0, 1/2]` -/

theorem T_uniformDensity_nonneg (s : ℝ) : 0 ≤ T uniformDensity s := by
  rw [T_uniformDensity]
  have := le_max_left (0 : ℝ) (min 1 (2 - s) - max 0 (-s))
  linarith

theorem T_uniformDensity_le (s : ℝ) : T uniformDensity s ≤ 1 / 2 := by
  rw [T_uniformDensity]
  have h1 : min 1 (2 - s) ≤ 1 := min_le_left _ _
  have h2 : (0 : ℝ) ≤ max 0 (-s) := le_max_left _ _
  have h3 : max 0 (min 1 (2 - s) - max 0 (-s)) ≤ 1 := max_le zero_le_one (by linarith)
  linarith

/-! ### Pointwise properties of the mixture -/

theorem mix_measurable {δ : ℝ} {g₀ : ℝ × ℝ → ℝ} (hg : Feasible g₀) : Measurable (mix δ g₀) := by
  unfold mix
  exact (hg.measurable.const_mul _).add (feasible_uniformDensity.measurable.const_mul _)

theorem mix_nonneg {δ : ℝ} {g₀ : ℝ × ℝ → ℝ} (hg : Feasible g₀) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (p : ℝ × ℝ) : 0 ≤ mix δ g₀ p := by
  unfold mix
  exact add_nonneg (mul_nonneg (sub_nonneg.mpr hδ1) (hg.nonneg p))
    (mul_nonneg hδ0 (uniformDensity_nonneg p))

theorem mix_support {δ : ℝ} {g₀ : ℝ × ℝ → ℝ} (hg : Feasible g₀) (p : ℝ × ℝ)
    (hp : p ∉ unitSquare) : mix δ g₀ p = 0 := by
  unfold mix
  rw [hg.support p hp, feasible_uniformDensity.support p hp]
  ring

theorem mix_of_mem {δ : ℝ} {g₀ : ℝ × ℝ → ℝ} {p : ℝ × ℝ} (hp : p ∈ unitSquare) :
    mix δ g₀ p = (1 - δ) * g₀ p + δ := by
  unfold mix
  rw [uniformDensity_of_mem hp, mul_one]

theorem le_mix {δ : ℝ} {g₀ : ℝ × ℝ → ℝ} (hg : Feasible g₀) (hδ1 : δ ≤ 1) (p : ℝ × ℝ)
    (hp : p ∈ unitSquare) : δ ≤ mix δ g₀ p := by
  rw [mix_of_mem hp]
  have := mul_nonneg (sub_nonneg.mpr hδ1) (hg.nonneg p)
  linarith

/-! ### Marginals of the mixture -/

theorem mix_marginal_fst {δ : ℝ} {g₀ : ℝ × ℝ → ℝ} (hg : Feasible g₀) :
    ∀ᵐ x : ℝ, x ∈ Icc (0 : ℝ) 1 → ∫ y in (0 : ℝ)..1, mix δ g₀ (x, y) = 1 := by
  filter_upwards [hg.marginal_fst] with x hx hx01
  have h1 := hx hx01
  have hint : IntervalIntegrable (fun y => g₀ (x, y)) volume 0 1 := by
    by_contra hni
    rw [intervalIntegral.integral_undef hni] at h1
    exact zero_ne_one h1
  have hcongr : ∫ y in (0 : ℝ)..1, mix δ g₀ (x, y)
      = ∫ y in (0 : ℝ)..1, ((1 - δ) * g₀ (x, y) + δ) := by
    refine intervalIntegral.integral_congr fun y hy => ?_
    rw [uIcc_of_le zero_le_one] at hy
    exact mix_of_mem ⟨hx01, hy⟩
  rw [hcongr, intervalIntegral.integral_add (hint.const_mul _) intervalIntegrable_const,
    intervalIntegral.integral_const_mul, h1, intervalIntegral.integral_const]
  simp

theorem mix_marginal_snd {δ : ℝ} {g₀ : ℝ × ℝ → ℝ} (hg : Feasible g₀) :
    ∀ᵐ y : ℝ, y ∈ Icc (0 : ℝ) 1 → ∫ x in (0 : ℝ)..1, mix δ g₀ (x, y) = 1 := by
  filter_upwards [hg.marginal_snd] with y hy hy01
  have h1 := hy hy01
  have hint : IntervalIntegrable (fun x => g₀ (x, y)) volume 0 1 := by
    by_contra hni
    rw [intervalIntegral.integral_undef hni] at h1
    exact zero_ne_one h1
  have hcongr : ∫ x in (0 : ℝ)..1, mix δ g₀ (x, y)
      = ∫ x in (0 : ℝ)..1, ((1 - δ) * g₀ (x, y) + δ) := by
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [uIcc_of_le zero_le_one] at hx
    exact mix_of_mem ⟨hx, hy01⟩
  rw [hcongr, intervalIntegral.integral_add (hint.const_mul _) intervalIntegrable_const,
    intervalIntegral.integral_const_mul, h1, intervalIntegral.integral_const]
  simp

/-! ### The score density of the mixture -/

theorem T_mix_ae {δ : ℝ} {g₀ : ℝ × ℝ → ℝ} (hg : Feasible g₀) :
    ∀ᵐ s : ℝ, T (mix δ g₀) s = (1 - δ) * T g₀ s + δ * T uniformDensity s := by
  have hu := feasible_uniformDensity
  have h := T_add_ae (f := fun p => (1 - δ) * g₀ p) (g := fun p => δ * uniformDensity p)
    (hg.measurable.const_mul _) (fun p hp => by simp [hg.support p hp])
    (Integrable.const_mul hg.integrableOn _) (hu.measurable.const_mul _)
    (fun p hp => by simp [hu.support p hp]) (Integrable.const_mul hu.integrableOn _)
  filter_upwards [h] with s hs
  rw [← T_const_mul, ← T_const_mul]
  exact hs

theorem T_mix_le {δ : ℝ} {g₀ : ℝ × ℝ → ℝ} (hg : Feasible g₀) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    ∀ᵐ s : ℝ, T (mix δ g₀) s ≤ 1 - δ / 2 := by
  filter_upwards [T_mix_ae (δ := δ) hg, hg.capacity] with s hs hcap
  rw [hs]
  have h1 : (1 - δ) * T g₀ s ≤ (1 - δ) * 1 :=
    mul_le_mul_of_nonneg_left hcap (sub_nonneg.mpr hδ1)
  have h2 : δ * T uniformDensity s ≤ δ * (1 / 2) :=
    mul_le_mul_of_nonneg_left (T_uniformDensity_le s) hδ0
  linarith

theorem feasible_mix {δ : ℝ} {g₀ : ℝ × ℝ → ℝ} (hg : Feasible g₀) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    Feasible (mix δ g₀) where
  measurable := mix_measurable hg
  nonneg := mix_nonneg hg hδ0 hδ1
  support := mix_support hg
  marginal_fst := mix_marginal_fst hg
  marginal_snd := mix_marginal_snd hg
  capacity := by
    filter_upwards [T_mix_le hg hδ0 hδ1] with s hs
    linarith

/-! ### The board term -/

theorem xlogx_mix_le_board {δ : ℝ} {g₀ : ℝ × ℝ → ℝ} (hg : Feasible g₀) (hδ0 : 0 ≤ δ)
    (hδ1 : δ ≤ 1) {p : ℝ × ℝ} (hp : p ∈ unitSquare) :
    xlogx (mix δ g₀ p) ≤ (1 - δ) * xlogx (g₀ p) := by
  rw [mix_of_mem hp]
  have h := xlogx_mix_le (hg.nonneg p) zero_le_one hδ0 hδ1
  rw [xlogx_one, mul_zero, add_zero, mul_one] at h
  exact h

theorem finiteEntropy_mix {δ : ℝ} {g₀ : ℝ × ℝ → ℝ} (hg : Feasible g₀) (hent : FiniteEntropy g₀)
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) : FiniteEntropy (mix δ g₀) := by
  unfold FiniteEntropy IntegrableOn at *
  have hfin : IsFiniteMeasure (volume.restrict unitSquare) :=
    ⟨by simp [volume_unitSquare]⟩
  have hbound : Integrable (fun p => 1 + |xlogx (g₀ p)|) (volume.restrict unitSquare) :=
    (integrable_const 1).add hent.abs
  refine hbound.mono' (measurable_xlogx.comp (mix_measurable hg)).aestronglyMeasurable ?_
  refine ae_restrict_of_forall_mem measurableSet_unitSquare fun p hp => ?_
  rw [Real.norm_eq_abs, abs_le]
  have h1 := xlogx_mix_le_board hg hδ0 hδ1 hp
  have h2 := neg_one_le_xlogx (mix_nonneg hg hδ0 hδ1 p)
  have h3 : (1 - δ) * xlogx (g₀ p) ≤ |xlogx (g₀ p)| :=
    calc (1 - δ) * xlogx (g₀ p) ≤ |(1 - δ) * xlogx (g₀ p)| := le_abs_self _
      _ = (1 - δ) * |xlogx (g₀ p)| := by rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr hδ1)]
      _ ≤ 1 * |xlogx (g₀ p)| := mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
      _ = |xlogx (g₀ p)| := one_mul _
  constructor <;> linarith [abs_nonneg (xlogx (g₀ p))]

theorem board_mix_le {δ : ℝ} {g₀ : ℝ × ℝ → ℝ} (hg : Feasible g₀) (hent : FiniteEntropy g₀)
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    ∫ p in unitSquare, xlogx (mix δ g₀ p) ≤ (1 - δ) * ∫ p in unitSquare, xlogx (g₀ p) := by
  rw [← integral_const_mul]
  exact setIntegral_mono_on (finiteEntropy_mix hg hent hδ0 hδ1) (Integrable.const_mul hent _)
    measurableSet_unitSquare fun p hp => xlogx_mix_le_board hg hδ0 hδ1 hp

/-! ### The score term -/

theorem intervalIntegrable_score {g : ℝ × ℝ → ℝ} (hg : Feasible g) :
    IntervalIntegrable (fun s => xlogx (1 - T g s)) volume (-1) 2 := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)]
  refine Measure.integrableOn_of_bounded (M := 1) measure_Ioc_lt_top.ne
    (measurable_xlogx.comp
      (measurable_const.sub (measurable_T hg.measurable))).aestronglyMeasurable ?_
  refine ae_restrict_of_ae ?_
  filter_upwards [hg.capacity] with s hs
  rw [Real.norm_eq_abs]
  exact abs_xlogx_le_one (by linarith) (by linarith [T_nonneg hg.nonneg s])

theorem score_mix_le {δ : ℝ} {g₀ : ℝ × ℝ → ℝ} (hg : Feasible g₀) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    ∫ s in (-1 : ℝ)..2, xlogx (1 - T (mix δ g₀) s) ≤
      (1 - δ) * (∫ s in (-1 : ℝ)..2, xlogx (1 - T g₀ s)) +
        δ * ∫ s in (-1 : ℝ)..2, xlogx (1 - T uniformDensity s) := by
  have h0 := intervalIntegrable_score hg
  have h1 := intervalIntegrable_score feasible_uniformDensity
  have hm := intervalIntegrable_score (feasible_mix hg hδ0 hδ1)
  calc ∫ s in (-1 : ℝ)..2, xlogx (1 - T (mix δ g₀) s)
      ≤ ∫ s in (-1 : ℝ)..2,
          ((1 - δ) * xlogx (1 - T g₀ s) + δ * xlogx (1 - T uniformDensity s)) := by
        refine intervalIntegral.integral_mono_ae (by norm_num) hm
          ((h0.const_mul _).add (h1.const_mul _)) ?_
        filter_upwards [T_mix_ae (δ := δ) hg, hg.capacity] with s hs hcap
        have hu := T_uniformDensity_le s
        have e : 1 - T (mix δ g₀) s
            = (1 - δ) * (1 - T g₀ s) + δ * (1 - T uniformDensity s) := by
          rw [hs]
          ring
        rw [e]
        exact xlogx_mix_le (by linarith) (by linarith) hδ0 hδ1
    _ = (1 - δ) * (∫ s in (-1 : ℝ)..2, xlogx (1 - T g₀ s)) +
          δ * ∫ s in (-1 : ℝ)..2, xlogx (1 - T uniformDensity s) := by
        rw [intervalIntegral.integral_add (h0.const_mul _) (h1.const_mul _),
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]

/-! ### Concavity of `Φ` along the mixture -/

theorem Phi_mix_ge {δ : ℝ} {g₀ : ℝ × ℝ → ℝ} (hg : Feasible g₀) (hent : FiniteEntropy g₀)
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    (1 - δ) * Phi g₀ - δ / 4 ≤ Phi (mix δ g₀) := by
  have hb := board_mix_le hg hent hδ0 hδ1
  have hs := score_mix_le hg hδ0 hδ1
  have hu := Phi_uniformDensity
  have hboard : ∫ p in unitSquare, xlogx (uniformDensity p) = 0 := by
    have : (fun p => xlogx (uniformDensity p)) = fun _ => (0 : ℝ) := by
      funext p
      unfold uniformDensity
      by_cases hp : p ∈ unitSquare <;> simp [hp, xlogx]
    rw [this]
    simp
  unfold Phi at hu ⊢
  rw [hboard] at hu
  have hSu : ∫ s in (-1 : ℝ)..2, xlogx (1 - T uniformDensity s) = -3 / 4 := by linarith
  rw [hSu] at hs
  linarith

end ApproxMix

/-- Near-optimal densities that are bounded below and have slack in the capacity constraint. -/
theorem exists_interior (ε : ℝ) (hε : 0 < ε) :
    ∃ (g : ℝ × ℝ → ℝ) (δ : ℝ), 0 < δ ∧ δ ≤ 1 ∧ Feasible g ∧ FiniteEntropy g ∧
      (∀ p ∈ unitSquare, δ ≤ g p) ∧ (∀ᵐ s : ℝ, T g s ≤ 1 - δ / 2) ∧ V - ε ≤ Phi g := by
  obtain ⟨v, ⟨g₀, hg, hent, rfl⟩, hv⟩ := exists_lt_of_lt_csSup PhiValues_nonempty
    (show V - ε / 2 < sSup PhiValues by
      change V - ε / 2 < V
      linarith)
  have hδ0 : (0 : ℝ) < min 1 (ε / 8) := lt_min one_pos (by linarith)
  have hδ1 : min 1 (ε / 8) ≤ 1 := min_le_left _ _
  have hδε : min 1 (ε / 8) ≤ ε / 8 := min_le_right _ _
  generalize min 1 (ε / 8) = δ at hδ0 hδ1 hδε
  refine ⟨ApproxMix.mix δ g₀, δ, hδ0, hδ1, ApproxMix.feasible_mix hg hδ0.le hδ1,
    ApproxMix.finiteEntropy_mix hg hent hδ0.le hδ1, ApproxMix.le_mix hg hδ1,
    ApproxMix.T_mix_le hg hδ0.le hδ1, ?_⟩
  have h1 := ApproxMix.Phi_mix_ge hg hent hδ0.le hδ1
  have h2 := Phi_le_three hg hent
  have h3 : δ * Phi g₀ ≤ δ * 3 := mul_le_mul_of_nonneg_left h2 hδ0.le
  linarith

end A322859
