import A322859.Lower.Geometry

/-!
Section 3 of the notes, third step: smoothing at the boundary.

A bounded feasible density `c ≤ u ≤ B` with `T u ≤ 1 - η` is replaced by the average `v` of its
wrapped translates `u((x - a) mod 1, (y - c) mod 1)` over `0 ≤ a, c ≤ θ`.  The average is
Lipschitz, keeps the pointwise bounds and the uniform marginals, satisfies `T v ≤ 1 - η/2` for
small `θ`, and loses at most `O(θ)` in `Φ`.

Implementation (everything except `exists_lipschitz` lives in the namespace `ApproxSmooth`):

* `per u (x, y) = u (fract x, fract y)` is the periodic extension;
  `avg θ u p = ∫_{t ∈ [0,1]²} per u (p - θ t)` is the window average (a probability average, so
  Jensen applies directly) and `smooth θ u = 1_{[0,1]²} · avg θ u` is the new density.
* `le_avg`, `avg_le`, `avg_lip` (constant `2B/θ`), `integral_avg_fst`, `integral_avg_snd`:
  bounds, Lipschitz estimate and marginals.
* `board_le`: `∫ φ(avg) ≤ ∫ φ(u)` on the unit square (Jensen, Fubini, periodicity).
* `T_smooth_fbar`: `|T (smooth θ u) s - fbar s| ≤ 3Bθ` for every `s`, where `fbar` is the window
  average of `cutT u η = min (T u) (1 - η)` (equal to `T u` almost everywhere) over the shifts
  `s + θ t₁ - 2 θ t₂`.
* `score_smooth_le`: `∫_{-1}^2 φ(1 - T (smooth θ u)) ≤ ∫_{-1}^2 φ(1 - T u) + (9KB + 4) θ` with
  `K = |log (η/2)| + 2/η`.
-/

namespace A322859.ApproxSmooth

open MeasureTheory Set

/-! ### Generic helpers -/

theorem integrable_of_bdd {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]
    {f : α → ℝ} (hf : Measurable f) {M : ℝ} (hM : ∀ x, |f x| ≤ M) : Integrable f μ :=
  Integrable.of_bound hf.aestronglyMeasurable M (Filter.Eventually.of_forall fun x => by
    rw [Real.norm_eq_abs]; exact hM x)

theorem intervalIntegrable_of_bdd {f : ℝ → ℝ} (hf : Measurable f) {M : ℝ} (hM : ∀ x, |f x| ≤ M)
    (a b : ℝ) : IntervalIntegrable f volume a b := by
  rw [intervalIntegrable_iff]
  have : IsFiniteMeasure (volume.restrict (uIoc a b)) := Real.isFiniteMeasure_restrict_Ioc _ _
  exact integrable_of_bdd hf hM

theorem isProbabilityMeasure_sq : IsProbabilityMeasure (volume.restrict unitSquare) :=
  ⟨by rw [Measure.restrict_apply_univ]; exact volume_unitSquare⟩

attribute [local instance] isProbabilityMeasure_sq

/-! ### The periodic extension -/

theorem fract_mem (p : ℝ × ℝ) : (Int.fract p.1, Int.fract p.2) ∈ unitSquare :=
  ⟨⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩, ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩⟩

/-- The `1`-periodic extension of (the restriction to `[0,1)²` of) `u`. -/
noncomputable def per (u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  u (Int.fract p.1, Int.fract p.2)

theorem measurable_per {u : ℝ × ℝ → ℝ} (hu : Measurable u) : Measurable (per u) :=
  hu.comp ((measurable_fract.comp measurable_fst).prodMk (measurable_fract.comp measurable_snd))

theorem integral_fract_shift (g : ℝ → ℝ) (d : ℝ) :
    ∫ y in (0 : ℝ)..1, g (Int.fract (y - d)) = ∫ y in (0 : ℝ)..1, g y := by
  have hper : Function.Periodic (fun y : ℝ => g (Int.fract y)) 1 := fun y => by
    simp only [Int.fract_add_one]
  have h1 : ∫ y in (0 : ℝ)..1, g (Int.fract (y - d)) = ∫ y in (0 - d)..(1 - d), g (Int.fract y) :=
    intervalIntegral.integral_comp_sub_right (fun y => g (Int.fract y)) d
  have h2 : ∫ y in (0 - d)..(1 - d), g (Int.fract y) = ∫ y in (0 : ℝ)..1, g (Int.fract y) := by
    have h := hper.intervalIntegral_add_eq (0 - d) 0
    rw [show (0 - d) + 1 = 1 - d by ring, zero_add] at h
    exact h
  rw [h1, h2, intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo,
    integral_Ioc_eq_integral_Ioo]
  refine setIntegral_congr_fun measurableSet_Ioo fun y hy => ?_
  rw [Int.fract_eq_self.2 ⟨hy.1.le, hy.2⟩]

theorem setIntegral_fract_shift (g : ℝ → ℝ) (d : ℝ) :
    ∫ y in Icc (0 : ℝ) 1, g (Int.fract (y - d)) = ∫ y in Icc (0 : ℝ) 1, g y := by
  rw [integral_Icc_eq_integral_Ioc, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le zero_le_one, ← intervalIntegral.integral_of_le zero_le_one]
  exact integral_fract_shift g d

/-! ### Null sets -/

theorem ae_fract {P : ℝ → Prop} (h : ∀ᵐ z : ℝ, z ∈ Icc (0 : ℝ) 1 → P z) :
    ∀ᵐ z : ℝ, P (Int.fract z) := by
  have h1 : ∀ n : ℤ, ∀ᵐ z : ℝ, z - n ∈ Icc (0 : ℝ) 1 → P (z - n) := fun n =>
    (measurePreserving_sub_right volume (n : ℝ)).quasiMeasurePreserving.ae h
  filter_upwards [ae_all_iff.2 h1] with z hz
  have h2 := hz ⌊z⌋
  rw [Int.self_sub_floor] at h2
  exact h2 ⟨Int.fract_nonneg z, (Int.fract_lt_one z).le⟩

theorem ae_affine {P : ℝ → Prop} (h : ∀ᵐ z : ℝ, P z) (x : ℝ) {θ : ℝ} (hθ : θ ≠ 0) :
    ∀ᵐ a : ℝ, P (x - θ * a) := by
  have h1 : ∀ᵐ z : ℝ, P (x - z) :=
    (Measure.measurePreserving_sub_left volume x).quasiMeasurePreserving.ae h
  rw [ae_iff] at h1 ⊢
  have h2 := Real.volume_preimage_mul_left hθ {z | ¬ P (x - z)}
  rw [h1, mul_zero] at h2
  exact h2

theorem ae_fst {Q : ℝ → Prop} (h : ∀ᵐ a : ℝ, Q a) : ∀ᵐ t : ℝ × ℝ, Q t.1 :=
  (Measure.quasiMeasurePreserving_fst (μ := (volume : Measure ℝ))
    (ν := (volume : Measure ℝ))).ae h

theorem ae_snd {Q : ℝ → Prop} (h : ∀ᵐ a : ℝ, Q a) : ∀ᵐ t : ℝ × ℝ, Q t.2 :=
  (Measure.quasiMeasurePreserving_snd (μ := (volume : Measure ℝ))
    (ν := (volume : Measure ℝ))).ae h

/-! ### The window average -/

theorem integral_sq_const (r : ℝ) : ∫ _ in unitSquare, r = r := by
  rw [setIntegral_const, volume_real_unitSquare, one_smul]

/-- The average of the wrapped translates of `u` over the window `[0, θ]²`. -/
noncomputable def avg (θ : ℝ) (u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  ∫ t in unitSquare, per u (p.1 - θ * t.1, p.2 - θ * t.2)

section
variable {u : ℝ × ℝ → ℝ} {c B θ : ℝ}

theorem le_per (hlow : ∀ p ∈ unitSquare, c ≤ u p) (p : ℝ × ℝ) : c ≤ per u p :=
  hlow _ (fract_mem p)

theorem per_le (hup : ∀ p ∈ unitSquare, u p ≤ B) (p : ℝ × ℝ) : per u p ≤ B :=
  hup _ (fract_mem p)

theorem abs_per_le (h0 : ∀ p, 0 ≤ u p) (hB : ∀ p, u p ≤ B) (p : ℝ × ℝ) : |per u p| ≤ B := by
  unfold per
  rw [abs_of_nonneg (h0 _)]
  exact hB _

theorem measurable_kernel (hm : Measurable u) (θ : ℝ) :
    Measurable fun q : (ℝ × ℝ) × (ℝ × ℝ) => per u (q.1.1 - θ * q.2.1, q.1.2 - θ * q.2.2) :=
  (measurable_per hm).comp (by fun_prop)

theorem measurable_avg (hm : Measurable u) (θ : ℝ) : Measurable (avg θ u) :=
  ((measurable_kernel hm θ).stronglyMeasurable.integral_prod_right'
    (ν := volume.restrict unitSquare)).measurable

theorem integrable_window (hm : Measurable u) (hB : ∀ p, |per u p| ≤ B) (θ : ℝ) (p : ℝ × ℝ) :
    Integrable (fun t : ℝ × ℝ => per u (p.1 - θ * t.1, p.2 - θ * t.2))
      (volume.restrict unitSquare) :=
  integrable_of_bdd ((measurable_per hm).comp (by fun_prop)) fun _ => hB _

theorem le_avg (hm : Measurable u) (hB : ∀ p, |per u p| ≤ B) (hlow : ∀ p ∈ unitSquare, c ≤ u p)
    (θ : ℝ) (p : ℝ × ℝ) : c ≤ avg θ u p := by
  have h : ∫ _ in unitSquare, c ≤ ∫ t in unitSquare, per u (p.1 - θ * t.1, p.2 - θ * t.2) :=
    integral_mono (integrable_const c) (integrable_window hm hB θ p) fun t => le_per hlow _
  rwa [integral_sq_const] at h

theorem avg_le (hm : Measurable u) (hB : ∀ p, |per u p| ≤ B) (hup : ∀ p ∈ unitSquare, u p ≤ B)
    (θ : ℝ) (p : ℝ × ℝ) : avg θ u p ≤ B := by
  have h : ∫ t in unitSquare, per u (p.1 - θ * t.1, p.2 - θ * t.2) ≤ ∫ _ in unitSquare, B :=
    integral_mono (integrable_window hm hB θ p) (integrable_const B) fun t => per_le hup _
  rwa [integral_sq_const] at h

/-! ### Marginals of the window average -/

theorem integral_avg_snd (hm : Measurable u) (hB : ∀ p, |per u p| ≤ B)
    (hmarg : ∀ᵐ x : ℝ, x ∈ Icc (0 : ℝ) 1 → ∫ y in (0 : ℝ)..1, u (x, y) = 1) (hθ : θ ≠ 0)
    (x : ℝ) : ∫ y in (0 : ℝ)..1, avg θ u (x, y) = 1 := by
  have hfin : IsFiniteMeasure (volume.restrict (uIoc (0 : ℝ) 1)) :=
    Real.isFiniteMeasure_restrict_Ioc _ _
  have hint : Integrable
      (Function.uncurry fun (y : ℝ) (t : ℝ × ℝ) => per u (x - θ * t.1, y - θ * t.2))
      ((volume.restrict (uIoc (0 : ℝ) 1)).prod (volume.restrict unitSquare)) :=
    integrable_of_bdd ((measurable_per hm).comp (by fun_prop)) fun _ => hB _
  have h1 : ∫ y in (0 : ℝ)..1, avg θ u (x, y)
      = ∫ t in unitSquare, ∫ y in (0 : ℝ)..1, per u (x - θ * t.1, y - θ * t.2) :=
    intervalIntegral_integral_swap hint
  rw [h1]
  have h2 : ∀ᵐ t : ℝ × ℝ ∂(volume.restrict unitSquare),
      ∫ y in (0 : ℝ)..1, per u (x - θ * t.1, y - θ * t.2) = 1 := by
    have h3 := ae_fst (ae_affine (ae_fract hmarg) x hθ)
    filter_upwards [ae_restrict_of_ae h3] with t ht
    exact (integral_fract_shift (fun y => u (Int.fract (x - θ * t.1), y)) (θ * t.2)).trans ht
  rw [integral_congr_ae h2, integral_sq_const]

theorem integral_avg_fst (hm : Measurable u) (hB : ∀ p, |per u p| ≤ B)
    (hmarg : ∀ᵐ y : ℝ, y ∈ Icc (0 : ℝ) 1 → ∫ x in (0 : ℝ)..1, u (x, y) = 1) (hθ : θ ≠ 0)
    (y : ℝ) : ∫ x in (0 : ℝ)..1, avg θ u (x, y) = 1 := by
  have hfin : IsFiniteMeasure (volume.restrict (uIoc (0 : ℝ) 1)) :=
    Real.isFiniteMeasure_restrict_Ioc _ _
  have hint : Integrable
      (Function.uncurry fun (x : ℝ) (t : ℝ × ℝ) => per u (x - θ * t.1, y - θ * t.2))
      ((volume.restrict (uIoc (0 : ℝ) 1)).prod (volume.restrict unitSquare)) :=
    integrable_of_bdd ((measurable_per hm).comp (by fun_prop)) fun _ => hB _
  have h1 : ∫ x in (0 : ℝ)..1, avg θ u (x, y)
      = ∫ t in unitSquare, ∫ x in (0 : ℝ)..1, per u (x - θ * t.1, y - θ * t.2) :=
    intervalIntegral_integral_swap hint
  rw [h1]
  have h2 : ∀ᵐ t : ℝ × ℝ ∂(volume.restrict unitSquare),
      ∫ x in (0 : ℝ)..1, per u (x - θ * t.1, y - θ * t.2) = 1 := by
    have h3 := ae_snd (ae_affine (ae_fract hmarg) y hθ)
    filter_upwards [ae_restrict_of_ae h3] with t ht
    exact (integral_fract_shift (fun x => u (x, Int.fract (y - θ * t.2))) (θ * t.1)).trans ht
  rw [integral_congr_ae h2, integral_sq_const]

/-! ### The window average is Lipschitz -/

theorem window_lip {h : ℝ → ℝ} (hm : Measurable h) (hB : ∀ z, |h z| ≤ B) (hθ : 0 < θ)
    (x x' : ℝ) :
    |(∫ a in Icc (0 : ℝ) 1, h (x - θ * a)) - ∫ a in Icc (0 : ℝ) 1, h (x' - θ * a)|
      ≤ 2 * B / θ * |x - x'| := by
  have hI : ∀ a b : ℝ, IntervalIntegrable h volume a b := intervalIntegrable_of_bdd hm hB
  have key : ∀ z : ℝ, ∫ a in Icc (0 : ℝ) 1, h (z - θ * a) = θ⁻¹ * ∫ w in (z - θ)..z, h w := by
    intro z
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
      intervalIntegral.integral_comp_sub_mul h hθ.ne' z]
    simp
  have hb : ∀ a b : ℝ, |∫ w in a..b, h w| ≤ B * |b - a| := by
    intro a b
    have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := b) (C := B)
      (f := h) (fun w _ => by rw [Real.norm_eq_abs]; exact hB w)
    rwa [Real.norm_eq_abs] at h1
  rw [key, key, ← mul_sub,
    intervalIntegral.integral_interval_sub_interval_comm (hI _ _) (hI _ _) (hI _ _),
    abs_mul, abs_of_pos (inv_pos.2 hθ)]
  have b1 := hb (x - θ) (x' - θ)
  have b2 := hb x x'
  rw [show x' - θ - (x - θ) = -(x - x') by ring, abs_neg] at b1
  rw [abs_sub_comm] at b2
  have b3 : |(∫ w in (x - θ)..(x' - θ), h w) - ∫ w in x..x', h w|
      ≤ B * |x - x'| + B * |x - x'| := by
    have c1 := abs_le.1 b1
    have c2 := abs_le.1 b2
    exact abs_le.2 ⟨by linarith, by linarith⟩
  calc θ⁻¹ * |(∫ w in (x - θ)..(x' - θ), h w) - ∫ w in x..x', h w|
      ≤ θ⁻¹ * (B * |x - x'| + B * |x - x'|) :=
        mul_le_mul_of_nonneg_left b3 (inv_pos.2 hθ).le
    _ = 2 * B / θ * |x - x'| := by field_simp; ring

theorem avg_lip_fst (hm : Measurable u) (hB : ∀ p, |per u p| ≤ B) (hθ : 0 < θ) (x x' y : ℝ) :
    |avg θ u (x, y) - avg θ u (x', y)| ≤ 2 * B / θ * |x - x'| := by
  have hint : ∀ z : ℝ, Integrable (fun t : ℝ × ℝ => per u (z - θ * t.1, y - θ * t.2))
      ((volume.restrict (Icc (0 : ℝ) 1)).prod (volume.restrict (Icc (0 : ℝ) 1))) := fun z =>
    integrable_of_bdd ((measurable_per hm).comp (by fun_prop)) fun _ => hB _
  have key : ∀ z : ℝ, avg θ u (z, y)
      = ∫ b in Icc (0 : ℝ) 1, ∫ a in Icc (0 : ℝ) 1, per u (z - θ * a, y - θ * b) := by
    intro z
    have h1 := integral_prod_symm _ (hint z)
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod] at h1
    exact h1
  rw [key, key, ← integral_sub (hint x).integral_prod_right (hint x').integral_prod_right]
  have h2 := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := Icc (0 : ℝ) 1)
    (C := 2 * B / θ * |x - x'|)
    (f := fun b => (∫ a in Icc (0 : ℝ) 1, per u (x - θ * a, y - θ * b))
      - ∫ a in Icc (0 : ℝ) 1, per u (x' - θ * a, y - θ * b)) (by simp)
    (fun b _ => by
      rw [Real.norm_eq_abs]
      exact window_lip (h := fun z => per u (z, y - θ * b))
        ((measurable_per hm).comp (by fun_prop)) (fun z => hB _) hθ x x')
  simpa using h2

theorem avg_lip_snd (hm : Measurable u) (hB : ∀ p, |per u p| ≤ B) (hθ : 0 < θ) (x y y' : ℝ) :
    |avg θ u (x, y) - avg θ u (x, y')| ≤ 2 * B / θ * |y - y'| := by
  have hint : ∀ z : ℝ, Integrable (fun t : ℝ × ℝ => per u (x - θ * t.1, z - θ * t.2))
      ((volume.restrict (Icc (0 : ℝ) 1)).prod (volume.restrict (Icc (0 : ℝ) 1))) := fun z =>
    integrable_of_bdd ((measurable_per hm).comp (by fun_prop)) fun _ => hB _
  have key : ∀ z : ℝ, avg θ u (x, z)
      = ∫ a in Icc (0 : ℝ) 1, ∫ b in Icc (0 : ℝ) 1, per u (x - θ * a, z - θ * b) := by
    intro z
    have h1 := integral_prod _ (hint z)
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod] at h1
    exact h1
  rw [key, key, ← integral_sub (hint y).integral_prod_left (hint y').integral_prod_left]
  have h2 := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := Icc (0 : ℝ) 1)
    (C := 2 * B / θ * |y - y'|)
    (f := fun a => (∫ b in Icc (0 : ℝ) 1, per u (x - θ * a, y - θ * b))
      - ∫ b in Icc (0 : ℝ) 1, per u (x - θ * a, y' - θ * b)) (by simp)
    (fun a _ => by
      rw [Real.norm_eq_abs]
      exact window_lip (h := fun z => per u (x - θ * a, z))
        ((measurable_per hm).comp (by fun_prop)) (fun z => hB _) hθ y y')
  simpa using h2

theorem avg_lip (hm : Measurable u) (hB : ∀ p, |per u p| ≤ B) (hθ : 0 < θ) (p q : ℝ × ℝ) :
    |avg θ u p - avg θ u q| ≤ 2 * B / θ * (|p.1 - q.1| + |p.2 - q.2|) := by
  have h1 := avg_lip_fst hm hB hθ p.1 q.1 p.2
  have h2 := avg_lip_snd hm hB hθ q.1 p.2 q.2
  have h3 : avg θ u p - avg θ u q
      = (avg θ u (p.1, p.2) - avg θ u (q.1, p.2)) + (avg θ u (q.1, p.2) - avg θ u (q.1, q.2)) := by
    ring
  rw [h3, mul_add]
  exact (abs_add_le _ _).trans (add_le_add h1 h2)

/-! ### The board term -/

theorem measurable_xlogx : Measurable xlogx :=
  Real.continuous_mul_log.measurable

theorem xlogx_le_sq {w : ℝ} (hw : 0 ≤ w) : xlogx w ≤ w * w := by
  rcases hw.eq_or_lt with rfl | hpos
  · simp [xlogx]
  · have h := Real.log_le_sub_one_of_pos hpos
    unfold xlogx
    nlinarith

theorem abs_xlogx_le {w : ℝ} (hw : 0 ≤ w) (hB : w ≤ B) : |xlogx w| ≤ 1 + B * B := by
  have h1 := neg_one_le_xlogx hw
  have h2 := xlogx_le_sq hw
  have h3 : w * w ≤ B * B := mul_le_mul hB hB hw (hw.trans hB)
  have h4 : 0 ≤ B * B := mul_self_nonneg B
  exact abs_le.2 ⟨by linarith, by linarith⟩

theorem setIntegral_sq_fract_shift {G : ℝ × ℝ → ℝ} (hG : Measurable G) {M : ℝ}
    (hM : ∀ p, |G p| ≤ M) (d₁ d₂ : ℝ) :
    ∫ p in unitSquare, G (Int.fract (p.1 - d₁), Int.fract (p.2 - d₂))
      = ∫ p in unitSquare, G p := by
  have hI : ∀ {F : ℝ × ℝ → ℝ}, Measurable F → (∀ p, |F p| ≤ M) →
      IntegrableOn F (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) (volume.prod volume) := by
    intro F hF hFM
    rw [IntegrableOn, ← Measure.prod_restrict]
    exact integrable_of_bdd hF hFM
  have e1 : ∫ p in unitSquare, G (Int.fract (p.1 - d₁), Int.fract (p.2 - d₂))
      = ∫ x in Icc (0 : ℝ) 1, ∫ y in Icc (0 : ℝ) 1,
          G (Int.fract (x - d₁), Int.fract (y - d₂)) :=
    setIntegral_prod _ (hI (hG.comp (by fun_prop)) fun p => hM _)
  have e2 : ∫ p in unitSquare, G p = ∫ x in Icc (0 : ℝ) 1, ∫ y in Icc (0 : ℝ) 1, G (x, y) :=
    setIntegral_prod _ (hI hG hM)
  have e3 : ∀ x : ℝ, ∫ y in Icc (0 : ℝ) 1, G (Int.fract (x - d₁), Int.fract (y - d₂))
      = ∫ y in Icc (0 : ℝ) 1, G (Int.fract (x - d₁), y) := fun x =>
    setIntegral_fract_shift (fun y => G (Int.fract (x - d₁), y)) d₂
  rw [e1, e2]
  simp_rw [e3]
  exact setIntegral_fract_shift (fun x => ∫ y in Icc (0 : ℝ) 1, G (x, y)) d₁

theorem board_le (hm : Measurable u) (h0 : ∀ p, 0 ≤ u p) (hB : ∀ p, u p ≤ B) (θ : ℝ) :
    ∫ p in unitSquare, xlogx (avg θ u p) ≤ ∫ p in unitSquare, xlogx (u p) := by
  have hper := abs_per_le h0 hB
  have hxl : ∀ p, |xlogx (u p)| ≤ 1 + B * B := fun p => abs_xlogx_le (h0 p) (hB p)
  -- Jensen, pointwise
  have hJ : ∀ p, xlogx (avg θ u p)
      ≤ ∫ t in unitSquare, xlogx (per u (p.1 - θ * t.1, p.2 - θ * t.2)) := by
    intro p
    have hconv : ConvexOn ℝ (Ici (0 : ℝ)) xlogx := Real.convexOn_mul_log
    have hcont : ContinuousOn xlogx (Ici (0 : ℝ)) := Real.continuous_mul_log.continuousOn
    exact hconv.map_integral_le hcont isClosed_Ici
      (Filter.Eventually.of_forall fun t => h0 _) (integrable_window hm hper θ p)
      (integrable_of_bdd (measurable_xlogx.comp ((measurable_per hm).comp (by fun_prop)))
        fun t => hxl _)
  have hint : Integrable
      (Function.uncurry fun (p t : ℝ × ℝ) => xlogx (per u (p.1 - θ * t.1, p.2 - θ * t.2)))
      ((volume.restrict unitSquare).prod (volume.restrict unitSquare)) :=
    integrable_of_bdd (measurable_xlogx.comp (measurable_kernel hm θ)) fun _ => hxl _
  have h1 : ∫ p in unitSquare, xlogx (avg θ u p)
      ≤ ∫ p in unitSquare, ∫ t in unitSquare,
          xlogx (per u (p.1 - θ * t.1, p.2 - θ * t.2)) := by
    refine integral_mono ?_ hint.integral_prod_left hJ
    exact integrable_of_bdd (measurable_xlogx.comp (measurable_avg hm θ)) fun p =>
      abs_xlogx_le (le_avg hm hper (c := 0) (fun p _ => h0 p) θ p)
        (avg_le hm hper (fun p _ => hB p) θ p)
  have h2 : ∫ p in unitSquare, ∫ t in unitSquare,
        xlogx (per u (p.1 - θ * t.1, p.2 - θ * t.2))
      = ∫ t in unitSquare, ∫ p in unitSquare,
        xlogx (per u (p.1 - θ * t.1, p.2 - θ * t.2)) :=
    integral_integral_swap hint
  have h3 : ∀ t : ℝ × ℝ, ∫ p in unitSquare, xlogx (per u (p.1 - θ * t.1, p.2 - θ * t.2))
      = ∫ p in unitSquare, xlogx (u p) := fun t =>
    setIntegral_sq_fract_shift (G := fun p => xlogx (u p)) (measurable_xlogx.comp hm) hxl
      (θ * t.1) (θ * t.2)
  rw [h2] at h1
  simp_rw [h3] at h1
  rwa [integral_sq_const] at h1

/-! ### The score density of the smoothed function -/

/-- The smoothed density: the window average, cut off outside the unit square. -/
noncomputable def smooth (θ : ℝ) (u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  uniformDensity p * avg θ u p

theorem smooth_of_mem {p : ℝ × ℝ} (hp : p ∈ unitSquare) : smooth θ u p = avg θ u p := by
  rw [smooth, uniformDensity_of_mem hp, one_mul]

theorem smooth_of_notMem {p : ℝ × ℝ} (hp : p ∉ unitSquare) : smooth θ u p = 0 := by
  simp [smooth, uniformDensity, hp]

theorem measurable_uniformDensity : Measurable uniformDensity :=
  measurable_const.indicator measurableSet_unitSquare

theorem measurable_smooth (hm : Measurable u) (θ : ℝ) : Measurable (smooth θ u) :=
  measurable_uniformDensity.mul (measurable_avg hm θ)

theorem integral_indicator_Icc_le {a b p q : ℝ} (hab : a ≤ b) (hpq : p ≤ q) :
    ∫ x in a..b, (Icc p q).indicator (fun _ => (1 : ℝ)) x ≤ q - p := by
  rw [intervalIntegral.integral_of_le hab, setIntegral_indicator measurableSet_Icc,
    setIntegral_const, smul_eq_mul, mul_one]
  calc volume.real (Ioc a b ∩ Icc p q) ≤ volume.real (Icc p q) :=
        measureReal_mono inter_subset_right (by simp)
    _ = q - p := Real.volume_real_Icc_of_le hpq

theorem integral_indicator_half_le {a b p q : ℝ} (s : ℝ) (hab : a ≤ b) (hpq : p ≤ q) :
    ∫ x in a..b, (Icc p q).indicator (fun _ => (1 : ℝ)) ((s + x) / 2) ≤ 2 * (q - p) := by
  have h : ∀ x : ℝ, (Icc p q).indicator (fun _ => (1 : ℝ)) ((s + x) / 2)
      = (Icc (2 * p - s) (2 * q - s)).indicator (fun _ => (1 : ℝ)) x := by
    intro x
    by_cases hx : (s + x) / 2 ∈ Icc p q
    · rw [indicator_of_mem hx,
        indicator_of_mem (show x ∈ Icc (2 * p - s) (2 * q - s) from
          ⟨by linarith [hx.1], by linarith [hx.2]⟩)]
    · rw [indicator_of_notMem hx,
        indicator_of_notMem (fun h' : x ∈ Icc (2 * p - s) (2 * q - s) =>
          hx ⟨by linarith [h'.1], by linarith [h'.2]⟩)]
  simp_rw [h]
  calc ∫ x in a..b, (Icc (2 * p - s) (2 * q - s)).indicator (fun _ => (1 : ℝ)) x
      ≤ (2 * q - s) - (2 * p - s) := integral_indicator_Icc_le hab (by linarith)
    _ = 2 * (q - p) := by ring

theorem window_pointwise (hsupp : ∀ p, p ∉ unitSquare → u p = 0) (h0 : ∀ p, 0 ≤ u p)
    (hB : ∀ p, u p ≤ B) {x y a b : ℝ} (hx : a < x) (hx1 : x < 1) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    |uniformDensity (x, y) * per u (x - a, y - b) - u (x - a, y - b)|
      ≤ B * ((Icc (0 : ℝ) b).indicator (fun _ => (1 : ℝ)) y
          + (Icc (1 : ℝ) (1 + b)).indicator (fun _ => (1 : ℝ)) y) := by
  have hB0 : 0 ≤ B := (h0 (0, 0)).trans (hB _)
  have hi1 : 0 ≤ (Icc (0 : ℝ) b).indicator (fun _ => (1 : ℝ)) y :=
    indicator_nonneg (fun _ _ => zero_le_one) _
  have hi2 : 0 ≤ (Icc (1 : ℝ) (1 + b)).indicator (fun _ => (1 : ℝ)) y :=
    indicator_nonneg (fun _ _ => zero_le_one) _
  have hgen : |uniformDensity (x, y) * per u (x - a, y - b) - u (x - a, y - b)| ≤ B := by
    have hα0 : 0 ≤ uniformDensity (x, y) * per u (x - a, y - b) :=
      mul_nonneg (uniformDensity_nonneg _) (h0 _)
    have hαB : uniformDensity (x, y) * per u (x - a, y - b) ≤ B :=
      (mul_le_of_le_one_left (h0 _) (uniformDensity_le_one _)).trans (hB _)
    have h3 := h0 (x - a, y - b)
    have h4 := hB (x - a, y - b)
    exact abs_le.2 ⟨by linarith, by linarith⟩
  by_cases h1 : y ∈ Icc (0 : ℝ) b
  · rw [indicator_of_mem h1]
    nlinarith
  by_cases h2 : y ∈ Icc (1 : ℝ) (1 + b)
  · rw [indicator_of_mem h2]
    nlinarith
  rw [indicator_of_notMem h1, indicator_of_notMem h2, add_zero, mul_zero]
  have hzero : uniformDensity (x, y) * per u (x - a, y - b) = u (x - a, y - b) := by
    rw [mem_Icc, not_and_or, not_le, not_le] at h1 h2
    by_cases hy0 : y < 0
    · have hns : (x, y) ∉ unitSquare := fun h => by
        have h5 : 0 ≤ y := h.2.1
        linarith
      have hns' : (x - a, y - b) ∉ unitSquare := fun h => by
        have h5 : 0 ≤ y - b := h.2.1
        linarith
      rw [hsupp _ hns']
      simp [uniformDensity, hns]
    · have hyb : b < y := by
        rcases h1 with h | h
        · exact absurd h hy0
        · exact h
      by_cases hy1 : y < 1
      · have hs : (x, y) ∈ unitSquare := ⟨⟨by linarith, hx1.le⟩, ⟨by linarith, hy1.le⟩⟩
        rw [uniformDensity_of_mem hs, one_mul]
        show u (Int.fract (x - a), Int.fract (y - b)) = u (x - a, y - b)
        rw [Int.fract_eq_self.2 ⟨by linarith, by linarith⟩,
          Int.fract_eq_self.2 ⟨by linarith, by linarith⟩]
      · have hy1b : 1 + b < y := by
          rcases h2 with h | h
          · exact absurd h hy1
          · exact h
        have hns : (x, y) ∉ unitSquare := fun h => by
          have h5 : y ≤ 1 := h.2.2
          linarith
        have hns' : (x - a, y - b) ∉ unitSquare := fun h => by
          have h5 : y - b ≤ 1 := h.2.2
          linarith
        rw [hsupp _ hns']
        simp [uniformDensity, hns]
  rw [hzero, sub_self, abs_zero]

theorem compare_abstract {α β : ℝ → ℝ} (hαm : Measurable α) (hβm : Measurable β)
    (hα : ∀ x, |α x| ≤ B) (hβ : ∀ x, |β x| ≤ B) {a E : ℝ} (ha : 0 ≤ a)
    (hE : |∫ x in a..1, (α x - β x)| ≤ E) :
    |(∫ x in (0 : ℝ)..1, α x) - ∫ x in a..(1 + a), β x| ≤ 2 * B * a + E := by
  have hαI := intervalIntegrable_of_bdd hαm hα
  have hβI := intervalIntegrable_of_bdd hβm hβ
  have e1 : ∫ x in (0 : ℝ)..1, α x = (∫ x in (0 : ℝ)..a, α x) + ∫ x in a..1, α x :=
    (intervalIntegral.integral_add_adjacent_intervals (hαI _ _) (hαI _ _)).symm
  have e2 : ∫ x in a..(1 + a), β x = (∫ x in a..1, β x) + ∫ x in (1 : ℝ)..(1 + a), β x :=
    (intervalIntegral.integral_add_adjacent_intervals (hβI _ _) (hβI _ _)).symm
  have e3 : ∫ x in a..1, (α x - β x) = (∫ x in a..1, α x) - ∫ x in a..1, β x :=
    intervalIntegral.integral_sub (hαI _ _) (hβI _ _)
  have b1 : |∫ x in (0 : ℝ)..a, α x| ≤ B * a := by
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := a) (C := B)
      (f := α) (fun x _ => by rw [Real.norm_eq_abs]; exact hα x)
    rwa [Real.norm_eq_abs, sub_zero, abs_of_nonneg ha] at h
  have b2 : |∫ x in (1 : ℝ)..(1 + a), β x| ≤ B * a := by
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := 1) (b := 1 + a) (C := B)
      (f := β) (fun x _ => by rw [Real.norm_eq_abs]; exact hβ x)
    rwa [Real.norm_eq_abs, add_sub_cancel_left, abs_of_nonneg ha] at h
  rw [e1, e2]
  rw [e3] at hE
  have c1 := abs_le.1 b1
  have c2 := abs_le.1 b2
  have c3 := abs_le.1 hE
  exact abs_le.2 ⟨by linarith, by linarith⟩

theorem T_window_compare (hm : Measurable u) (hsupp : ∀ p, p ∉ unitSquare → u p = 0)
    (h0 : ∀ p, 0 ≤ u p) (hB : ∀ p, u p ≤ B) (s : ℝ) {a b : ℝ} (ha : 0 ≤ a) (ha1 : a ≤ 1)
    (hb : 0 ≤ b) :
    |(1 / 2) * (∫ x in (0 : ℝ)..1,
          uniformDensity (x, (s + x) / 2) * per u (x - a, (s + x) / 2 - b))
        - T u (s + a - 2 * b)| ≤ B * (a + 2 * b) := by
  have hB0 : 0 ≤ B := (h0 (0, 0)).trans (hB _)
  have hαm : Measurable fun x : ℝ =>
      uniformDensity (x, (s + x) / 2) * per u (x - a, (s + x) / 2 - b) :=
    (measurable_uniformDensity.comp (by fun_prop)).mul ((measurable_per hm).comp (by fun_prop))
  have hβm : Measurable fun x : ℝ => u (x - a, (s + x) / 2 - b) := hm.comp (by fun_prop)
  have hα : ∀ x : ℝ, |uniformDensity (x, (s + x) / 2) * per u (x - a, (s + x) / 2 - b)| ≤ B := by
    intro x
    have hnn : 0 ≤ uniformDensity (x, (s + x) / 2) * per u (x - a, (s + x) / 2 - b) :=
      mul_nonneg (uniformDensity_nonneg _) (h0 _)
    rw [abs_of_nonneg hnn]
    exact (mul_le_of_le_one_left (h0 _) (uniformDensity_le_one _)).trans (hB _)
  have hβ : ∀ x : ℝ, |u (x - a, (s + x) / 2 - b)| ≤ B := fun x => by
    rw [abs_of_nonneg (h0 _)]
    exact hB _
  have hT : T u (s + a - 2 * b) = (1 / 2) * ∫ x in a..(1 + a), u (x - a, (s + x) / 2 - b) := by
    have h := intervalIntegral.integral_comp_sub_right (a := a) (b := 1 + a)
      (fun x' => u (x', (s + a - 2 * b + x') / 2)) a
    rw [sub_self, add_sub_cancel_right] at h
    unfold T
    rw [← h]
    congr 1
    refine intervalIntegral.integral_congr fun x _ => ?_
    show u (x - a, (s + a - 2 * b + (x - a)) / 2) = u (x - a, (s + x) / 2 - b)
    rw [show (s + a - 2 * b + (x - a)) / 2 = (s + x) / 2 - b by ring]
  have hE : |∫ x in a..1, (uniformDensity (x, (s + x) / 2) * per u (x - a, (s + x) / 2 - b)
      - u (x - a, (s + x) / 2 - b))| ≤ B * (4 * b) := by
    have hδI : IntervalIntegrable (fun x : ℝ =>
        |uniformDensity (x, (s + x) / 2) * per u (x - a, (s + x) / 2 - b)
          - u (x - a, (s + x) / 2 - b)|) volume a 1 :=
      intervalIntegrable_of_bdd (continuous_abs.measurable.comp (hαm.sub hβm))
      (M := B + B) (fun x => by
        show |(|uniformDensity (x, (s + x) / 2) * per u (x - a, (s + x) / 2 - b)
          - u (x - a, (s + x) / 2 - b)|)| ≤ B + B
        rw [abs_abs]
        have c1 := abs_le.1 (hα x)
        have c2 := abs_le.1 (hβ x)
        exact abs_le.2 ⟨by linarith, by linarith⟩) a 1
    have hi : ∀ p q : ℝ, IntervalIntegrable
        (fun x : ℝ => (Icc p q).indicator (fun _ => (1 : ℝ)) ((s + x) / 2)) volume a 1 :=
      fun p q => intervalIntegrable_of_bdd
        ((measurable_const.indicator measurableSet_Icc).comp (by fun_prop)) (M := 1)
        (fun x => by
          show |(Icc p q).indicator (fun _ => (1 : ℝ)) ((s + x) / 2)| ≤ 1
          by_cases hx : (s + x) / 2 ∈ Icc p q
          · rw [indicator_of_mem hx, abs_one]
          · rw [indicator_of_notMem hx, abs_zero]
            exact zero_le_one) a 1
    have hgI : IntervalIntegrable (fun x : ℝ =>
        B * ((Icc (0 : ℝ) b).indicator (fun _ => (1 : ℝ)) ((s + x) / 2)
          + (Icc (1 : ℝ) (1 + b)).indicator (fun _ => (1 : ℝ)) ((s + x) / 2))) volume a 1 :=
      ((hi _ _).add (hi _ _)).const_mul B
    refine (intervalIntegral.abs_integral_le_integral_abs ha1).trans ?_
    refine (intervalIntegral.integral_mono_on_of_le_Ioo ha1 hδI hgI fun x hx =>
      window_pointwise hsupp h0 hB hx.1 hx.2 ha hb).trans ?_
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add (hi _ _) (hi _ _)]
    have k1 := integral_indicator_half_le (p := 0) (q := b) s ha1 hb
    have k2 := integral_indicator_half_le (p := 1) (q := 1 + b) s ha1 (by linarith)
    have k3 : (∫ x in a..1, (Icc (0 : ℝ) b).indicator (fun _ => (1 : ℝ)) ((s + x) / 2))
        + ∫ x in a..1, (Icc (1 : ℝ) (1 + b)).indicator (fun _ => (1 : ℝ)) ((s + x) / 2)
        ≤ 4 * b := by linarith
    exact mul_le_mul_of_nonneg_left k3 hB0
  have h := compare_abstract hαm hβm hα hβ ha hE
  rw [hT, ← mul_sub, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  calc (1 / 2 : ℝ) * |(∫ x in (0 : ℝ)..1,
          uniformDensity (x, (s + x) / 2) * per u (x - a, (s + x) / 2 - b))
        - ∫ x in a..(1 + a), u (x - a, (s + x) / 2 - b)|
      ≤ (1 / 2) * (2 * B * a + B * (4 * b)) := mul_le_mul_of_nonneg_left h (by norm_num)
    _ = B * (a + 2 * b) := by ring

theorem integrable_T_kernel (hm : Measurable u) (h0 : ∀ p, 0 ≤ u p) (hB : ∀ p, u p ≤ B)
    (θ s : ℝ) :
    Integrable (Function.uncurry fun (x : ℝ) (t : ℝ × ℝ) =>
        uniformDensity (x, (s + x) / 2) * per u (x - θ * t.1, (s + x) / 2 - θ * t.2))
      ((volume.restrict (Ioc (0 : ℝ) 1)).prod (volume.restrict unitSquare)) := by
  refine integrable_of_bdd (M := B)
    ((measurable_uniformDensity.comp (by fun_prop)).mul ((measurable_per hm).comp (by fun_prop)))
    fun q => ?_
  have hnn : 0 ≤ uniformDensity (q.1, (s + q.1) / 2)
      * per u (q.1 - θ * q.2.1, (s + q.1) / 2 - θ * q.2.2) :=
    mul_nonneg (uniformDensity_nonneg _) (h0 _)
  show |uniformDensity (q.1, (s + q.1) / 2)
      * per u (q.1 - θ * q.2.1, (s + q.1) / 2 - θ * q.2.2)| ≤ B
  rw [abs_of_nonneg hnn]
  exact (mul_le_of_le_one_left (h0 _) (uniformDensity_le_one _)).trans (hB _)

theorem T_smooth_eq (hm : Measurable u) (h0 : ∀ p, 0 ≤ u p) (hB : ∀ p, u p ≤ B) (θ s : ℝ) :
    T (smooth θ u) s = ∫ t in unitSquare, (1 / 2) * ∫ x in Ioc (0 : ℝ) 1,
      uniformDensity (x, (s + x) / 2) * per u (x - θ * t.1, (s + x) / 2 - θ * t.2) := by
  have h1 : ∫ x in Ioc (0 : ℝ) 1, smooth θ u (x, (s + x) / 2)
      = ∫ x in Ioc (0 : ℝ) 1, ∫ t in unitSquare,
          uniformDensity (x, (s + x) / 2) * per u (x - θ * t.1, (s + x) / 2 - θ * t.2) := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    exact (integral_const_mul _ _).symm
  unfold T
  rw [intervalIntegral.integral_of_le zero_le_one, h1,
    integral_integral_swap (integrable_T_kernel hm h0 hB θ s), integral_const_mul]

theorem T_smooth_sub_le (hm : Measurable u) (hsupp : ∀ p, p ∉ unitSquare → u p = 0)
    (h0 : ∀ p, 0 ≤ u p) (hB : ∀ p, u p ≤ B) (hθ : 0 ≤ θ) (hθ1 : θ ≤ 1) (s : ℝ) :
    |T (smooth θ u) s - ∫ t in unitSquare, T u (s + θ * t.1 - 2 * (θ * t.2))| ≤ 3 * B * θ := by
  have hB0 : 0 ≤ B := (h0 (0, 0)).trans (hB _)
  have hA : Integrable (fun t : ℝ × ℝ => (1 / 2) * ∫ x in Ioc (0 : ℝ) 1,
      uniformDensity (x, (s + x) / 2) * per u (x - θ * t.1, (s + x) / 2 - θ * t.2))
      (volume.restrict unitSquare) :=
    (integrable_T_kernel hm h0 hB θ s).integral_prod_right.const_mul (1 / 2)
  have hD : Integrable (fun t : ℝ × ℝ => T u (s + θ * t.1 - 2 * (θ * t.2)))
      (volume.restrict unitSquare) :=
    integrable_of_bdd ((measurable_T hm).comp (by fun_prop)) fun t =>
      abs_T_le (B := B) (fun p => by rw [abs_of_nonneg (h0 p)]; exact hB p) _
  rw [T_smooth_eq hm h0 hB θ s, ← integral_sub hA hD]
  have h := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := unitSquare)
    (C := 3 * B * θ)
    (f := fun t : ℝ × ℝ => (1 / 2) * (∫ x in Ioc (0 : ℝ) 1,
      uniformDensity (x, (s + x) / 2) * per u (x - θ * t.1, (s + x) / 2 - θ * t.2))
      - T u (s + θ * t.1 - 2 * (θ * t.2)))
    (by rw [volume_unitSquare]; exact ENNReal.one_lt_top)
    (fun t ht => by
      have ht1 : 0 ≤ t.1 ∧ t.1 ≤ 1 := ht.1
      have ht2 : 0 ≤ t.2 ∧ t.2 ≤ 1 := ht.2
      have ha : 0 ≤ θ * t.1 := mul_nonneg hθ ht1.1
      have ha' : θ * t.1 ≤ θ := mul_le_of_le_one_right hθ ht1.2
      have hb : 0 ≤ θ * t.2 := mul_nonneg hθ ht2.1
      have hb' : θ * t.2 ≤ θ := mul_le_of_le_one_right hθ ht2.2
      have hc := T_window_compare hm hsupp h0 hB s ha (ha'.trans hθ1) hb
      rw [intervalIntegral.integral_of_le zero_le_one] at hc
      rw [Real.norm_eq_abs]
      refine hc.trans ?_
      calc B * (θ * t.1 + 2 * (θ * t.2)) ≤ B * (3 * θ) :=
            mul_le_mul_of_nonneg_left (by linarith) hB0
        _ = 3 * B * θ := by ring)
  rw [volume_real_unitSquare, mul_one, Real.norm_eq_abs] at h
  exact h

/-! ### The window average of the score density -/

variable {η : ℝ}

/-- `T u`, cut at the level `1 - η` (equal to `T u` almost everywhere). -/
noncomputable def cutT (u : ℝ × ℝ → ℝ) (η : ℝ) (s : ℝ) : ℝ :=
  min (T u s) (1 - η)

/-- The window average of the (cut) score density of `u`. -/
noncomputable def fbar (θ η : ℝ) (u : ℝ × ℝ → ℝ) (s : ℝ) : ℝ :=
  ∫ t in unitSquare, cutT u η (s + θ * t.1 - 2 * (θ * t.2))

theorem measurable_cutT (hm : Measurable u) (η : ℝ) : Measurable (cutT u η) :=
  (measurable_T hm).min measurable_const

theorem cutT_nonneg (h0 : ∀ p, 0 ≤ u p) (hη1 : η ≤ 1) (s : ℝ) : 0 ≤ cutT u η s :=
  le_min (T_nonneg h0 s) (by linarith)

theorem cutT_le (u : ℝ × ℝ → ℝ) (η s : ℝ) : cutT u η s ≤ 1 - η :=
  min_le_right _ _

theorem ae_cutT_eq (hcap : ∀ᵐ s : ℝ, T u s ≤ 1 - η) : ∀ᵐ s : ℝ, cutT u η s = T u s := by
  filter_upwards [hcap] with s hs
  exact min_eq_left hs

theorem ae_cutT_window (hm : Measurable u) (hcap : ∀ᵐ s : ℝ, T u s ≤ 1 - η) (hθ : θ ≠ 0)
    (s : ℝ) : ∀ᵐ t : ℝ × ℝ,
      cutT u η (s + θ * t.1 - 2 * (θ * t.2)) = T u (s + θ * t.1 - 2 * (θ * t.2)) := by
  have hset : MeasurableSet {t : ℝ × ℝ |
      cutT u η (s + θ * t.1 - 2 * (θ * t.2)) = T u (s + θ * t.1 - 2 * (θ * t.2))} :=
    measurableSet_eq_fun ((measurable_cutT hm η).comp (by fun_prop))
      ((measurable_T hm).comp (by fun_prop))
  rw [Measure.volume_eq_prod]
  refine (Measure.ae_prod_iff_ae_ae hset).2 (Filter.Eventually.of_forall fun t₁ => ?_)
  have h := ae_affine (ae_cutT_eq hcap) (s + θ * t₁) (θ := 2 * θ) (mul_ne_zero two_ne_zero hθ)
  filter_upwards [h] with a ha
  rw [mul_assoc] at ha
  exact ha

theorem abs_cutT_le (h0 : ∀ p, 0 ≤ u p) (hη : 0 ≤ η) (hη1 : η ≤ 1) (s : ℝ) :
    |cutT u η s| ≤ 1 := by
  rw [abs_of_nonneg (cutT_nonneg h0 hη1 s)]
  exact (cutT_le u η s).trans (by linarith)

theorem integrable_cut_window (hm : Measurable u) (h0 : ∀ p, 0 ≤ u p) (hη : 0 ≤ η)
    (hη1 : η ≤ 1) (θ s : ℝ) :
    Integrable (fun t : ℝ × ℝ => cutT u η (s + θ * t.1 - 2 * (θ * t.2)))
      (volume.restrict unitSquare) :=
  integrable_of_bdd ((measurable_cutT hm η).comp (by fun_prop)) fun _ =>
    abs_cutT_le h0 hη hη1 _

theorem measurable_fbar (hm : Measurable u) (θ η : ℝ) : Measurable (fbar θ η u) :=
  (((measurable_cutT hm η).comp
    (by fun_prop : Measurable fun q : ℝ × (ℝ × ℝ) =>
      q.1 + θ * q.2.1 - 2 * (θ * q.2.2))).stronglyMeasurable.integral_prod_right'
    (ν := volume.restrict unitSquare)).measurable

theorem fbar_nonneg (h0 : ∀ p, 0 ≤ u p) (hη1 : η ≤ 1) (θ s : ℝ) : 0 ≤ fbar θ η u s :=
  integral_nonneg fun _ => cutT_nonneg h0 hη1 _

theorem fbar_le (hm : Measurable u) (h0 : ∀ p, 0 ≤ u p) (hη : 0 ≤ η) (hη1 : η ≤ 1)
    (θ s : ℝ) : fbar θ η u s ≤ 1 - η := by
  have h : ∫ t in unitSquare, cutT u η (s + θ * t.1 - 2 * (θ * t.2))
      ≤ ∫ _ in unitSquare, (1 - η) :=
    integral_mono (integrable_cut_window hm h0 hη hη1 θ s) (integrable_const _) fun t =>
      cutT_le u η _
  rwa [integral_sq_const] at h

theorem T_smooth_fbar (hm : Measurable u) (hsupp : ∀ p, p ∉ unitSquare → u p = 0)
    (h0 : ∀ p, 0 ≤ u p) (hB : ∀ p, u p ≤ B) (hcap : ∀ᵐ s : ℝ, T u s ≤ 1 - η) (hθ : 0 < θ)
    (hθ1 : θ ≤ 1) (s : ℝ) : |T (smooth θ u) s - fbar θ η u s| ≤ 3 * B * θ := by
  have e : fbar θ η u s = ∫ t in unitSquare, T u (s + θ * t.1 - 2 * (θ * t.2)) :=
    integral_congr_ae (ae_restrict_of_ae (ae_cutT_window hm hcap hθ.ne' s))
  rw [e]
  exact T_smooth_sub_le hm hsupp h0 hB hθ.le hθ1 s

/-! ### The score term -/

theorem abs_xlogx_le_one {w : ℝ} (hw0 : 0 ≤ w) (hw1 : w ≤ 1) : |xlogx w| ≤ 1 := by
  have h1 := neg_one_le_xlogx hw0
  have h2 : xlogx w ≤ 0 := mul_nonpos_iff.2 (Or.inl ⟨hw0, Real.log_nonpos hw0 hw1⟩)
  exact abs_le.2 ⟨h1, by linarith⟩

theorem xlogx_sub_le {m a b : ℝ} (hm : 0 < m) (ha : m ≤ a) (ha1 : a ≤ 1) (hb : m ≤ b)
    (hb1 : b ≤ 1) : xlogx a - xlogx b ≤ (|Real.log m| + 1 / m) * |a - b| := by
  have ha0 : 0 < a := hm.trans_le ha
  have hb0 : 0 < b := hm.trans_le hb
  have h1 : (a - b) * Real.log b ≤ |Real.log m| * |a - b| := by
    have hlb : Real.log b ≤ 0 := Real.log_nonpos hb0.le hb1
    have hlm : Real.log m ≤ Real.log b := Real.log_le_log hm hb
    have hlogb : |Real.log b| ≤ |Real.log m| := by
      rw [abs_of_nonpos hlb, abs_of_nonpos (hlm.trans hlb)]
      linarith
    calc (a - b) * Real.log b ≤ |(a - b) * Real.log b| := le_abs_self _
      _ = |a - b| * |Real.log b| := abs_mul _ _
      _ ≤ |a - b| * |Real.log m| := mul_le_mul_of_nonneg_left hlogb (abs_nonneg _)
      _ = |Real.log m| * |a - b| := mul_comm _ _
  have h2 : a * (Real.log a - Real.log b) ≤ 1 / m * |a - b| := by
    have h3 : Real.log a - Real.log b ≤ (a - b) / b := by
      rw [← Real.log_div ha0.ne' hb0.ne']
      have h4 := Real.log_le_sub_one_of_pos (div_pos ha0 hb0)
      calc Real.log (a / b) ≤ a / b - 1 := h4
        _ = (a - b) / b := by field_simp
    have h5 : a / b ≤ 1 / m := by
      rw [div_le_div_iff₀ hb0 hm]
      nlinarith
    calc a * (Real.log a - Real.log b) ≤ a * ((a - b) / b) :=
          mul_le_mul_of_nonneg_left h3 ha0.le
      _ = (a / b) * (a - b) := by field_simp
      _ ≤ (a / b) * |a - b| := mul_le_mul_of_nonneg_left (le_abs_self _) (div_pos ha0 hb0).le
      _ ≤ 1 / m * |a - b| := mul_le_mul_of_nonneg_right h5 (abs_nonneg _)
  have h6 : xlogx a - xlogx b = (a - b) * Real.log b + a * (Real.log a - Real.log b) := by
    unfold xlogx
    ring
  rw [h6, add_mul]
  linarith

theorem integral_shift_le {ψ : ℝ → ℝ} (hψm : Measurable ψ) (hψ : ∀ r, |ψ r| ≤ 1) (a b d : ℝ) :
    ∫ r in (a + d)..(b + d), ψ r ≤ (∫ r in a..b, ψ r) + 2 * |d| := by
  have hI := intervalIntegrable_of_bdd hψm hψ
  have e : ∫ r in (a + d)..(b + d), ψ r
      = (∫ r in (a + d)..a, ψ r) + (∫ r in a..b, ψ r) + ∫ r in b..(b + d), ψ r := by
    rw [intervalIntegral.integral_add_adjacent_intervals (hI _ _) (hI _ _),
      intervalIntegral.integral_add_adjacent_intervals (hI _ _) (hI _ _)]
  have hb : ∀ p q : ℝ, |∫ r in p..q, ψ r| ≤ |q - p| := by
    intro p q
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := p) (b := q) (C := 1)
      (f := ψ) (fun r _ => by rw [Real.norm_eq_abs]; exact hψ r)
    rwa [Real.norm_eq_abs, one_mul] at h
  have b1 := hb (a + d) a
  have b2 := hb b (b + d)
  rw [show a - (a + d) = -d by ring, abs_neg] at b1
  rw [add_sub_cancel_left] at b2
  have c1 := (abs_le.1 b1).2
  have c2 := (abs_le.1 b2).2
  rw [e]
  linarith

theorem measurable_psi (hm : Measurable u) (η : ℝ) :
    Measurable fun r : ℝ => xlogx (1 - cutT u η r) :=
  measurable_xlogx.comp (measurable_const.sub (measurable_cutT hm η))

theorem abs_psi_le (h0 : ∀ p, 0 ≤ u p) (hη : 0 ≤ η) (hη1 : η ≤ 1) (r : ℝ) :
    |xlogx (1 - cutT u η r)| ≤ 1 :=
  abs_xlogx_le_one (by have := cutT_le u η r; linarith) (by have := cutT_nonneg h0 hη1 r; linarith)

theorem xlogx_fbar_le (hm : Measurable u) (h0 : ∀ p, 0 ≤ u p) (hη : 0 ≤ η) (hη1 : η ≤ 1)
    (θ s : ℝ) :
    xlogx (1 - fbar θ η u s)
      ≤ ∫ t in unitSquare, xlogx (1 - cutT u η (s + θ * t.1 - 2 * (θ * t.2))) := by
  have hconv : ConvexOn ℝ (Ici (0 : ℝ)) xlogx := Real.convexOn_mul_log
  have hcont : ContinuousOn xlogx (Ici (0 : ℝ)) := Real.continuous_mul_log.continuousOn
  have hI := integrable_cut_window hm h0 hη hη1 θ s
  have hint1 : Integrable (fun t : ℝ × ℝ => 1 - cutT u η (s + θ * t.1 - 2 * (θ * t.2)))
      (volume.restrict unitSquare) := (integrable_const 1).sub hI
  have e : ∫ t in unitSquare, (1 - cutT u η (s + θ * t.1 - 2 * (θ * t.2)))
      = 1 - fbar θ η u s := by
    rw [integral_sub (integrable_const 1) hI, integral_sq_const]
    rfl
  rw [← e]
  exact hconv.map_integral_le hcont isClosed_Ici
    (Filter.Eventually.of_forall fun t => by
      show (0 : ℝ) ≤ 1 - cutT u η (s + θ * t.1 - 2 * (θ * t.2))
      have := cutT_le u η (s + θ * t.1 - 2 * (θ * t.2))
      linarith) hint1
    (integrable_of_bdd ((measurable_psi hm η).comp (by fun_prop)) fun t =>
      abs_psi_le h0 hη hη1 _)

theorem score_fbar_le (hm : Measurable u) (h0 : ∀ p, 0 ≤ u p) (hη : 0 ≤ η) (hη1 : η ≤ 1)
    (hθ : 0 ≤ θ) :
    ∫ s in (-1 : ℝ)..2, xlogx (1 - fbar θ η u s)
      ≤ (∫ s in (-1 : ℝ)..2, xlogx (1 - cutT u η s)) + 4 * θ := by
  have hle : (-1 : ℝ) ≤ 2 := by norm_num
  have hψm := measurable_psi hm η
  have hψ := abs_psi_le (η := η) h0 hη hη1
  have hint : Integrable (Function.uncurry fun (s : ℝ) (t : ℝ × ℝ) =>
        xlogx (1 - cutT u η (s + θ * t.1 - 2 * (θ * t.2))))
      ((volume.restrict (Ioc (-1 : ℝ) 2)).prod (volume.restrict unitSquare)) :=
    integrable_of_bdd (hψm.comp (by fun_prop)) fun q => hψ _
  have hL : Integrable (fun s : ℝ => xlogx (1 - fbar θ η u s))
      (volume.restrict (Ioc (-1 : ℝ) 2)) :=
    integrable_of_bdd (measurable_xlogx.comp (measurable_const.sub (measurable_fbar hm θ η)))
      (M := 1) fun s => abs_xlogx_le_one
        (by have := fbar_le hm h0 hη hη1 θ s; linarith)
        (by have := fbar_nonneg (η := η) h0 hη1 θ s; linarith)
  rw [intervalIntegral.integral_of_le hle]
  calc ∫ s in Ioc (-1 : ℝ) 2, xlogx (1 - fbar θ η u s)
      ≤ ∫ s in Ioc (-1 : ℝ) 2, ∫ t in unitSquare,
          xlogx (1 - cutT u η (s + θ * t.1 - 2 * (θ * t.2))) :=
        integral_mono hL hint.integral_prod_left fun s => xlogx_fbar_le hm h0 hη hη1 θ s
    _ = ∫ t in unitSquare, ∫ s in Ioc (-1 : ℝ) 2,
          xlogx (1 - cutT u η (s + θ * t.1 - 2 * (θ * t.2))) := integral_integral_swap hint
    _ ≤ ∫ _ in unitSquare, ((∫ s in (-1 : ℝ)..2, xlogx (1 - cutT u η s)) + 4 * θ) := by
        refine setIntegral_mono_on hint.integral_prod_right (integrable_const _)
          measurableSet_unitSquare fun t ht => ?_
        have ht1 : 0 ≤ t.1 ∧ t.1 ≤ 1 := ht.1
        have ht2 : 0 ≤ t.2 ∧ t.2 ≤ 1 := ht.2
        have ha : 0 ≤ θ * t.1 := mul_nonneg hθ ht1.1
        have ha' : θ * t.1 ≤ θ := mul_le_of_le_one_right hθ ht1.2
        have hb : 0 ≤ θ * t.2 := mul_nonneg hθ ht2.1
        have hb' : θ * t.2 ≤ θ := mul_le_of_le_one_right hθ ht2.2
        have e1 : ∫ s in Ioc (-1 : ℝ) 2, xlogx (1 - cutT u η (s + θ * t.1 - 2 * (θ * t.2)))
            = ∫ r in (-1 + (θ * t.1 - 2 * (θ * t.2)))..(2 + (θ * t.1 - 2 * (θ * t.2))),
                xlogx (1 - cutT u η r) := by
          rw [← intervalIntegral.integral_of_le hle,
            ← intervalIntegral.integral_comp_add_right (fun r => xlogx (1 - cutT u η r))]
          refine intervalIntegral.integral_congr fun s _ => ?_
          show xlogx (1 - cutT u η (s + θ * t.1 - 2 * (θ * t.2)))
            = xlogx (1 - cutT u η (s + (θ * t.1 - 2 * (θ * t.2))))
          rw [add_sub_assoc]
        have hd : |θ * t.1 - 2 * (θ * t.2)| ≤ 2 * θ := abs_le.2 ⟨by linarith, by linarith⟩
        show ∫ s in Ioc (-1 : ℝ) 2, xlogx (1 - cutT u η (s + θ * t.1 - 2 * (θ * t.2)))
          ≤ (∫ s in (-1 : ℝ)..2, xlogx (1 - cutT u η s)) + 4 * θ
        rw [e1]
        refine (integral_shift_le hψm hψ _ _ _).trans ?_
        linarith
    _ = (∫ s in (-1 : ℝ)..2, xlogx (1 - cutT u η s)) + 4 * θ := integral_sq_const _

theorem smooth_nonneg (hm : Measurable u) (h0 : ∀ p, 0 ≤ u p) (hB : ∀ p, u p ≤ B) (θ : ℝ)
    (p : ℝ × ℝ) : 0 ≤ smooth θ u p :=
  mul_nonneg (uniformDensity_nonneg p)
    (le_avg hm (abs_per_le h0 hB) (c := 0) (fun p _ => h0 p) θ p)

theorem score_smooth_le (hm : Measurable u) (hsupp : ∀ p, p ∉ unitSquare → u p = 0)
    (h0 : ∀ p, 0 ≤ u p) (hB : ∀ p, u p ≤ B) (hη : 0 < η) (hη1 : η ≤ 1)
    (hcap : ∀ᵐ s : ℝ, T u s ≤ 1 - η) (hθ : 0 < θ) (hθ1 : θ ≤ 1) (hθη : 3 * B * θ ≤ η / 2) :
    ∫ s in (-1 : ℝ)..2, xlogx (1 - T (smooth θ u) s)
      ≤ (∫ s in (-1 : ℝ)..2, xlogx (1 - T u s))
        + (9 * (|Real.log (η / 2)| + 1 / (η / 2)) * B + 4) * θ := by
  have hle : (-1 : ℝ) ≤ 2 := by norm_num
  have hB0 : 0 ≤ B := (h0 (0, 0)).trans (hB _)
  have hK0 : 0 ≤ |Real.log (η / 2)| + 1 / (η / 2) := by positivity
  have hcmp := T_smooth_fbar hm hsupp h0 hB hcap hθ hθ1
  have hTv0 : ∀ s, 0 ≤ T (smooth θ u) s := fun s => T_nonneg (smooth_nonneg hm h0 hB θ) s
  have hfb0 := fbar_nonneg (η := η) (u := u) h0 hη1 θ
  have hfb1 := fbar_le hm h0 hη.le hη1 θ
  have hTv1 : ∀ s, T (smooth θ u) s ≤ 1 - η / 2 := fun s => by
    have h1 := (abs_le.1 (hcmp s)).2
    have h2 := hfb1 s
    linarith
  -- pointwise comparison of the two integrands
  have hpt : ∀ s, xlogx (1 - T (smooth θ u) s)
      ≤ xlogx (1 - fbar θ η u s) + (|Real.log (η / 2)| + 1 / (η / 2)) * (3 * B * θ) := by
    intro s
    have h1 := xlogx_sub_le (m := η / 2) (a := 1 - T (smooth θ u) s) (b := 1 - fbar θ η u s)
      (by positivity) (by linarith [hTv1 s]) (by linarith [hTv0 s]) (by linarith [hfb1 s])
      (by linarith [hfb0 s])
    have h2 : |1 - T (smooth θ u) s - (1 - fbar θ η u s)| ≤ 3 * B * θ := by
      rw [show 1 - T (smooth θ u) s - (1 - fbar θ η u s)
        = -(T (smooth θ u) s - fbar θ η u s) by ring, abs_neg]
      exact hcmp s
    have h3 := mul_le_mul_of_nonneg_left h2 hK0
    linarith
  have hI1 : IntervalIntegrable (fun s : ℝ => xlogx (1 - T (smooth θ u) s)) volume (-1) 2 :=
    intervalIntegrable_of_bdd
      (measurable_xlogx.comp (measurable_const.sub (measurable_T (measurable_smooth hm θ))))
      (M := 1) (fun s => abs_xlogx_le_one
        (show (0 : ℝ) ≤ 1 - T (smooth θ u) s by linarith [hTv1 s])
        (show 1 - T (smooth θ u) s ≤ 1 by linarith [hTv0 s])) _ _
  have hI2 : IntervalIntegrable (fun s : ℝ => xlogx (1 - fbar θ η u s)) volume (-1) 2 :=
    intervalIntegrable_of_bdd
      (measurable_xlogx.comp (measurable_const.sub (measurable_fbar hm θ η)))
      (M := 1) (fun s => abs_xlogx_le_one
        (show (0 : ℝ) ≤ 1 - fbar θ η u s by linarith [hfb1 s])
        (show 1 - fbar θ η u s ≤ 1 by linarith [hfb0 s])) _ _
  have h1 : ∫ s in (-1 : ℝ)..2, xlogx (1 - T (smooth θ u) s)
      ≤ ∫ s in (-1 : ℝ)..2, (xlogx (1 - fbar θ η u s)
          + (|Real.log (η / 2)| + 1 / (η / 2)) * (3 * B * θ)) :=
    intervalIntegral.integral_mono_on hle hI1 (hI2.add intervalIntegrable_const)
      fun s _ => hpt s
  rw [intervalIntegral.integral_add hI2 intervalIntegrable_const,
    intervalIntegral.integral_const, smul_eq_mul] at h1
  have h2 := score_fbar_le hm h0 hη.le hη1 hθ.le (η := η) (θ := θ)
  have h3 : ∫ s in (-1 : ℝ)..2, xlogx (1 - cutT u η s)
      = ∫ s in (-1 : ℝ)..2, xlogx (1 - T u s) := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [ae_cutT_eq hcap] with s hs _
    rw [hs]
  rw [h3] at h2
  have h4 : (2 - (-1) : ℝ) * ((|Real.log (η / 2)| + 1 / (η / 2)) * (3 * B * θ)) + 4 * θ
      = (9 * (|Real.log (η / 2)| + 1 / (η / 2)) * B + 4) * θ := by ring
  linarith

end

end A322859.ApproxSmooth

namespace A322859

open MeasureTheory Set

theorem exists_lipschitz {u : ℝ × ℝ → ℝ} {c B η : ℝ} (hc : 0 < c) (hη : 0 < η) (hu : Feasible u)
    (hlow : ∀ p ∈ unitSquare, c ≤ u p) (hup : ∀ p ∈ unitSquare, u p ≤ B)
    (hcap : ∀ᵐ s : ℝ, T u s ≤ 1 - η) (ε : ℝ) (hε : 0 < ε) :
    ∃ (v : ℝ × ℝ → ℝ) (L : ℝ), GoodTarget v c B (η / 2) L ∧ Phi u - ε ≤ Phi v := by
  have hm := hu.measurable
  have h0 := hu.nonneg
  have hsupp := hu.support
  have h00 : ((0 : ℝ), (0 : ℝ)) ∈ unitSquare := ⟨⟨le_rfl, zero_le_one⟩, ⟨le_rfl, zero_le_one⟩⟩
  have hBpos : 0 < B := hc.trans_le ((hlow _ h00).trans (hup _ h00))
  have hB : ∀ p, u p ≤ B := fun p => by
    by_cases hp : p ∈ unitSquare
    · exact hup p hp
    · rw [hsupp p hp]
      exact hBpos.le
  have hper := ApproxSmooth.abs_per_le h0 hB
  have hη1 : η ≤ 1 := by
    obtain ⟨s, hs⟩ := hcap.exists
    have h1 := T_nonneg h0 s
    linarith
  -- the smoothing parameter
  have hK0 : 0 ≤ |Real.log (η / 2)| + 1 / (η / 2) := by positivity
  have hE : 0 < 9 * (|Real.log (η / 2)| + 1 / (η / 2)) * B + 4 := by positivity
  obtain ⟨θ, hθ, hθ1, hθη, hθε⟩ : ∃ θ : ℝ, 0 < θ ∧ θ ≤ 1 ∧ 3 * B * θ ≤ η / 2 ∧
      (9 * (|Real.log (η / 2)| + 1 / (η / 2)) * B + 4) * θ ≤ ε := by
    refine ⟨min 1 (min (η / (6 * B)) (ε / (9 * (|Real.log (η / 2)| + 1 / (η / 2)) * B + 4))),
      lt_min one_pos (lt_min (by positivity) (by positivity)), min_le_left _ _, ?_, ?_⟩
    · have h1 : min 1 (min (η / (6 * B))
          (ε / (9 * (|Real.log (η / 2)| + 1 / (η / 2)) * B + 4))) ≤ η / (6 * B) :=
        (min_le_right _ _).trans (min_le_left _ _)
      rw [le_div_iff₀ (by positivity)] at h1
      linarith
    · have h1 : min 1 (min (η / (6 * B))
          (ε / (9 * (|Real.log (η / 2)| + 1 / (η / 2)) * B + 4)))
          ≤ ε / (9 * (|Real.log (η / 2)| + 1 / (η / 2)) * B + 4) :=
        (min_le_right _ _).trans (min_le_right _ _)
      rw [le_div_iff₀ hE] at h1
      linarith
  -- slack in the capacity constraint
  have hslack : ∀ s, T (ApproxSmooth.smooth θ u) s ≤ 1 - η / 2 := fun s => by
    have h1 := (abs_le.1 (ApproxSmooth.T_smooth_fbar hm hsupp h0 hB hcap hθ hθ1 s)).2
    have h2 := ApproxSmooth.fbar_le hm h0 hη.le hη1 θ s
    linarith
  refine ⟨ApproxSmooth.smooth θ u, 2 * B / θ, ?_, ?_⟩
  · refine
      { feasible :=
          { measurable := ApproxSmooth.measurable_smooth hm θ
            nonneg := ApproxSmooth.smooth_nonneg hm h0 hB θ
            support := fun p hp => ApproxSmooth.smooth_of_notMem hp
            marginal_fst := Filter.Eventually.of_forall fun x hx => ?_
            marginal_snd := Filter.Eventually.of_forall fun y hy => ?_
            capacity := Filter.Eventually.of_forall fun s => (hslack s).trans (by linarith) }
        b_pos := hc
        η_pos := by positivity
        lower := fun p hp => ?_
        upper := fun p hp => ?_
        lipschitz := fun p hp q hq => ?_
        slack := hslack }
    · have h1 : ∫ y in (0 : ℝ)..1, ApproxSmooth.smooth θ u (x, y)
          = ∫ y in (0 : ℝ)..1, ApproxSmooth.avg θ u (x, y) :=
        intervalIntegral.integral_congr fun y hy =>
          ApproxSmooth.smooth_of_mem ⟨hx, by rwa [uIcc_of_le zero_le_one] at hy⟩
      rw [h1]
      exact ApproxSmooth.integral_avg_snd hm hper hu.marginal_fst hθ.ne' x
    · have h1 : ∫ x in (0 : ℝ)..1, ApproxSmooth.smooth θ u (x, y)
          = ∫ x in (0 : ℝ)..1, ApproxSmooth.avg θ u (x, y) :=
        intervalIntegral.integral_congr fun x hx =>
          ApproxSmooth.smooth_of_mem ⟨by rwa [uIcc_of_le zero_le_one] at hx, hy⟩
      rw [h1]
      exact ApproxSmooth.integral_avg_fst hm hper hu.marginal_snd hθ.ne' y
    · rw [ApproxSmooth.smooth_of_mem hp]
      exact ApproxSmooth.le_avg hm hper hlow θ p
    · rw [ApproxSmooth.smooth_of_mem hp]
      exact ApproxSmooth.avg_le hm hper hup θ p
    · rw [ApproxSmooth.smooth_of_mem hp, ApproxSmooth.smooth_of_mem hq]
      exact ApproxSmooth.avg_lip hm hper hθ p q
  · have hboard : ∫ p in unitSquare, xlogx (ApproxSmooth.smooth θ u p)
        ≤ ∫ p in unitSquare, xlogx (u p) := by
      have h1 : ∫ p in unitSquare, xlogx (ApproxSmooth.smooth θ u p)
          = ∫ p in unitSquare, xlogx (ApproxSmooth.avg θ u p) :=
        setIntegral_congr_fun measurableSet_unitSquare fun p hp => by
          show xlogx (ApproxSmooth.smooth θ u p) = xlogx (ApproxSmooth.avg θ u p)
          rw [ApproxSmooth.smooth_of_mem hp]
      rw [h1]
      exact ApproxSmooth.board_le hm h0 hB θ
    have hscore := ApproxSmooth.score_smooth_le hm hsupp h0 hB hη hη1 hcap hθ hθ1 hθη
    unfold Phi
    linarith

end A322859
