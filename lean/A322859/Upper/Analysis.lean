import A322859.Upper.Basic

/-!
Analytic estimates for the upper bound (notes, Section 2.1 and 2.2).

* `expSum_le`: the Riemann-type sum is at most the integral plus `O(1/M)`.
* `integral_log_sq_le`, `integral_log_lin_le`: the bounds
  `∫₀¹ log (m + u²) du ≤ -2 + 5 √m` and `∫₀¹ log (m + u) du ≤ -1 + 2 √m`.
* `log_factorial_ge`: `n log n - n ≤ log n!`.
* `entropy_le_of_max`: a probability vector on `n ≥ 2` points whose largest entry is `m` has
  entropy at most `log 2 + (1 - m) log n`.
-/

namespace A322859

open Finset

/-- Comparison of the Riemann-type sum with the integral. -/
theorem expSum_le (M : ℕ) (hM : 0 < M) (m : ℝ) (hm : 0 < m) (d : ℕ) :
    expSum M m d ≤
      (∫ u in (0 : ℝ)..1, Real.log (m + u ^ d)) + (Real.log (1 + m) - Real.log m) / (M : ℝ) := by
  have hMpos : (0 : ℝ) < M := by exact_mod_cast hM
  have hMne : (M : ℝ) ≠ 0 := hMpos.ne'
  obtain ⟨g, hg⟩ : ∃ g : ℕ → ℝ, ∀ j, g j = Real.log (m + ((j : ℝ) / (M : ℝ)) ^ d) :=
    ⟨_, fun _ => rfl⟩
  -- reindex `t ↦ M - t`
  have h1 : ∑ t ∈ Finset.range M, Real.log (m + (((M - t : ℕ) : ℝ) / (M : ℝ)) ^ d)
      = ∑ j ∈ Finset.range M, g (j + 1) := by
    rw [← Finset.sum_range_reflect (fun j => g (j + 1)) M]
    refine Finset.sum_congr rfl fun t ht => ?_
    have ht' : M - 1 - t + 1 = M - t := by
      have := Finset.mem_range.1 ht
      omega
    simp only [ht', hg]
  have h2 : ∑ j ∈ Finset.range M, g (j + 1) = ∑ j ∈ Finset.range M, g j + g M - g 0 := by
    have e1 := Finset.sum_range_succ g M
    have e2 := Finset.sum_range_succ' g M
    linarith
  have hgM : g M = Real.log (1 + m) := by
    rw [hg, div_self hMne, one_pow, add_comm]
  have hg0 : Real.log m ≤ g 0 := by
    rw [hg]
    apply Real.log_le_log hm
    have h0 : (0 : ℝ) ≤ ((0 : ℕ) : ℝ) / M := by simp
    have := pow_nonneg h0 d
    linarith
  have hmono : MonotoneOn (fun x : ℝ => Real.log (m + (x / (M : ℝ)) ^ d))
      (Set.Icc (0 : ℝ) (0 + (M : ℕ))) := by
    intro x hx y _ hxy
    have hx0 : 0 ≤ x / M := div_nonneg hx.1 hMpos.le
    have hxy' : x / M ≤ y / M := div_le_div_of_nonneg_right hxy hMpos.le
    have hpow := pow_le_pow_left₀ hx0 hxy' d
    have hnn := pow_nonneg hx0 d
    exact Real.log_le_log (by linarith) (by linarith)
  have h3 : ∑ j ∈ Finset.range M, g j ≤
      (M : ℝ) * ∫ u in (0 : ℝ)..1, Real.log (m + u ^ d) := by
    have hle := hmono.sum_le_integral
    have h4 : (∫ x in (0 : ℝ)..0 + (M : ℕ), Real.log (m + (x / (M : ℝ)) ^ d))
        = (M : ℝ) * ∫ u in (0 : ℝ)..1, Real.log (m + u ^ d) := by
      rw [intervalIntegral.integral_comp_div (fun u => Real.log (m + u ^ d)) hMne]
      simp [hMne]
    rw [h4] at hle
    refine le_trans (le_of_eq ?_) hle
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hg, zero_add]
  unfold expSum
  rw [h1, h2, hgM]
  have h5 : (1 / (M : ℝ)) * (∑ j ∈ Finset.range M, g j + Real.log (1 + m) - g 0) ≤
      (1 / (M : ℝ)) * ((M : ℝ) * (∫ u in (0 : ℝ)..1, Real.log (m + u ^ d))
        + Real.log (1 + m) - Real.log m) := by
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    linarith
  refine le_trans h5 (le_of_eq ?_)
  field_simp
  ring

/-- `∫₀¹ log (m + u²) du ≤ -2 + 5 √m` for `0 < m ≤ 1`. -/
theorem integral_log_sq_le (m : ℝ) (hm0 : 0 < m) (hm1 : m ≤ 1) :
    ∫ u in (0 : ℝ)..1, Real.log (m + u ^ 2) ≤ -2 + 5 * Real.sqrt m := by
  obtain ⟨s, hs, hs0, hsq⟩ : ∃ s : ℝ, Real.sqrt m = s ∧ 0 < s ∧ s ^ 2 = m :=
    ⟨_, rfl, Real.sqrt_pos.2 hm0, Real.sq_sqrt hm0.le⟩
  rw [hs]
  subst hsq
  have hs1 : s ≤ 1 := by nlinarith
  have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun u : ℝ => u * Real.log (s ^ 2 + u ^ 2) - 2 * u
        + 2 * s * Real.arctan (u / s)) (Real.log (s ^ 2 + x ^ 2)) x := by
    intro x _
    have hpos : 0 < s ^ 2 + x ^ 2 := by positivity
    have h1 : HasDerivAt (fun u : ℝ => s ^ 2 + u ^ 2) (2 * x) x := by
      simpa using ((hasDerivAt_pow 2 x).const_add (s ^ 2))
    have h2 : HasDerivAt (fun u : ℝ => Real.log (s ^ 2 + u ^ 2)) ((2 * x) / (s ^ 2 + x ^ 2)) x :=
      h1.log hpos.ne'
    have h3 : HasDerivAt (fun u : ℝ => u * Real.log (s ^ 2 + u ^ 2))
        (1 * Real.log (s ^ 2 + x ^ 2) + x * ((2 * x) / (s ^ 2 + x ^ 2))) x :=
      (hasDerivAt_id x).mul h2
    have h4 : HasDerivAt (fun u : ℝ => u / s) (1 / s) x := (hasDerivAt_id x).div_const s
    have h5 : HasDerivAt (fun u : ℝ => Real.arctan (u / s))
        (1 / (1 + (x / s) ^ 2) * (1 / s)) x := h4.arctan
    have h6 : HasDerivAt (fun u : ℝ => u * Real.log (s ^ 2 + u ^ 2) - 2 * u
        + 2 * s * Real.arctan (u / s))
        (1 * Real.log (s ^ 2 + x ^ 2) + x * ((2 * x) / (s ^ 2 + x ^ 2)) - 2 * 1
          + 2 * s * (1 / (1 + (x / s) ^ 2) * (1 / s))) x :=
      (h3.sub ((hasDerivAt_id x).const_mul 2)).add (h5.const_mul (2 * s))
    convert h6 using 1
    field_simp
    ring
  have hint : IntervalIntegrable (fun u : ℝ => Real.log (s ^ 2 + u ^ 2)) MeasureTheory.volume 0 1 := by
    apply Continuous.intervalIntegrable
    exact (continuous_const.add (continuous_pow 2)).log
      (fun u => (by positivity : (0 : ℝ) < s ^ 2 + u ^ 2).ne')
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  have hlog : Real.log (s ^ 2 + 1) ≤ s ^ 2 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < s ^ 2 + 1 by positivity)
    linarith
  have harc : Real.arctan (1 / s) < Real.pi / 2 := Real.arctan_lt_pi_div_two _
  have hpi : Real.pi < 4 := Real.pi_lt_four
  have h7 : s * Real.arctan (1 / s) ≤ s * 2 := by
    apply mul_le_mul_of_nonneg_left _ hs0.le
    linarith
  have h8 : s ^ 2 ≤ s := by nlinarith
  simp only [one_pow, mul_one, one_mul, zero_div, Real.arctan_zero, mul_zero, zero_mul, sub_zero,
    add_zero]
  linarith

/-- `∫₀¹ log (m + u) du ≤ -1 + 2 √m` for `0 < m ≤ 1`. -/
theorem integral_log_lin_le (m : ℝ) (hm0 : 0 < m) (hm1 : m ≤ 1) :
    ∫ u in (0 : ℝ)..1, Real.log (m + u ^ 1) ≤ -1 + 2 * Real.sqrt m := by
  obtain ⟨s, hs, hs0, hsq⟩ : ∃ s : ℝ, Real.sqrt m = s ∧ 0 < s ∧ s ^ 2 = m :=
    ⟨_, rfl, Real.sqrt_pos.2 hm0, Real.sq_sqrt hm0.le⟩
  rw [hs]
  simp only [pow_one]
  have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun u : ℝ => (m + u) * Real.log (m + u) - u) (Real.log (m + x)) x := by
    intro x hx
    rw [Set.uIcc_of_le zero_le_one] at hx
    have hpos : 0 < m + x := by linarith [hx.1]
    have h1 : HasDerivAt (fun u : ℝ => m + u) 1 x := (hasDerivAt_id x).const_add m
    have h2 : HasDerivAt (fun u : ℝ => Real.log (m + u)) (1 / (m + x)) x := h1.log hpos.ne'
    have h3 : HasDerivAt (fun u : ℝ => (m + u) * Real.log (m + u) - u)
        (1 * Real.log (m + x) + (m + x) * (1 / (m + x)) - 1) x :=
      (h1.mul h2).sub (hasDerivAt_id x)
    convert h3 using 1
    field_simp
    ring
  have hint : IntervalIntegrable (fun u : ℝ => Real.log (m + u)) MeasureTheory.volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    apply ContinuousOn.log (continuousOn_const.add continuousOn_id)
    intro x hx
    rw [Set.uIcc_of_le zero_le_one] at hx
    have : 0 < m + x := by linarith [hx.1]
    exact this.ne'
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  have hlog1 : Real.log (m + 1) ≤ m := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < m + 1 by linarith)
    linarith
  have hlogm : Real.log m = 2 * Real.log s := by
    rw [← hsq, Real.log_pow]
    norm_num
  have hlogs : -Real.log s ≤ 1 / s - 1 := by
    have := Real.log_le_sub_one_of_pos (inv_pos.2 hs0)
    rw [Real.log_inv] at this
    simpa [one_div] using this
  have hms : m * (1 / s) = s := by
    rw [← hsq]
    field_simp
  have h9 : m * (-Real.log s) ≤ m * (1 / s - 1) := mul_le_mul_of_nonneg_left hlogs hm0.le
  have h10 : (m + 1) * Real.log (m + 1) ≤ (m + 1) * m :=
    mul_le_mul_of_nonneg_left hlog1 (by linarith)
  have h11 : m ^ 2 ≤ m := by nlinarith
  simp only [add_zero, sub_zero]
  rw [hlogm]
  nlinarith

/-- `n log n - n ≤ log n!`. -/
theorem log_factorial_ge (n : ℕ) :
    (n : ℝ) * Real.log n - n ≤ Real.log (n.factorial : ℝ) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have h := Stirling.le_log_factorial_stirling (n := n) hn.ne'
    have h1 : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn)
    have h2 : 0 ≤ Real.log (2 * Real.pi) := Real.log_nonneg (by linarith [Real.pi_gt_three])
    linarith

/-- One term of Gibbs' inequality: `-q log q ≤ -q log ρ + ρ - q` for `q ≥ 0`, `ρ > 0`. -/
private lemma neg_xlogx_le (q ρ : ℝ) (hq : 0 ≤ q) (hρ : 0 < ρ) :
    -xlogx q ≤ -(q * Real.log ρ) + ρ - q := by
  unfold xlogx
  rcases hq.eq_or_lt with h | h
  · subst h
    simpa using hρ.le
  · have h1 := Real.log_le_sub_one_of_pos (div_pos hρ h)
    rw [Real.log_div hρ.ne' h.ne'] at h1
    have h2 := mul_le_mul_of_nonneg_left h1 h.le
    have h3 : q * (ρ / q - 1) = ρ - q := by
      field_simp
    rw [h3] at h2
    linarith

/-- A probability vector `q` on `n ≥ 2` points that has an entry equal to `m`, where `m`
bounds all entries, has entropy at most `log 2 + (1 - m) log n`. -/
theorem entropy_le_of_max {n : ℕ} (hn : 2 ≤ n) (q : Fin n → ℝ) (hq : ∀ j, 0 ≤ q j)
    (hsum : ∑ j, q j = 1) (m : ℝ) (hm : ∀ j, q j ≤ m) (j₀ : Fin n) (hj₀ : q j₀ = m) :
    -∑ j, xlogx (q j) ≤ Real.log 2 + (1 - m) * Real.log n := by
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn1 : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  have hm1 : m ≤ 1 := by
    rw [← hj₀, ← hsum]
    exact Finset.single_le_sum (fun j _ => hq j) (Finset.mem_univ j₀)
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = 1 / (2 * ((n : ℝ) - 1)) := ⟨_, rfl⟩
  have hc0 : 0 < c := by
    rw [hc]
    exact div_pos one_pos (mul_pos two_pos hn1)
  have hlogc : Real.log c = -(Real.log 2 + Real.log ((n : ℝ) - 1)) := by
    rw [hc, one_div, Real.log_inv, Real.log_mul (by norm_num) hn1.ne']
  have hloghalf : Real.log (1 / 2 : ℝ) = -Real.log 2 := by
    rw [one_div, Real.log_inv]
  have hnc : (n : ℝ) * c = 1 / 2 + c := by
    rw [hc]
    field_simp
    ring
  have hterm : ∀ j, -xlogx (q j) ≤ (-(q j * Real.log c) + c - q j) +
      (if j = j₀ then (-(m * (Real.log (1 / 2) - Real.log c)) + (1 / 2 - c)) else 0) := by
    intro j
    by_cases hj : j = j₀
    · subst hj
      simp only [↓reduceIte]
      have := neg_xlogx_le (q j) (1 / 2) (hq j) (by norm_num)
      rw [hj₀] at this ⊢
      linarith
    · simp only [hj, ↓reduceIte, add_zero]
      exact neg_xlogx_le (q j) c (hq j) hc0
  calc -∑ j, xlogx (q j) = ∑ j, -xlogx (q j) := by rw [Finset.sum_neg_distrib]
    _ ≤ ∑ j, ((-(q j * Real.log c) + c - q j) +
          (if j = j₀ then (-(m * (Real.log (1 / 2) - Real.log c)) + (1 / 2 - c)) else 0)) :=
        Finset.sum_le_sum fun j _ => hterm j
    _ = -(Real.log c) + n * c - 1
          + (-(m * (Real.log (1 / 2) - Real.log c)) + (1 / 2 - c)) := by
        simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_neg_distrib,
          ← Finset.sum_mul, hsum, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, nsmul_eq_mul, one_mul]
    _ = Real.log 2 + (1 - m) * Real.log ((n : ℝ) - 1) := by
        rw [hloghalf, hlogc]
        linear_combination hnc
    _ ≤ Real.log 2 + (1 - m) * Real.log n := by
        have hle : Real.log ((n : ℝ) - 1) ≤ Real.log n := Real.log_le_log hn1 (by linarith)
        have := mul_le_mul_of_nonneg_left hle (sub_nonneg.2 hm1)
        linarith

end A322859
