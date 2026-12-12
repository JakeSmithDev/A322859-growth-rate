import A322859.Upper.Analysis
import A322859.Upper.Continuum
import A322859.Upper.Discrete

/-!
The upper bound `limsup (1/n) log P_n ≤ V` (notes, Section 2), assembled from

* `log_a_le`, `entropy_bound_discrete` (`Upper/Discrete.lean`): the exposure inequality,
* `expSum_le`, `integral_log_sq_le`, `integral_log_lin_le`, `log_factorial_ge`,
  `entropy_le_of_max` (`Upper/Analysis.lean`): analytic estimates,
* `discrete_value_le_V` (`Upper/Continuum.lean`): the comparison with the continuum.

Main result: `upper_bound : ∀ ε > 0, ∀ᶠ n in atTop, log (P n) / n ≤ V + ε`.
-/

namespace A322859

open Finset Filter Topology

/-- `D_n = (1/n) ∑_{ij} p_ij log (n p_ij)`, the entropy of the piecewise-constant density. -/
noncomputable def boardEntropy (n : ℕ) : ℝ :=
  (1 / (n : ℝ)) * ∑ i : Fin n, ∑ j : Fin n, cellProb n i j * Real.log ((n : ℝ) * cellProb n i j)

theorem mul_log_mul (n : ℝ) (hn : 0 < n) (p : ℝ) (hp : 0 ≤ p) :
    p * Real.log (n * p) = p * Real.log n + xlogx p := by
  rcases hp.eq_or_lt with rfl | hp
  · simp [xlogx]
  · rw [Real.log_mul hn.ne' hp.ne']
    unfold xlogx
    ring

theorem sum_xlogx_cellProb (n : ℕ) (hn : 0 < n) :
    -(∑ i, ∑ j, xlogx (cellProb n i j)) = n * Real.log n - n * boardEntropy n := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h : ∑ i : Fin n, ∑ j : Fin n, cellProb n i j * Real.log ((n : ℝ) * cellProb n i j)
      = n * Real.log n + ∑ i, ∑ j, xlogx (cellProb n i j) := by
    simp_rw [mul_log_mul n hn' _ (cellProb_nonneg n _ _), Finset.sum_add_distrib,
      ← Finset.sum_mul, cellProb_row_sum]
    simp
  unfold boardEntropy
  rw [h]
  field_simp
  ring

theorem log_P_eq (n : ℕ) :
    Real.log (P n) = Real.log (a n : ℝ) - Real.log (n.factorial : ℝ) := by
  unfold P
  rw [Real.log_div (a_cast_pos n).ne' (by positivity)]

/-- The easy bound `log P_n ≤ n (1 - D_n)` from subadditivity of entropy. -/
theorem log_P_le_one_sub (n : ℕ) (hn : 0 < n) :
    Real.log (P n) ≤ n * (1 - boardEntropy n) := by
  have h1 := log_a_le n
  rw [sum_xlogx_cellProb n hn] at h1
  have h2 := log_factorial_ge n
  rw [log_P_eq]
  linarith

/-! ### Row maxima -/

/-- `m_i = max_j p_ij`. -/
noncomputable def rowMax (n : ℕ) (i : Fin n) : ℝ :=
  Finset.sup' Finset.univ ⟨i, Finset.mem_univ i⟩ (cellProb n i)

theorem cellProb_le_rowMax (n : ℕ) (i j : Fin n) : cellProb n i j ≤ rowMax n i :=
  Finset.le_sup' (cellProb n i) (Finset.mem_univ j)

theorem exists_eq_rowMax (n : ℕ) (i : Fin n) : ∃ j, cellProb n i j = rowMax n i := by
  obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_sup' ⟨i, Finset.mem_univ i⟩ (cellProb n i)
  exact ⟨j, hj.symm⟩

theorem rowMax_le_one (n : ℕ) (i : Fin n) : rowMax n i ≤ 1 := by
  obtain ⟨j, hj⟩ := exists_eq_rowMax n i
  rw [← hj, ← cellProb_row_sum n i]
  exact Finset.single_le_sum (fun j _ => cellProb_nonneg n i j) (Finset.mem_univ j)

theorem rowMax_pos (n : ℕ) (i : Fin n) : 0 < rowMax n i := by
  by_contra h
  have h := not_lt.mp h
  have : ∑ j, cellProb n i j ≤ 0 :=
    Finset.sum_nonpos fun j _ => (cellProb_le_rowMax n i j).trans h
  rw [cellProb_row_sum] at this
  linarith

/-! ### Passing from the grid of clocks to the integral -/

/-- The exposure inequality after letting the grid size tend to infinity and inserting the
bounds for the two integrals. -/
theorem entropy_bound_integral (n : ℕ) (hn : 0 < n) :
    Real.log (a n : ℝ) + Real.log ((2 * n).factorial : ℝ) ≤
      -(∑ i, ∑ j, xlogx (cellProb n i j)) + 2 * (n : ℝ) * Real.log (2 * (n : ℝ))
        - ∑ k ∈ Finset.Icc (-(n : ℤ)) (2 * (n : ℤ) - 1), xlogx (1 - labelWeight (cellProb n) k)
        + ∑ i, (-2 + 5 * Real.sqrt (rowMax n i))
        + 2 * (n : ℝ) * (-1 + 2 * Real.sqrt (1 / (2 * (n : ℝ)))) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hμ0 : (0 : ℝ) < 1 / (2 * (n : ℝ)) := by positivity
  have hμ1 : 1 / (2 * (n : ℝ)) ≤ 1 := by
    rw [div_le_one (by positivity)]
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  -- the total `O(1/M)` error constant
  set C : ℝ := ∑ i, (Real.log (1 + rowMax n i) - Real.log (rowMax n i))
    + 2 * (n : ℝ) * (Real.log (1 + 1 / (2 * (n : ℝ))) - Real.log (1 / (2 * (n : ℝ)))) with hC
  have hC0 : 0 ≤ C := by
    have h1 : ∀ i, 0 ≤ Real.log (1 + rowMax n i) - Real.log (rowMax n i) := fun i => by
      have := Real.log_le_log (rowMax_pos n i) (by linarith : rowMax n i ≤ 1 + rowMax n i)
      linarith
    have h2 : 0 ≤ Real.log (1 + 1 / (2 * (n : ℝ))) - Real.log (1 / (2 * (n : ℝ))) := by
      have := Real.log_le_log hμ0 (by linarith : 1 / (2 * (n : ℝ)) ≤ 1 + 1 / (2 * (n : ℝ)))
      linarith
    have h3 := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => h1 i
    have h4 : 0 ≤ 2 * (n : ℝ) *
        (Real.log (1 + 1 / (2 * (n : ℝ))) - Real.log (1 / (2 * (n : ℝ)))) := by positivity
    rw [hC]
    linarith
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨M, hM⟩ := exists_nat_gt (C / ε)
  have hMpos : 0 < M := by
    have h0 : 0 ≤ C / ε := div_nonneg hC0 hε.le
    have : (0 : ℝ) < M := lt_of_le_of_lt h0 hM
    exact_mod_cast this
  have hM' : (0 : ℝ) < M := by exact_mod_cast hMpos
  have hCM : C / M ≤ ε := by
    rw [div_le_iff₀ hM']
    rw [div_lt_iff₀ hε] at hM
    linarith
  have hmain := entropy_bound_discrete n hn (rowMax n) (cellProb_le_rowMax n) M hMpos
  have hsum1 : ∑ i, expSum M (rowMax n i) 2 ≤
      ∑ i, ((-2 + 5 * Real.sqrt (rowMax n i))
        + (Real.log (1 + rowMax n i) - Real.log (rowMax n i)) / (M : ℝ)) := by
    refine Finset.sum_le_sum fun i _ => ?_
    have h1 := expSum_le M hMpos (rowMax n i) (rowMax_pos n i) 2
    have h2 := integral_log_sq_le (rowMax n i) (rowMax_pos n i) (rowMax_le_one n i)
    linarith
  have hsum2 : expSum M (1 / (2 * (n : ℝ))) 1 ≤
      (-1 + 2 * Real.sqrt (1 / (2 * (n : ℝ))))
        + (Real.log (1 + 1 / (2 * (n : ℝ))) - Real.log (1 / (2 * (n : ℝ)))) / (M : ℝ) := by
    have h1 := expSum_le M hMpos (1 / (2 * (n : ℝ))) hμ0 1
    have h2 := integral_log_lin_le (1 / (2 * (n : ℝ))) hμ0 hμ1
    linarith
  have hsum2' : 2 * (n : ℝ) * expSum M (1 / (2 * (n : ℝ))) 1 ≤
      2 * (n : ℝ) * ((-1 + 2 * Real.sqrt (1 / (2 * (n : ℝ))))
        + (Real.log (1 + 1 / (2 * (n : ℝ))) - Real.log (1 / (2 * (n : ℝ)))) / (M : ℝ)) :=
    mul_le_mul_of_nonneg_left hsum2 (by positivity)
  have hCsplit : C / M = ∑ i, (Real.log (1 + rowMax n i) - Real.log (rowMax n i)) / (M : ℝ)
      + 2 * (n : ℝ) *
        ((Real.log (1 + 1 / (2 * (n : ℝ))) - Real.log (1 / (2 * (n : ℝ)))) / (M : ℝ)) := by
    rw [hC, add_div, Finset.sum_div, mul_div_assoc]
  rw [Finset.sum_add_distrib] at hsum1
  linarith

/-- The main finite inequality: `log P_n ≤ n V + 5 ∑_i √m_i + 4 n √(1/(2n))`. -/
theorem log_P_le (n : ℕ) (hn : 0 < n) :
    Real.log (P n) ≤
      n * V + 5 * ∑ i, Real.sqrt (rowMax n i) + 4 * (n : ℝ) * Real.sqrt (1 / (2 * (n : ℝ))) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h1 := entropy_bound_integral n hn
  rw [sum_xlogx_cellProb n hn] at h1
  have h2 := log_factorial_ge n
  have h3 := log_factorial_ge (2 * n)
  push_cast at h3
  have h4 := discrete_value_le_V hn (cellProb n) (cellProb_nonneg n) (cellProb_row_sum n)
    (cellProb_col_sum n) (labelWeight_cellProb_le_one n)
  have h5 : (n : ℝ) * (-((1 / (n : ℝ)) * ∑ i, ∑ j, cellProb n i j *
        Real.log ((n : ℝ) * cellProb n i j)) - 1
        - (1 / (n : ℝ)) * ∑ k ∈ Finset.Icc (-(n : ℤ)) (2 * (n : ℤ) - 1),
          xlogx (1 - labelWeight (cellProb n) k)) ≤ n * V :=
    mul_le_mul_of_nonneg_left h4 hn'.le
  have h6 : (n : ℝ) * (-((1 / (n : ℝ)) * ∑ i, ∑ j, cellProb n i j *
        Real.log ((n : ℝ) * cellProb n i j)) - 1
        - (1 / (n : ℝ)) * ∑ k ∈ Finset.Icc (-(n : ℤ)) (2 * (n : ℤ) - 1),
          xlogx (1 - labelWeight (cellProb n) k))
      = -(n * boardEntropy n) - n
        - ∑ k ∈ Finset.Icc (-(n : ℤ)) (2 * (n : ℤ) - 1),
          xlogx (1 - labelWeight (cellProb n) k) := by
    unfold boardEntropy
    field_simp
  rw [h6] at h5
  have h7 : ∑ i : Fin n, (-2 + 5 * Real.sqrt (rowMax n i))
      = -2 * (n : ℝ) + 5 * ∑ i, Real.sqrt (rowMax n i) := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    simp
    ring
  rw [h7] at h1
  rw [log_P_eq]
  linarith

/-! ### Control of the row maxima when `D_n ≤ 2` (inequality (3) of the notes) -/

theorem sum_rowMax_le (n : ℕ) (hn : 2 ≤ n) (hD : boardEntropy n ≤ 2) :
    (∑ i, rowMax n i) * Real.log n ≤ n * (Real.log 2 + 2) := by
  have hn0 : 0 < n := by omega
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn0
  have h1 : ∀ i : Fin n, -∑ j, xlogx (cellProb n i j) ≤
      Real.log 2 + (1 - rowMax n i) * Real.log n := fun i => by
    obtain ⟨j₀, hj₀⟩ := exists_eq_rowMax n i
    exact entropy_le_of_max hn (cellProb n i) (cellProb_nonneg n i) (cellProb_row_sum n i)
      (rowMax n i) (cellProb_le_rowMax n i) j₀ hj₀
  have h2 : ∑ i : Fin n, -∑ j, xlogx (cellProb n i j) ≤
      ∑ i : Fin n, (Real.log 2 + (1 - rowMax n i) * Real.log n) :=
    Finset.sum_le_sum fun i _ => h1 i
  have h3 : ∑ i : Fin n, -∑ j, xlogx (cellProb n i j) = n * Real.log n - n * boardEntropy n := by
    rw [← sum_xlogx_cellProb n hn0, Finset.sum_neg_distrib]
  have h4 : ∑ i : Fin n, (Real.log 2 + (1 - rowMax n i) * Real.log n)
      = n * Real.log 2 + n * Real.log n - (∑ i, rowMax n i) * Real.log n := by
    simp_rw [sub_mul, one_mul]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul]
    simp
    ring
  rw [h3, h4] at h2
  have h5 : (n : ℝ) * boardEntropy n ≤ n * 2 := mul_le_mul_of_nonneg_left hD hn'.le
  linarith

theorem sum_sqrt_rowMax_le (n : ℕ) (hn : 2 ≤ n) (hD : boardEntropy n ≤ 2) :
    ∑ i, Real.sqrt (rowMax n i) ≤ n * Real.sqrt ((Real.log 2 + 2) / Real.log n) := by
  have hn0 : 0 < n := by omega
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn0
  have hlog : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hn)
  have hcs : (∑ i : Fin n, Real.sqrt (rowMax n i) * 1) ^ 2 ≤
      (∑ i : Fin n, Real.sqrt (rowMax n i) ^ 2) * ∑ _i : Fin n, (1 : ℝ) ^ 2 :=
    Finset.sum_mul_sq_le_sq_mul_sq _ _ _
  have hsq : ∀ i : Fin n, Real.sqrt (rowMax n i) ^ 2 = rowMax n i := fun i =>
    Real.sq_sqrt (rowMax_pos n i).le
  simp only [mul_one, hsq, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul] at hcs
  have hsum := sum_rowMax_le n hn hD
  have hsum' : ∑ i, rowMax n i ≤ n * (Real.log 2 + 2) / Real.log n := by
    rw [le_div_iff₀ hlog]
    exact hsum
  have hnonneg : 0 ≤ ∑ i, Real.sqrt (rowMax n i) :=
    Finset.sum_nonneg fun i _ => Real.sqrt_nonneg _
  have hbound : (∑ i : Fin n, Real.sqrt (rowMax n i)) ^ 2 ≤
      (n * Real.sqrt ((Real.log 2 + 2) / Real.log n)) ^ 2 := by
    have hc : 0 ≤ (Real.log 2 + 2) / Real.log n := by
      have := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)
      positivity
    rw [mul_pow, Real.sq_sqrt hc]
    calc (∑ i : Fin n, Real.sqrt (rowMax n i)) ^ 2
        ≤ (∑ i, rowMax n i) * n := by simpa using hcs
      _ ≤ (n * (Real.log 2 + 2) / Real.log n) * n := mul_le_mul_of_nonneg_right hsum' hn'.le
      _ = (n : ℝ) ^ 2 * ((Real.log 2 + 2) / Real.log n) := by ring
  exact abs_le_of_sq_le_sq' hbound (by positivity) |>.2

/-! ### `V ≥ -1` -/

theorem T_uniformDensity_nonneg (s : ℝ) : 0 ≤ T uniformDensity s := by
  unfold T
  have := intervalIntegral.integral_nonneg (μ := MeasureTheory.volume) (a := 0) (b := 1)
    (f := fun x : ℝ => uniformDensity (x, (s + x) / 2)) zero_le_one
    (fun x _ => uniformDensity_nonneg _)
  positivity

theorem T_uniformDensity_le_one (s : ℝ) : T uniformDensity s ≤ 1 := by
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := 1) (C := 1)
    (f := fun x : ℝ => uniformDensity (x, (s + x) / 2))
    (fun x _ => by
      rw [Real.norm_eq_abs, abs_of_nonneg (uniformDensity_nonneg _)]
      exact uniformDensity_le_one _)
  rw [Real.norm_eq_abs] at h
  have h' := (abs_le.mp h).2
  unfold T
  norm_num at h' ⊢
  linarith

theorem neg_one_le_V : -1 ≤ V := by
  refine le_trans ?_ (Phi_le_V feasible_uniformDensity finiteEntropy_uniformDensity)
  have h1 : ∫ p in unitSquare, xlogx (uniformDensity p) = 0 := by
    have : (fun p => xlogx (uniformDensity p)) = fun _ => (0 : ℝ) := by
      funext p
      unfold uniformDensity
      by_cases hp : p ∈ unitSquare <;> simp [hp, xlogx]
    rw [this]
    simp
  have h2 : 0 ≤ ∫ s in (-1 : ℝ)..2, -xlogx (1 - T uniformDensity s) := by
    refine intervalIntegral.integral_nonneg (by norm_num) fun s _ => ?_
    have h0 := T_uniformDensity_nonneg s
    have h1 := T_uniformDensity_le_one s
    have : Real.log (1 - T uniformDensity s) ≤ 0 := Real.log_nonpos (by linarith) (by linarith)
    unfold xlogx
    nlinarith
  rw [intervalIntegral.integral_neg] at h2
  unfold Phi
  rw [h1]
  linarith

/-! ### The upper bound -/

/-- The error term `5 √((log 2 + 2)/log n) + 4 √(1/(2n))` tends to `0`. -/
theorem tendsto_upperError :
    Tendsto (fun n : ℕ => 5 * Real.sqrt ((Real.log 2 + 2) / Real.log (n : ℝ))
      + 4 * Real.sqrt (1 / (2 * (n : ℝ)))) atTop (𝓝 0) := by
  have hnat : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have h1 : Tendsto (fun n : ℕ => (Real.log 2 + 2) / Real.log (n : ℝ)) atTop (𝓝 0) :=
    (Real.tendsto_log_atTop.comp hnat).const_div_atTop _
  have h2 : Tendsto (fun n : ℕ => 1 / (2 * (n : ℝ))) atTop (𝓝 0) :=
    (hnat.const_mul_atTop (by norm_num : (0 : ℝ) < 2)).const_div_atTop _
  have h3 := (Real.continuous_sqrt.tendsto 0).comp h1
  have h4 := (Real.continuous_sqrt.tendsto 0).comp h2
  have h5 := (h3.const_mul 5).add (h4.const_mul 4)
  simpa using h5

/-- **Upper bound.** For every `ε > 0`, eventually `log (P n) / n ≤ V + ε`. -/
theorem upper_bound : ∀ ε > 0, ∀ᶠ n : ℕ in atTop, Real.log (P n) / (n : ℝ) ≤ V + ε := by
  intro ε hε
  have herr := tendsto_upperError.eventually_lt_const hε
  filter_upwards [herr, eventually_ge_atTop 2] with n hn h2
  have hn0 : 0 < n := by omega
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn0
  by_cases hD : boardEntropy n ≤ 2
  · have h1 := log_P_le n hn0
    have h3 := sum_sqrt_rowMax_le n h2 hD
    rw [div_le_iff₀ hn']
    have h4 : (V + ε) * n = n * V + n * ε := by ring
    rw [h4]
    have h5 : (n : ℝ) * (5 * Real.sqrt ((Real.log 2 + 2) / Real.log (n : ℝ))
        + 4 * Real.sqrt (1 / (2 * (n : ℝ)))) ≤ n * ε :=
      mul_le_mul_of_nonneg_left hn.le hn'.le
    nlinarith
  · have hD := not_le.mp hD
    have h1 := log_P_le_one_sub n hn0
    have h3 := neg_one_le_V
    rw [div_le_iff₀ hn']
    have h4 : (n : ℝ) * (1 - boardEntropy n) ≤ n * (-1) :=
      mul_le_mul_of_nonneg_left (by linarith) hn'.le
    nlinarith

end A322859
