import A322859.UpperBound
import A322859.Slope1.Upper.Continuum
import A322859.Slope1.Upper.Discrete
import A322859.Slope1.Value.Uniform

/-!
The slope-1 upper bound `limsup (1/n) log P1_n ≤ V11` (notes-slope, Section 13.1, "Upper
bound"), assembled exactly as `upper_bound` in `A322859/UpperBound.lean` from

* `log_a1_le`, `entropy_bound_discrete1` (`Slope1/Upper/Discrete.lean`): the exposure
  inequality with `n` auxiliary rows,
* `expSum_le`, `integral_log_sq_le`, `integral_log_lin_le`, `log_factorial_ge`,
  `entropy_le_of_max` (`Upper/Analysis.lean`, rule-independent): analytic estimates,
* `discrete_value_le_V11` (`Slope1/Upper/Continuum.lean`): the comparison with the continuum,
* `neg_half_le_V11` (`Slope1/Value/Uniform.lean`): `V11 ≥ -1/2 > -1`, for the case `D_n > 2`.

Main result: `upper_bound11 : ∀ ε > 0, ∀ᶠ n in atTop, log (P1 n) / n ≤ V11 + ε`.
-/

namespace A322859

open Finset Filter Topology


/-- `D_n = (1/n) ∑_{ij} p_ij log (n p_ij)`, the entropy of the piecewise-constant density. -/
noncomputable def boardEntropy1 (n : ℕ) : ℝ :=
  (1 / (n : ℝ)) * ∑ i : Fin n, ∑ j : Fin n, cellProb1 n i j * Real.log ((n : ℝ) * cellProb1 n i j)

theorem sum_xlogx_cellProb1 (n : ℕ) (hn : 0 < n) :
    -(∑ i, ∑ j, xlogx (cellProb1 n i j)) = n * Real.log n - n * boardEntropy1 n := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h : ∑ i : Fin n, ∑ j : Fin n, cellProb1 n i j * Real.log ((n : ℝ) * cellProb1 n i j)
      = n * Real.log n + ∑ i, ∑ j, xlogx (cellProb1 n i j) := by
    simp_rw [mul_log_mul n hn' _ (cellProb1_nonneg n _ _), Finset.sum_add_distrib,
      ← Finset.sum_mul, cellProb1_row_sum]
    simp
  unfold boardEntropy1
  rw [h]
  field_simp
  ring

theorem log_P1_eq (n : ℕ) :
    Real.log (P1 n) = Real.log (a1 n : ℝ) - Real.log (n.factorial : ℝ) := by
  unfold P1
  rw [Real.log_div (a1_cast_pos n).ne' (by positivity)]

/-- The easy bound `log P_n ≤ n (1 - D_n)` from subadditivity of entropy. -/
theorem log_P1_le_one_sub (n : ℕ) (hn : 0 < n) :
    Real.log (P1 n) ≤ n * (1 - boardEntropy1 n) := by
  have h1 := log_a1_le n
  rw [sum_xlogx_cellProb1 n hn] at h1
  have h2 := log_factorial_ge n
  rw [log_P1_eq]
  linarith

/-! ### Row maxima -/

/-- `m_i = max_j p_ij`. -/
noncomputable def rowMax1 (n : ℕ) (i : Fin n) : ℝ :=
  Finset.sup' Finset.univ ⟨i, Finset.mem_univ i⟩ (cellProb1 n i)

theorem cellProb1_le_rowMax1 (n : ℕ) (i j : Fin n) : cellProb1 n i j ≤ rowMax1 n i :=
  Finset.le_sup' (cellProb1 n i) (Finset.mem_univ j)

theorem exists_eq_rowMax1 (n : ℕ) (i : Fin n) : ∃ j, cellProb1 n i j = rowMax1 n i := by
  obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_sup' ⟨i, Finset.mem_univ i⟩ (cellProb1 n i)
  exact ⟨j, hj.symm⟩

theorem rowMax1_le_one (n : ℕ) (i : Fin n) : rowMax1 n i ≤ 1 := by
  obtain ⟨j, hj⟩ := exists_eq_rowMax1 n i
  rw [← hj, ← cellProb1_row_sum n i]
  exact Finset.single_le_sum (fun j _ => cellProb1_nonneg n i j) (Finset.mem_univ j)

theorem rowMax1_pos (n : ℕ) (i : Fin n) : 0 < rowMax1 n i := by
  by_contra h
  have h := not_lt.mp h
  have : ∑ j, cellProb1 n i j ≤ 0 :=
    Finset.sum_nonpos fun j _ => (cellProb1_le_rowMax1 n i j).trans h
  rw [cellProb1_row_sum] at this
  linarith

/-! ### Passing from the grid of clocks to the integral -/

/-- The exposure inequality after letting the grid size tend to infinity and inserting the
bounds for the two integrals. -/
theorem entropy_bound_integral1 (n : ℕ) (hn : 0 < n) :
    Real.log (a1 n : ℝ) + Real.log (n.factorial : ℝ) ≤
      -(∑ i, ∑ j, xlogx (cellProb1 n i j)) + (n : ℝ) * Real.log (n : ℝ)
        - ∑ k ∈ Finset.Icc (-(n : ℤ)) ((n : ℤ) - 1), xlogx (1 - labelWeight1 (cellProb1 n) k)
        + ∑ i, (-2 + 5 * Real.sqrt (rowMax1 n i))
        + (n : ℝ) * (-1 + 2 * Real.sqrt (1 / (n : ℝ))) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hμ0 : (0 : ℝ) < 1 / (n : ℝ) := by positivity
  have hμ1 : 1 / (n : ℝ) ≤ 1 := by
    rw [div_le_one hn']
    exact_mod_cast hn
  -- the total `O(1/M)` error constant
  set C : ℝ := ∑ i, (Real.log (1 + rowMax1 n i) - Real.log (rowMax1 n i))
    + (n : ℝ) * (Real.log (1 + 1 / (n : ℝ)) - Real.log (1 / (n : ℝ))) with hC
  have hC0 : 0 ≤ C := by
    have h1 : ∀ i, 0 ≤ Real.log (1 + rowMax1 n i) - Real.log (rowMax1 n i) := fun i => by
      have := Real.log_le_log (rowMax1_pos n i) (by linarith : rowMax1 n i ≤ 1 + rowMax1 n i)
      linarith
    have h2 : 0 ≤ Real.log (1 + 1 / (n : ℝ)) - Real.log (1 / (n : ℝ)) := by
      have := Real.log_le_log hμ0 (by linarith : 1 / (n : ℝ) ≤ 1 + 1 / (n : ℝ))
      linarith
    have h3 := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => h1 i
    have h4 : 0 ≤ (n : ℝ) * (Real.log (1 + 1 / (n : ℝ)) - Real.log (1 / (n : ℝ))) := by
      positivity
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
  have hmain := entropy_bound_discrete1 n hn (rowMax1 n) (cellProb1_le_rowMax1 n) M hMpos
  have hsum1 : ∑ i, expSum M (rowMax1 n i) 2 ≤
      ∑ i, ((-2 + 5 * Real.sqrt (rowMax1 n i))
        + (Real.log (1 + rowMax1 n i) - Real.log (rowMax1 n i)) / (M : ℝ)) := by
    refine Finset.sum_le_sum fun i _ => ?_
    have h1 := expSum_le M hMpos (rowMax1 n i) (rowMax1_pos n i) 2
    have h2 := integral_log_sq_le (rowMax1 n i) (rowMax1_pos n i) (rowMax1_le_one n i)
    linarith
  have hsum2 : expSum M (1 / (n : ℝ)) 1 ≤
      (-1 + 2 * Real.sqrt (1 / (n : ℝ)))
        + (Real.log (1 + 1 / (n : ℝ)) - Real.log (1 / (n : ℝ))) / (M : ℝ) := by
    have h1 := expSum_le M hMpos (1 / (n : ℝ)) hμ0 1
    have h2 := integral_log_lin_le (1 / (n : ℝ)) hμ0 hμ1
    linarith
  have hsum2' : (n : ℝ) * expSum M (1 / (n : ℝ)) 1 ≤
      (n : ℝ) * ((-1 + 2 * Real.sqrt (1 / (n : ℝ)))
        + (Real.log (1 + 1 / (n : ℝ)) - Real.log (1 / (n : ℝ))) / (M : ℝ)) :=
    mul_le_mul_of_nonneg_left hsum2 hn'.le
  have hCsplit : C / M = ∑ i, (Real.log (1 + rowMax1 n i) - Real.log (rowMax1 n i)) / (M : ℝ)
      + (n : ℝ) * ((Real.log (1 + 1 / (n : ℝ)) - Real.log (1 / (n : ℝ))) / (M : ℝ)) := by
    rw [hC, add_div, Finset.sum_div, mul_div_assoc]
  rw [Finset.sum_add_distrib] at hsum1
  linarith

/-- The main finite inequality: `log P1_n ≤ n V11 + 5 ∑_i √m_i + 2 n √(1/n)`. -/
theorem log_P1_le (n : ℕ) (hn : 0 < n) :
    Real.log (P1 n) ≤
      n * V11 + 5 * ∑ i, Real.sqrt (rowMax1 n i) + 2 * (n : ℝ) * Real.sqrt (1 / (n : ℝ)) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h1 := entropy_bound_integral1 n hn
  rw [sum_xlogx_cellProb1 n hn] at h1
  have h2 := log_factorial_ge n
  have h4 := discrete_value_le_V11 hn (cellProb1 n) (cellProb1_nonneg n) (cellProb1_row_sum n)
    (cellProb1_col_sum n) (labelWeight1_cellProb1_le_one n)
  have h5 : (n : ℝ) * (-((1 / (n : ℝ)) * ∑ i, ∑ j, cellProb1 n i j *
        Real.log ((n : ℝ) * cellProb1 n i j)) - 1
        - (1 / (n : ℝ)) * ∑ k ∈ Finset.Icc (-(n : ℤ)) ((n : ℤ) - 1),
          xlogx (1 - labelWeight1 (cellProb1 n) k)) ≤ n * V11 :=
    mul_le_mul_of_nonneg_left h4 hn'.le
  have h6 : (n : ℝ) * (-((1 / (n : ℝ)) * ∑ i, ∑ j, cellProb1 n i j *
        Real.log ((n : ℝ) * cellProb1 n i j)) - 1
        - (1 / (n : ℝ)) * ∑ k ∈ Finset.Icc (-(n : ℤ)) ((n : ℤ) - 1),
          xlogx (1 - labelWeight1 (cellProb1 n) k))
      = -(n * boardEntropy1 n) - n
        - ∑ k ∈ Finset.Icc (-(n : ℤ)) ((n : ℤ) - 1),
          xlogx (1 - labelWeight1 (cellProb1 n) k) := by
    unfold boardEntropy1
    field_simp
  rw [h6] at h5
  have h7 : ∑ i : Fin n, (-2 + 5 * Real.sqrt (rowMax1 n i))
      = -2 * (n : ℝ) + 5 * ∑ i, Real.sqrt (rowMax1 n i) := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    simp
    ring
  rw [h7] at h1
  rw [log_P1_eq]
  linarith

/-! ### Control of the row maxima when `D_n ≤ 2` (inequality (3) of the notes) -/

theorem sum_rowMax1_le (n : ℕ) (hn : 2 ≤ n) (hD : boardEntropy1 n ≤ 2) :
    (∑ i, rowMax1 n i) * Real.log n ≤ n * (Real.log 2 + 2) := by
  have hn0 : 0 < n := by omega
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn0
  have h1 : ∀ i : Fin n, -∑ j, xlogx (cellProb1 n i j) ≤
      Real.log 2 + (1 - rowMax1 n i) * Real.log n := fun i => by
    obtain ⟨j₀, hj₀⟩ := exists_eq_rowMax1 n i
    exact entropy_le_of_max hn (cellProb1 n i) (cellProb1_nonneg n i) (cellProb1_row_sum n i)
      (rowMax1 n i) (cellProb1_le_rowMax1 n i) j₀ hj₀
  have h2 : ∑ i : Fin n, -∑ j, xlogx (cellProb1 n i j) ≤
      ∑ i : Fin n, (Real.log 2 + (1 - rowMax1 n i) * Real.log n) :=
    Finset.sum_le_sum fun i _ => h1 i
  have h3 : ∑ i : Fin n, -∑ j, xlogx (cellProb1 n i j) = n * Real.log n - n * boardEntropy1 n := by
    rw [← sum_xlogx_cellProb1 n hn0, Finset.sum_neg_distrib]
  have h4 : ∑ i : Fin n, (Real.log 2 + (1 - rowMax1 n i) * Real.log n)
      = n * Real.log 2 + n * Real.log n - (∑ i, rowMax1 n i) * Real.log n := by
    simp_rw [sub_mul, one_mul]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul]
    simp
    ring
  rw [h3, h4] at h2
  have h5 : (n : ℝ) * boardEntropy1 n ≤ n * 2 := mul_le_mul_of_nonneg_left hD hn'.le
  linarith

theorem sum_sqrt_rowMax1_le (n : ℕ) (hn : 2 ≤ n) (hD : boardEntropy1 n ≤ 2) :
    ∑ i, Real.sqrt (rowMax1 n i) ≤ n * Real.sqrt ((Real.log 2 + 2) / Real.log n) := by
  have hn0 : 0 < n := by omega
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn0
  have hlog : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hn)
  have hcs : (∑ i : Fin n, Real.sqrt (rowMax1 n i) * 1) ^ 2 ≤
      (∑ i : Fin n, Real.sqrt (rowMax1 n i) ^ 2) * ∑ _i : Fin n, (1 : ℝ) ^ 2 :=
    Finset.sum_mul_sq_le_sq_mul_sq _ _ _
  have hsq : ∀ i : Fin n, Real.sqrt (rowMax1 n i) ^ 2 = rowMax1 n i := fun i =>
    Real.sq_sqrt (rowMax1_pos n i).le
  simp only [mul_one, hsq, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul] at hcs
  have hsum := sum_rowMax1_le n hn hD
  have hsum' : ∑ i, rowMax1 n i ≤ n * (Real.log 2 + 2) / Real.log n := by
    rw [le_div_iff₀ hlog]
    exact hsum
  have hnonneg : 0 ≤ ∑ i, Real.sqrt (rowMax1 n i) :=
    Finset.sum_nonneg fun i _ => Real.sqrt_nonneg _
  have hbound : (∑ i : Fin n, Real.sqrt (rowMax1 n i)) ^ 2 ≤
      (n * Real.sqrt ((Real.log 2 + 2) / Real.log n)) ^ 2 := by
    have hc : 0 ≤ (Real.log 2 + 2) / Real.log n := by
      have := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)
      positivity
    rw [mul_pow, Real.sq_sqrt hc]
    calc (∑ i : Fin n, Real.sqrt (rowMax1 n i)) ^ 2
        ≤ (∑ i, rowMax1 n i) * n := by simpa using hcs
      _ ≤ (n * (Real.log 2 + 2) / Real.log n) * n := mul_le_mul_of_nonneg_right hsum' hn'.le
      _ = (n : ℝ) ^ 2 * ((Real.log 2 + 2) / Real.log n) := by ring
  exact abs_le_of_sq_le_sq' hbound (by positivity) |>.2

/-! ### `V11 ≥ -1` -/

theorem neg_one_le_V11 : -1 ≤ V11 := by
  have := neg_half_le_V11
  linarith

/-! ### The upper bound -/

/-- The error term `5 √((log 2 + 2)/log n) + 2 √(1/n)` tends to `0`. -/
theorem tendsto_upperError1 :
    Tendsto (fun n : ℕ => 5 * Real.sqrt ((Real.log 2 + 2) / Real.log (n : ℝ))
      + 2 * Real.sqrt (1 / (n : ℝ))) atTop (𝓝 0) := by
  have hnat : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have h1 : Tendsto (fun n : ℕ => (Real.log 2 + 2) / Real.log (n : ℝ)) atTop (𝓝 0) :=
    (Real.tendsto_log_atTop.comp hnat).const_div_atTop _
  have h2 : Tendsto (fun n : ℕ => 1 / (n : ℝ)) atTop (𝓝 0) :=
    hnat.const_div_atTop _
  have h3 := (Real.continuous_sqrt.tendsto 0).comp h1
  have h4 := (Real.continuous_sqrt.tendsto 0).comp h2
  have h5 := (h3.const_mul 5).add (h4.const_mul 2)
  simpa using h5

/-- **Upper bound.** For every `ε > 0`, eventually `log (P1 n) / n ≤ V11 + ε`. -/
theorem upper_bound11 : ∀ ε > 0, ∀ᶠ n : ℕ in atTop, Real.log (P1 n) / (n : ℝ) ≤ V11 + ε := by
  intro ε hε
  have herr := tendsto_upperError1.eventually_lt_const hε
  filter_upwards [herr, eventually_ge_atTop 2] with n hn h2
  have hn0 : 0 < n := by omega
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn0
  by_cases hD : boardEntropy1 n ≤ 2
  · have h1 := log_P1_le n hn0
    have h3 := sum_sqrt_rowMax1_le n h2 hD
    rw [div_le_iff₀ hn']
    have h4 : (V11 + ε) * n = n * V11 + n * ε := by ring
    rw [h4]
    have h5 : (n : ℝ) * (5 * Real.sqrt ((Real.log 2 + 2) / Real.log (n : ℝ))
        + 2 * Real.sqrt (1 / (n : ℝ))) ≤ n * ε :=
      mul_le_mul_of_nonneg_left hn.le hn'.le
    nlinarith
  · have hD := not_le.mp hD
    have h1 := log_P1_le_one_sub n hn0
    have h3 := neg_one_le_V11
    rw [div_le_iff₀ hn']
    have h4 : (n : ℝ) * (1 - boardEntropy1 n) ≤ n * (-1) :=
      mul_le_mul_of_nonneg_left (by linarith) hn'.le
    nlinarith

end A322859
