import A322859.Lower.Approx
import A322859.Lower.DiscretizeBoard
import A322859.Lower.DiscretizeScore
import A322859.Lower.Counting

/-!
The lower bound `liminf (1/n) log P_n ≥ V` (notes, Section 5.3), assembled from

* `exists_goodTarget` (`Lower/Approx.lean`, Section 3): approximation by good targets,
* `cellWeight_*`, `tendsto_board` (`Lower/DiscretizeBoard.lean`) and
  `labelWeight_cellWeight_le`, `tendsto_score` (`Lower/DiscretizeScore.lean`, Section 3.1),
* `counting_lemma` (`Lower/Counting.lean`, Sections 4 and 5).

Main result: `lower_bound : ∀ ε > 0, ∀ᶠ n in atTop, V - ε ≤ log (P n) / n`.
-/

namespace A322859

open Finset Filter Topology

/-- `log n! ≤ n log n - n + log n + 1` for `n ≥ 1`. -/
theorem log_factorial_le (n : ℕ) (hn : 1 ≤ n) :
    Real.log (n.factorial : ℝ) ≤ n * Real.log n - n + Real.log n + 1 := by
  induction n, hn using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have hfac : (0 : ℝ) < n.factorial := by exact_mod_cast n.factorial_pos
    rw [Nat.factorial_succ, Nat.cast_mul, Real.log_mul (by positivity) hfac.ne']
    push_cast
    have h := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < ((n : ℝ) + 1) / n by positivity)
    rw [Real.log_div (by positivity) hn'.ne'] at h
    have h2 : 1 - (((n : ℝ) + 1) / n)⁻¹ = 1 / ((n : ℝ) + 1) := by
      field_simp
      ring
    rw [h2] at h
    have h3 : 1 ≤ ((n : ℝ) + 1) * (Real.log ((n : ℝ) + 1) - Real.log n) := by
      have := mul_le_mul_of_nonneg_left h (by positivity : (0 : ℝ) ≤ (n : ℝ) + 1)
      rwa [mul_one_div_cancel (by positivity)] at this
    nlinarith

/-- `(log n + 1)/n → 0`. -/
theorem tendsto_log_add_one_div :
    Tendsto (fun n : ℕ => (Real.log (n : ℝ) + 1) / (n : ℝ)) atTop (𝓝 0) := by
  have hnat : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have h1 : Tendsto (fun n : ℕ => Real.log (n : ℝ) / (n : ℝ)) atTop (𝓝 0) := by
    have := (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp hnat
    simpa [Function.comp_def] using this
  have h2 : Tendsto (fun n : ℕ => 1 / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_one_div_atTop_nhds_zero_nat
  have h3 := h1.add h2
  simp only [add_zero] at h3
  refine h3.congr fun n => ?_
  rw [add_div]

/-- **Lower bound.** For every `ε > 0`, eventually `V - ε ≤ log (P n) / n`. -/
theorem lower_bound : ∀ ε > 0, ∀ᶠ n : ℕ in atTop, V - ε ≤ Real.log (P n) / (n : ℝ) := by
  intro ε hε
  obtain ⟨g, b, B, η, L, hg, hΦ⟩ := exists_goodTarget (ε / 4) (by positivity)
  have h00 : ((0 : ℝ), (0 : ℝ)) ∈ unitSquare := by simp [unitSquare]
  have hbB : b ≤ B := (hg.lower _ h00).trans (hg.upper _ h00)
  have hη := hg.η_pos
  obtain ⟨N, hN⟩ := counting_lemma b B (η / 2) hg.b_pos hbB (by positivity) (ε / 4)
    (by positivity)
  have h1 := (tendsto_board hg.board).eventually
    (eventually_lt_nhds (show (∫ p in unitSquare, xlogx (g p)) <
      (∫ p in unitSquare, xlogx (g p)) + ε / 8 by linarith))
  have h2 := (tendsto_score hg).eventually
    (eventually_lt_nhds (show (∫ s in (-1 : ℝ)..2, xlogx (1 - T g s)) <
      (∫ s in (-1 : ℝ)..2, xlogx (1 - T g s)) + ε / 8 by linarith))
  have h3 := labelWeight_cellWeight_le hg
  have h4 := tendsto_log_add_one_div.eventually
    (eventually_lt_nhds (show (0 : ℝ) < ε / 8 by positivity))
  filter_upwards [h1, h2, h3, h4, eventually_ge_atTop N, eventually_ge_atTop 1]
    with n hboard hscore hlab hlog hnN hn1
  have hn0 : 0 < n := hn1
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn0
  have hc := hN n hnN (cellWeight g n) (fun i j => cellWeight_lower hg.board hn0 i j)
    (fun i j => cellWeight_upper hg.board hn0 i j) (fun i => cellWeight_row_sum hg.board hn0 i)
    (fun j => cellWeight_col_sum hg.board hn0 j) hlab
  have hfac := log_factorial_le n hn1
  set Dn : ℝ := (1 / (n : ℝ)) * ∑ i : Fin n, ∑ j : Fin n,
    cellWeight g n i j * Real.log ((n : ℝ) * cellWeight g n i j) with hDn
  set Sn : ℝ := (1 / (n : ℝ)) * ∑ k ∈ Finset.Icc (-(n : ℤ)) (2 * (n : ℤ) - 1),
    xlogx (1 - labelWeight (cellWeight g n) k) with hSn
  have hD' : ∑ i : Fin n, ∑ j : Fin n,
      cellWeight g n i j * Real.log ((n : ℝ) * cellWeight g n i j) = n * Dn := by
    rw [hDn, ← mul_assoc, mul_one_div_cancel hn'.ne', one_mul]
  have hS' : ∑ k ∈ Finset.Icc (-(n : ℤ)) (2 * (n : ℤ) - 1),
      xlogx (1 - labelWeight (cellWeight g n) k) = n * Sn := by
    rw [hSn, ← mul_assoc, mul_one_div_cancel hn'.ne', one_mul]
  rw [hD', hS'] at hc
  have hlog' : Real.log (n : ℝ) + 1 < (ε / 8) * n := by
    rwa [div_lt_iff₀ hn'] at hlog
  rw [le_div_iff₀ hn', log_P_eq']
  have hPhi : Phi g = -(∫ p in unitSquare, xlogx (g p)) - 1
      - ∫ s in (-1 : ℝ)..2, xlogx (1 - T g s) := rfl
  have hb1 : (n : ℝ) * Dn ≤ n * ((∫ p in unitSquare, xlogx (g p)) + ε / 8) :=
    mul_le_mul_of_nonneg_left hboard.le hn'.le
  have hb2 : (n : ℝ) * Sn ≤ n * ((∫ s in (-1 : ℝ)..2, xlogx (1 - T g s)) + ε / 8) :=
    mul_le_mul_of_nonneg_left hscore.le hn'.le
  have hb3 : (V - ε / 4) * n ≤ Phi g * n := mul_le_mul_of_nonneg_right hΦ hn'.le
  rw [hPhi] at hb3
  nlinarith
where
  log_P_eq' {n : ℕ} : Real.log (P n) = Real.log (a n : ℝ) - Real.log (n.factorial : ℝ) := by
    unfold P
    have ha : (0 : ℝ) < a n := by exact_mod_cast a_pos n
    rw [Real.log_div ha.ne' (by positivity)]

end A322859
