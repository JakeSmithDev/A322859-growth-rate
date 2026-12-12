import A322859.LowerBound
import A322859.Slope1.Lower.Approx
import A322859.Slope1.Lower.DiscretizeScore
import A322859.Slope1.Lower.Counting

/-!
The slope-1 lower bound `liminf (1/n) log P1_n ≥ V11` (notes-slope, Section 13.1, "Lower
bound"), assembled exactly as `lower_bound` in `A322859/LowerBound.lean` from

* `exists_goodTarget11` (`Slope1/Lower/Approx.lean`): approximation by good targets,
* `cellWeight_*`, `tendsto_board` (`Lower/DiscretizeBoard.lean`, rule-independent) and
  `labelWeight1_cellWeight_le`, `tendsto_score11` (`Slope1/Lower/DiscretizeScore.lean`),
* `counting_lemma11` (`Slope1/Lower/Counting.lean`).

Main result: `lower_bound11 : ∀ ε > 0, ∀ᶠ n in atTop, V11 - ε ≤ log (P1 n) / n`.
-/

namespace A322859

open Finset Filter Topology

/-- **Lower bound.** For every `ε > 0`, eventually `V11 - ε ≤ log (P1 n) / n`. -/
theorem lower_bound11 : ∀ ε > 0, ∀ᶠ n : ℕ in atTop, V11 - ε ≤ Real.log (P1 n) / (n : ℝ) := by
  intro ε hε
  obtain ⟨g, b, B, η, L, hg, hΦ⟩ := exists_goodTarget11 (ε / 4) (by positivity)
  have h00 : ((0 : ℝ), (0 : ℝ)) ∈ unitSquare := by simp [unitSquare]
  have hbB : b ≤ B := (hg.lower _ h00).trans (hg.upper _ h00)
  have hη := hg.η_pos
  obtain ⟨N, hN⟩ := counting_lemma11 b B (η / 2) hg.b_pos hbB (by positivity) (ε / 4)
    (by positivity)
  have h1 := (tendsto_board hg.board).eventually
    (eventually_lt_nhds (show (∫ p in unitSquare, xlogx (g p)) <
      (∫ p in unitSquare, xlogx (g p)) + ε / 8 by linarith))
  have h2 := (tendsto_score11 hg).eventually
    (eventually_lt_nhds (show (∫ s in (-1 : ℝ)..1, xlogx (1 - T11 g s)) <
      (∫ s in (-1 : ℝ)..1, xlogx (1 - T11 g s)) + ε / 8 by linarith))
  have h3 := labelWeight1_cellWeight_le hg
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
  set Sn : ℝ := (1 / (n : ℝ)) * ∑ k ∈ Finset.Icc (-(n : ℤ)) ((n : ℤ) - 1),
    xlogx (1 - labelWeight1 (cellWeight g n) k) with hSn
  have hD' : ∑ i : Fin n, ∑ j : Fin n,
      cellWeight g n i j * Real.log ((n : ℝ) * cellWeight g n i j) = n * Dn := by
    rw [hDn, ← mul_assoc, mul_one_div_cancel hn'.ne', one_mul]
  have hS' : ∑ k ∈ Finset.Icc (-(n : ℤ)) ((n : ℤ) - 1),
      xlogx (1 - labelWeight1 (cellWeight g n) k) = n * Sn := by
    rw [hSn, ← mul_assoc, mul_one_div_cancel hn'.ne', one_mul]
  rw [hD', hS'] at hc
  have hlog' : Real.log (n : ℝ) + 1 < (ε / 8) * n := by
    rwa [div_lt_iff₀ hn'] at hlog
  rw [le_div_iff₀ hn', log_P1_eq']
  have hPhi : Phi11 g = -(∫ p in unitSquare, xlogx (g p)) - 1
      - ∫ s in (-1 : ℝ)..1, xlogx (1 - T11 g s) := rfl
  have hb1 : (n : ℝ) * Dn ≤ n * ((∫ p in unitSquare, xlogx (g p)) + ε / 8) :=
    mul_le_mul_of_nonneg_left hboard.le hn'.le
  have hb2 : (n : ℝ) * Sn ≤ n * ((∫ s in (-1 : ℝ)..1, xlogx (1 - T11 g s)) + ε / 8) :=
    mul_le_mul_of_nonneg_left hscore.le hn'.le
  have hb3 : (V11 - ε / 4) * n ≤ Phi11 g * n := mul_le_mul_of_nonneg_right hΦ hn'.le
  rw [hPhi] at hb3
  nlinarith
where
  log_P1_eq' {n : ℕ} : Real.log (P1 n) = Real.log (a1 n : ℝ) - Real.log (n.factorial : ℝ) := by
    unfold P1
    have ha : (0 : ℝ) < a1 n := by exact_mod_cast a1_pos n
    rw [Real.log_div ha.ne' (by positivity)]

end A322859
