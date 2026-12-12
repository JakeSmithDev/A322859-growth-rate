import A322859.Slope1.Upper.Basic

/-!
Elementary properties of the cell probabilities `cellProb1 n i j` of a uniformly random slope-1
valid permutation (the analogue of `A322859/Upper/CellProb.lean`): they are nonnegative, every
row and column sums to `1`, and every score label `j - i` has weight at most `1`.
-/

namespace A322859

open Finset

theorem cellProb1_nonneg (n : ℕ) (i j : Fin n) : 0 ≤ cellProb1 n i j := by
  unfold cellProb1
  positivity

theorem a1_cast_pos (n : ℕ) : (0 : ℝ) < (a1 n : ℝ) := by
  exact_mod_cast a1_pos n

theorem cellProb1_row_sum (n : ℕ) (i : Fin n) : ∑ j, cellProb1 n i j = 1 := by
  unfold cellProb1
  rw [← Finset.sum_div, ← Nat.cast_sum]
  have h : ∑ j : Fin n, ((validPerms1 n).filter fun p => p i = j).card = (validPerms1 n).card :=
    (Finset.card_eq_sum_card_fiberwise (f := fun p : Equiv.Perm (Fin n) => p i)
      (t := Finset.univ) (fun _ _ => Finset.mem_univ _)).symm
  rw [h, card_validPerms1]
  exact div_self (a1_cast_pos n).ne'

theorem cellProb1_col_sum (n : ℕ) (j : Fin n) : ∑ i, cellProb1 n i j = 1 := by
  unfold cellProb1
  rw [← Finset.sum_div, ← Nat.cast_sum]
  have h : ∑ i : Fin n, ((validPerms1 n).filter fun p => p i = j).card = (validPerms1 n).card := by
    rw [Finset.card_eq_sum_card_fiberwise (f := fun p : Equiv.Perm (Fin n) => p.symm j)
      (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 1
    ext p
    simp only [Finset.mem_filter, and_congr_right_iff]
    intro _
    rw [Equiv.symm_apply_eq]
    exact eq_comm
  rw [h, card_validPerms1]
  exact div_self (a1_cast_pos n).ne'

/-- `cellProb1` as a normalized sum of indicators. -/
theorem cellProb1_eq_sum (n : ℕ) (i j : Fin n) :
    cellProb1 n i j = (∑ p ∈ validPerms1 n, if p i = j then (1 : ℝ) else 0) / (a1 n : ℝ) := by
  unfold cellProb1
  rw [Finset.card_filter]
  push_cast
  rfl

theorem labelWeight1_cellProb1_eq (n : ℕ) (k : ℤ) :
    labelWeight1 (cellProb1 n) k =
      (∑ p ∈ validPerms1 n, ∑ i : Fin n, if score1 p i = k then (1 : ℝ) else 0) / (a1 n : ℝ) := by
  unfold labelWeight1
  have h1 : ∀ i j : Fin n,
      (if ((j : ℕ) : ℤ) - ((i : ℕ) : ℤ) = k then cellProb1 n i j else 0) =
        (∑ p ∈ validPerms1 n,
          if ((j : ℕ) : ℤ) - ((i : ℕ) : ℤ) = k ∧ p i = j then (1 : ℝ) else 0) / (a1 n : ℝ) := by
    intro i j
    rw [cellProb1_eq_sum]
    by_cases hk : ((j : ℕ) : ℤ) - ((i : ℕ) : ℤ) = k
    · simp [hk]
    · simp [hk]
  simp_rw [h1, ← Finset.sum_div]
  congr 1
  have h2 : ∀ (p : Equiv.Perm (Fin n)) (i : Fin n),
      (∑ j : Fin n, if ((j : ℕ) : ℤ) - ((i : ℕ) : ℤ) = k ∧ p i = j then (1 : ℝ) else 0) =
        if score1 p i = k then (1 : ℝ) else 0 := by
    intro p i
    rw [Finset.sum_eq_single (p i)]
    · simp only [and_true]
      rfl
    · intro j _ hj
      simp [Ne.symm hj]
    · simp
  calc (∑ i : Fin n, ∑ j : Fin n, ∑ p ∈ validPerms1 n,
          if ((j : ℕ) : ℤ) - ((i : ℕ) : ℤ) = k ∧ p i = j then (1 : ℝ) else 0)
      = ∑ i : Fin n, ∑ p ∈ validPerms1 n, ∑ j : Fin n,
          if ((j : ℕ) : ℤ) - ((i : ℕ) : ℤ) = k ∧ p i = j then (1 : ℝ) else 0 :=
        Finset.sum_congr rfl fun i _ => Finset.sum_comm
    _ = ∑ p ∈ validPerms1 n, ∑ i : Fin n, ∑ j : Fin n,
          if ((j : ℕ) : ℤ) - ((i : ℕ) : ℤ) = k ∧ p i = j then (1 : ℝ) else 0 :=
        Finset.sum_comm
    _ = ∑ p ∈ validPerms1 n, ∑ i : Fin n, if score1 p i = k then (1 : ℝ) else 0 := by
        simp_rw [h2]

theorem labelWeight1_cellProb1_le_one (n : ℕ) (k : ℤ) : labelWeight1 (cellProb1 n) k ≤ 1 := by
  rw [labelWeight1_cellProb1_eq, div_le_one (a1_cast_pos n)]
  have h : ∀ p ∈ validPerms1 n, (∑ i : Fin n, if score1 p i = k then (1 : ℝ) else 0) ≤ 1 := by
    intro p hp
    have hinj := mem_validPerms1.mp hp
    have : (∑ i : Fin n, if score1 p i = k then (1 : ℝ) else 0) =
        ((Finset.univ.filter fun i : Fin n => score1 p i = k).card : ℝ) := by
      rw [Finset.card_filter]
      push_cast
      rfl
    rw [this]
    have hc : (Finset.univ.filter fun i : Fin n => score1 p i = k).card ≤ 1 := by
      rw [Finset.card_le_one]
      intro i hi j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
      exact hinj (hi.trans hj.symm)
    exact_mod_cast hc
  calc (∑ p ∈ validPerms1 n, ∑ i : Fin n, if score1 p i = k then (1 : ℝ) else 0)
      ≤ ∑ _p ∈ validPerms1 n, (1 : ℝ) := Finset.sum_le_sum h
    _ = (a1 n : ℝ) := by simp [card_validPerms1]

end A322859
