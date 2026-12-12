import A322859.Upper.Basic

/-!
Elementary properties of the cell probabilities `p_ij = cellProb n i j` of a uniformly random
valid permutation: they are nonnegative, every row and column sums to `1`, and every score
label has weight at most `1`.
-/

namespace A322859

open Finset

theorem cellProb_nonneg (n : ℕ) (i j : Fin n) : 0 ≤ cellProb n i j := by
  unfold cellProb
  positivity

theorem a_cast_pos (n : ℕ) : (0 : ℝ) < (a n : ℝ) := by
  exact_mod_cast a_pos n

theorem cellProb_row_sum (n : ℕ) (i : Fin n) : ∑ j, cellProb n i j = 1 := by
  unfold cellProb
  rw [← Finset.sum_div, ← Nat.cast_sum]
  have h : ∑ j : Fin n, ((validPerms n).filter fun p => p i = j).card = (validPerms n).card :=
    (Finset.card_eq_sum_card_fiberwise (f := fun p : Equiv.Perm (Fin n) => p i)
      (t := Finset.univ) (fun _ _ => Finset.mem_univ _)).symm
  rw [h, card_validPerms]
  exact div_self (a_cast_pos n).ne'

theorem cellProb_col_sum (n : ℕ) (j : Fin n) : ∑ i, cellProb n i j = 1 := by
  unfold cellProb
  rw [← Finset.sum_div, ← Nat.cast_sum]
  have h : ∑ i : Fin n, ((validPerms n).filter fun p => p i = j).card = (validPerms n).card := by
    rw [Finset.card_eq_sum_card_fiberwise (f := fun p : Equiv.Perm (Fin n) => p.symm j)
      (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 1
    ext p
    simp only [Finset.mem_filter, and_congr_right_iff]
    intro _
    rw [Equiv.symm_apply_eq]
    exact eq_comm
  rw [h, card_validPerms]
  exact div_self (a_cast_pos n).ne'

/-- `cellProb` as a normalized sum of indicators. -/
theorem cellProb_eq_sum (n : ℕ) (i j : Fin n) :
    cellProb n i j = (∑ p ∈ validPerms n, if p i = j then (1 : ℝ) else 0) / (a n : ℝ) := by
  unfold cellProb
  rw [Finset.card_filter]
  push_cast
  rfl

theorem labelWeight_cellProb_eq (n : ℕ) (k : ℤ) :
    labelWeight (cellProb n) k =
      (∑ p ∈ validPerms n, ∑ i : Fin n, if score p i = k then (1 : ℝ) else 0) / (a n : ℝ) := by
  unfold labelWeight
  have h1 : ∀ i j : Fin n,
      (if 2 * ((j : ℕ) : ℤ) - ((i : ℕ) : ℤ) = k then cellProb n i j else 0) =
        (∑ p ∈ validPerms n,
          if 2 * ((j : ℕ) : ℤ) - ((i : ℕ) : ℤ) = k ∧ p i = j then (1 : ℝ) else 0) / (a n : ℝ) := by
    intro i j
    rw [cellProb_eq_sum]
    by_cases hk : 2 * ((j : ℕ) : ℤ) - ((i : ℕ) : ℤ) = k
    · simp [hk]
    · simp [hk]
  simp_rw [h1, ← Finset.sum_div]
  congr 1
  have h2 : ∀ (p : Equiv.Perm (Fin n)) (i : Fin n),
      (∑ j : Fin n, if 2 * ((j : ℕ) : ℤ) - ((i : ℕ) : ℤ) = k ∧ p i = j then (1 : ℝ) else 0) =
        if score p i = k then (1 : ℝ) else 0 := by
    intro p i
    rw [Finset.sum_eq_single (p i)]
    · simp only [and_true]
      rfl
    · intro j _ hj
      simp [Ne.symm hj]
    · simp
  calc (∑ i : Fin n, ∑ j : Fin n, ∑ p ∈ validPerms n,
          if 2 * ((j : ℕ) : ℤ) - ((i : ℕ) : ℤ) = k ∧ p i = j then (1 : ℝ) else 0)
      = ∑ i : Fin n, ∑ p ∈ validPerms n, ∑ j : Fin n,
          if 2 * ((j : ℕ) : ℤ) - ((i : ℕ) : ℤ) = k ∧ p i = j then (1 : ℝ) else 0 :=
        Finset.sum_congr rfl fun i _ => Finset.sum_comm
    _ = ∑ p ∈ validPerms n, ∑ i : Fin n, ∑ j : Fin n,
          if 2 * ((j : ℕ) : ℤ) - ((i : ℕ) : ℤ) = k ∧ p i = j then (1 : ℝ) else 0 :=
        Finset.sum_comm
    _ = ∑ p ∈ validPerms n, ∑ i : Fin n, if score p i = k then (1 : ℝ) else 0 := by
        simp_rw [h2]

theorem labelWeight_cellProb_le_one (n : ℕ) (k : ℤ) : labelWeight (cellProb n) k ≤ 1 := by
  rw [labelWeight_cellProb_eq, div_le_one (a_cast_pos n)]
  have h : ∀ p ∈ validPerms n, (∑ i : Fin n, if score p i = k then (1 : ℝ) else 0) ≤ 1 := by
    intro p hp
    have hinj := mem_validPerms.mp hp
    have : (∑ i : Fin n, if score p i = k then (1 : ℝ) else 0) =
        ((Finset.univ.filter fun i : Fin n => score p i = k).card : ℝ) := by
      rw [Finset.card_filter]
      push_cast
      rfl
    rw [this]
    have hc : (Finset.univ.filter fun i : Fin n => score p i = k).card ≤ 1 := by
      rw [Finset.card_le_one]
      intro i hi j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
      exact hinj (hi.trans hj.symm)
    exact_mod_cast hc
  calc (∑ p ∈ validPerms n, ∑ i : Fin n, if score p i = k then (1 : ℝ) else 0)
      ≤ ∑ _p ∈ validPerms n, (1 : ℝ) := Finset.sum_le_sum h
    _ = (a n : ℝ) := by simp [card_validPerms]

end A322859
