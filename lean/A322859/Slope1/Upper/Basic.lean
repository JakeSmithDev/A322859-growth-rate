import A322859.Upper.Basic
import A322859.Slope1.WellPosed

/-!
Shared definitions for the slope-1 upper bound (the analogue of `A322859/Upper/Basic.lean`).

* `validPerms1 n`: the finite set of permutations with pairwise distinct scores `p(i) - i`;
  `card_validPerms1 : card = a1 n`.
* `cellProb1 n i j`: the probability that a uniformly random such permutation sends `i` to `j`.
* `labelWeight1 p k`: the total weight `∑_{j - i = k} p i j` of the score label `k`.
-/

namespace A322859

/-- The finite set of slope-1 valid permutations of `Fin n` (those with pairwise distinct
scores `p(i) - i`). -/
noncomputable def validPerms1 (n : ℕ) : Finset (Equiv.Perm (Fin n)) :=
  open Classical in Finset.univ.filter fun p => Function.Injective (score1 p)

theorem mem_validPerms1 {n : ℕ} {p : Equiv.Perm (Fin n)} :
    p ∈ validPerms1 n ↔ Function.Injective (score1 p) := by
  classical
  simp [validPerms1]

theorem card_validPerms1 (n : ℕ) : (validPerms1 n).card = a1 n := by
  classical
  unfold validPerms1 a1
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]

theorem validPerms1_nonempty (n : ℕ) : (validPerms1 n).Nonempty := by
  rw [← Finset.card_pos, card_validPerms1]
  exact a1_pos n

/-- `cellProb1 n i j` is the probability that a uniformly random slope-1 valid permutation of
`Fin n` sends `i` to `j`. -/
noncomputable def cellProb1 (n : ℕ) (i j : Fin n) : ℝ :=
  (((validPerms1 n).filter fun p => p i = j).card : ℝ) / (a1 n : ℝ)

/-- The weight of the slope-1 score label `k` under a matrix `p`: the sum of `p i j` over the
cells with `j - i = k`. -/
noncomputable def labelWeight1 {n : ℕ} (p : Fin n → Fin n → ℝ) (k : ℤ) : ℝ :=
  ∑ i : Fin n, ∑ j : Fin n, if ((j : ℕ) : ℤ) - ((i : ℕ) : ℤ) = k then p i j else 0

end A322859
