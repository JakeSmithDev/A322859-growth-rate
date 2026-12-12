import A322859.WellPosed

/-!
Shared definitions for the upper bound (notes, Section 2).

* `validPerms n`: the finite set of valid permutations; `card_validPerms : card = a n`.
* `cellProb n i j`: the probability `p_ij` that a uniformly random valid permutation sends
  `i` to `j`.
* `labelWeight p k`: the total weight `∑_{2j - i = k} p i j` of the score label `k`.
* `expSum M m d`: the Riemann-type sum `(1/M) ∑_{t<M} log (m + ((M-t)/M)^d)` produced by the
  exposure argument with clocks on a grid of size `M`.
-/

namespace A322859

/-- The finite set of valid permutations of `Fin n` (those with pairwise distinct scores). -/
noncomputable def validPerms (n : ℕ) : Finset (Equiv.Perm (Fin n)) :=
  open Classical in Finset.univ.filter fun p => Function.Injective (score p)

theorem mem_validPerms {n : ℕ} {p : Equiv.Perm (Fin n)} :
    p ∈ validPerms n ↔ Function.Injective (score p) := by
  classical
  simp [validPerms]

theorem card_validPerms (n : ℕ) : (validPerms n).card = a n := by
  classical
  unfold validPerms a
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]

theorem validPerms_nonempty (n : ℕ) : (validPerms n).Nonempty := by
  rw [← Finset.card_pos, card_validPerms]
  exact a_pos n

/-- `cellProb n i j` is the probability that a uniformly random valid permutation of `Fin n`
sends `i` to `j` (the `p_ij` of the notes). -/
noncomputable def cellProb (n : ℕ) (i j : Fin n) : ℝ :=
  (((validPerms n).filter fun p => p i = j).card : ℝ) / (a n : ℝ)

/-- The weight of the score label `k` under a matrix `p`: the sum of `p i j` over the cells
with `2 * j - i = k`. -/
noncomputable def labelWeight {n : ℕ} (p : Fin n → Fin n → ℝ) (k : ℤ) : ℝ :=
  ∑ i : Fin n, ∑ j : Fin n, if 2 * ((j : ℕ) : ℤ) - ((i : ℕ) : ℤ) = k then p i j else 0

/-- The Riemann-type sum `(1/M) ∑_{t < M} log (m + ((M - t)/M)^d)`. -/
noncomputable def expSum (M : ℕ) (m : ℝ) (d : ℕ) : ℝ :=
  (1 / (M : ℝ)) *
    ∑ t ∈ Finset.range M, Real.log (m + (((M - t : ℕ) : ℝ) / (M : ℝ)) ^ d)

end A322859
