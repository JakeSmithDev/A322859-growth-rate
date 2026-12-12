import A322859.Values
import A322859.Slope1.Defs

/-!
Pinning the definition of `a1 n` against the OEIS data for A099152.

The backtracking counter `countAux` of `A322859/Values.lean` is generic in the score function,
so only the score changes: `natScore1 n i v = v + n - i`.  We prove `a1 n = count1 n` for every
`n` (`a1_eq_count1`) and evaluate `count1 n` for `n ≤ 8` inside the Lean kernel
(`decide +kernel`; no `native_decide`, no extra axioms).
-/

namespace A322859

/-- The score `v - i` shifted by `n` so that it is a natural number when `i ≤ n`. -/
def natScore1 (n i v : ℕ) : ℕ :=
  v + n - i

/-- The computable counter for A099152. -/
def count1 (n : ℕ) : ℕ :=
  countAux n (natScore1 n) n [] []

theorem natScore1_eq (n : ℕ) (p : Equiv.Perm (Fin n)) (i : Fin n) :
    ((natScore1 n i (p i) : ℕ) : ℤ) = score1 p i + n := by
  have := i.isLt
  unfold natScore1 score1
  omega

theorem injective_score1_iff (n : ℕ) (p : Equiv.Perm (Fin n)) :
    Function.Injective (score1 p) ↔
      Function.Injective (fun i : Fin n => natScore1 n i (p i)) := by
  constructor
  · intro h i j hij
    apply h
    have hi := natScore1_eq n p i
    have hj := natScore1_eq n p j
    simp only at hij
    rw [hij] at hi
    omega
  · intro h i j hij
    apply h
    have hi := natScore1_eq n p i
    have hj := natScore1_eq n p j
    simp only
    omega

/-- The sequence `a1` is computed by the backtracking counter `count1`. -/
theorem a1_eq_count1 (n : ℕ) : a1 n = count1 n := by
  unfold a1 count1
  rw [countAux_eq]
  refine Nat.card_congr ?_
  refine ((permEquivInjective n).subtypeEquiv
    (q := fun f : {f : Fin n → Fin n // Function.Injective f} =>
      Function.Injective (fun i : Fin n => natScore1 n i (f.1 i)))
    (fun p => injective_score1_iff n p)).trans ?_
  exact
    { toFun := fun f => ⟨f.1.1, f.1.2, f.2, by simp, by simp⟩
      invFun := fun f => ⟨⟨f.1, f.2.1⟩, f.2.2.1⟩
      left_inv := fun f => rfl
      right_inv := fun f => rfl }

/-! ### The first nine terms, as listed in the OEIS: 1, 1, 1, 3, 7, 23, 83, 405, 2113 -/

theorem a1_zero : a1 0 = 1 := by rw [a1_eq_count1]; decide +kernel
theorem a1_one : a1 1 = 1 := by rw [a1_eq_count1]; decide +kernel
theorem a1_two : a1 2 = 1 := by rw [a1_eq_count1]; decide +kernel
theorem a1_three : a1 3 = 3 := by rw [a1_eq_count1]; decide +kernel
theorem a1_four : a1 4 = 7 := by rw [a1_eq_count1]; decide +kernel
theorem a1_five : a1 5 = 23 := by rw [a1_eq_count1]; decide +kernel
theorem a1_six : a1 6 = 83 := by rw [a1_eq_count1]; decide +kernel
theorem a1_seven : a1 7 = 405 := by rw [a1_eq_count1]; decide +kernel
theorem a1_eight : a1 8 = 2113 := by rw [a1_eq_count1]; decide +kernel

end A322859
