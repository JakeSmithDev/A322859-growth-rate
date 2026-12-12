import A322859.Defs

/-!
Pinning the definition of `a n` against the OEIS data for A322859.

We define a small backtracking counter `count`, prove `a n = count n` for every `n`
(`a_eq_count`), and then evaluate `count n` for `n ≤ 8` inside the Lean kernel
(`decide +kernel`; no `native_decide`, no extra axioms).
-/

namespace A322859

/-- Backtracking counter.  `countAux n sc k vals scores` is the number of ways to give the
positions `k-1, …, 0` values `< n` such that the values are pairwise distinct and avoid
`vals`, and the scores `sc i v` (position `i`, value `v`) are pairwise distinct and avoid
`scores`. -/
def countAux (n : ℕ) (sc : ℕ → ℕ → ℕ) : ℕ → List ℕ → List ℕ → ℕ
  | 0, _, _ => 1
  | k + 1, vals, scores =>
    ((List.range n).map fun v =>
      if vals.contains v || scores.contains (sc k v) then 0
      else countAux n sc k (v :: vals) (sc k v :: scores)).sum

/-- The score `2 v - i` shifted by `n` so that it is a natural number when `i ≤ n`. -/
def natScore (n i v : ℕ) : ℕ :=
  2 * v + n - i

/-- The computable counter for A322859. -/
def count (n : ℕ) : ℕ :=
  countAux n (natScore n) n [] []

/-- The specification of `countAux`. -/
def Good (n : ℕ) (sc : ℕ → ℕ → ℕ) (k : ℕ) (vals scores : List ℕ) (f : Fin k → Fin n) : Prop :=
  Function.Injective f ∧ Function.Injective (fun i : Fin k => sc i (f i)) ∧
    (∀ i : Fin k, (f i : ℕ) ∉ vals) ∧ (∀ i : Fin k, sc i (f i) ∉ scores)

theorem good_snoc (n : ℕ) (sc : ℕ → ℕ → ℕ) (k : ℕ) (vals scores : List ℕ)
    (f' : Fin k → Fin n) (v : Fin n) :
    Good n sc (k + 1) vals scores (Fin.snoc (α := fun _ => Fin n) f' v) ↔
      ((v : ℕ) ∉ vals ∧ sc k v ∉ scores) ∧
        Good n sc k ((v : ℕ) :: vals) (sc k v :: scores) f' := by
  have hsc : (fun i : Fin (k + 1) => sc i ((Fin.snoc (α := fun _ => Fin n) f' v) i)) =
      Fin.snoc (α := fun _ => ℕ) (fun i : Fin k => sc i (f' i)) (sc k v) := by
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp
    · simp
  unfold Good
  rw [hsc, Fin.snoc_injective_iff, Fin.snoc_injective_iff, Fin.forall_fin_succ',
    Fin.forall_fin_succ']
  simp only [Fin.snoc_castSucc, Fin.snoc_last, Fin.val_last, Fin.val_castSucc, Set.mem_range,
    not_exists, List.mem_cons, not_or]
  constructor
  · rintro ⟨⟨hf, hv⟩, ⟨hs, hsv⟩, ⟨h1, h2⟩, h3, h4⟩
    refine ⟨⟨h2, h4⟩, hf, hs, fun i => ⟨fun h => hv i (Fin.ext h), h1 i⟩,
      fun i => ⟨hsv i, h3 i⟩⟩
  · rintro ⟨⟨h2, h4⟩, hf, hs, h1, h3⟩
    exact ⟨⟨hf, fun i h => (h1 i).1 (congrArg Fin.val h)⟩, ⟨hs, fun i => (h3 i).1⟩,
      ⟨fun i => (h1 i).2, h2⟩, fun i => (h3 i).2, h4⟩

theorem list_sum_map_range (f : ℕ → ℕ) (n : ℕ) :
    ((List.range n).map f).sum = ∑ i : Fin n, f i := by
  rw [Fin.sum_univ_eq_sum_range]
  induction n with
  | zero => simp
  | succ n ih => simp [List.range_succ, Finset.sum_range_succ, ih]

/-- Correctness of the backtracking counter. -/
theorem countAux_eq (n : ℕ) (sc : ℕ → ℕ → ℕ) :
    ∀ (k : ℕ) (vals scores : List ℕ),
      countAux n sc k vals scores = Nat.card {f : Fin k → Fin n // Good n sc k vals scores f} := by
  intro k
  induction k with
  | zero =>
    intro vals scores
    have : Unique {f : Fin 0 → Fin n // Good n sc 0 vals scores f} :=
      { default := ⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0,
          fun i => i.elim0⟩
        uniq := fun f => Subtype.ext (funext fun i => i.elim0) }
    simp [countAux]
  | succ k ih =>
    intro vals scores
    -- split a function on `Fin (k+1)` into its last value and its initial segment
    let e : {f : Fin (k + 1) → Fin n // Good n sc (k + 1) vals scores f} ≃
        Σ v : Fin n, {f' : Fin k → Fin n //
          Good n sc (k + 1) vals scores (Fin.snoc (α := fun _ => Fin n) f' v)} :=
      ((Fin.snocEquiv (fun _ : Fin (k + 1) => Fin n)).symm.subtypeEquiv
        (q := fun q : Fin n × (Fin k → Fin n) =>
          Good n sc (k + 1) vals scores (Fin.snoc (α := fun _ => Fin n) q.2 q.1))
        (fun f => by
          show Good n sc (k + 1) vals scores f ↔ Good n sc (k + 1) vals scores
            (Fin.snoc (α := fun _ => Fin n) (Fin.init f) (f (Fin.last k)))
          rw [Fin.snoc_init_self])).trans
      (Equiv.subtypeProdEquivSigmaSubtype
        (fun (v : Fin n) (f' : Fin k → Fin n) =>
          Good n sc (k + 1) vals scores (Fin.snoc (α := fun _ => Fin n) f' v)))
    rw [Nat.card_congr e, Nat.card_sigma]
    simp only [countAux]
    rw [list_sum_map_range]
    refine Finset.sum_congr rfl fun v _ => ?_
    by_cases hbad : vals.contains (v : ℕ) || scores.contains (sc k v)
    · simp only [hbad, ↓reduceIte]
      have : IsEmpty {f' : Fin k → Fin n //
          Good n sc (k + 1) vals scores (Fin.snoc (α := fun _ => Fin n) f' v)} := by
        refine ⟨fun f' => ?_⟩
        have h := ((good_snoc n sc k vals scores f'.1 v).1 f'.2).1
        simp only [Bool.or_eq_true, List.contains_iff_mem] at hbad
        tauto
      simp
    · simp only [hbad]
      rw [ih]
      simp only [Bool.or_eq_true, List.contains_iff_mem, not_or] at hbad
      exact Nat.card_congr (Equiv.subtypeEquivRight fun f' => by
        rw [good_snoc]
        exact ⟨fun h => ⟨hbad, h⟩, fun h => h.2⟩)

/-- Injective self-maps of `Fin n` are the same as permutations of `Fin n`. -/
noncomputable def permEquivInjective (n : ℕ) :
    Equiv.Perm (Fin n) ≃ {f : Fin n → Fin n // Function.Injective f} where
  toFun p := ⟨p, p.injective⟩
  invFun f := Equiv.ofBijective f.1 (Finite.injective_iff_bijective.mp f.2)
  left_inv p := by ext i; simp
  right_inv f := by ext i; simp

theorem natScore_eq (n : ℕ) (p : Equiv.Perm (Fin n)) (i : Fin n) :
    ((natScore n i (p i) : ℕ) : ℤ) = score p i + n := by
  have := i.isLt
  unfold natScore score
  omega

theorem injective_score_iff (n : ℕ) (p : Equiv.Perm (Fin n)) :
    Function.Injective (score p) ↔
      Function.Injective (fun i : Fin n => natScore n i (p i)) := by
  constructor
  · intro h i j hij
    apply h
    have hi := natScore_eq n p i
    have hj := natScore_eq n p j
    simp only at hij
    rw [hij] at hi
    omega
  · intro h i j hij
    apply h
    have hi := natScore_eq n p i
    have hj := natScore_eq n p j
    simp only
    omega

/-- The sequence `a` is computed by the backtracking counter `count`. -/
theorem a_eq_count (n : ℕ) : a n = count n := by
  unfold a count
  rw [countAux_eq]
  refine Nat.card_congr ?_
  refine ((permEquivInjective n).subtypeEquiv
    (q := fun f : {f : Fin n → Fin n // Function.Injective f} =>
      Function.Injective (fun i : Fin n => natScore n i (f.1 i)))
    (fun p => injective_score_iff n p)).trans ?_
  exact
    { toFun := fun f => ⟨f.1.1, f.1.2, f.2, by simp, by simp⟩
      invFun := fun f => ⟨⟨f.1, f.2.1⟩, f.2.2.1⟩
      left_inv := fun f => rfl
      right_inv := fun f => rfl }

/-! ### The first nine terms, as listed in the OEIS: 1, 1, 2, 4, 14, 52, 256, 1396, 9064 -/

theorem a_zero : a 0 = 1 := by rw [a_eq_count]; decide +kernel
theorem a_one : a 1 = 1 := by rw [a_eq_count]; decide +kernel
theorem a_two : a 2 = 2 := by rw [a_eq_count]; decide +kernel
theorem a_three : a 3 = 4 := by rw [a_eq_count]; decide +kernel
theorem a_four : a 4 = 14 := by rw [a_eq_count]; decide +kernel
theorem a_five : a 5 = 52 := by rw [a_eq_count]; decide +kernel
theorem a_six : a 6 = 256 := by rw [a_eq_count]; decide +kernel
theorem a_seven : a 7 = 1396 := by rw [a_eq_count]; decide +kernel
theorem a_eight : a 8 = 9064 := by rw [a_eq_count]; decide +kernel

end A322859
