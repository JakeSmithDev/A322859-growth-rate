import A322859.Upper.Exposure
import A322859.Upper.CellProb

/-!
The exposure inequality applied to A322859 (notes, Section 2, up to the display before (4)).

Take a uniformly random valid permutation `p` and add `2n` auxiliary rows carrying a uniformly
random bijection onto the `2n` vacant score labels (out of the `3n` labels `-n, …, 2n-1`).
The combined object is uniform on a set of `a n * (2n)!` outcomes.

* `log_a_le`: subadditivity for the real rows alone, `log a(n) ≤ -∑_{ij} φ(p_ij)`.
* `entropy_bound_discrete`: the exposure inequality for all `3n` rows:

      log a(n) + log (2n)! ≤ -∑_{ij} φ(p_ij) + 2n log(2n) - ∑_k φ(1 - λ_k)
                               + ∑_i expSum M (m i) 2 + 2n * expSum M (1/(2n)) 1

  for every grid size `M ≥ 1`, where `m i` bounds the entries of row `i` of `p`.
-/

namespace A322859

open Finset

/-- Subadditivity of entropy for a uniformly random valid permutation. -/
theorem log_a_le (n : ℕ) :
    Real.log (a n : ℝ) ≤ -∑ i, ∑ j, xlogx (cellProb n i j) := by
  classical
  have hinj : Function.Injective (fun p : Equiv.Perm (Fin n) => (p : Fin n → Fin n)) :=
    DFunLike.coe_injective
  set X : Finset (Fin n → Fin n) :=
    (validPerms n).image (fun p : Equiv.Perm (Fin n) => (p : Fin n → Fin n)) with hXdef
  have hcard : X.card = a n := by
    rw [hXdef, Finset.card_image_of_injective _ hinj, card_validPerms]
  have hXne : X.Nonempty := (validPerms_nonempty n).image _
  have hmarg : ∀ i j, marginal X i j = cellProb n i j := by
    intro i j
    unfold marginal cellProb
    rw [hcard, hXdef, Finset.filter_image, Finset.card_image_of_injective _ hinj]
  have h := subadditivity X hXne
  rw [hcard] at h
  calc Real.log (a n : ℝ) ≤ ∑ r : Fin n, rowEntropy X r := h
    _ = -∑ i, ∑ j, xlogx (cellProb n i j) := by
        simp only [rowEntropy, hmarg, Finset.sum_neg_distrib]

/-! ### The labels and the outcome set

The auxiliary definitions and lemmas for `entropy_bound_discrete` live in the namespace
`A322859.Discrete`. -/

namespace Discrete

variable {n : ℕ}

/-- The label of the cell `(i, j)`: its score `2 * j - i` shifted by `n`. -/
def lab (i j : Fin n) : Fin (3 * n) :=
  ⟨2 * (j : ℕ) + n - (i : ℕ), by have := i.isLt; have := j.isLt; omega⟩

theorem lab_val (i j : Fin n) : ((lab i j : Fin (3 * n)) : ℕ) = 2 * (j : ℕ) + n - (i : ℕ) :=
  rfl

theorem lab_cast (i j : Fin n) :
    (((lab i j : Fin (3 * n)) : ℕ) : ℤ) = 2 * ((j : ℕ) : ℤ) - ((i : ℕ) : ℤ) + (n : ℤ) := by
  have := i.isLt
  rw [lab_val]
  omega

theorem lab_inj_right (i : Fin n) : Function.Injective (lab i) := by
  intro j j' h
  have h' := congrArg Fin.val h
  simp only [lab_val] at h'
  have := i.isLt
  ext
  omega

theorem lab_inj_left {i i' j : Fin n} (h : lab i j = lab i' j) : i = i' := by
  have h' := congrArg Fin.val h
  simp only [lab_val] at h'
  have := i.isLt
  have := i'.isLt
  ext
  omega

theorem lab_perm_injective {p : Equiv.Perm (Fin n)} (hp : p ∈ validPerms n) :
    Function.Injective (fun i => lab i (p i)) := by
  intro i i' h
  apply mem_validPerms.1 hp
  have h' := congrArg (fun z : Fin (3 * n) => ((z : ℕ) : ℤ)) h
  simp only [lab_cast] at h'
  unfold score
  linarith

/-- The outcomes extending the permutation `p`: the injective assignments of labels to the
`n` real rows and the `2n` auxiliary rows, in which the real row `i` gets the label of the
cell `(i, p i)`. -/
noncomputable def extOutcomes (p : Equiv.Perm (Fin n)) :
    Finset (Fin n ⊕ Fin (2 * n) → Fin (3 * n)) :=
  open Classical in
  Finset.univ.filter fun x => Function.Injective x ∧ ∀ i, x (Sum.inl i) = lab i (p i)

/-- All outcomes: a valid permutation together with an injective assignment of the vacant
labels to the auxiliary rows. -/
noncomputable def outcomes (n : ℕ) : Finset (Fin n ⊕ Fin (2 * n) → Fin (3 * n)) :=
  (validPerms n).biUnion extOutcomes

theorem mem_extOutcomes {p : Equiv.Perm (Fin n)} {x : Fin n ⊕ Fin (2 * n) → Fin (3 * n)} :
    x ∈ extOutcomes p ↔ Function.Injective x ∧ ∀ i, x (Sum.inl i) = lab i (p i) := by
  classical
  simp [extOutcomes]

theorem mem_outcomes {x : Fin n ⊕ Fin (2 * n) → Fin (3 * n)} :
    x ∈ outcomes n ↔ ∃ p ∈ validPerms n,
      Function.Injective x ∧ ∀ i, x (Sum.inl i) = lab i (p i) := by
  simp [outcomes, mem_extOutcomes]

theorem extOutcomes_pairwiseDisjoint :
    ((validPerms n : Finset (Equiv.Perm (Fin n))) : Set (Equiv.Perm (Fin n))).PairwiseDisjoint
      extOutcomes := by
  intro p _ p' _ hne
  rw [Function.onFun, Finset.disjoint_left]
  intro x hx hx'
  apply hne
  rw [mem_extOutcomes] at hx hx'
  ext i
  have := lab_inj_right i ((hx.2 i).symm.trans (hx'.2 i))
  rw [this]

theorem sum_outcomes {β : Type*} [AddCommMonoid β]
    (f : (Fin n ⊕ Fin (2 * n) → Fin (3 * n)) → β) :
    ∑ x ∈ outcomes n, f x = ∑ p ∈ validPerms n, ∑ x ∈ extOutcomes p, f x :=
  Finset.sum_biUnion extOutcomes_pairwiseDisjoint

theorem outcome_bijective {p : Equiv.Perm (Fin n)} {x : Fin n ⊕ Fin (2 * n) → Fin (3 * n)}
    (hx : x ∈ extOutcomes p) : Function.Bijective x := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨(mem_extOutcomes.1 hx).1, ?_⟩
  simp only [Fintype.card_sum, Fintype.card_fin]
  omega

theorem card_extOutcomes {p : Equiv.Perm (Fin n)} (hp : p ∈ validPerms n) :
    (extOutcomes p).card = (2 * n).factorial := by
  classical
  set S : Finset (Fin (3 * n)) := Finset.univ.image (fun i => lab i (p i)) with hS
  have hScard : S.card = n := by
    rw [hS, Finset.card_image_of_injective _ (lab_perm_injective hp), Finset.card_univ,
      Fintype.card_fin]
  have hTcard : Fintype.card {z // z ∈ Sᶜ} = 2 * n := by
    rw [Fintype.card_coe, Finset.card_compl, hScard, Fintype.card_fin]
    omega
  have hmemS : ∀ i, lab i (p i) ∈ S := fun i => by
    rw [hS]; exact Finset.mem_image_of_mem _ (Finset.mem_univ i)
  have key : (extOutcomes p).card =
      (Finset.univ : Finset (Fin (2 * n) ↪ {z // z ∈ Sᶜ})).card := by
    refine Finset.card_bij (fun x hx => ⟨fun q => ⟨x (Sum.inr q), ?_⟩, ?_⟩) ?_ ?_ ?_
    · rw [Finset.mem_compl, hS, Finset.mem_image]
      rintro ⟨i, -, hi⟩
      rw [mem_extOutcomes] at hx
      rw [← hx.2 i] at hi
      exact Sum.inl_ne_inr (hx.1 hi)
    · intro q q' h
      rw [mem_extOutcomes] at hx
      exact Sum.inr_injective (hx.1 (congrArg Subtype.val h))
    · intro x hx
      exact Finset.mem_univ _
    · intro x hx x' hx' h
      rw [mem_extOutcomes] at hx hx'
      funext r
      rcases r with i | q
      · rw [hx.2 i, hx'.2 i]
      · exact congrArg
          (fun y : Fin (2 * n) ↪ {z // z ∈ Sᶜ} => ((y q : {z // z ∈ Sᶜ}) : Fin (3 * n))) h
    · intro y _
      have hyS : ∀ q, ((y q : {z // z ∈ Sᶜ}) : Fin (3 * n)) ∉ S := fun q =>
        Finset.mem_compl.1 (y q).2
      refine ⟨Sum.elim (fun i => lab i (p i)) (fun q => ((y q : {z // z ∈ Sᶜ}) : Fin (3 * n))),
        ?_, ?_⟩
      · rw [mem_extOutcomes]
        refine ⟨Function.Injective.sumElim (lab_perm_injective hp) ?_ ?_, fun i => rfl⟩
        · intro q q' h
          exact y.injective (Subtype.ext h)
        · intro i q h
          exact hyS q (h ▸ hmemS i)
      · ext q
        rfl
  rw [key, Finset.card_univ, Fintype.card_embedding_eq, hTcard, Fintype.card_fin,
    Nat.descFactorial_self]

theorem card_outcomes (n : ℕ) : (outcomes n).card = a n * (2 * n).factorial := by
  rw [outcomes, Finset.card_biUnion extOutcomes_pairwiseDisjoint,
    Finset.sum_congr rfl (fun p hp => card_extOutcomes hp), Finset.sum_const, card_validPerms,
    smul_eq_mul]

theorem outcomes_nonempty (n : ℕ) : (outcomes n).Nonempty := by
  rw [← Finset.card_pos, card_outcomes]
  exact Nat.mul_pos (a_pos n) (Nat.factorial_pos _)

/-! ### Counting the outcomes with a prescribed coordinate -/

theorem card_filter_inl (i : Fin n) (ℓ : Fin (3 * n)) :
    ((outcomes n).filter fun x => x (Sum.inl i) = ℓ).card =
      (2 * n).factorial * ((validPerms n).filter fun p => lab i (p i) = ℓ).card := by
  have h1 : ((outcomes n).filter fun x => x (Sum.inl i) = ℓ).card =
      ∑ p ∈ validPerms n, ∑ x ∈ extOutcomes p, if x (Sum.inl i) = ℓ then 1 else 0 := by
    rw [Finset.card_filter, sum_outcomes]
  have h2 : ((validPerms n).filter fun p => lab i (p i) = ℓ).card =
      ∑ p ∈ validPerms n, if lab i (p i) = ℓ then 1 else 0 := Finset.card_filter _ _
  rw [h1, h2, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [Finset.sum_congr rfl (g := fun _ => if lab i (p i) = ℓ then 1 else 0)
    (fun x hx => by rw [(mem_extOutcomes.1 hx).2 i]),
    Finset.sum_const, card_extOutcomes hp, smul_eq_mul]

theorem card_filter_inr_swap (q q' : Fin (2 * n)) (ℓ : Fin (3 * n)) :
    ((outcomes n).filter fun x => x (Sum.inr q) = ℓ).card =
      ((outcomes n).filter fun x => x (Sum.inr q') = ℓ).card := by
  set σ : Fin n ⊕ Fin (2 * n) → Fin n ⊕ Fin (2 * n) := Sum.map id (Equiv.swap q q') with hσ
  have hσσ : ∀ r, σ (σ r) = r := by
    rintro (i | t)
    · rfl
    · simp [hσ]
  have hσinj : Function.Injective σ := fun r r' h => by rw [← hσσ r, h, hσσ]
  have hmaps : ∀ x ∈ outcomes n, x ∘ σ ∈ outcomes n := by
    intro x hx
    rw [mem_outcomes] at hx ⊢
    obtain ⟨p, hp, hinj, hl⟩ := hx
    exact ⟨p, hp, hinj.comp hσinj, fun i => hl i⟩
  have hcomp : ∀ x : Fin n ⊕ Fin (2 * n) → Fin (3 * n), (x ∘ σ) ∘ σ = x := by
    intro x
    funext r
    simp only [Function.comp_apply, hσσ]
  refine Finset.card_nbij' (fun x => x ∘ σ) (fun x => x ∘ σ) ?_ ?_ ?_ ?_
  · intro x hx
    simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hx ⊢
    refine ⟨hmaps x hx.1, ?_⟩
    simp [hσ, hx.2]
  · intro x hx
    simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hx ⊢
    refine ⟨hmaps x hx.1, ?_⟩
    simp [hσ, hx.2]
  · intro x _
    exact hcomp x
  · intro x _
    exact hcomp x

theorem sum_indicator_inr {p : Equiv.Perm (Fin n)} {x : Fin n ⊕ Fin (2 * n) → Fin (3 * n)}
    (hx : x ∈ extOutcomes p) (ℓ : Fin (3 * n)) :
    (∑ q : Fin (2 * n), if x (Sum.inr q) = ℓ then 1 else 0) =
      if (∀ i, lab i (p i) ≠ ℓ) then 1 else 0 := by
  have hbij := outcome_bijective hx
  rw [mem_extOutcomes] at hx
  obtain ⟨hinj, hl⟩ := hx
  by_cases h : ∀ i, lab i (p i) ≠ ℓ
  · rw [ite_eq_left h]
    obtain ⟨r, hr⟩ := hbij.2 ℓ
    rcases r with i | q0
    · exact absurd ((hl i).symm.trans hr) (h i)
    · rw [Finset.sum_eq_single q0, ite_eq_left hr]
      · intro q _ hq
        rw [ite_eq_right]
        intro hq'
        exact hq (Sum.inr_injective (hinj (hq'.trans hr.symm)))
      · intro h'
        exact absurd (Finset.mem_univ _) h'
  · rw [ite_eq_right h]
    push Not at h
    obtain ⟨i, hi⟩ := h
    refine Finset.sum_eq_zero fun q _ => ?_
    rw [ite_eq_right]
    intro hq
    exact Sum.inr_ne_inl (hinj (hq.trans (hi.symm.trans (hl i).symm)))

/-- The number of valid permutations for which the label `ℓ` is vacant. -/
noncomputable def vacantCount (ℓ : Fin (3 * n)) : ℕ :=
  ((validPerms n).filter fun p => ∀ i, lab i (p i) ≠ ℓ).card

theorem sum_card_filter_inr (ℓ : Fin (3 * n)) :
    ∑ q : Fin (2 * n), ((outcomes n).filter fun x => x (Sum.inr q) = ℓ).card =
      (2 * n).factorial * vacantCount ℓ := by
  have h1 : ∑ q : Fin (2 * n), ((outcomes n).filter fun x => x (Sum.inr q) = ℓ).card =
      ∑ p ∈ validPerms n, ∑ x ∈ extOutcomes p,
        ∑ q : Fin (2 * n), if x (Sum.inr q) = ℓ then 1 else 0 := by
    rw [← sum_outcomes, Finset.sum_comm]
    exact Finset.sum_congr rfl fun q _ => Finset.card_filter _ _
  have h2 : vacantCount ℓ =
      ∑ p ∈ validPerms n, if (∀ i, lab i (p i) ≠ ℓ) then 1 else 0 := Finset.card_filter _ _
  rw [h1, h2, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [Finset.sum_congr rfl (fun x hx => sum_indicator_inr hx ℓ), Finset.sum_const,
    card_extOutcomes hp, smul_eq_mul]

theorem card_filter_inr (q : Fin (2 * n)) (ℓ : Fin (3 * n)) :
    2 * n * ((outcomes n).filter fun x => x (Sum.inr q) = ℓ).card =
      (2 * n).factorial * vacantCount ℓ := by
  rw [← sum_card_filter_inr ℓ, Finset.sum_congr rfl (fun q' _ => card_filter_inr_swap q' q ℓ),
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]

/-! ### The marginals and entropies of the real rows -/

theorem marginal_inl (i : Fin n) (ℓ : Fin (3 * n)) :
    marginal (outcomes n) (Sum.inl i) ℓ =
      (((validPerms n).filter fun p => lab i (p i) = ℓ).card : ℝ) / (a n : ℝ) := by
  have hF : ((2 * n).factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
  have hA : (a n : ℝ) ≠ 0 := by exact_mod_cast (a_pos n).ne'
  unfold marginal
  rw [card_filter_inl, card_outcomes, Nat.cast_mul, Nat.cast_mul]
  field_simp

theorem marginal_inl_lab (i j : Fin n) :
    marginal (outcomes n) (Sum.inl i) (lab i j) = cellProb n i j := by
  have h : ((validPerms n).filter fun p => lab i (p i) = lab i j) =
      (validPerms n).filter fun p => p i = j :=
    Finset.filter_congr fun p _ => (lab_inj_right i).eq_iff
  rw [marginal_inl, h, cellProb]

theorem marginal_inl_of_ne (i : Fin n) (ℓ : Fin (3 * n)) (h : ∀ j, lab i j ≠ ℓ) :
    marginal (outcomes n) (Sum.inl i) ℓ = 0 := by
  rw [marginal_inl, Finset.filter_eq_empty_iff.2 (fun p _ => h (p i))]
  simp

theorem rowEntropy_inl (i : Fin n) :
    rowEntropy (outcomes n) (Sum.inl i) = -∑ j, xlogx (cellProb n i j) := by
  classical
  have h1 : ∑ ℓ : Fin (3 * n), xlogx (marginal (outcomes n) (Sum.inl i) ℓ) =
      ∑ ℓ ∈ Finset.univ.image (lab i), xlogx (marginal (outcomes n) (Sum.inl i) ℓ) := by
    symm
    apply Finset.sum_subset (Finset.subset_univ _)
    intro ℓ _ hℓ
    rw [marginal_inl_of_ne, xlogx, zero_mul]
    intro j hj
    exact hℓ (hj ▸ Finset.mem_image_of_mem _ (Finset.mem_univ j))
  unfold rowEntropy
  rw [h1, Finset.sum_image (fun j _ j' _ h => lab_inj_right i h)]
  simp only [marginal_inl_lab]

/-! ### The marginals and entropies of the auxiliary rows -/

theorem sum_ite_cellProb (i : Fin n) (ℓ : Fin (3 * n)) :
    (∑ j : Fin n, if 2 * ((j : ℕ) : ℤ) - ((i : ℕ) : ℤ) = ((ℓ : ℕ) : ℤ) - (n : ℤ)
      then cellProb n i j else 0) = marginal (outcomes n) (Sum.inl i) ℓ := by
  have hiff : ∀ j : Fin n,
      (2 * ((j : ℕ) : ℤ) - ((i : ℕ) : ℤ) = ((ℓ : ℕ) : ℤ) - (n : ℤ)) ↔ lab i j = ℓ := by
    intro j
    rw [Fin.ext_iff, ← Int.natCast_inj, lab_cast]
    constructor <;> intro h <;> linarith
  simp only [hiff]
  by_cases h : ∃ j0, lab i j0 = ℓ
  · obtain ⟨j0, rfl⟩ := h
    rw [marginal_inl_lab]
    simp only [(lab_inj_right i).eq_iff]
    simp
  · push Not at h
    rw [marginal_inl_of_ne i ℓ h]
    exact Finset.sum_eq_zero fun j _ => ite_eq_right (h j)

theorem labelWeight_shift (ℓ : Fin (3 * n)) :
    labelWeight (cellProb n) (((ℓ : ℕ) : ℤ) - (n : ℤ)) =
      ∑ i : Fin n, marginal (outcomes n) (Sum.inl i) ℓ := by
  unfold labelWeight
  exact Finset.sum_congr rfl fun i _ => sum_ite_cellProb i ℓ

theorem vacantCount_eq (ℓ : Fin (3 * n)) :
    (vacantCount ℓ : ℝ) / (a n : ℝ) =
      1 - labelWeight (cellProb n) (((ℓ : ℕ) : ℤ) - (n : ℤ)) := by
  have hA : (a n : ℝ) ≠ 0 := by exact_mod_cast (a_pos n).ne'
  have hocc : ((validPerms n).filter fun p => ¬ ∀ i, lab i (p i) ≠ ℓ).card =
      ∑ i : Fin n, ((validPerms n).filter fun p => lab i (p i) = ℓ).card := by
    have h1 : ∑ i : Fin n, ((validPerms n).filter fun p => lab i (p i) = ℓ).card =
        ∑ p ∈ validPerms n, ∑ i : Fin n, if lab i (p i) = ℓ then 1 else 0 := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => Finset.card_filter _ _
    rw [h1, Finset.card_filter]
    refine Finset.sum_congr rfl fun p hp => ?_
    by_cases h : ∀ i, lab i (p i) ≠ ℓ
    · rw [ite_eq_right (not_not.2 h)]
      exact (Finset.sum_eq_zero fun i _ => ite_eq_right (h i)).symm
    · rw [ite_eq_left h]
      push Not at h
      obtain ⟨i0, hi0⟩ := h
      rw [Finset.sum_eq_single i0, ite_eq_left hi0]
      · intro i _ hi
        rw [ite_eq_right]
        intro hi'
        exact hi (lab_perm_injective hp (hi'.trans hi0.symm))
      · intro h'
        exact absurd (Finset.mem_univ _) h'
  have htot := Finset.card_filter_add_card_filter_not (s := validPerms n)
    (fun p => ∀ i, lab i (p i) ≠ ℓ)
  rw [card_validPerms, hocc] at htot
  have htot' : (vacantCount ℓ : ℝ) +
      ∑ i : Fin n, (((validPerms n).filter fun p => lab i (p i) = ℓ).card : ℝ) = (a n : ℝ) := by
    unfold vacantCount
    exact_mod_cast htot
  rw [labelWeight_shift]
  simp only [marginal_inl]
  rw [← Finset.sum_div, eq_sub_iff_add_eq, ← add_div, htot', div_self hA]

theorem labelWeight_cellProb_nonneg (k : ℤ) : 0 ≤ labelWeight (cellProb n) k := by
  unfold labelWeight
  refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => ?_
  split_ifs
  · exact cellProb_nonneg n i j
  · exact le_rfl

theorem marginal_inr (hn : 0 < n) (q : Fin (2 * n)) (ℓ : Fin (3 * n)) :
    marginal (outcomes n) (Sum.inr q) ℓ =
      (1 - labelWeight (cellProb n) (((ℓ : ℕ) : ℤ) - (n : ℤ))) / (2 * (n : ℝ)) := by
  have hF : ((2 * n).factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
  have hA : (a n : ℝ) ≠ 0 := by exact_mod_cast (a_pos n).ne'
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have h' : 2 * (n : ℝ) * (((outcomes n).filter fun x => x (Sum.inr q) = ℓ).card : ℝ) =
      ((2 * n).factorial : ℝ) * (vacantCount ℓ : ℝ) := by
    exact_mod_cast card_filter_inr q ℓ
  rw [← vacantCount_eq]
  unfold marginal
  rw [card_outcomes, Nat.cast_mul, div_div,
    div_eq_div_iff (mul_ne_zero hA hF) (mul_ne_zero hA (mul_ne_zero two_ne_zero hn'))]
  linear_combination (a n : ℝ) * h'

theorem sum_marginal_eq_one {R Z : Type*} [Fintype R] [Fintype Z] [DecidableEq Z]
    (X : Finset (R → Z)) (hX : X.Nonempty) (r : R) : ∑ z, marginal X r z = 1 := by
  have hX' : (X.card : ℝ) ≠ 0 := by exact_mod_cast hX.card_pos.ne'
  unfold marginal
  rw [← Finset.sum_div, ← Nat.cast_sum,
    ← Finset.card_eq_sum_card_fiberwise (f := fun x : R → Z => x r)
      (fun x _ => Finset.mem_coe.2 (Finset.mem_univ _)),
    div_self hX']

theorem rowEntropy_inr (hn : 0 < n) (q : Fin (2 * n)) :
    rowEntropy (outcomes n) (Sum.inr q) = Real.log (2 * (n : ℝ)) -
      (1 / (2 * (n : ℝ))) *
        ∑ ℓ : Fin (3 * n), xlogx (1 - labelWeight (cellProb n) (((ℓ : ℕ) : ℤ) - (n : ℤ))) := by
  have hn' : (2 * (n : ℝ)) ≠ 0 := by positivity
  have hsum := sum_marginal_eq_one (outcomes n) (outcomes_nonempty n) (Sum.inr q)
  have hterm : ∀ ℓ : Fin (3 * n), xlogx (marginal (outcomes n) (Sum.inr q) ℓ) =
      (1 / (2 * (n : ℝ))) * xlogx (1 - labelWeight (cellProb n) (((ℓ : ℕ) : ℤ) - (n : ℤ))) -
        Real.log (2 * (n : ℝ)) * marginal (outcomes n) (Sum.inr q) ℓ := by
    intro ℓ
    rw [marginal_inr hn q ℓ]
    generalize 1 - labelWeight (cellProb n) (((ℓ : ℕ) : ℤ) - (n : ℤ)) = h
    unfold xlogx
    by_cases h0 : h = 0
    · rw [h0]
      simp
    · rw [Real.log_div h0 hn']
      ring
  unfold rowEntropy
  rw [Finset.sum_congr rfl (fun ℓ _ => hterm ℓ), Finset.sum_sub_distrib, ← Finset.mul_sum,
    ← Finset.mul_sum, hsum]
  ring

theorem sum_labels_eq (f : ℤ → ℝ) :
    ∑ ℓ : Fin (3 * n), f (((ℓ : ℕ) : ℤ) - (n : ℤ)) =
      ∑ k ∈ Finset.Icc (-(n : ℤ)) (2 * (n : ℤ) - 1), f k := by
  refine Finset.sum_bij (fun ℓ _ => ((ℓ : ℕ) : ℤ) - (n : ℤ)) ?_ ?_ ?_ ?_
  · intro ℓ _
    have := ℓ.isLt
    rw [Finset.mem_Icc]
    constructor <;> omega
  · intro ℓ _ ℓ' _ h
    have h' : ((ℓ : ℕ) : ℤ) - (n : ℤ) = ((ℓ' : ℕ) : ℤ) - (n : ℤ) := h
    ext
    omega
  · intro k hk
    rw [Finset.mem_Icc] at hk
    refine ⟨⟨(k + n).toNat, by omega⟩, Finset.mem_univ _, ?_⟩
    show (((k + n).toNat : ℕ) : ℤ) - (n : ℤ) = k
    omega
  · intro ℓ _
    rfl

/-! ### The blocking hypothesis -/

theorem blocking (x : Fin n ⊕ Fin (2 * n) → Fin (3 * n)) (hx : x ∈ outcomes n)
    (r : Fin n ⊕ Fin (2 * n)) (z : Fin (3 * n)) (hz : z ≠ x r)
    (hpos : 0 < marginal (outcomes n) r z) :
    ∃ O : Finset (Fin n ⊕ Fin (2 * n)),
      O.card = Sum.elim (fun _ : Fin n => 2) (fun _ : Fin (2 * n) => 1) r ∧ r ∉ O ∧
        ∀ o ∈ O, ∀ x' ∈ outcomes n, x' o = x o → x' r ≠ z := by
  classical
  obtain ⟨p, hp, hxe⟩ := mem_outcomes.1 hx
  have hxmem : x ∈ extOutcomes p := mem_extOutcomes.2 hxe
  obtain ⟨hinj, hl⟩ := hxe
  obtain ⟨ρ, hρ⟩ := (outcome_bijective hxmem).2 z
  have hρr : ρ ≠ r := by
    intro h
    rw [h] at hρ
    exact hz hρ.symm
  have hblockρ : ∀ x' ∈ outcomes n, x' ρ = x ρ → x' r ≠ z := by
    intro x' hx' h hr
    obtain ⟨p', hp', hinj', hl'⟩ := mem_outcomes.1 hx'
    exact hρr (hinj' (h.trans (hρ.trans hr.symm)))
  rcases r with i | q
  · -- a real row
    have hex : ∃ j, lab i j = z := by
      by_contra hne
      push Not at hne
      rw [marginal_inl_of_ne i z hne] at hpos
      exact lt_irrefl _ hpos
    obtain ⟨j, rfl⟩ := hex
    have hj : j ≠ p i := by
      intro h
      rw [h] at hz
      exact hz (hl i).symm
    obtain ⟨i', hpi'⟩ : ∃ i', p i' = j := ⟨p.symm j, p.apply_symm_apply j⟩
    have hii' : i' ≠ i := by
      intro h
      rw [h] at hpi'
      exact hj hpi'.symm
    have hne : (Sum.inl i' : Fin n ⊕ Fin (2 * n)) ≠ ρ := by
      intro h
      rw [← h, hl i', hpi'] at hρ
      exact hii' (lab_inj_left hρ)
    refine ⟨{Sum.inl i', ρ}, Finset.card_pair hne, ?_, ?_⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨fun h => hii' (Sum.inl_injective h).symm, fun h => hρr h.symm⟩
    · intro o ho
      rw [Finset.mem_insert, Finset.mem_singleton] at ho
      rcases ho with rfl | rfl
      · intro x' hx' h hr
        obtain ⟨p', hp', hinj', hl'⟩ := mem_outcomes.1 hx'
        rw [hl' i', hl i', hpi'] at h
        have h1 : p' i' = j := lab_inj_right i' h
        rw [hl' i] at hr
        have h2 : p' i = j := lab_inj_right i hr
        exact hii' (p'.injective (h1.trans h2.symm))
      · exact hblockρ
  · -- an auxiliary row
    refine ⟨{ρ}, Finset.card_singleton _, ?_, ?_⟩
    · rw [Finset.mem_singleton]
      exact fun h => hρr h.symm
    · intro o ho
      rw [Finset.mem_singleton] at ho
      subst ho
      exact hblockρ

end Discrete

/-- The exposure inequality for the valid permutation together with the auxiliary rows. -/
theorem entropy_bound_discrete (n : ℕ) (hn : 0 < n) (m : Fin n → ℝ)
    (hm : ∀ i j, cellProb n i j ≤ m i) (M : ℕ) (hM : 0 < M) :
    Real.log (a n : ℝ) + Real.log ((2 * n).factorial : ℝ) ≤
      -(∑ i, ∑ j, xlogx (cellProb n i j)) + 2 * (n : ℝ) * Real.log (2 * (n : ℝ))
        - ∑ k ∈ Finset.Icc (-(n : ℤ)) (2 * (n : ℤ) - 1), xlogx (1 - labelWeight (cellProb n) k)
        + ∑ i, expSum M (m i) 2 + 2 * (n : ℝ) * expSum M (1 / (2 * (n : ℝ))) 1 := by
  have hn' : (0 : ℝ) < 2 * (n : ℝ) := by positivity
  have hF : ((2 * n).factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
  have hA : (a n : ℝ) ≠ 0 := by exact_mod_cast (a_pos n).ne'
  -- the bounds on the marginals
  have hmarg : ∀ (r : Fin n ⊕ Fin (2 * n)) (z : Fin (3 * n)),
      marginal (Discrete.outcomes n) r z ≤ Sum.elim m (fun _ => 1 / (2 * (n : ℝ))) r := by
    rintro (i | q) z
    · show marginal (Discrete.outcomes n) (Sum.inl i) z ≤ m i
      by_cases h : ∃ j, Discrete.lab i j = z
      · obtain ⟨j, rfl⟩ := h
        rw [Discrete.marginal_inl_lab]
        exact hm i j
      · push Not at h
        rw [Discrete.marginal_inl_of_ne i z h]
        exact (cellProb_nonneg n i i).trans (hm i i)
    · show marginal (Discrete.outcomes n) (Sum.inr q) z ≤ 1 / (2 * (n : ℝ))
      rw [Discrete.marginal_inr hn q z]
      have := Discrete.labelWeight_cellProb_nonneg (n := n) (((z : ℕ) : ℤ) - (n : ℤ))
      exact div_le_div_of_nonneg_right (by linarith) hn'.le
  have key := exposure_inequality (Discrete.outcomes n) (Discrete.outcomes_nonempty n)
    (Sum.elim (fun _ : Fin n => 2) (fun _ : Fin (2 * n) => 1))
    (Sum.elim m (fun _ => 1 / (2 * (n : ℝ)))) hmarg
    (fun x hx r z hz hpos => Discrete.blocking x hx r z hz hpos) M hM
  -- the entropies of the real rows
  have hE1 : ∑ i : Fin n, rowEntropy (Discrete.outcomes n) (Sum.inl i) =
      -∑ i, ∑ j, xlogx (cellProb n i j) := by
    simp only [Discrete.rowEntropy_inl, Finset.sum_neg_distrib]
  -- the entropies of the auxiliary rows
  have hre : ∑ ℓ : Fin (3 * n), xlogx (1 - labelWeight (cellProb n) (((ℓ : ℕ) : ℤ) - (n : ℤ))) =
      ∑ k ∈ Finset.Icc (-(n : ℤ)) (2 * (n : ℤ) - 1), xlogx (1 - labelWeight (cellProb n) k) :=
    Discrete.sum_labels_eq fun k => xlogx (1 - labelWeight (cellProb n) k)
  have hE2 : ∑ q : Fin (2 * n), rowEntropy (Discrete.outcomes n) (Sum.inr q) =
      2 * (n : ℝ) * Real.log (2 * (n : ℝ)) -
        ∑ k ∈ Finset.Icc (-(n : ℤ)) (2 * (n : ℤ) - 1),
          xlogx (1 - labelWeight (cellProb n) k) := by
    rw [Finset.sum_congr rfl (fun q _ => Discrete.rowEntropy_inr hn q), Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hre, Nat.cast_mul, Nat.cast_ofNat, mul_sub,
      ← mul_assoc, mul_one_div_cancel hn'.ne', one_mul]
  -- the error terms
  have hE3 : ∑ r : Fin n ⊕ Fin (2 * n),
      expSum M (Sum.elim m (fun _ => 1 / (2 * (n : ℝ))) r)
        (Sum.elim (fun _ : Fin n => 2) (fun _ : Fin (2 * n) => 1) r) =
      ∑ i, expSum M (m i) 2 + 2 * (n : ℝ) * expSum M (1 / (2 * (n : ℝ))) 1 := by
    rw [Fintype.sum_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_mul, Nat.cast_ofNat]
  rw [Discrete.card_outcomes, Nat.cast_mul, Real.log_mul hA hF, Fintype.sum_sum_type, hE1, hE2,
    hE3] at key
  linarith

end A322859
