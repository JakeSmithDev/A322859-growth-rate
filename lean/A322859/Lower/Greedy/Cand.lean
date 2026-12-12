import A322859.Lower.Greedy.Basic

/-!
One-step estimates for the number of switch candidates (notes, Section 5.1, inequality (15)).

For a fixed pair (row `i`, column `j`), in a state `h` that is a matching with
`k = h.length ≤ n - 2` cells and all tracked degrees within `1/2` of their initial values:

* the conditional expected change of `candCount h i j` at the next step is at least
  `c₀ 1[10 k < n] - (C₁/n) candCount h i j`;
* every possible change is at most `2` in absolute value (at most two candidates are lost, at
  most one is gained).
-/

namespace A322859

namespace Greedy

open Finset

variable {n : ℕ} [LabelRule n]

/-! ### Candidates after one step -/

open Classical in
/-- `candCount` unfolded. -/
theorem cand_count_eq (h : List (Cell n)) (i j : Fin n) :
    candCount h i j = (h.toFinset.filter fun f => IsCand h i j f).card :=
  rfl

/-- (a) The candidates among the old cells after the cell `e` has been added. -/
theorem cand_isCand_cons (e : Cell n) (h : List (Cell n)) (i j : Fin n) (f : Cell n) :
    IsCand (e :: h) i j f ↔
      IsCand h i j f ∧ lbl e ≠ lbl (i, f.2) ∧ lbl e ≠ lbl (f.1, j) := by
  unfold IsCand
  rw [lblFree_cons, lblFree_cons]
  tauto

/-- (b) The new cell is a candidate as soon as its two cross labels are distinct and free. -/
theorem cand_isCand_new {e : Cell n} {h : List (Cell n)} {i j : Fin n}
    (h1 : e.1 ≠ i) (h2 : e.2 ≠ j) (h3 : lbl (i, e.2) ≠ lbl (e.1, j))
    (h4 : lblFree h (lbl (i, e.2))) (h5 : lblFree h (lbl (e.1, j))) :
    IsCand (e :: h) i j e := by
  rw [cand_isCand_cons]
  refine ⟨⟨h1, h2, h3, h4, h5⟩, ?_, ?_⟩
  · intro heq
    exact h1 (@lbl_injective_left n _ e.2 e.1 i heq)
  · intro heq
    exact h2 (@lbl_injective_right n _ e.1 e.2 j heq)

open Classical in
/-- The count after a step: the surviving old candidates, plus possibly the new cell. -/
theorem cand_count_cons {e : Cell n} {h : List (Cell n)} (he : e ∉ h) (i j : Fin n) :
    candCount (e :: h) i j =
      ((h.toFinset.filter fun f => IsCand h i j f).filter
        fun f => lbl e ≠ lbl (i, f.2) ∧ lbl e ≠ lbl (f.1, j)).card +
      (if IsCand (e :: h) i j e then 1 else 0) := by
  rw [cand_count_eq, List.toFinset_cons, Finset.filter_insert]
  have hfilt : (h.toFinset.filter fun f => IsCand (e :: h) i j f) =
      ((h.toFinset.filter fun f => IsCand h i j f).filter
        fun f => lbl e ≠ lbl (i, f.2) ∧ lbl e ≠ lbl (f.1, j)) := by
    rw [Finset.filter_filter]
    refine Finset.filter_congr fun f _ => ?_
    exact cand_isCand_cons e h i j f
  have hnot : e ∉ h.toFinset.filter fun f => IsCand (e :: h) i j f := by
    intro hmem
    exact he (List.mem_toFinset.mp (Finset.mem_filter.mp hmem).1)
  split_ifs with hc
  · rw [Finset.card_insert_of_notMem hnot, hfilt]
  · rw [hfilt, add_zero]

open Classical in
/-- The count before a step: the surviving candidates plus the lost ones. -/
theorem cand_count_split (e : Cell n) (h : List (Cell n)) (i j : Fin n) :
    candCount h i j =
      ((h.toFinset.filter fun f => IsCand h i j f).filter
        fun f => lbl e ≠ lbl (i, f.2) ∧ lbl e ≠ lbl (f.1, j)).card +
      ((h.toFinset.filter fun f => IsCand h i j f).filter
        fun f => ¬(lbl e ≠ lbl (i, f.2) ∧ lbl e ≠ lbl (f.1, j))).card := by
  rw [cand_count_eq, Finset.card_filter_add_card_filter_not]

open Classical in
/-- In a matching at most two candidates are lost in a step. -/
theorem cand_lost_le_two {h : List (Cell n)} (hm : IsMatching h) (e : Cell n) (i j : Fin n) :
    ((h.toFinset.filter fun f => IsCand h i j f).filter
        fun f => ¬(lbl e ≠ lbl (i, f.2) ∧ lbl e ≠ lbl (f.1, j))).card ≤ 2 := by
  have hsub : ((h.toFinset.filter fun f => IsCand h i j f).filter
        fun f => ¬(lbl e ≠ lbl (i, f.2) ∧ lbl e ≠ lbl (f.1, j))) ⊆
      (h.toFinset.filter fun f => lbl (i, f.2) = lbl e) ∪
        (h.toFinset.filter fun f => lbl (f.1, j) = lbl e) := by
    intro f hf
    simp only [Finset.mem_filter, List.mem_toFinset, Finset.mem_union] at hf ⊢
    obtain ⟨⟨hfh, -⟩, hne⟩ := hf
    by_cases h1 : lbl e = lbl (i, f.2)
    · exact Or.inl ⟨hfh, h1.symm⟩
    · by_cases h2 : lbl e = lbl (f.1, j)
      · exact Or.inr ⟨hfh, h2.symm⟩
      · exact absurd ⟨h1, h2⟩ hne
  have hc1 : (h.toFinset.filter fun f => lbl (i, f.2) = lbl e).card ≤ 1 := by
    rw [Finset.card_le_one]
    intro f hf f' hf'
    simp only [Finset.mem_filter, List.mem_toFinset] at hf hf'
    have h2 : f.2 = f'.2 := @lbl_injective_right n _ i f.2 f'.2 (hf.2.trans hf'.2.symm)
    exact List.inj_on_of_nodup_map hm.2.1 hf.1 hf'.1 h2
  have hc2 : (h.toFinset.filter fun f => lbl (f.1, j) = lbl e).card ≤ 1 := by
    rw [Finset.card_le_one]
    intro f hf f' hf'
    simp only [Finset.mem_filter, List.mem_toFinset] at hf hf'
    have h2 : f.1 = f'.1 := @lbl_injective_left n _ j f.1 f'.1 (hf.2.trans hf'.2.symm)
    exact List.inj_on_of_nodup_map hm.1 hf.1 hf'.1 h2
  have h1 := Finset.card_le_card hsub
  have h2 := Finset.card_union_le (h.toFinset.filter fun f => lbl (i, f.2) = lbl e)
    (h.toFinset.filter fun f => lbl (f.1, j) = lbl e)
  omega

/-- The increment bound: at most two candidates are lost and at most one is gained. -/
theorem cand_abs_le_two {h : List (Cell n)} (hm : IsMatching h) {e : Cell n} (he : e ∉ h)
    (i j : Fin n) : |(candCount (e :: h) i j : ℝ) - candCount h i j| ≤ 2 := by
  classical
  have h1 := cand_count_cons he i j
  have h2 := cand_count_split e h i j
  have h3 := cand_lost_le_two hm e i j
  have hg : (if IsCand (e :: h) i j e then 1 else 0 : ℕ) ≤ 1 := by
    split_ifs <;> simp
  generalize (if IsCand (e :: h) i j e then 1 else 0 : ℕ) = g at h1 hg
  have ha : candCount h i j ≤ candCount (e :: h) i j + 2 := by omega
  have hb : candCount (e :: h) i j ≤ candCount h i j + 2 := by omega
  have ha' : (candCount h i j : ℝ) ≤ candCount (e :: h) i j + 2 := by exact_mod_cast ha
  have hb' : (candCount (e :: h) i j : ℝ) ≤ candCount h i j + 2 := by exact_mod_cast hb
  rw [abs_le]
  constructor <;> linarith

open Classical in
/-- The number of lost candidates is at most the number of (candidate, cross label) pairs whose
label is taken. -/
theorem cand_lost_le_sum (e : Cell n) (h : List (Cell n)) (i j : Fin n) :
    (((h.toFinset.filter fun f => IsCand h i j f).filter
        fun f => ¬(lbl e ≠ lbl (i, f.2) ∧ lbl e ≠ lbl (f.1, j))).card : ℝ) ≤
      ∑ f ∈ h.toFinset.filter fun f => IsCand h i j f,
        ((if lbl e = lbl (i, f.2) then (1 : ℝ) else 0) +
          (if lbl e = lbl (f.1, j) then (1 : ℝ) else 0)) := by
  rw [Finset.natCast_card_filter]
  refine Finset.sum_le_sum fun f _ => ?_
  have ha : (0 : ℝ) ≤ (if lbl e = lbl (i, f.2) then (1 : ℝ) else 0) := by
    split_ifs <;> norm_num
  have hb : (0 : ℝ) ≤ (if lbl e = lbl (f.1, j) then (1 : ℝ) else 0) := by
    split_ifs <;> norm_num
  by_cases h0 : ¬(lbl e ≠ lbl (i, f.2) ∧ lbl e ≠ lbl (f.1, j))
  · rw [ite_eq_left h0]
    by_cases h1 : lbl e = lbl (i, f.2)
    · rw [ite_eq_left h1]
      linarith
    · have h2 : lbl e = lbl (f.1, j) := by
        by_contra h2
        exact h0 ⟨h1, h2⟩
      rw [ite_eq_left h2]
      linarith
  · rw [ite_eq_right h0]
    linarith

open Classical in
/-- The change of the count in one step is at least the gain minus the loss bound. -/
theorem cand_step_ge {e : Cell n} {h : List (Cell n)} (he : e ∉ h) (i j : Fin n) :
    (if IsCand (e :: h) i j e then (1 : ℝ) else 0) -
      ∑ f ∈ h.toFinset.filter fun f => IsCand h i j f,
        ((if lbl e = lbl (i, f.2) then (1 : ℝ) else 0) +
          (if lbl e = lbl (f.1, j) then (1 : ℝ) else 0)) ≤
      (candCount (e :: h) i j : ℝ) - candCount h i j := by
  have h1 := cand_count_cons he i j
  have h2 := cand_count_split e h i j
  have h3 := cand_lost_le_sum e h i j
  rw [h1, h2]
  push_cast
  linarith

/-! ### The expected loss -/

/-- Any given label is taken at the next step with probability at most `3 / (n γ)`. -/
theorem cand_prob_lbl_le {w : Fin n → Fin n → ℝ} {b B γ : ℝ} (hw : WeightHyp n w b B γ)
    {h : List (Cell n)} (hm : IsMatching h) (hk : h.length + 2 ≤ n) (hg : Good w h (1 / 2))
    (s : ℤ) :
    ∑ e : Cell n, (if lbl e = s then greedyP w h e else 0) ≤ 3 / ((n : ℝ) * γ) := by
  have hk' : h.length < n := by omega
  have hn : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hr := regular_of_good hw hm hk' (by norm_num) hg
  have hZ := (Z_bounds hw hm hk' hg).1
  have hql := ql_ge hw s hk'.le
  have hγ := hw.γ_pos
  have hD := (abs_le.mp (hg.2.2 s)).2
  have hl := hw.lblWeight_le_one s
  rw [sum_greedyP_lbl hr]
  have hnum : ind (lblFree h s) * Dlbl w h s ≤ 3 / 2 := by
    by_cases hs : lblFree h s
    · rw [ind_of hs, one_mul]
      linarith
    · rw [ind_of_not hs, zero_mul]
      norm_num
  have hZ' : (n : ℝ) / 2 ≤ Z w h := by linarith
  have hden : γ * ((n : ℝ) / 2) ≤ ql w s h.length * Z w h :=
    mul_le_mul hql hZ' (by positivity) (le_trans hγ.le hql)
  calc ind (lblFree h s) * Dlbl w h s / (ql w s h.length * Z w h)
      ≤ 3 / 2 / (γ * ((n : ℝ) / 2)) :=
        div_le_div₀ (by norm_num) hnum (by positivity) hden
    _ = 3 / ((n : ℝ) * γ) := by
        field_simp

open Classical in
/-- The expected loss is at most `(6 / (n γ))` times the number of candidates. -/
theorem cand_expected_loss_le {w : Fin n → Fin n → ℝ} {b B γ : ℝ} (hw : WeightHyp n w b B γ)
    {h : List (Cell n)} (hm : IsMatching h) (hk : h.length + 2 ≤ n) (hg : Good w h (1 / 2))
    (i j : Fin n) :
    ∑ e : Cell n, greedyP w h e *
        ∑ f ∈ h.toFinset.filter fun f => IsCand h i j f,
          ((if lbl e = lbl (i, f.2) then (1 : ℝ) else 0) +
            (if lbl e = lbl (f.1, j) then (1 : ℝ) else 0)) ≤
      6 / ((n : ℝ) * γ) * (candCount h i j : ℝ) := by
  have hswap : ∑ e : Cell n, greedyP w h e *
        ∑ f ∈ h.toFinset.filter fun f => IsCand h i j f,
          ((if lbl e = lbl (i, f.2) then (1 : ℝ) else 0) +
            (if lbl e = lbl (f.1, j) then (1 : ℝ) else 0)) =
      ∑ f ∈ h.toFinset.filter fun f => IsCand h i j f,
        (∑ e : Cell n, (if lbl e = lbl (i, f.2) then greedyP w h e else 0) +
          ∑ e : Cell n, (if lbl e = lbl (f.1, j) then greedyP w h e else 0)) := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun e _ => ?_
    split_ifs <;> ring
  rw [hswap, cand_count_eq]
  calc ∑ f ∈ h.toFinset.filter fun f => IsCand h i j f,
        (∑ e : Cell n, (if lbl e = lbl (i, f.2) then greedyP w h e else 0) +
          ∑ e : Cell n, (if lbl e = lbl (f.1, j) then greedyP w h e else 0))
      ≤ ∑ _f ∈ h.toFinset.filter fun f => IsCand h i j f,
          (3 / ((n : ℝ) * γ) + 3 / ((n : ℝ) * γ)) :=
        Finset.sum_le_sum fun f _ =>
          add_le_add (cand_prob_lbl_le hw hm hk hg _) (cand_prob_lbl_le hw hm hk hg _)
    _ = 6 / ((n : ℝ) * γ) * ((h.toFinset.filter fun f => IsCand h i j f).card : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul]
        ring

/-! ### Counting the cells that create a candidate -/

open Classical in
/-- The available cells whose choice creates a new candidate for `(i, j)`. -/
noncomputable def cand_cells (h : List (Cell n)) (i j : Fin n) : Finset (Cell n) :=
  Finset.univ.filter fun e =>
    rowFree h e.1 ∧ colFree h e.2 ∧ lblFree h (lbl e) ∧ e.1 ≠ i ∧ e.2 ≠ j ∧
      lbl (i, e.2) ≠ lbl (e.1, j) ∧ lblFree h (lbl (i, e.2)) ∧ lblFree h (lbl (e.1, j))

theorem cand_mem_cells {h : List (Cell n)} {i j : Fin n} {e : Cell n} :
    e ∈ cand_cells h i j ↔
      rowFree h e.1 ∧ colFree h e.2 ∧ lblFree h (lbl e) ∧ e.1 ≠ i ∧ e.2 ≠ j ∧
        lbl (i, e.2) ≠ lbl (e.1, j) ∧ lblFree h (lbl (i, e.2)) ∧ lblFree h (lbl (e.1, j)) := by
  classical
  simp only [cand_cells, Finset.mem_filter, Finset.mem_univ, true_and]

omit [LabelRule n] in
/-- A set of cells on which `g : Cell n → Fin n` is injective has at most `n` elements. -/
theorem cand_card_filter_le (P : Cell n → Prop) [DecidablePred P] (g : Cell n → Fin n)
    (hinj : ∀ e e' : Cell n, P e → P e' → g e = g e' → e = e') :
    (Finset.univ.filter P).card ≤ n := by
  have h1 : (Finset.univ.filter P).card ≤ (Finset.univ : Finset (Fin n)).card := by
    refine Finset.card_le_card_of_injOn g (fun _ _ => Finset.mem_coe.mpr (Finset.mem_univ _)) ?_
    intro e he e' he' heq
    exact hinj e e' (Finset.mem_filter.mp (Finset.mem_coe.mp he)).2
      (Finset.mem_filter.mp (Finset.mem_coe.mp he')).2 heq
  simpa using h1

omit [LabelRule n] in
theorem cand_fibre_fst (a : Fin n) :
    (Finset.univ.filter fun e : Cell n => e.1 = a).card ≤ n :=
  cand_card_filter_le _ Prod.snd fun _ _ he he' heq => Prod.ext (he.trans he'.symm) heq

omit [LabelRule n] in
theorem cand_fibre_snd (a : Fin n) :
    (Finset.univ.filter fun e : Cell n => e.2 = a).card ≤ n :=
  cand_card_filter_le _ Prod.fst fun _ _ he he' heq => Prod.ext heq (he.trans he'.symm)

theorem cand_fibre_lbl (s : ℤ) :
    (Finset.univ.filter fun e : Cell n => lbl e = s).card ≤ n :=
  cand_card_filter_le _ Prod.fst fun ⟨a, c⟩ ⟨a', c'⟩ he he' heq => by
    have h1 : a = a' := heq
    subst h1
    have h2 : c = c' := @lbl_injective_right n _ a c c' (he.trans he'.symm)
    rw [h2]

theorem cand_fibre_lbl_row (i : Fin n) (s : ℤ) :
    (Finset.univ.filter fun e : Cell n => lbl (i, e.2) = s).card ≤ n :=
  cand_card_filter_le _ Prod.fst fun ⟨a, c⟩ ⟨a', c'⟩ he he' heq => by
    have h1 : a = a' := heq
    have h2 : c = c' := @lbl_injective_right n _ i c c' (he.trans he'.symm)
    rw [h1, h2]

theorem cand_fibre_lbl_col (j : Fin n) (s : ℤ) :
    (Finset.univ.filter fun e : Cell n => lbl (e.1, j) = s).card ≤ n :=
  cand_card_filter_le _ Prod.snd fun ⟨a, c⟩ ⟨a', c'⟩ he he' heq => by
    have h1 : c = c' := heq
    have h2 : a = a' := @lbl_injective_left n _ j a a' (he.trans he'.symm)
    rw [h1, h2]

theorem cand_fibre_eq (i j : Fin n) :
    (Finset.univ.filter fun e : Cell n => lbl (i, e.2) = lbl (e.1, j)).card ≤ n :=
  cand_card_filter_le _ Prod.snd fun ⟨a, c⟩ ⟨a', c'⟩ he he' heq => by
    have h1 : c = c' := heq
    subst h1
    have h2 : a = a' := @lbl_injective_left n _ j a a' (he.symm.trans he')
    rw [h2]

omit [LabelRule n] in
/-- A used value is the value of some cell of the history. -/
theorem cand_not_free {α : Type*} {h : List (Cell n)} {ψ : Cell n → α} {a : α}
    (hne : ¬∀ f ∈ h, ψ f ≠ a) : ∃ f ∈ h, ψ f = a := by
  by_contra hcon
  exact hne fun f hf heq => hcon ⟨f, hf, heq⟩

omit [LabelRule n] in
/-- If every cell of `P` has its `φ`-value among the `ψ`-values of the history, and the fibres
of `φ` have at most `n` elements, then `P` has at most `|h| n` elements. -/
theorem cand_card_used_le {α : Type*} [DecidableEq α] (h : List (Cell n)) (ψ : Cell n → α)
    (P : Cell n → Prop) [DecidablePred P] (φ : Cell n → α)
    (hP : ∀ e, P e → ∃ f ∈ h, ψ f = φ e)
    (hφ : ∀ a : α, (Finset.univ.filter fun e : Cell n => φ e = a).card ≤ n) :
    (Finset.univ.filter P).card ≤ h.length * n := by
  have hsub : Finset.univ.filter P ⊆
      (h.map ψ).toFinset.biUnion fun a => Finset.univ.filter fun e : Cell n => φ e = a := by
    intro e he
    obtain ⟨f, hf, hfe⟩ := hP e (Finset.mem_filter.mp he).2
    rw [Finset.mem_biUnion]
    exact ⟨ψ f, List.mem_toFinset.mpr (List.mem_map.mpr ⟨f, hf, rfl⟩),
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfe.symm⟩⟩
  calc (Finset.univ.filter P).card
      ≤ ((h.map ψ).toFinset.biUnion
          fun a => Finset.univ.filter fun e : Cell n => φ e = a).card :=
        Finset.card_le_card hsub
    _ ≤ ∑ a ∈ (h.map ψ).toFinset, (Finset.univ.filter fun e : Cell n => φ e = a).card :=
        Finset.card_biUnion_le
    _ ≤ ∑ _a ∈ (h.map ψ).toFinset, n := Finset.sum_le_sum fun a _ => hφ a
    _ = (h.map ψ).toFinset.card * n := by rw [Finset.sum_const, smul_eq_mul]
    _ ≤ h.length * n := by
        refine Nat.mul_le_mul_right n ?_
        have h1 := List.toFinset_card_le (h.map ψ)
        simpa using h1

/-- The union bound for eight sets. -/
theorem cand_card_union_le {α : Type*} [DecidableEq α] {s B1 B2 B3 B4 B5 B6 B7 B8 : Finset α}
    {m n : ℕ} (hsub : s ⊆ B1 ∪ B2 ∪ B3 ∪ B4 ∪ B5 ∪ B6 ∪ B7 ∪ B8)
    (h1 : B1.card ≤ m) (h2 : B2.card ≤ m) (h3 : B3.card ≤ m) (h4 : B4.card ≤ m)
    (h5 : B5.card ≤ m) (h6 : B6.card ≤ n) (h7 : B7.card ≤ n) (h8 : B8.card ≤ n) :
    s.card ≤ 5 * m + 3 * n := by
  have h := Finset.card_le_card hsub
  have u7 := Finset.card_union_le (B1 ∪ B2 ∪ B3 ∪ B4 ∪ B5 ∪ B6 ∪ B7) B8
  have u6 := Finset.card_union_le (B1 ∪ B2 ∪ B3 ∪ B4 ∪ B5 ∪ B6) B7
  have u5 := Finset.card_union_le (B1 ∪ B2 ∪ B3 ∪ B4 ∪ B5) B6
  have u4 := Finset.card_union_le (B1 ∪ B2 ∪ B3 ∪ B4) B5
  have u3 := Finset.card_union_le (B1 ∪ B2 ∪ B3) B4
  have u2 := Finset.card_union_le (B1 ∪ B2) B3
  have u1 := Finset.card_union_le B1 B2
  omega

/-- (d) All but `5 k n + 3 n` cells create a new candidate. -/
theorem cand_cells_card (h : List (Cell n)) (i j : Fin n) :
    n * n ≤ (cand_cells h i j).card + (5 * (h.length * n) + 3 * n) := by
  classical
  have hcard : (cand_cells h i j).card + (cand_cells h i j)ᶜ.card = n * n := by
    rw [Finset.card_add_card_compl]
    simp
  have hB1 : (Finset.univ.filter fun e : Cell n => ¬rowFree h e.1).card ≤ h.length * n :=
    cand_card_used_le h Prod.fst _ Prod.fst (fun e he => cand_not_free (ψ := Prod.fst) he)
      cand_fibre_fst
  have hB2 : (Finset.univ.filter fun e : Cell n => ¬colFree h e.2).card ≤ h.length * n :=
    cand_card_used_le h Prod.snd _ Prod.snd (fun e he => cand_not_free (ψ := Prod.snd) he)
      cand_fibre_snd
  have hB3 : (Finset.univ.filter fun e : Cell n => ¬lblFree h (lbl e)).card ≤ h.length * n :=
    cand_card_used_le h lbl _ lbl (fun e he => cand_not_free (ψ := lbl) he) cand_fibre_lbl
  have hB4 : (Finset.univ.filter fun e : Cell n => ¬lblFree h (lbl (i, e.2))).card ≤
      h.length * n :=
    cand_card_used_le h lbl _ (fun e => lbl (i, e.2))
      (fun e he => cand_not_free (ψ := lbl) he) (cand_fibre_lbl_row i)
  have hB5 : (Finset.univ.filter fun e : Cell n => ¬lblFree h (lbl (e.1, j))).card ≤
      h.length * n :=
    cand_card_used_le h lbl _ (fun e => lbl (e.1, j))
      (fun e he => cand_not_free (ψ := lbl) he) (cand_fibre_lbl_col j)
  have hB6 := cand_fibre_fst i
  have hB7 := cand_fibre_snd j
  have hB8 := cand_fibre_eq i j
  have hsub : (cand_cells h i j)ᶜ ⊆
      (Finset.univ.filter fun e : Cell n => ¬rowFree h e.1) ∪
      (Finset.univ.filter fun e : Cell n => ¬colFree h e.2) ∪
      (Finset.univ.filter fun e : Cell n => ¬lblFree h (lbl e)) ∪
      (Finset.univ.filter fun e : Cell n => ¬lblFree h (lbl (i, e.2))) ∪
      (Finset.univ.filter fun e : Cell n => ¬lblFree h (lbl (e.1, j))) ∪
      (Finset.univ.filter fun e : Cell n => e.1 = i) ∪
      (Finset.univ.filter fun e : Cell n => e.2 = j) ∪
      (Finset.univ.filter fun e : Cell n => lbl (i, e.2) = lbl (e.1, j)) := by
    intro e he
    rw [Finset.mem_compl, cand_mem_cells] at he
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    tauto
  have hle := cand_card_union_le hsub hB1 hB2 hB3 hB4 hB5 hB6 hB7 hB8
  omega

/-! ### The expected gain -/

/-- (d) During the first `n/10` steps a new candidate is created with probability at least
`2b/9`. -/
theorem cand_expected_gain_ge {w : Fin n → Fin n → ℝ} {b B γ : ℝ} (hw : WeightHyp n w b B γ)
    {h : List (Cell n)} (hm : IsMatching h) (hk : h.length + 2 ≤ n) (hg : Good w h (1 / 2))
    (i j : Fin n) (h10 : 10 * h.length < n) (hn : 18 ≤ n) :
    2 * b / 9 ≤ ∑ e ∈ cand_cells h i j, greedyP w h e := by
  have hb := hw.b_pos
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hcount := cand_cells_card h i j
  have hcountR : (n : ℝ) * n ≤
      ((cand_cells h i j).card : ℝ) + (5 * ((h.length : ℝ) * n) + 3 * n) := by
    exact_mod_cast hcount
  have h10R : 10 * (h.length : ℝ) ≤ n := by exact_mod_cast h10.le
  have hnR : (18 : ℝ) ≤ n := by exact_mod_cast hn
  have hp1 := mul_le_mul_of_nonneg_right h10R hn0.le
  have hp2 := mul_le_mul_of_nonneg_right hnR hn0.le
  have hcard : (n : ℝ) * n / 3 ≤ ((cand_cells h i j).card : ℝ) := by
    linarith
  calc 2 * b / 9 = (n : ℝ) * n / 3 * (2 * b / (3 * (n : ℝ) ^ 2)) := by
        field_simp
        norm_num
    _ ≤ ((cand_cells h i j).card : ℝ) * (2 * b / (3 * (n : ℝ) ^ 2)) :=
        mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = ∑ _e ∈ cand_cells h i j, 2 * b / (3 * (n : ℝ) ^ 2) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ e ∈ cand_cells h i j, greedyP w h e := Finset.sum_le_sum fun e he => by
        have he' := cand_mem_cells.mp he
        exact greedyP_ge hw hm hk le_rfl hg he'.1 he'.2.1 he'.2.2.1

open Classical in
/-- The expected gain is at least the probability of choosing a cell of `cand_cells`. -/
theorem cand_gain_sum_ge (w : Fin n → Fin n → ℝ) (h : List (Cell n)) (i j : Fin n) :
    ∑ e ∈ cand_cells h i j, greedyP w h e ≤
      ∑ e : Cell n, greedyP w h e * (if IsCand (e :: h) i j e then (1 : ℝ) else 0) := by
  calc ∑ e ∈ cand_cells h i j, greedyP w h e
      = ∑ e ∈ cand_cells h i j,
          greedyP w h e * (if IsCand (e :: h) i j e then (1 : ℝ) else 0) := by
        refine Finset.sum_congr rfl fun e he => ?_
        have he' := cand_mem_cells.mp he
        have hc : IsCand (e :: h) i j e :=
          cand_isCand_new he'.2.2.2.1 he'.2.2.2.2.1 he'.2.2.2.2.2.1 he'.2.2.2.2.2.2.1
            he'.2.2.2.2.2.2.2
        rw [ite_eq_left hc, mul_one]
    _ ≤ ∑ e : Cell n, greedyP w h e * (if IsCand (e :: h) i j e then (1 : ℝ) else 0) := by
        refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun e _ _ => ?_
        refine mul_nonneg (greedyP_nonneg w h e) ?_
        split_ifs <;> norm_num

/-! ### The drift inequality (15) -/

theorem cand_sum_aux {ι : Type*} [Fintype ι] (P g l d : ι → ℝ)
    (hstep : ∀ e, P e * (g e - l e) ≤ P e * d e) :
    ∑ e, P e * g e - ∑ e, P e * l e ≤ ∑ e, P e * d e := by
  have h := Finset.sum_le_sum fun e (_ : e ∈ (Finset.univ : Finset ι)) => hstep e
  simp_rw [mul_sub] at h
  rw [Finset.sum_sub_distrib] at h
  exact h

open Classical in
theorem cand_drift_main {w : Fin n → Fin n → ℝ} {b B γ : ℝ} (hw : WeightHyp n w b B γ)
    {h : List (Cell n)} (hm : IsMatching h) (hk : h.length + 2 ≤ n) (hg : Good w h (1 / 2))
    (i j : Fin n) :
    ∑ e ∈ cand_cells h i j, greedyP w h e - 6 / ((n : ℝ) * γ) * (candCount h i j : ℝ) ≤
      ∑ e : Cell n, greedyP w h e * ((candCount (e :: h) i j : ℝ) - candCount h i j) := by
  have hk' : h.length < n := by omega
  have hr := regular_of_good hw hm hk' (by norm_num) hg
  have hloss := cand_expected_loss_le hw hm hk hg i j
  have hgain := cand_gain_sum_ge w h i j
  have hstep : ∀ e : Cell n,
      greedyP w h e * ((if IsCand (e :: h) i j e then (1 : ℝ) else 0) -
        ∑ f ∈ h.toFinset.filter fun f => IsCand h i j f,
          ((if lbl e = lbl (i, f.2) then (1 : ℝ) else 0) +
            (if lbl e = lbl (f.1, j) then (1 : ℝ) else 0))) ≤
      greedyP w h e * ((candCount (e :: h) i j : ℝ) - candCount h i j) := by
    intro e
    rcases (greedyP_nonneg w h e).eq_or_lt with h0 | hpos
    · rw [← h0, zero_mul, zero_mul]
    · have hfree := free_of_greedyP_pos hr hpos
      have he : e ∉ h := fun hmem => hfree.2.2 e hmem rfl
      exact mul_le_mul_of_nonneg_left (cand_step_ge he i j) hpos.le
  have h3 := cand_sum_aux _ _ _ _ hstep
  linarith

theorem cand_drift (b B γ : ℝ) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∃ C₁ : ℝ, 0 ≤ C₁ ∧ ∃ N : ℕ, ∀ (n : ℕ) [LabelRule n], N ≤ n →
      ∀ w : Fin n → Fin n → ℝ, WeightHyp n w b B γ →
      ∀ h : List (Cell n), IsMatching h → h.length + 2 ≤ n → Good w h (1 / 2) →
      ∀ i j : Fin n,
        (if 10 * h.length < n then c₀ else 0) - C₁ / n * (candCount h i j : ℝ) ≤
            ∑ e : Cell n, greedyP w h e * ((candCount (e :: h) i j : ℝ) - candCount h i j) ∧
          ∀ e : Cell n, 0 < greedyP w h e →
            |(candCount (e :: h) i j : ℝ) - candCount h i j| ≤ 2 := by
  refine ⟨if 0 < b then 2 * b / 9 else 1, ?_, if 0 < γ then 6 / γ else 0, ?_, 18, ?_⟩
  · split_ifs with hb
    · linarith
    · exact one_pos
  · split_ifs with hγ
    · exact (div_pos (by norm_num) hγ).le
    · exact le_rfl
  intro n _ hn w hw h hm hk hg i j
  have hb := hw.b_pos
  have hγ := hw.γ_pos
  have hk' : h.length < n := by omega
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hr := regular_of_good hw hm hk' (by norm_num) hg
  rw [ite_eq_left hb, ite_eq_left hγ]
  constructor
  · have hmain := cand_drift_main hw hm hk hg i j
    have hC : 6 / γ / (n : ℝ) = 6 / ((n : ℝ) * γ) := by
      field_simp
    rw [hC]
    have hgain : (if 10 * h.length < n then 2 * b / 9 else 0) ≤
        ∑ e ∈ cand_cells h i j, greedyP w h e := by
      split_ifs with h10
      · exact cand_expected_gain_ge hw hm hk hg i j h10 hn
      · exact Finset.sum_nonneg fun e _ => greedyP_nonneg w h e
    linarith
  · intro e hpos
    have hfree := free_of_greedyP_pos hr hpos
    have he : e ∉ h := fun hmem => hfree.2.2 e hmem rfl
    exact cand_abs_le_two hm he i j

end Greedy

end A322859
