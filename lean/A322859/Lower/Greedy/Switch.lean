import A322859.Lower.Greedy.Defs

/-!
Completion by switches (notes, Section 5.1, "Switch and inverse").

A partial matching `M` with `n - r` cells in which every pair (row `i`, column `j`) has at
least `5r` candidates can be completed to a perfect matching, i.e. a valid permutation, by `r`
successive switches: for a free row `i` and a free column `j` pick a candidate `(a, b')`,
remove it, and add `(i, b')` and `(a, j)`.  Each switch lowers every candidate count by at most
five.  A switch can be undone knowing only the pair `(i, j)`, so each perfect matching has at
most `n^(2r)` preimages.  Counting ordered matchings (lists) gives a further factor `(n-r)!`.

The proof works with finite sets of cells:

* `sw_IsM M`: rows, columns and labels are injective on `M`;
* `sw_cand M i j e`, `sw_N M i j`: candidates and their number;
* `sw_sw M i j e`: the switched matching; `sw_Ok M i j e`: the switch is legal;
* `sw_S n r`: the matchings with `n - r` cells and all candidate counts at least `5r`.

`sw_card_S_succ` is the one-step injection `sw_S n (r+1) → sw_S n r × (Fin n × Fin n)`,
`sw_card_S_zero` the injection of perfect matchings into valid permutations, and `sw_fibre`
bounds the number of orderings of a given set of cells.
-/

namespace A322859

namespace Greedy

open Finset

variable {n : ℕ} [LabelRule n]

/-! ### Labels -/

theorem sw_lbl_col_inj {i x y : Fin n} (h : lbl (i, x) = lbl (i, y)) : x = y :=
  LabelRule.inj_right i h

theorem sw_lbl_row_inj {j x y : Fin n} (h : lbl (x, j) = lbl (y, j)) : x = y :=
  LabelRule.inj_left j h

/-! ### Matchings as finite sets of cells -/

/-- A finite set of cells is a matching: rows, columns and labels are injective on it. -/
def sw_IsM (M : Finset (Cell n)) : Prop :=
  (∀ e ∈ M, ∀ f ∈ M, e.1 = f.1 → e = f) ∧ (∀ e ∈ M, ∀ f ∈ M, e.2 = f.2 → e = f) ∧
    (∀ e ∈ M, ∀ f ∈ M, lbl e = lbl f → e = f)

/-- The cell `e` is a candidate for the pair `(i, j)` with respect to the set `M`. -/
def sw_cand (M : Finset (Cell n)) (i j : Fin n) (e : Cell n) : Prop :=
  e.1 ≠ i ∧ e.2 ≠ j ∧ lbl (i, e.2) ≠ lbl (e.1, j) ∧
    (∀ f ∈ M, lbl f ≠ lbl (i, e.2)) ∧ (∀ f ∈ M, lbl f ≠ lbl (e.1, j))

/-- The number of candidates for `(i, j)` among the cells of `M`. -/
noncomputable def sw_N (M : Finset (Cell n)) (i j : Fin n) : ℕ := by
  classical exact (M.filter fun e => sw_cand M i j e).card

theorem sw_N_eq (M : Finset (Cell n)) (i j : Fin n) [DecidablePred (sw_cand M i j)] :
    sw_N M i j = (M.filter (sw_cand M i j)).card := by
  unfold sw_N
  congr

/-- The switch: remove `e = (a, b')` and add `(i, b')` and `(a, j)`. -/
def sw_sw (M : Finset (Cell n)) (i j : Fin n) (e : Cell n) : Finset (Cell n) :=
  insert (i, e.2) (insert (e.1, j) (M.erase e))

/-- The switch of `e` for the pair `(i, j)` is legal in `M`. -/
structure sw_Ok (M : Finset (Cell n)) (i j : Fin n) (e : Cell n) : Prop where
  isM : sw_IsM M
  row : ∀ f ∈ M, f.1 ≠ i
  col : ∀ f ∈ M, f.2 ≠ j
  mem : e ∈ M
  cand : sw_cand M i j e

theorem sw_IsM_mono {M M' : Finset (Cell n)} (h : sw_IsM M) (hs : M' ⊆ M) : sw_IsM M' :=
  ⟨fun e he f hf => h.1 e (hs he) f (hs hf), fun e he f hf => h.2.1 e (hs he) f (hs hf),
    fun e he f hf => h.2.2 e (hs he) f (hs hf)⟩

theorem sw_IsM_insert {M : Finset (Cell n)} (h : sw_IsM M) {x : Cell n}
    (h1 : ∀ f ∈ M, f.1 ≠ x.1) (h2 : ∀ f ∈ M, f.2 ≠ x.2) (h3 : ∀ f ∈ M, lbl f ≠ lbl x) :
    sw_IsM (insert x M) := by
  refine ⟨?_, ?_, ?_⟩
  · intro e he f hf hef
    rcases Finset.mem_insert.mp he with hex | he
    · rcases Finset.mem_insert.mp hf with hfx | hf
      · rw [hex, hfx]
      · exact absurd (hex ▸ hef).symm (h1 f hf)
    · rcases Finset.mem_insert.mp hf with hfx | hf
      · exact absurd (hfx ▸ hef) (h1 e he)
      · exact h.1 e he f hf hef
  · intro e he f hf hef
    rcases Finset.mem_insert.mp he with hex | he
    · rcases Finset.mem_insert.mp hf with hfx | hf
      · rw [hex, hfx]
      · exact absurd (hex ▸ hef).symm (h2 f hf)
    · rcases Finset.mem_insert.mp hf with hfx | hf
      · exact absurd (hfx ▸ hef) (h2 e he)
      · exact h.2.1 e he f hf hef
  · intro e he f hf hef
    rcases Finset.mem_insert.mp he with hex | he
    · rcases Finset.mem_insert.mp hf with hfx | hf
      · rw [hex, hfx]
      · exact absurd (hex ▸ hef).symm (h3 f hf)
    · rcases Finset.mem_insert.mp hf with hfx | hf
      · exact absurd (hfx ▸ hef) (h3 e he)
      · exact h.2.2 e he f hf hef

/-! ### One switch -/

theorem sw_isM_sw {M : Finset (Cell n)} {i j : Fin n} {e : Cell n} (h : sw_Ok M i j e) :
    sw_IsM (sw_sw M i j e) := by
  obtain ⟨hM, hrow, hcol, he, hc1, hc2, hc3, hc4, hc5⟩ := h
  have hE : sw_IsM (M.erase e) := sw_IsM_mono hM (Finset.erase_subset _ _)
  have hA : sw_IsM (insert (e.1, j) (M.erase e)) := by
    apply sw_IsM_insert hE
    · intro f hf hfe
      have hf' := Finset.mem_erase.mp hf
      exact hf'.1 (hM.1 f hf'.2 e he hfe)
    · intro f hf
      exact hcol f (Finset.mem_of_mem_erase hf)
    · intro f hf
      exact hc5 f (Finset.mem_of_mem_erase hf)
  unfold sw_sw
  apply sw_IsM_insert hA
  · intro f hf
    rcases Finset.mem_insert.mp hf with hf | hf
    · rw [hf]; exact hc1
    · exact hrow f (Finset.mem_of_mem_erase hf)
  · intro f hf hfe
    rcases Finset.mem_insert.mp hf with hf | hf
    · rw [hf] at hfe; exact hc2 hfe.symm
    · have hf' := Finset.mem_erase.mp hf
      exact hf'.1 (hM.2.1 f hf'.2 e he hfe)
  · intro f hf
    rcases Finset.mem_insert.mp hf with hf | hf
    · rw [hf]; exact fun h => hc3 h.symm
    · exact hc4 f (Finset.mem_of_mem_erase hf)

theorem sw_card_sw {M : Finset (Cell n)} {i j : Fin n} {e : Cell n} (h : sw_Ok M i j e) :
    (sw_sw M i j e).card = M.card + 1 := by
  obtain ⟨hM, hrow, hcol, he, hc1, hc2, hc3, hc4, hc5⟩ := h
  have h1 : (e.1, j) ∉ M.erase e := fun hf => hcol _ (Finset.mem_of_mem_erase hf) rfl
  have h2 : (i, e.2) ∉ insert (e.1, j) (M.erase e) := by
    intro hf
    rcases Finset.mem_insert.mp hf with h | hf
    · exact hc1 (congrArg Prod.fst h).symm
    · exact hrow _ (Finset.mem_of_mem_erase hf) rfl
  have h3 : 0 < M.card := Finset.card_pos.mpr ⟨e, he⟩
  unfold sw_sw
  rw [Finset.card_insert_of_notMem h2, Finset.card_insert_of_notMem h1,
    Finset.card_erase_of_mem he]
  omega

theorem sw_card_filter_col {M : Finset (Cell n)} (hM : sw_IsM M) (i₀ : Fin n) (s : ℤ) :
    (M.filter fun f => lbl (i₀, f.2) = s).card ≤ 1 := by
  rw [Finset.card_le_one]
  intro f hf g hg
  rw [Finset.mem_filter] at hf hg
  exact hM.2.1 f hf.1 g hg.1 (sw_lbl_col_inj (hf.2.trans hg.2.symm))

theorem sw_card_filter_row {M : Finset (Cell n)} (hM : sw_IsM M) (j₀ : Fin n) (s : ℤ) :
    (M.filter fun f => lbl (f.1, j₀) = s).card ≤ 1 := by
  rw [Finset.card_le_one]
  intro f hf g hg
  rw [Finset.mem_filter] at hf hg
  exact hM.1 f hf.1 g hg.1 (sw_lbl_row_inj (hf.2.trans hg.2.symm))

/-- A switch lowers every candidate count by at most five. -/
theorem sw_N_le {M : Finset (Cell n)} {i j : Fin n} {e : Cell n} (h : sw_Ok M i j e)
    (i₀ j₀ : Fin n) : sw_N M i₀ j₀ ≤ sw_N (sw_sw M i j e) i₀ j₀ + 5 := by
  classical
  obtain ⟨hM, hrow, hcol, he, hc1, hc2, hc3, hc4, hc5⟩ := h
  let B : Finset (Cell n) := (((({e} ∪ M.filter fun f => lbl (i₀, f.2) = lbl (i, e.2)) ∪
    M.filter fun f => lbl (i₀, f.2) = lbl (e.1, j)) ∪
    M.filter fun f => lbl (f.1, j₀) = lbl (i, e.2)) ∪
    M.filter fun f => lbl (f.1, j₀) = lbl (e.1, j))
  have hB : B.card ≤ 5 := by
    have a1 := sw_card_filter_col hM i₀ (lbl (i, e.2))
    have a2 := sw_card_filter_col hM i₀ (lbl (e.1, j))
    have a3 := sw_card_filter_row hM j₀ (lbl (i, e.2))
    have a4 := sw_card_filter_row hM j₀ (lbl (e.1, j))
    have b1 := Finset.card_union_le ((({e} ∪ M.filter fun f => lbl (i₀, f.2) = lbl (i, e.2)) ∪
      M.filter fun f => lbl (i₀, f.2) = lbl (e.1, j)) ∪
      M.filter fun f => lbl (f.1, j₀) = lbl (i, e.2))
      (M.filter fun f => lbl (f.1, j₀) = lbl (e.1, j))
    have b2 := Finset.card_union_le (({e} ∪ M.filter fun f => lbl (i₀, f.2) = lbl (i, e.2)) ∪
      M.filter fun f => lbl (i₀, f.2) = lbl (e.1, j))
      (M.filter fun f => lbl (f.1, j₀) = lbl (i, e.2))
    have b3 := Finset.card_union_le ({e} ∪ M.filter fun f => lbl (i₀, f.2) = lbl (i, e.2))
      (M.filter fun f => lbl (i₀, f.2) = lbl (e.1, j))
    have b4 := Finset.card_union_le ({e} : Finset (Cell n))
      (M.filter fun f => lbl (i₀, f.2) = lbl (i, e.2))
    have b5 : ({e} : Finset (Cell n)).card = 1 := Finset.card_singleton e
    change ((((({e} ∪ M.filter fun f => lbl (i₀, f.2) = lbl (i, e.2)) ∪
      M.filter fun f => lbl (i₀, f.2) = lbl (e.1, j)) ∪
      M.filter fun f => lbl (f.1, j₀) = lbl (i, e.2)) ∪
      M.filter fun f => lbl (f.1, j₀) = lbl (e.1, j))).card ≤ 5
    omega
  have hsub : (M.filter (sw_cand M i₀ j₀)) ⊆
      ((sw_sw M i j e).filter (sw_cand (sw_sw M i j e) i₀ j₀)) ∪ B := by
    intro f hf
    rw [Finset.mem_filter] at hf
    obtain ⟨hfM, hf1, hf2, hf3, hf4, hf5⟩ := hf
    by_cases hfB : f ∈ B
    · exact Finset.mem_union_right _ hfB
    · apply Finset.mem_union_left
      simp only [B, Finset.mem_union, Finset.mem_singleton, Finset.mem_filter, not_or,
        not_and] at hfB
      obtain ⟨⟨⟨⟨hfe, hb1⟩, hb2⟩, hb3⟩, hb4⟩ := hfB
      rw [Finset.mem_filter]
      have hfE : f ∈ M.erase e := Finset.mem_erase.mpr ⟨hfe, hfM⟩
      refine ⟨Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hfE), hf1, hf2, hf3, ?_, ?_⟩
      · intro g hg
        rcases Finset.mem_insert.mp hg with hg | hg
        · rw [hg]; exact fun h => hb1 hfM h.symm
        rcases Finset.mem_insert.mp hg with hg | hg
        · rw [hg]; exact fun h => hb2 hfM h.symm
        · exact hf4 g (Finset.mem_of_mem_erase hg)
      · intro g hg
        rcases Finset.mem_insert.mp hg with hg | hg
        · rw [hg]; exact fun h => hb3 hfM h.symm
        rcases Finset.mem_insert.mp hg with hg | hg
        · rw [hg]; exact fun h => hb4 hfM h.symm
        · exact hf5 g (Finset.mem_of_mem_erase hg)
  rw [sw_N_eq, sw_N_eq]
  calc (M.filter (sw_cand M i₀ j₀)).card
      ≤ (((sw_sw M i j e).filter (sw_cand (sw_sw M i j e) i₀ j₀)) ∪ B).card :=
        Finset.card_le_card hsub
    _ ≤ ((sw_sw M i j e).filter (sw_cand (sw_sw M i j e) i₀ j₀)).card + B.card :=
        Finset.card_union_le _ _
    _ ≤ ((sw_sw M i j e).filter (sw_cand (sw_sw M i j e) i₀ j₀)).card + 5 := by omega

/-! ### Undoing a switch -/

theorem sw_undo_eq {M₁ M₂ : Finset (Cell n)} {i j : Fin n} {e₁ e₂ : Cell n}
    (h₁ : sw_Ok M₁ i j e₁) (h₂ : sw_Ok M₂ i j e₂)
    (h : sw_sw M₁ i j e₁ = sw_sw M₂ i j e₂) : e₁ = e₂ := by
  have ha : (i, e₁.2) ∈ sw_sw M₂ i j e₂ := by
    rw [← h]; exact Finset.mem_insert_self _ _
  have hb : (e₁.1, j) ∈ sw_sw M₂ i j e₂ := by
    rw [← h]; exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  unfold sw_sw at ha hb
  have h2 : e₁.2 = e₂.2 := by
    rcases Finset.mem_insert.mp ha with h' | h'
    · exact (Prod.mk.inj h').2
    rcases Finset.mem_insert.mp h' with h' | h'
    · exact (h₂.cand.1 (congrArg Prod.fst h').symm).elim
    · exact (h₂.row _ (Finset.mem_of_mem_erase h') rfl).elim
  have h1 : e₁.1 = e₂.1 := by
    rcases Finset.mem_insert.mp hb with h' | h'
    · exact (h₁.cand.1 (congrArg Prod.fst h')).elim
    rcases Finset.mem_insert.mp h' with h' | h'
    · exact (Prod.mk.inj h').1
    · exact (h₂.col _ (Finset.mem_of_mem_erase h') rfl).elim
  exact Prod.ext h1 h2

theorem sw_undo_sub {M₁ M₂ : Finset (Cell n)} {i j : Fin n} {e₁ e₂ : Cell n}
    (h₁ : sw_Ok M₁ i j e₁) (h₂ : sw_Ok M₂ i j e₂)
    (h : sw_sw M₁ i j e₁ = sw_sw M₂ i j e₂) : M₁ ⊆ M₂ := by
  have he := sw_undo_eq h₁ h₂ h
  intro f hf
  by_cases hfe : f = e₁
  · rw [hfe, he]; exact h₂.mem
  · have hf' : f ∈ sw_sw M₂ i j e₂ := by
      rw [← h]
      exact Finset.mem_insert_of_mem
        (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hfe, hf⟩))
    unfold sw_sw at hf'
    rcases Finset.mem_insert.mp hf' with h' | h'
    · exact (h₁.row f hf (congrArg Prod.fst h')).elim
    rcases Finset.mem_insert.mp h' with h' | h'
    · exact (h₁.col f hf (congrArg Prod.snd h')).elim
    · exact Finset.mem_of_mem_erase h'

/-- A switch is determined by its result and the pair `(i, j)`. -/
theorem sw_undo {M₁ M₂ : Finset (Cell n)} {i j : Fin n} {e₁ e₂ : Cell n}
    (h₁ : sw_Ok M₁ i j e₁) (h₂ : sw_Ok M₂ i j e₂)
    (h : sw_sw M₁ i j e₁ = sw_sw M₂ i j e₂) : M₁ = M₂ :=
  Finset.Subset.antisymm (sw_undo_sub h₁ h₂ h) (sw_undo_sub h₂ h₁ h.symm)

/-! ### Counting matchings -/

/-- The matchings with `n - r` cells in which every pair has at least `5r` candidates. -/
noncomputable def sw_S (n r : ℕ) [LabelRule n] : Finset (Finset (Cell n)) := by
  classical
  exact Finset.univ.filter fun M =>
    sw_IsM M ∧ M.card + r = n ∧ ∀ i j, 5 * r ≤ sw_N M i j

theorem sw_mem_S {r : ℕ} {M : Finset (Cell n)} :
    M ∈ sw_S n r ↔ sw_IsM M ∧ M.card + r = n ∧ ∀ i j, 5 * r ≤ sw_N M i j := by
  classical
  simp [sw_S]

theorem sw_exists_switch {r : ℕ} {M : Finset (Cell n)} (hM : M ∈ sw_S n (r + 1)) :
    ∃ i j e, sw_Ok M i j e := by
  classical
  rw [sw_mem_S] at hM
  obtain ⟨hIs, hcard, hN⟩ := hM
  have hrow : ∃ i, ∀ f ∈ M, f.1 ≠ i := by
    by_contra hcon
    push Not at hcon
    have huniv : M.image Prod.fst = Finset.univ := by
      rw [Finset.eq_univ_iff_forall]
      intro i
      obtain ⟨f, hf, hfi⟩ := hcon i
      exact Finset.mem_image.mpr ⟨f, hf, hfi⟩
    have hle := Finset.card_image_le (s := M) (f := Prod.fst)
    rw [huniv, Finset.card_univ, Fintype.card_fin] at hle
    omega
  have hcol : ∃ j, ∀ f ∈ M, f.2 ≠ j := by
    by_contra hcon
    push Not at hcon
    have huniv : M.image Prod.snd = Finset.univ := by
      rw [Finset.eq_univ_iff_forall]
      intro j
      obtain ⟨f, hf, hfj⟩ := hcon j
      exact Finset.mem_image.mpr ⟨f, hf, hfj⟩
    have hle := Finset.card_image_le (s := M) (f := Prod.snd)
    rw [huniv, Finset.card_univ, Fintype.card_fin] at hle
    omega
  obtain ⟨i, hi⟩ := hrow
  obtain ⟨j, hj⟩ := hcol
  have hpos : 0 < sw_N M i j := by
    have := hN i j
    omega
  rw [sw_N_eq, Finset.card_pos] at hpos
  obtain ⟨e, he⟩ := hpos
  rw [Finset.mem_filter] at he
  exact ⟨i, j, e, hIs, hi, hj, he.1, he.2⟩

/-- The one-step injection `sw_S n (r+1) → sw_S n r × (Fin n × Fin n)`. -/
theorem sw_card_S_succ (r : ℕ) : (sw_S n (r + 1)).card ≤ n ^ 2 * (sw_S n r).card := by
  classical
  have key : (sw_S n (r + 1)).card ≤
      ((sw_S n r) ×ˢ (Finset.univ : Finset (Cell n))).card := by
    apply Finset.card_le_card_of_forall_subsingleton
      (fun (M : Finset (Cell n)) (p : Finset (Cell n) × Cell n) =>
        ∃ e, sw_Ok M p.2.1 p.2.2 e ∧ p.1 = sw_sw M p.2.1 p.2.2 e)
    · intro M hM
      obtain ⟨i, j, e, hOk⟩ := sw_exists_switch hM
      have hmem : sw_sw M i j e ∈ sw_S n r := by
        rw [sw_mem_S] at hM ⊢
        refine ⟨sw_isM_sw hOk, ?_, ?_⟩
        · rw [sw_card_sw hOk]
          omega
        · intro i₀ j₀
          have h1 := hM.2.2 i₀ j₀
          have h2 := sw_N_le hOk i₀ j₀
          omega
      exact ⟨(sw_sw M i j e, (i, j)), Finset.mem_product.mpr ⟨hmem, Finset.mem_univ _⟩,
        e, hOk, rfl⟩
    · rintro ⟨M', i, j⟩ - M₁ ⟨-, e₁, h₁, h₁'⟩ M₂ ⟨-, e₂, h₂, h₂'⟩
      exact sw_undo h₁ h₂ (h₁'.symm.trans h₂')
  rw [Finset.card_product, Finset.card_univ, Fintype.card_prod, Fintype.card_fin] at key
  calc (sw_S n (r + 1)).card ≤ (sw_S n r).card * (n * n) := key
    _ = n ^ 2 * (sw_S n r).card := by ring

theorem sw_perm_sub {M₁ M₂ : Finset (Cell n)} (h₁ : sw_IsM M₁) {p : Fin n → Fin n}
    (hp₁ : ∀ i, (i, p i) ∈ M₁) (hp₂ : ∀ i, (i, p i) ∈ M₂) : M₁ ⊆ M₂ := by
  intro e he
  have h : e = (e.1, p e.1) := h₁.1 e he _ (hp₁ e.1) rfl
  rw [h]
  exact hp₂ e.1

/-- Perfect matchings inject into valid permutations. -/
theorem sw_card_S_zero : (sw_S n 0).card ≤ (lblPerms n).card := by
  classical
  apply Finset.card_le_card_of_forall_subsingleton
    (fun (M : Finset (Cell n)) (p : Equiv.Perm (Fin n)) => ∀ i, (i, p i) ∈ M)
  · intro M hM
    rw [sw_mem_S] at hM
    obtain ⟨hIs, hcard, -⟩ := hM
    have huniv : M.image Prod.fst = Finset.univ := by
      apply Finset.eq_univ_of_card
      rw [Finset.card_image_of_injOn, Fintype.card_fin]
      · omega
      · intro e he f hf hef
        exact hIs.1 e he f hf hef
    have hex : ∀ i : Fin n, ∃ e ∈ M, e.1 = i := by
      intro i
      have hi : i ∈ M.image Prod.fst := by
        rw [huniv]; exact Finset.mem_univ _
      obtain ⟨e, he, hei⟩ := Finset.mem_image.mp hi
      exact ⟨e, he, hei⟩
    choose g hg hg1 using hex
    have hginj : Function.Injective (fun i => (g i).2) := by
      intro i i' h
      have h' := hIs.2.1 (g i) (hg i) (g i') (hg i') h
      rw [← hg1 i, ← hg1 i', h']
    let p : Equiv.Perm (Fin n) :=
      Equiv.ofBijective (fun i => (g i).2) (Finite.injective_iff_bijective.mp hginj)
    have hp : ∀ i, (i, p i) = g i := by
      intro i
      exact Prod.ext (hg1 i).symm rfl
    refine ⟨p, ?_, ?_⟩
    · rw [mem_lblPerms]
      intro i i' h
      have h' : lbl (g i) = lbl (g i') := by
        rw [← hp i, ← hp i']
        exact h
      have h'' := hIs.2.2 (g i) (hg i) (g i') (hg i') h'
      rw [← hg1 i, ← hg1 i', h'']
    · intro i
      rw [hp i]
      exact hg i
  · rintro p - M₁ ⟨hM₁, hp₁⟩ M₂ ⟨hM₂, hp₂⟩
    rw [sw_mem_S] at hM₁ hM₂
    exact Finset.Subset.antisymm (sw_perm_sub hM₁.1 hp₁ hp₂) (sw_perm_sub hM₂.1 hp₂ hp₁)

theorem sw_card_S (r : ℕ) : (sw_S n r).card ≤ n ^ (2 * r) * (lblPerms n).card := by
  induction r with
  | zero => simpa using sw_card_S_zero (n := n)
  | succ r ih =>
    calc (sw_S n (r + 1)).card ≤ n ^ 2 * (sw_S n r).card := sw_card_S_succ r
      _ ≤ n ^ 2 * (n ^ (2 * r) * (lblPerms n).card) := Nat.mul_le_mul_left _ ih
      _ = n ^ (2 * (r + 1)) * (lblPerms n).card := by ring

/-! ### From lists to sets -/

theorem sw_isM_toFinset {l : List (Cell n)} (h : IsMatching l) : sw_IsM l.toFinset := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨?_, ?_, ?_⟩
  · intro e he f hf hef
    exact List.inj_on_of_nodup_map h1 (List.mem_toFinset.mp he) (List.mem_toFinset.mp hf) hef
  · intro e he f hf hef
    exact List.inj_on_of_nodup_map h2 (List.mem_toFinset.mp he) (List.mem_toFinset.mp hf) hef
  · intro e he f hf hef
    exact List.inj_on_of_nodup_map h3 (List.mem_toFinset.mp he) (List.mem_toFinset.mp hf) hef

theorem sw_cand_toFinset (l : List (Cell n)) (i j : Fin n) (e : Cell n) :
    sw_cand l.toFinset i j e ↔ IsCand l i j e := by
  simp only [sw_cand, IsCand, lblFree, List.mem_toFinset]

theorem sw_candCount_eq (l : List (Cell n)) (i j : Fin n) :
    candCount l i j = sw_N l.toFinset i j := by
  classical
  rw [sw_N_eq]
  unfold candCount
  congr 1
  ext e
  simp only [Finset.mem_filter, sw_cand_toFinset]

omit [LabelRule n] in
/-- The number of orderings of a given set of cells. -/
theorem sw_fibre (𝒢 : Finset (List (Cell n))) (h𝒢 : ∀ l ∈ 𝒢, l.Nodup) (M : Finset (Cell n)) :
    (𝒢.filter fun l => l.toFinset = M).card ≤ M.card.factorial := by
  classical
  have hsub : (𝒢.filter fun l => l.toFinset = M) ⊆ M.toList.permutations.toFinset := by
    intro l hl
    rw [Finset.mem_filter] at hl
    rw [List.mem_toFinset, List.mem_permutations]
    apply List.perm_of_nodup_nodup_toFinset_eq (h𝒢 l hl.1) (Finset.nodup_toList M)
    rw [hl.2, Finset.toList_toFinset]
  calc (𝒢.filter fun l => l.toFinset = M).card
      ≤ M.toList.permutations.toFinset.card := Finset.card_le_card hsub
    _ ≤ M.toList.permutations.length := List.toFinset_card_le _
    _ = M.card.factorial := by rw [List.length_permutations, Finset.length_toList]

/-- The number of ordered partial matchings of size `n - r` with at least `5r` candidates for
every pair is at most `(n - r)! * n^(2r) * a(n)`. -/
theorem switch_count (r : ℕ) (hr : r ≤ n) (𝒢 : Finset (List (Cell n)))
    (h𝒢 : ∀ l ∈ 𝒢, l.length = n - r ∧ IsMatching l ∧ ∀ i j, 5 * r ≤ candCount l i j) :
    𝒢.card ≤ (n - r).factorial * n ^ (2 * r) * (lblPerms n).card := by
  classical
  have hnd : ∀ l ∈ 𝒢, l.Nodup := fun l hl => List.Nodup.of_map _ (h𝒢 l hl).2.1.1
  have hmap : ∀ l ∈ 𝒢, l.toFinset ∈ sw_S n r := by
    intro l hl
    obtain ⟨h1, h2, h3⟩ := h𝒢 l hl
    rw [sw_mem_S]
    refine ⟨sw_isM_toFinset h2, ?_, ?_⟩
    · rw [List.toFinset_card_of_nodup (hnd l hl), h1]
      omega
    · intro i j
      rw [← sw_candCount_eq]
      exact h3 i j
  have hfib : ∀ M ∈ sw_S n r, (𝒢.filter fun l => l.toFinset = M).card ≤ (n - r).factorial := by
    intro M hM
    rw [sw_mem_S] at hM
    have hc : M.card = n - r := by omega
    rw [← hc]
    exact sw_fibre 𝒢 hnd M
  calc 𝒢.card ≤ (n - r).factorial * (sw_S n r).card :=
        Finset.card_le_mul_card_image_of_maps_to hmap _ hfib
    _ ≤ (n - r).factorial * (n ^ (2 * r) * (lblPerms n).card) := Nat.mul_le_mul_left _ (sw_card_S r)
    _ = (n - r).factorial * n ^ (2 * r) * (lblPerms n).card := by ring

end Greedy

end A322859
