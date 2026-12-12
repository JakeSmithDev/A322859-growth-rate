import A322859.Lower.Greedy.Defs

/-!
Basic facts about the state of the greedy process (notes, Section 4.1 and the beginning of
Section 4.2): bounds on the weights and on `q`, `q_s`; matchings; initial values; the identity
(9) `Z = q⁻¹ ∑_{i free} D_i = n (1 + θ)`; regularity; and the probability that a given free
row, column or label is taken at the next step (estimate (10)).
-/

namespace A322859

namespace Greedy

open Finset

variable {n : ℕ} {w : Fin n → Fin n → ℝ} {b B γ : ℝ}

/-! ### Weights and labels -/

theorem WeightHyp.w_pos (hw : WeightHyp n w b B γ) (i j : Fin n) : 0 < w i j := by
  have hn : (0 : ℝ) < n := by exact_mod_cast i.pos
  exact lt_of_lt_of_le (div_pos hw.b_pos hn) (hw.lower i j)

theorem WeightHyp.labelWeight_nonneg (hw : WeightHyp n w b B γ) (s : ℤ) :
    0 ≤ labelWeight w s := by
  unfold labelWeight
  refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => ?_
  split_ifs
  · exact (hw.w_pos i j).le
  · exact le_rfl

theorem WeightHyp.labelWeight_le_one (hw : WeightHyp n w b B γ) (s : ℤ) :
    labelWeight w s ≤ 1 := by
  have h1 := hw.cap s
  have h2 := hw.γ_pos
  linarith

theorem WeightHyp.γ_le_one (hw : WeightHyp n w b B γ) : γ ≤ 1 := by
  have h1 := hw.cap 0
  have h2 := hw.labelWeight_nonneg 0
  linarith

/-- `n w_e ∈ [b, B]`. -/
theorem WeightHyp.mul_mem (hw : WeightHyp n w b B γ) (hn : 0 < n) (i j : Fin n) :
    b ≤ (n : ℝ) * w i j ∧ (n : ℝ) * w i j ≤ B := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h1 := hw.lower i j
  have h2 := hw.upper i j
  rw [div_le_iff₀ hn'] at h1
  rw [le_div_iff₀ hn'] at h2
  constructor <;> linarith

theorem lbl_injective_right (i : Fin n) : Function.Injective fun j : Fin n => lbl (i, j) := by
  intro j j' hjj
  simp only [lbl] at hjj
  apply Fin.ext
  omega

theorem lbl_injective_left (j : Fin n) : Function.Injective fun i : Fin n => lbl (i, j) := by
  intro i i' hii
  simp only [lbl] at hii
  apply Fin.ext
  omega

theorem lbl_mem_Icc (e : Cell n) : lbl e ∈ Finset.Icc (-(n : ℤ)) (2 * (n : ℤ) - 1) := by
  have h1 := e.1.isLt
  have h2 := e.2.isLt
  simp only [lbl, Finset.mem_Icc]
  omega

/-- `labelWeight` written with `lbl`. -/
theorem basic_labelWeight_eq (w : Fin n → Fin n → ℝ) (s : ℤ) :
    labelWeight w s = ∑ i : Fin n, ∑ j : Fin n, if lbl (i, j) = s then w i j else 0 :=
  rfl

theorem labelWeight_eq_zero (w : Fin n → Fin n → ℝ) {s : ℤ}
    (hs : s ∉ Finset.Icc (-(n : ℤ)) (2 * (n : ℤ) - 1)) : labelWeight w s = 0 := by
  rw [basic_labelWeight_eq]
  refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
  have hne : ¬(lbl (i, j) = s) := by
    intro heq
    exact hs (heq ▸ lbl_mem_Icc (i, j))
  simp [hne]

/-- Sums over cells can be grouped by label. -/
theorem sum_cells_by_label (f : Cell n → ℝ) :
    ∑ e : Cell n, f e =
      ∑ s ∈ Finset.Icc (-(n : ℤ)) (2 * (n : ℤ) - 1), ∑ e : Cell n, if lbl e = s then f e else 0 := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [Finset.sum_ite_eq]
  simp [lbl_mem_Icc e]

theorem sum_labelWeight (hw : WeightHyp n w b B γ) :
    ∑ s ∈ Finset.Icc (-(n : ℤ)) (2 * (n : ℤ) - 1), labelWeight w s = n := by
  have h1 : ∀ s : ℤ, labelWeight w s = ∑ e : Cell n, if lbl e = s then w e.1 e.2 else 0 := by
    intro s
    rw [Fintype.sum_prod_type, basic_labelWeight_eq]
  simp_rw [h1]
  rw [← sum_cells_by_label (fun e => w e.1 e.2), Fintype.sum_prod_type]
  simp [hw.row]

/-! ### `q` and `q_s` -/

theorem q_eq (hn : 0 < n) (k : ℕ) : q n k = ((n : ℝ) - k) / n := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  unfold q
  field_simp

theorem q_pos {k : ℕ} (hk : k < n) : 0 < q n k := by
  have hn : 0 < n := by omega
  rw [q_eq hn]
  have h1 : (k : ℝ) < n := by exact_mod_cast hk
  have h2 : (0 : ℝ) < n := by exact_mod_cast hn
  exact div_pos (by linarith) h2

theorem q_le_one (n k : ℕ) : q n k ≤ 1 := by
  unfold q
  have h : (0 : ℝ) ≤ (k : ℝ) / n := by positivity
  linarith

theorem ql_le_one (hw : WeightHyp n w b B γ) (s : ℤ) (k : ℕ) : ql w s k ≤ 1 := by
  unfold ql
  have h : (0 : ℝ) ≤ (k : ℝ) * labelWeight w s / n :=
    div_nonneg (mul_nonneg (Nat.cast_nonneg k) (hw.labelWeight_nonneg s)) (Nat.cast_nonneg n)
  linarith

theorem q_le_ql (hw : WeightHyp n w b B γ) (s : ℤ) (k : ℕ) : q n k ≤ ql w s k := by
  unfold q ql
  have h : (k : ℝ) * labelWeight w s / n ≤ (k : ℝ) / n := by
    refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg n)
    have h1 := hw.labelWeight_le_one s
    have h2 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    nlinarith
  linarith

theorem ql_ge (hw : WeightHyp n w b B γ) (s : ℤ) {k : ℕ} (hk : k ≤ n) : γ ≤ ql w s k := by
  unfold ql
  have hl0 := hw.labelWeight_nonneg s
  have hcap := hw.cap s
  rcases Nat.eq_zero_or_pos n with hn | hn
  · have hn0 : (n : ℝ) = 0 := by exact_mod_cast hn
    rw [hn0, div_zero, sub_zero]
    exact hw.γ_le_one
  · have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have hk' : (k : ℝ) ≤ n := by exact_mod_cast hk
    have h : (k : ℝ) * labelWeight w s / n ≤ labelWeight w s := by
      rw [div_le_iff₀ hn']
      nlinarith
    linarith

/-! ### Free rows, columns, labels and matchings -/

theorem rowFree_cons (e : Cell n) (h : List (Cell n)) (i : Fin n) :
    rowFree (e :: h) i ↔ e.1 ≠ i ∧ rowFree h i := by
  unfold rowFree
  exact List.forall_mem_cons

theorem colFree_cons (e : Cell n) (h : List (Cell n)) (j : Fin n) :
    colFree (e :: h) j ↔ e.2 ≠ j ∧ colFree h j := by
  unfold colFree
  exact List.forall_mem_cons

theorem lblFree_cons (e : Cell n) (h : List (Cell n)) (s : ℤ) :
    lblFree (e :: h) s ↔ lbl e ≠ s ∧ lblFree h s := by
  unfold lblFree
  exact List.forall_mem_cons

theorem isMatching_nil : IsMatching ([] : List (Cell n)) := by
  simp [IsMatching]

/-- Not being in the image of a list under `f` means that no element of the list maps there. -/
theorem basic_not_mem_map {α β : Type*} (f : α → β) (h : List α) (x : β) :
    x ∉ h.map f ↔ ∀ e ∈ h, f e ≠ x := by
  constructor
  · intro hne e he heq
    exact hne (List.mem_map.mpr ⟨e, he, heq⟩)
  · intro hf hmem
    obtain ⟨e, he, heq⟩ := List.mem_map.mp hmem
    exact hf e he heq

theorem isMatching_cons (e : Cell n) (h : List (Cell n)) :
    IsMatching (e :: h) ↔ rowFree h e.1 ∧ colFree h e.2 ∧ lblFree h (lbl e) ∧ IsMatching h := by
  have h1 : e.1 ∉ h.map Prod.fst ↔ rowFree h e.1 := basic_not_mem_map Prod.fst h e.1
  have h2 : e.2 ∉ h.map Prod.snd ↔ colFree h e.2 := basic_not_mem_map Prod.snd h e.2
  have h3 : lbl e ∉ h.map lbl ↔ lblFree h (lbl e) := basic_not_mem_map lbl h (lbl e)
  simp only [IsMatching, List.map_cons, List.nodup_cons, h1, h2, h3]
  tauto

theorem IsMatching.drop {h : List (Cell n)} (hm : IsMatching h) (j : ℕ) :
    IsMatching (h.drop j) := by
  obtain ⟨h1, h2, h3⟩ := hm
  exact ⟨List.Nodup.sublist ((List.drop_sublist j h).map _) h1,
    List.Nodup.sublist ((List.drop_sublist j h).map _) h2,
    List.Nodup.sublist ((List.drop_sublist j h).map _) h3⟩

theorem IsMatching.nodup {h : List (Cell n)} (hm : IsMatching h) : h.Nodup :=
  List.Nodup.of_map _ hm.1

theorem IsMatching.length_le {h : List (Cell n)} (hm : IsMatching h) : h.length ≤ n := by
  have h1 := hm.1.length_le_card
  simpa using h1

theorem basic_ind_nonneg (p : Prop) : 0 ≤ ind p := by
  by_cases hp : p
  · rw [ind_of hp]
    exact zero_le_one
  · rw [ind_of_not hp]

theorem basic_ind_le_one (p : Prop) : ind p ≤ 1 := by
  by_cases hp : p
  · rw [ind_of hp]
  · rw [ind_of_not hp]
    exact zero_le_one

/-- If the values `f e` (`e ∈ h`) are distinct then exactly `n - |h|` elements of `Fin n` are
not of this form. -/
theorem basic_sum_ind_free (f : Cell n → Fin n) {h : List (Cell n)} (hnd : (h.map f).Nodup) :
    ∑ i : Fin n, ind (∀ e ∈ h, f e ≠ i) = (n : ℝ) - h.length := by
  classical
  have h1 : ∀ i : Fin n, ind (∀ e ∈ h, f e ≠ i) =
      1 - (if i ∈ (h.map f).toFinset then (1 : ℝ) else 0) := by
    intro i
    by_cases hi : i ∈ (h.map f).toFinset
    · have hnf : ¬(∀ e ∈ h, f e ≠ i) := by
        intro hf
        rw [List.mem_toFinset] at hi
        exact (basic_not_mem_map f h i).mpr hf hi
      rw [ind_of_not hnf]
      simp [hi]
    · have hf : ∀ e ∈ h, f e ≠ i := by
        rw [List.mem_toFinset] at hi
        exact (basic_not_mem_map f h i).mp hi
      rw [ind_of hf]
      simp [hi]
  simp_rw [h1]
  rw [Finset.sum_sub_distrib, Finset.sum_boole]
  have h2 : (Finset.univ.filter fun i : Fin n => i ∈ (h.map f).toFinset) =
      (h.map f).toFinset := by
    ext i
    simp
  rw [h2, List.toFinset_card_of_nodup hnd]
  simp

/-- A matching with `k` cells leaves `n - k` rows free. -/
theorem sum_ind_rowFree {h : List (Cell n)} (hm : IsMatching h) :
    ∑ i : Fin n, ind (rowFree h i) = (n : ℝ) - h.length :=
  basic_sum_ind_free Prod.fst hm.1

theorem sum_ind_colFree {h : List (Cell n)} (hm : IsMatching h) :
    ∑ j : Fin n, ind (colFree h j) = (n : ℝ) - h.length :=
  basic_sum_ind_free Prod.snd hm.2.1

/-! ### Initial values -/

theorem basic_ind_rowFree_nil (i : Fin n) : ind (rowFree ([] : List (Cell n)) i) = 1 :=
  ind_of (by simp [rowFree])

theorem basic_ind_colFree_nil (j : Fin n) : ind (colFree ([] : List (Cell n)) j) = 1 :=
  ind_of (by simp [colFree])

theorem basic_ind_lblFree_nil (s : ℤ) : ind (lblFree ([] : List (Cell n)) s) = 1 :=
  ind_of (by simp [lblFree])

theorem basic_q_zero (n : ℕ) : q n 0 = 1 := by
  simp [q]

theorem basic_ql_zero (w : Fin n → Fin n → ℝ) (s : ℤ) : ql w s 0 = 1 := by
  simp [ql]

theorem Y_nil (w : Fin n → Fin n → ℝ) (e : Cell n) : Y w [] e = 1 := by
  unfold Y
  rw [basic_ind_rowFree_nil, basic_ind_colFree_nil, basic_ind_lblFree_nil, List.length_nil,
    basic_q_zero, basic_ql_zero]
  norm_num

theorem Drow_nil (hw : WeightHyp n w b B γ) (i : Fin n) : Drow w [] i = 1 := by
  unfold Drow
  rw [← hw.row i]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [basic_ind_colFree_nil, basic_ind_lblFree_nil, List.length_nil, basic_q_zero, basic_ql_zero]
  norm_num

theorem Dcol_nil (hw : WeightHyp n w b B γ) (j : Fin n) : Dcol w [] j = 1 := by
  unfold Dcol
  rw [← hw.col j]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [basic_ind_rowFree_nil, basic_ind_lblFree_nil, List.length_nil, basic_q_zero, basic_ql_zero]
  norm_num

theorem Dlbl_nil (w : Fin n → Fin n → ℝ) (s : ℤ) : Dlbl w [] s = labelWeight w s := by
  rw [basic_labelWeight_eq]
  unfold Dlbl
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [basic_ind_rowFree_nil, basic_ind_colFree_nil, List.length_nil, basic_q_zero]
  norm_num

theorem good_nil (hw : WeightHyp n w b B γ) : Good w [] 0 := by
  refine ⟨fun i => ?_, fun j => ?_, fun s => ?_⟩
  · rw [Drow_nil hw]
    simp
  · rw [Dcol_nil hw]
    simp
  · rw [Dlbl_nil]
    simp

theorem Wc_nil (w : Fin n → Fin n → ℝ) (c : Cell n → ℝ) :
    Wc w c [] = (1 / (n : ℝ)) * ∑ e : Cell n, w e.1 e.2 * c e := by
  unfold Wc
  simp only [Y_nil, mul_one]

/-- Outside the range of labels the label degree vanishes. -/
theorem Dlbl_eq_zero (w : Fin n → Fin n → ℝ) (h : List (Cell n)) {s : ℤ}
    (hs : s ∉ Finset.Icc (-(n : ℤ)) (2 * (n : ℤ) - 1)) : Dlbl w h s = 0 := by
  unfold Dlbl
  refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
  have hne : ¬(lbl (i, j) = s) := by
    intro heq
    exact hs (heq ▸ lbl_mem_Icc (i, j))
  simp [hne]

/-! ### The identity (9) and regularity -/

theorem basic_ql_pos (hw : WeightHyp n w b B γ) (s : ℤ) {k : ℕ} (hk : k ≤ n) :
    0 < ql w s k :=
  lt_of_lt_of_le hw.γ_pos (ql_ge hw s hk)

theorem Y_nonneg (hw : WeightHyp n w b B γ) {h : List (Cell n)} (hk : h.length < n)
    (e : Cell n) : 0 ≤ Y w h e := by
  unfold Y
  have hq := q_pos hk
  have hql := basic_ql_pos hw (lbl e) hk.le
  exact div_nonneg
    (mul_nonneg (mul_nonneg (basic_ind_nonneg _) (basic_ind_nonneg _)) (basic_ind_nonneg _))
    (mul_pos (pow_pos hq 2) hql).le

/-- For an available cell, `Y = 1 / (q² q_s)`. -/
theorem Y_of_free (w : Fin n → Fin n → ℝ) {h : List (Cell n)} {e : Cell n}
    (h1 : rowFree h e.1) (h2 : colFree h e.2) (h3 : lblFree h (lbl e)) :
    Y w h e = 1 / (q n h.length ^ 2 * ql w (lbl e) h.length) := by
  unfold Y
  rw [ind_of h1, ind_of h2, ind_of h3, mul_one, mul_one]

/-- For an unavailable cell, `Y = 0`. -/
theorem Y_of_not_free (w : Fin n → Fin n → ℝ) {h : List (Cell n)} {e : Cell n}
    (hne : ¬(rowFree h e.1 ∧ colFree h e.2 ∧ lblFree h (lbl e))) : Y w h e = 0 := by
  unfold Y
  by_cases h1 : rowFree h e.1
  · by_cases h2 : colFree h e.2
    · have h3 : ¬lblFree h (lbl e) := fun h3 => hne ⟨h1, h2, h3⟩
      rw [ind_of_not h3, mul_zero, zero_div]
    · rw [ind_of_not h2, mul_zero, zero_mul, zero_div]
  · rw [ind_of_not h1, zero_mul, zero_mul, zero_div]

theorem Z_eq_sum_Drow (w : Fin n → Fin n → ℝ) (h : List (Cell n)) :
    Z w h = (1 / q n h.length) * ∑ i : Fin n, ind (rowFree h i) * Drow w h i := by
  unfold Z Drow
  rw [Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Y]
  ring

/-- Identity (9): `Z = n (1 + θ')` with `|θ'| ≤ θ`. -/
theorem Z_bounds (hw : WeightHyp n w b B γ) {h : List (Cell n)} (hm : IsMatching h)
    (hk : h.length < n) {θ : ℝ} (hg : Good w h θ) :
    (n : ℝ) * (1 - θ) ≤ Z w h ∧ Z w h ≤ (n : ℝ) * (1 + θ) := by
  have _ := hw
  have hn : 0 < n := by omega
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hq := q_pos hk
  have hsum := sum_ind_rowFree hm
  have hlow : ((n : ℝ) - h.length) * (1 - θ) ≤ ∑ i : Fin n, ind (rowFree h i) * Drow w h i := by
    rw [← hsum, Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => ?_
    have h1 := abs_le.mp (hg.1 i)
    exact mul_le_mul_of_nonneg_left (by linarith [h1.1]) (basic_ind_nonneg _)
  have hupp : ∑ i : Fin n, ind (rowFree h i) * Drow w h i ≤ ((n : ℝ) - h.length) * (1 + θ) := by
    rw [← hsum, Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => ?_
    have h1 := abs_le.mp (hg.1 i)
    exact mul_le_mul_of_nonneg_left (by linarith [h1.2]) (basic_ind_nonneg _)
  have hZ : Z w h * q n h.length = ∑ i : Fin n, ind (rowFree h i) * Drow w h i := by
    rw [Z_eq_sum_Drow]
    field_simp
  have hqn : (n : ℝ) * q n h.length = (n : ℝ) - h.length := by
    rw [q_eq hn]
    field_simp
  constructor
  · refine le_of_mul_le_mul_right ?_ hq
    calc (n : ℝ) * (1 - θ) * q n h.length = ((n : ℝ) - h.length) * (1 - θ) := by
          rw [← hqn]
          ring
      _ ≤ ∑ i : Fin n, ind (rowFree h i) * Drow w h i := hlow
      _ = Z w h * q n h.length := hZ.symm
  · refine le_of_mul_le_mul_right ?_ hq
    calc Z w h * q n h.length = ∑ i : Fin n, ind (rowFree h i) * Drow w h i := hZ
      _ ≤ ((n : ℝ) - h.length) * (1 + θ) := hupp
      _ = (n : ℝ) * (1 + θ) * q n h.length := by
          rw [← hqn]
          ring

theorem regular_of_good (hw : WeightHyp n w b B γ) {h : List (Cell n)} (hm : IsMatching h)
    (hk : h.length < n) {θ : ℝ} (hθ : θ < 1) (hg : Good w h θ) : Regular w h := by
  have hn : 0 < n := by omega
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  refine ⟨?_, fun e => mul_nonneg (hw.w_pos _ _).le (Y_nonneg hw hk e)⟩
  have h1 := (Z_bounds hw hm hk hg).1
  have h2 : 0 < (n : ℝ) * (1 - θ) := mul_pos hn' (by linarith)
  linarith

/-- In a regular state only available cells have positive probability. -/
theorem free_of_greedyP_pos {h : List (Cell n)} (hr : Regular w h) {e : Cell n}
    (hp : 0 < greedyP w h e) : rowFree h e.1 ∧ colFree h e.2 ∧ lblFree h (lbl e) := by
  by_contra hne
  rw [greedyP_of_regular hr, Y_of_not_free w hne, mul_zero, zero_div] at hp
  exact lt_irrefl _ hp

theorem isMatching_cons_of_pos {h : List (Cell n)} (hr : Regular w h) (hm : IsMatching h)
    {e : Cell n} (hp : 0 < greedyP w h e) : IsMatching (e :: h) := by
  obtain ⟨h1, h2, h3⟩ := free_of_greedyP_pos hr hp
  exact (isMatching_cons e h).mpr ⟨h1, h2, h3, hm⟩

/-! ### The probability that a vertex is taken (estimate (10)) -/

theorem sum_greedyP_row {h : List (Cell n)} (hr : Regular w h) (i : Fin n) :
    ∑ j : Fin n, greedyP w h (i, j) =
      ind (rowFree h i) * Drow w h i / (q n h.length * Z w h) := by
  simp_rw [greedyP_of_regular hr]
  unfold Drow
  rw [Finset.mul_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Y]
  ring

theorem sum_greedyP_col {h : List (Cell n)} (hr : Regular w h) (j : Fin n) :
    ∑ i : Fin n, greedyP w h (i, j) =
      ind (colFree h j) * Dcol w h j / (q n h.length * Z w h) := by
  simp_rw [greedyP_of_regular hr]
  unfold Dcol
  rw [Finset.mul_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Y]
  ring

theorem sum_greedyP_lbl {h : List (Cell n)} (hr : Regular w h) (s : ℤ) :
    ∑ e : Cell n, (if lbl e = s then greedyP w h e else 0) =
      ind (lblFree h s) * Dlbl w h s / (ql w s h.length * Z w h) := by
  simp_rw [greedyP_of_regular hr]
  unfold Dlbl
  rw [Fintype.sum_prod_type, Finset.mul_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hs : lbl (i, j) = s
  · simp only [Y, hs, ↓reduceIte]
    ring
  · simp [hs]

/-- The arithmetic behind estimate (10): if `Z = N (1 + t)` with `|t| ≤ θ ≤ 1/2` and
`|D - λ| ≤ θ` with `0 ≤ λ ≤ 1`, then `D / (q_v Z)` is within `4θ / (N q_v)` of `λ / (N q_v)`. -/
theorem basic_taken_aux {D Z N θ lam qv : ℝ} (hN : 0 < N) (hqv : 0 < qv) (hθ : θ ≤ 1 / 2)
    (hZ1 : N * (1 - θ) ≤ Z) (hZ2 : Z ≤ N * (1 + θ)) (hD : |D - lam| ≤ θ) (hl0 : 0 ≤ lam)
    (hl1 : lam ≤ 1) :
    |D / (qv * Z) - lam / (N * qv)| ≤ 4 * θ / (N * qv) := by
  have hθ0 : 0 ≤ θ := le_trans (abs_nonneg _) hD
  have hNθ : 0 ≤ N * θ := mul_nonneg hN.le hθ0
  have hZpos : 0 < Z := by nlinarith [mul_nonneg hN.le (sub_nonneg.mpr hθ)]
  have hD' := abs_le.mp hD
  have heq : D / (qv * Z) - lam / (N * qv) = (N * D - lam * Z) / (N * qv * Z) := by
    field_simp
  have hpos : 0 < N * qv * Z := by positivity
  rw [heq, abs_div, abs_of_pos hpos, div_le_div_iff₀ hpos (by positivity)]
  have h1 : |N * D - lam * Z| ≤ 2 * N * θ := by
    rw [abs_le]
    constructor
    · nlinarith [mul_nonneg hN.le (sub_nonneg.mpr hD'.1), mul_nonneg hl0 (sub_nonneg.mpr hZ2),
        mul_nonneg hNθ (sub_nonneg.mpr hl1)]
    · nlinarith [mul_nonneg hN.le (sub_nonneg.mpr hD'.2), mul_nonneg hl0 (sub_nonneg.mpr hZ1),
        mul_nonneg hNθ (sub_nonneg.mpr hl1)]
  have h2 : 2 * N * θ ≤ 4 * θ * Z := by
    nlinarith [mul_nonneg hθ0 (sub_nonneg.mpr hZ1), mul_nonneg hNθ (sub_nonneg.mpr hθ)]
  calc |N * D - lam * Z| * (N * qv) ≤ 4 * θ * Z * (N * qv) :=
        mul_le_mul_of_nonneg_right (h1.trans h2) (by positivity)
    _ = 4 * θ * (N * qv * Z) := by ring

/-- Estimate (10) for a free row: it is taken with probability `1/(n-k)` up to `4θ/(n-k)`. -/
theorem taken_row (hw : WeightHyp n w b B γ) {h : List (Cell n)} (hm : IsMatching h)
    (hk : h.length + 2 ≤ n) {θ : ℝ} (hθ : θ ≤ 1 / 2) (hg : Good w h θ) (i : Fin n)
    (hi : rowFree h i) :
    |∑ j : Fin n, greedyP w h (i, j) - 1 / ((n : ℝ) - h.length)| ≤
      4 * θ / ((n : ℝ) - h.length) := by
  have hk' : h.length < n := by omega
  have hn : 0 < n := by omega
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hr := regular_of_good hw hm hk' (by linarith) hg
  have hZ := Z_bounds hw hm hk' hg
  have hq := q_pos hk'
  have hqn : (n : ℝ) * q n h.length = (n : ℝ) - h.length := by
    rw [q_eq hn]
    field_simp
  rw [sum_greedyP_row hr, ind_of hi, one_mul, ← hqn]
  exact basic_taken_aux hn' hq hθ hZ.1 hZ.2 (hg.1 i) zero_le_one le_rfl

theorem taken_col (hw : WeightHyp n w b B γ) {h : List (Cell n)} (hm : IsMatching h)
    (hk : h.length + 2 ≤ n) {θ : ℝ} (hθ : θ ≤ 1 / 2) (hg : Good w h θ) (j : Fin n)
    (hj : colFree h j) :
    |∑ i : Fin n, greedyP w h (i, j) - 1 / ((n : ℝ) - h.length)| ≤
      4 * θ / ((n : ℝ) - h.length) := by
  have hk' : h.length < n := by omega
  have hn : 0 < n := by omega
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hr := regular_of_good hw hm hk' (by linarith) hg
  have hZ := Z_bounds hw hm hk' hg
  have hq := q_pos hk'
  have hqn : (n : ℝ) * q n h.length = (n : ℝ) - h.length := by
    rw [q_eq hn]
    field_simp
  rw [sum_greedyP_col hr, ind_of hj, one_mul, ← hqn]
  exact basic_taken_aux hn' hq hθ hZ.1 hZ.2 (hg.2.1 j) zero_le_one le_rfl

/-- Estimate (10) for a free label `s`: it is taken with probability `λ_s / (n q_s)` up to
`4θ / (n q_s)`. -/
theorem taken_lbl (hw : WeightHyp n w b B γ) {h : List (Cell n)} (hm : IsMatching h)
    (hk : h.length + 2 ≤ n) {θ : ℝ} (hθ : θ ≤ 1 / 2) (hg : Good w h θ) (s : ℤ)
    (hs : lblFree h s) :
    |∑ e : Cell n, (if lbl e = s then greedyP w h e else 0)
        - labelWeight w s / ((n : ℝ) * ql w s h.length)| ≤
      4 * θ / ((n : ℝ) * ql w s h.length) := by
  have hk' : h.length < n := by omega
  have hn : 0 < n := by omega
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hr := regular_of_good hw hm hk' (by linarith) hg
  have hZ := Z_bounds hw hm hk' hg
  have hqs := basic_ql_pos hw s hk'.le
  rw [sum_greedyP_lbl hr, ind_of hs, one_mul]
  exact basic_taken_aux hn' hqs hθ hZ.1 hZ.2 (hg.2.2 s) (hw.labelWeight_nonneg s)
    (hw.labelWeight_le_one s)

/-- Every single cell has probability at most `2B / (n² q³) = 2 B n / (n-k)³`. -/
theorem greedyP_le (hw : WeightHyp n w b B γ) {h : List (Cell n)} (hm : IsMatching h)
    (hk : h.length + 2 ≤ n) {θ : ℝ} (hθ : θ ≤ 1 / 2) (hg : Good w h θ) (e : Cell n) :
    greedyP w h e ≤ 2 * B * n / ((n : ℝ) - h.length) ^ 3 := by
  have hk' : h.length < n := by omega
  have hn : 0 < n := by omega
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hkn : (h.length : ℝ) < n := by exact_mod_cast hk'
  have hd : (0 : ℝ) < (n : ℝ) - h.length := by linarith
  have hr := regular_of_good hw hm hk' (by linarith) hg
  have hZ := Z_bounds hw hm hk' hg
  have hq := q_pos hk'
  have hqs := basic_ql_pos hw (lbl e) hk'.le
  have hqqs := q_le_ql hw (lbl e) h.length
  have hw0 := (hw.w_pos e.1 e.2).le
  have hwB := hw.upper e.1 e.2
  have hB : 0 ≤ B := le_trans (mul_nonneg hn'.le hw0) (hw.mul_mem hn e.1 e.2).2
  have hZhalf : (n : ℝ) / 2 ≤ Z w h := by
    have h1 : (n : ℝ) / 2 ≤ (n : ℝ) * (1 - θ) := by nlinarith
    linarith [hZ.1]
  have hZpos : 0 < Z w h := hr.1
  rw [greedyP_of_regular hr]
  by_cases hf : rowFree h e.1 ∧ colFree h e.2 ∧ lblFree h (lbl e)
  · rw [Y_of_free w hf.1 hf.2.1 hf.2.2]
    have hden : q n h.length ^ 3 * ((n : ℝ) / 2) ≤
        q n h.length ^ 2 * ql w (lbl e) h.length * Z w h := by
      have h1 : q n h.length ^ 2 * q n h.length ≤ q n h.length ^ 2 * ql w (lbl e) h.length :=
        mul_le_mul_of_nonneg_left hqqs (sq_nonneg _)
      calc q n h.length ^ 3 * ((n : ℝ) / 2) = q n h.length ^ 2 * q n h.length * ((n : ℝ) / 2) := by
            ring
        _ ≤ q n h.length ^ 2 * ql w (lbl e) h.length * Z w h :=
            mul_le_mul h1 hZhalf (by positivity) (by positivity)
    have hden0 : 0 < q n h.length ^ 3 * ((n : ℝ) / 2) := by positivity
    calc w e.1 e.2 * (1 / (q n h.length ^ 2 * ql w (lbl e) h.length)) / Z w h
        = w e.1 e.2 / (q n h.length ^ 2 * ql w (lbl e) h.length * Z w h) := by
          field_simp
      _ ≤ w e.1 e.2 / (q n h.length ^ 3 * ((n : ℝ) / 2)) :=
          div_le_div_of_nonneg_left hw0 hden0 hden
      _ ≤ B / n / (q n h.length ^ 3 * ((n : ℝ) / 2)) :=
          div_le_div_of_nonneg_right hwB hden0.le
      _ = 2 * B * n / ((n : ℝ) - h.length) ^ 3 := by
          rw [q_eq hn]
          field_simp
  · rw [Y_of_not_free w hf, mul_zero, zero_div]
    positivity

/-- Every available cell has probability at least `2b / (3n²)`. -/
theorem greedyP_ge (hw : WeightHyp n w b B γ) {h : List (Cell n)} (hm : IsMatching h)
    (hk : h.length + 2 ≤ n) {θ : ℝ} (hθ : θ ≤ 1 / 2) (hg : Good w h θ) {e : Cell n}
    (h1 : rowFree h e.1) (h2 : colFree h e.2) (h3 : lblFree h (lbl e)) :
    2 * b / (3 * (n : ℝ) ^ 2) ≤ greedyP w h e := by
  have hk' : h.length < n := by omega
  have hn : 0 < n := by omega
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hr := regular_of_good hw hm hk' (by linarith) hg
  have hZ := Z_bounds hw hm hk' hg
  have hq := q_pos hk'
  have hq1 := q_le_one n h.length
  have hqs := basic_ql_pos hw (lbl e) hk'.le
  have hqs1 := ql_le_one hw (lbl e) h.length
  have hw0 := (hw.w_pos e.1 e.2).le
  have hwb := hw.lower e.1 e.2
  have hb := hw.b_pos
  have hZupp : Z w h ≤ 3 * (n : ℝ) / 2 := by
    have h4 : (n : ℝ) * (1 + θ) ≤ 3 * (n : ℝ) / 2 := by nlinarith
    linarith [hZ.2]
  have hZpos : 0 < Z w h := hr.1
  have hY : 1 ≤ Y w h e := by
    rw [Y_of_free w h1 h2 h3]
    refine one_le_one_div (mul_pos (pow_pos hq 2) hqs) ?_
    calc q n h.length ^ 2 * ql w (lbl e) h.length ≤ 1 * 1 :=
          mul_le_mul (pow_le_one₀ hq.le hq1) hqs1 hqs.le zero_le_one
      _ = 1 := one_mul 1
  rw [greedyP_of_regular hr, le_div_iff₀ hZpos]
  calc 2 * b / (3 * (n : ℝ) ^ 2) * Z w h ≤ 2 * b / (3 * (n : ℝ) ^ 2) * (3 * (n : ℝ) / 2) :=
        mul_le_mul_of_nonneg_left hZupp (by positivity)
    _ = b / n := by
        field_simp
    _ ≤ w e.1 e.2 := hwb
    _ = w e.1 e.2 * 1 := (mul_one _).symm
    _ ≤ w e.1 e.2 * Y w h e := mul_le_mul_of_nonneg_left hY hw0

end Greedy

end A322859
