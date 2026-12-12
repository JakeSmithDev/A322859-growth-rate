import A322859.Lower.Greedy.Basic

/-!
One-step estimates (12) of the notes for the weighted sums `W_c = (1/n) ∑_e w_e c_e Y_e`
(Section 4.2), for an arbitrary deterministic array `c` bounded by `C₀`.

In a state `h` that is a matching with `k = h.length ≤ n - 2` cells and in which all tracked
degrees are within `θ ≤ 1/2` of their initial values:

* the conditional expected change of `W_c` at the next step is at most
  `C C₀ (θ/(n-k) + n/(n-k)³)` in absolute value;
* every possible change is at most `C C₀ n/(n-k)²` in absolute value.

The constant `C` depends only on `b, B, γ`.
-/

namespace A322859

namespace Greedy

open Finset

variable {n : ℕ} [LabelRule n] {w : Fin n → Fin n → ℝ} {b B γ : ℝ}

/-! ### Indicators -/

theorem dw_ind_cases (p : Prop) : ind p = 0 ∨ ind p = 1 := by
  by_cases hp : p
  · exact Or.inr (ind_of hp)
  · exact Or.inl (ind_of_not hp)

theorem dw_ind_and (p₁ p₂ : Prop) : ind (p₁ ∧ p₂) = ind p₁ * ind p₂ := by
  by_cases h1 : p₁
  · by_cases h2 : p₂
    · rw [ind_of h1, ind_of h2, ind_of ⟨h1, h2⟩, mul_one]
    · rw [ind_of_not h2, ind_of_not (fun h => h2 h.2), mul_zero]
  · rw [ind_of_not h1, ind_of_not (fun h => h1 h.1), zero_mul]

theorem dw_ind_ne {α : Type*} (a a' : α) : ind (a ≠ a') = 1 - ind (a = a') := by
  by_cases h : a = a'
  · rw [show ind (a ≠ a') = 0 from ind_of_not (not_not.mpr h), ind_of h, sub_self]
  · rw [show ind (a ≠ a') = 1 from ind_of h, ind_of_not h, sub_zero]

theorem dw_ind_comm {α : Type*} (a a' : α) : ind (a = a') = ind (a' = a) := by
  by_cases h : a = a'
  · rw [ind_of h, ind_of h.symm]
  · rw [ind_of_not h, ind_of_not (fun h' => h h'.symm)]

omit [LabelRule n] in
/-- A sum against the indicator of a row is the sum over the row. -/
theorem dw_sum_ind_row (F : Cell n → ℝ) (i : Fin n) :
    ∑ f : Cell n, F f * ind (f.1 = i) = ∑ j : Fin n, F (i, j) := by
  rw [Fintype.sum_prod_type]
  rw [Finset.sum_eq_single i]
  · refine Finset.sum_congr rfl fun j _ => ?_
    have h1 : ind ((i, j).1 = i) = 1 := ind_of rfl
    rw [h1, mul_one]
  · intro i' _ hne
    refine Finset.sum_eq_zero fun j _ => ?_
    have h1 : ind ((i', j).1 = i) = 0 := ind_of_not hne
    rw [h1, mul_zero]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

omit [LabelRule n] in
/-- A sum against the indicator of a column is the sum over the column. -/
theorem dw_sum_ind_col (F : Cell n → ℝ) (j : Fin n) :
    ∑ f : Cell n, F f * ind (f.2 = j) = ∑ i : Fin n, F (i, j) := by
  rw [Fintype.sum_prod_type_right]
  rw [Finset.sum_eq_single j]
  · refine Finset.sum_congr rfl fun i _ => ?_
    have h1 : ind ((i, j).2 = j) = 1 := ind_of rfl
    rw [h1, mul_one]
  · intro j' _ hne
    refine Finset.sum_eq_zero fun i _ => ?_
    have h1 : ind ((i, j').2 = j) = 0 := ind_of_not hne
    rw [h1, mul_zero]
  · intro hj
    exact absurd (Finset.mem_univ j) hj

theorem dw_sum_ind_lbl (F : Cell n → ℝ) (s : ℤ) :
    ∑ f : Cell n, F f * ind (lbl f = s) = ∑ f : Cell n, if lbl f = s then F f else 0 := by
  refine Finset.sum_congr rfl fun f _ => ?_
  by_cases hs : lbl f = s
  · rw [ind_of hs, mul_one]
    simp only [hs, ↓reduceIte]
  · rw [ind_of_not hs, mul_zero]
    simp only [hs, ↓reduceIte]

omit [LabelRule n] in
theorem dw_sum_ind_eq (F : Cell n → ℝ) (f₀ : Cell n) :
    ∑ f : Cell n, F f * ind (f = f₀) = F f₀ := by
  rw [Finset.sum_eq_single f₀]
  · have h1 : ind (f₀ = f₀) = 1 := ind_of rfl
    rw [h1, mul_one]
  · intro f _ hne
    rw [ind_of_not hne, mul_zero]
  · intro hf
    exact absurd (Finset.mem_univ f₀) hf

/-! ### The weight in a row, a column, a label -/

theorem dw_row_mass (w : Fin n → Fin n → ℝ) (h : List (Cell n)) (i : Fin n) :
    ∑ f : Cell n, w f.1 f.2 * Y w h f * ind (f.1 = i) =
      ind (rowFree h i) * Drow w h i / q n h.length := by
  refine (dw_sum_ind_row (fun f => w f.1 f.2 * Y w h f) i).trans ?_
  unfold Drow
  rw [Finset.mul_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Y]
  ring

theorem dw_col_mass (w : Fin n → Fin n → ℝ) (h : List (Cell n)) (j : Fin n) :
    ∑ f : Cell n, w f.1 f.2 * Y w h f * ind (f.2 = j) =
      ind (colFree h j) * Dcol w h j / q n h.length := by
  refine (dw_sum_ind_col (fun f => w f.1 f.2 * Y w h f) j).trans ?_
  unfold Dcol
  rw [Finset.mul_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Y]
  ring

theorem dw_lbl_mass (w : Fin n → Fin n → ℝ) (h : List (Cell n)) (s : ℤ) :
    ∑ f : Cell n, w f.1 f.2 * Y w h f * ind (lbl f = s) =
      ind (lblFree h s) * Dlbl w h s / ql w s h.length := by
  unfold Dlbl
  rw [Fintype.sum_prod_type, Finset.mul_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hs : lbl (i, j) = s
  · rw [ind_of hs, mul_one]
    simp only [Y, hs, ↓reduceIte]
    ring
  · rw [ind_of_not hs, mul_zero]
    simp [hs]

/-- The arithmetic behind the bound on the weight of a taken row, column or label. -/
theorem dw_real_mass {i D θ lam qv q' : ℝ} (hi : i = 0 ∨ i = 1) (hD : |D - lam| ≤ θ)
    (hθ : θ ≤ 1 / 2) (hlam : lam ≤ 1) (hq : 0 < q') (hqv : q' ≤ qv) :
    i * D / qv ≤ 3 / 2 / q' := by
  have hD' := abs_le.mp hD
  have hqv0 : 0 < qv := lt_of_lt_of_le hq hqv
  have h1 : i * D ≤ 3 / 2 := by
    rcases hi with rfl | rfl
    · rw [zero_mul]
      norm_num
    · rw [one_mul]
      linarith
  calc i * D / qv ≤ 3 / 2 / qv := div_le_div_of_nonneg_right h1 hqv0.le
    _ ≤ 3 / 2 / q' := div_le_div_of_nonneg_left (by norm_num) hq hqv

/-! ### One step of the process -/

/-- The indicator that the cells `e` and `f` share no row, column or label. -/
noncomputable def dw_dis (e f : Cell n) : ℝ :=
  ind (e.1 ≠ f.1) * ind (e.2 ≠ f.2) * ind (lbl e ≠ lbl f)

/-- The factor by which `Y_f` grows in one step if `f` survives (`s` is the label of `f`). -/
noncomputable def dw_kap (w : Fin n → Fin n → ℝ) (k : ℕ) (s : ℤ) : ℝ :=
  q n k ^ 2 * ql w s k / (q n (k + 1) ^ 2 * ql w s (k + 1))

theorem dw_dis_eq_prod (e f : Cell n) :
    dw_dis e f = (1 - ind (e.1 = f.1)) * (1 - ind (e.2 = f.2)) * (1 - ind (lbl e = lbl f)) := by
  unfold dw_dis
  rw [dw_ind_ne, dw_ind_ne, dw_ind_ne]

/-- Inclusion–exclusion: two of the events "same row", "same column", "same label" force
`e = f`. -/
theorem dw_dis_eq (e f : Cell n) :
    dw_dis e f = 1 - ind (e.1 = f.1) - ind (e.2 = f.2) - ind (lbl e = lbl f)
      + 2 * ind (e = f) := by
  rw [dw_dis_eq_prod]
  obtain ⟨e1, e2⟩ := e
  obtain ⟨f1, f2⟩ := f
  show (1 - ind (e1 = f1)) * (1 - ind (e2 = f2)) * (1 - ind (lbl (e1, e2) = lbl (f1, f2))) =
    1 - ind (e1 = f1) - ind (e2 = f2) - ind (lbl (e1, e2) = lbl (f1, f2))
      + 2 * ind ((e1, e2) = (f1, f2))
  by_cases h1 : e1 = f1
  · by_cases h2 : e2 = f2
    · have h3 : lbl (e1, e2) = lbl (f1, f2) := by rw [h1, h2]
      have h4 : (e1, e2) = (f1, f2) := by rw [h1, h2]
      rw [ind_of h1, ind_of h2, ind_of h3, ind_of h4]
      norm_num
    · have h3 : lbl (e1, e2) ≠ lbl (f1, f2) := by
        intro h3
        rw [h1] at h3
        exact h2 (lbl_injective_right f1 h3)
      have h4 : (e1, e2) ≠ (f1, f2) := fun h => h2 (Prod.mk.inj h).2
      rw [ind_of h1, ind_of_not h2, ind_of_not h3, ind_of_not h4]
      norm_num
  · have h4 : (e1, e2) ≠ (f1, f2) := fun h => h1 (Prod.mk.inj h).1
    by_cases h2 : e2 = f2
    · have h3 : lbl (e1, e2) ≠ lbl (f1, f2) := by
        intro h3
        rw [h2] at h3
        exact h1 (lbl_injective_left f2 h3)
      rw [ind_of_not h1, ind_of h2, ind_of_not h3, ind_of_not h4]
      norm_num
    · by_cases h3 : lbl (e1, e2) = lbl (f1, f2)
      · rw [ind_of_not h1, ind_of_not h2, ind_of h3, ind_of_not h4]
        norm_num
      · rw [ind_of_not h1, ind_of_not h2, ind_of_not h3, ind_of_not h4]
        norm_num

/-- The value of `Y_f` after the cell `e` has been chosen. -/
theorem dw_Y_cons (hw : WeightHyp n w b B γ) {h : List (Cell n)} (hk : h.length + 2 ≤ n)
    (e f : Cell n) :
    Y w (e :: h) f = Y w h f * (dw_dis e f * dw_kap w h.length (lbl f)) := by
  have hq : q n h.length ≠ 0 := (q_pos (by omega)).ne'
  have hq' : q n (h.length + 1) ≠ 0 := (q_pos (by omega)).ne'
  have hs : ql w (lbl f) h.length ≠ 0 := (basic_ql_pos hw _ (by omega)).ne'
  have hs' : ql w (lbl f) (h.length + 1) ≠ 0 := (basic_ql_pos hw _ (by omega)).ne'
  unfold Y dw_dis dw_kap
  rw [List.length_cons]
  simp only [rowFree_cons, colFree_cons, lblFree_cons, dw_ind_and]
  field_simp

/-- The parameter `β_s = λ_s / (n q_s)` lies in `[0, 1/(n-k)]`, and
`κ = 1 / ((1 - 1/(n-k))² (1 - β_s))`. -/
theorem dw_kap_spec (hw : WeightHyp n w b B γ) {k : ℕ} (hk : k + 2 ≤ n) (s : ℤ) :
    0 ≤ lblWeight w s / ((n : ℝ) * ql w s k) ∧
      lblWeight w s / ((n : ℝ) * ql w s k) ≤ 1 / ((n : ℝ) - k) ∧
      dw_kap w k s *
        ((1 - 1 / ((n : ℝ) - k)) ^ 2 * (1 - lblWeight w s / ((n : ℝ) * ql w s k))) = 1 := by
  have hn : 0 < n := by omega
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hn0 : (n : ℝ) ≠ 0 := hn'.ne'
  have hkR : (k : ℝ) + 2 ≤ n := by exact_mod_cast hk
  have hN0 : (0 : ℝ) < (n : ℝ) - k := by linarith
  have hN0' : (n : ℝ) - k ≠ 0 := hN0.ne'
  have hq : 0 < q n k := q_pos (by omega)
  have hq' : 0 < q n (k + 1) := q_pos (by omega)
  have hs : 0 < ql w s k := basic_ql_pos hw s (by omega)
  have hs' : 0 < ql w s (k + 1) := basic_ql_pos hw s (by omega)
  have hq0 : q n k ≠ 0 := hq.ne'
  have hq0' : q n (k + 1) ≠ 0 := hq'.ne'
  have hs0 : ql w s k ≠ 0 := hs.ne'
  have hs0' : ql w s (k + 1) ≠ 0 := hs'.ne'
  have hqs : q n k ≤ ql w s k := q_le_ql hw s k
  have hqn : (n : ℝ) * q n k = (n : ℝ) - k := by
    rw [q_eq hn]
    field_simp
  have hl0 := hw.lblWeight_nonneg s
  have hl1 := hw.lblWeight_le_one s
  refine ⟨div_nonneg hl0 (mul_pos hn' hs).le, ?_, ?_⟩
  · rw [div_le_div_iff₀ (mul_pos hn' hs) hN0]
    have h1 : (n : ℝ) * q n k ≤ (n : ℝ) * ql w s k := mul_le_mul_of_nonneg_left hqs hn'.le
    nlinarith [mul_nonneg (sub_nonneg.mpr hl1) hN0.le]
  · have e1 : 1 - 1 / ((n : ℝ) - k) = q n (k + 1) / q n k := by
      rw [q_eq hn, q_eq hn]
      push_cast
      field_simp
      ring
    have e2 : 1 - lblWeight w s / ((n : ℝ) * ql w s k) = ql w s (k + 1) / ql w s k := by
      have h1 : ql w s (k + 1) = ql w s k - lblWeight w s / n := by
        unfold ql
        push_cast
        ring
      rw [h1]
      field_simp
    rw [e1, e2]
    unfold dw_kap
    field_simp

/-- `1 ≤ κ ≤ 8` and `κ - 1 ≤ 24 x` for `κ = 1 / ((1-x)² (1-y))`, `0 ≤ y ≤ x ≤ 1/2`. -/
theorem dw_real_kap {x y κ : ℝ} (hx0 : 0 ≤ x) (hx : x ≤ 1 / 2) (hy0 : 0 ≤ y) (hy : y ≤ x)
    (hκ : κ * ((1 - x) ^ 2 * (1 - y)) = 1) : 1 ≤ κ ∧ κ ≤ 8 ∧ κ - 1 ≤ 24 * x := by
  have hsq1 : (1 - x) ^ 2 ≤ 1 := by nlinarith
  have hD1 : (1 - x) ^ 2 * (1 - y) ≤ 1 := by
    have h3 : 1 - y ≤ 1 := by linarith
    have h4 : 0 ≤ 1 - y := by linarith
    calc (1 - x) ^ 2 * (1 - y) ≤ 1 * 1 := mul_le_mul hsq1 h3 h4 zero_le_one
      _ = 1 := one_mul 1
  have hD8 : 1 / 8 ≤ (1 - x) ^ 2 * (1 - y) := by
    have h1 : 1 / 4 ≤ (1 - x) ^ 2 := by nlinarith [sq_nonneg (1 / 2 - x)]
    have h4 : 1 / 2 ≤ 1 - y := by linarith
    calc (1 : ℝ) / 8 = 1 / 4 * (1 / 2) := by norm_num
      _ ≤ (1 - x) ^ 2 * (1 - y) := mul_le_mul h1 h4 (by norm_num) (sq_nonneg _)
  have hD3 : 1 - (1 - x) ^ 2 * (1 - y) ≤ 3 * x := by
    have h1 : y * (1 - x) ^ 2 ≤ y := mul_le_of_le_one_right hy0 hsq1
    have h3 : 1 - (1 - x) ^ 2 * (1 - y) = 2 * x - x ^ 2 + y * (1 - x) ^ 2 := by ring
    nlinarith [sq_nonneg x]
  generalize (1 - x) ^ 2 * (1 - y) = D at hκ hD1 hD8 hD3
  have hκ0 : 0 < κ := by
    by_contra hneg
    have h1 : κ ≤ 0 := not_lt.mp hneg
    have h2 : κ * D ≤ 0 := mul_nonpos_of_nonpos_of_nonneg h1 (by linarith)
    linarith
  have h1 : 1 ≤ κ := by nlinarith [mul_nonneg hκ0.le (sub_nonneg.mpr hD1)]
  have h8 : κ ≤ 8 := by nlinarith [mul_nonneg hκ0.le (sub_nonneg.mpr hD8)]
  refine ⟨h1, h8, ?_⟩
  have h2 : κ - 1 = κ * (1 - D) := by rw [mul_sub, mul_one, hκ]
  rw [h2]
  calc κ * (1 - D) ≤ 8 * (3 * x) := mul_le_mul h8 hD3 (by linarith) (by norm_num)
    _ = 24 * x := by ring

/-- The change of a single term: a surviving term grows by the factor `κ`, a killed term
disappears. -/
theorem dw_real_surv {a₁ a₂ a₃ κ t : ℝ} (h1 : a₁ = 0 ∨ a₁ = 1) (h2 : a₂ = 0 ∨ a₂ = 1)
    (h3 : a₃ = 0 ∨ a₃ = 1) (hκ1 : 1 ≤ κ) (hκ : κ - 1 ≤ t) :
    |(1 - a₁) * (1 - a₂) * (1 - a₃) * κ - 1| ≤ t + a₁ + a₂ + a₃ := by
  have ht : 0 ≤ t := by linarith
  rw [abs_le]
  rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl <;> rcases h3 with rfl | rfl <;>
    constructor <;> norm_num <;> linarith

/-- The arithmetic of the drift of a single term. -/
theorem dw_real_drift {x y κ t aR aK aL g G : ℝ} (hx0 : 0 ≤ x) (hx : x ≤ 1 / 2) (hy0 : 0 ≤ y)
    (hy : y ≤ x) (hκ : κ * ((1 - x) ^ 2 * (1 - y)) = 1) (hR : |aR - x| ≤ t) (hK : |aK - x| ≤ t)
    (hL : |aL - y| ≤ t) (hg0 : 0 ≤ g) (hg : g ≤ G) :
    |κ * (1 - aR - aK - aL + 2 * g) - 1| ≤ 8 * (3 * t + 2 * G + 3 * x ^ 2) := by
  obtain ⟨h1, h8, -⟩ := dw_real_kap hx0 hx hy0 hy hκ
  have hR' := abs_le.mp hR
  have hK' := abs_le.mp hK
  have hL' := abs_le.mp hL
  have hxx : 0 ≤ x ^ 2 := sq_nonneg x
  have hxy0 : 0 ≤ x * y := mul_nonneg hx0 hy0
  have hxy1 : x * y ≤ x ^ 2 := by nlinarith [mul_nonneg hx0 (sub_nonneg.mpr hy)]
  have hxxy0 : 0 ≤ x ^ 2 * y := mul_nonneg hxx hy0
  have hxxy1 : x ^ 2 * y ≤ x ^ 2 := by
    nlinarith [mul_nonneg hxx (by linarith : (0 : ℝ) ≤ 1 - y)]
  have hD : (1 - x) ^ 2 * (1 - y) = 1 - 2 * x - y + x ^ 2 + 2 * (x * y) - x ^ 2 * y := by ring
  have h2 : κ * (1 - aR - aK - aL + 2 * g) - 1 =
      κ * ((1 - aR - aK - aL + 2 * g) - (1 - x) ^ 2 * (1 - y)) := by
    rw [mul_sub, hκ]
  have h3 : |(1 - aR - aK - aL + 2 * g) - (1 - x) ^ 2 * (1 - y)| ≤ 3 * t + 2 * G + 3 * x ^ 2 := by
    rw [hD, abs_le]
    constructor <;> linarith
  rw [h2, abs_mul, abs_of_nonneg (by linarith : (0 : ℝ) ≤ κ)]
  exact mul_le_mul h8 h3 (abs_nonneg _) (by norm_num)

/-- The change of `W_c` when the cell `e` is chosen. -/
theorem dw_Wc_diff (hw : WeightHyp n w b B γ) (c : Cell n → ℝ) {h : List (Cell n)}
    (hk : h.length + 2 ≤ n) (e : Cell n) :
    Wc w c (e :: h) - Wc w c h = 1 / (n : ℝ) * ∑ f : Cell n,
      w f.1 f.2 * c f * Y w h f * (dw_dis e f * dw_kap w h.length (lbl f) - 1) := by
  unfold Wc
  rw [← mul_sub, ← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [dw_Y_cons hw hk e f]
  ring

/-! ### The increment bound -/

theorem dw_incr (hw : WeightHyp n w b B γ) (c : Cell n → ℝ) (C₀ : ℝ) (hc : ∀ e, |c e| ≤ C₀)
    {h : List (Cell n)} (hm : IsMatching h) (hk : h.length + 2 ≤ n) {θ : ℝ} (hθ : θ ≤ 1 / 2)
    (hg : Good w h θ) (e : Cell n) :
    |Wc w c (e :: h) - Wc w c h| ≤ 41 * C₀ / ((n : ℝ) - h.length) := by
  have hk' : h.length < n := by omega
  have hn : 0 < n := by omega
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hn0 : (n : ℝ) ≠ 0 := hn'.ne'
  have hkR : (h.length : ℝ) + 2 ≤ n := by exact_mod_cast hk
  have hN0 : (0 : ℝ) < (n : ℝ) - h.length := by linarith
  have hN0' : (n : ℝ) - h.length ≠ 0 := hN0.ne'
  have hC0 : 0 ≤ C₀ := le_trans (abs_nonneg _) (hc e)
  have hZ := Z_bounds hw hm hk' hg
  have hZ2 : Z w h ≤ 3 / 2 * n := by nlinarith [hZ.2]
  have hq := q_pos hk'
  have hqeq : q n h.length = ((n : ℝ) - h.length) / n := q_eq hn _
  have hx0 : (0 : ℝ) ≤ 1 / ((n : ℝ) - h.length) := by positivity
  have hx : 1 / ((n : ℝ) - h.length) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ hN0 (by norm_num)]
    linarith
  have hterm : ∀ f : Cell n,
      |w f.1 f.2 * c f * Y w h f * (dw_dis e f * dw_kap w h.length (lbl f) - 1)| ≤
        C₀ * (24 * (1 / ((n : ℝ) - h.length)) * (w f.1 f.2 * Y w h f)
          + w f.1 f.2 * Y w h f * ind (f.1 = e.1) + w f.1 f.2 * Y w h f * ind (f.2 = e.2)
          + w f.1 f.2 * Y w h f * ind (lbl f = lbl e)) := by
    intro f
    have hwY : 0 ≤ w f.1 f.2 * Y w h f := mul_nonneg (hw.w_pos _ _).le (Y_nonneg hw hk' f)
    obtain ⟨hy0, hy1, hκ⟩ := dw_kap_spec hw hk (lbl f)
    obtain ⟨hκ1, -, hκ24⟩ := dw_real_kap hx0 hx hy0 hy1 hκ
    have hsurv : |dw_dis e f * dw_kap w h.length (lbl f) - 1| ≤
        24 * (1 / ((n : ℝ) - h.length)) + ind (f.1 = e.1) + ind (f.2 = e.2)
          + ind (lbl f = lbl e) := by
      rw [dw_dis_eq_prod, dw_ind_comm f.1 e.1, dw_ind_comm f.2 e.2, dw_ind_comm (lbl f) (lbl e)]
      exact dw_real_surv (dw_ind_cases _) (dw_ind_cases _) (dw_ind_cases _) hκ1 hκ24
    calc |w f.1 f.2 * c f * Y w h f * (dw_dis e f * dw_kap w h.length (lbl f) - 1)|
        = w f.1 f.2 * Y w h f * |c f| * |dw_dis e f * dw_kap w h.length (lbl f) - 1| := by
          rw [show w f.1 f.2 * c f * Y w h f * (dw_dis e f * dw_kap w h.length (lbl f) - 1) =
            w f.1 f.2 * Y w h f * c f * (dw_dis e f * dw_kap w h.length (lbl f) - 1) by ring,
            abs_mul, abs_mul, abs_of_nonneg hwY]
      _ ≤ w f.1 f.2 * Y w h f * C₀ * (24 * (1 / ((n : ℝ) - h.length)) + ind (f.1 = e.1)
            + ind (f.2 = e.2) + ind (lbl f = lbl e)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left (hc f) hwY) hsurv (abs_nonneg _)
            (mul_nonneg hwY hC0)
      _ = _ := by ring
  have hRm : ind (rowFree h e.1) * Drow w h e.1 / q n h.length ≤ 3 / 2 / q n h.length :=
    dw_real_mass (dw_ind_cases _) (hg.1 e.1) hθ le_rfl hq le_rfl
  have hKm : ind (colFree h e.2) * Dcol w h e.2 / q n h.length ≤ 3 / 2 / q n h.length :=
    dw_real_mass (dw_ind_cases _) (hg.2.1 e.2) hθ le_rfl hq le_rfl
  have hLm : ind (lblFree h (lbl e)) * Dlbl w h (lbl e) / ql w (lbl e) h.length ≤
      3 / 2 / q n h.length :=
    dw_real_mass (dw_ind_cases _) (hg.2.2 (lbl e)) hθ (hw.lblWeight_le_one _) hq
      (q_le_ql hw _ _)
  have hsumeq : ∑ f : Cell n, C₀ * (24 * (1 / ((n : ℝ) - h.length)) * (w f.1 f.2 * Y w h f)
          + w f.1 f.2 * Y w h f * ind (f.1 = e.1) + w f.1 f.2 * Y w h f * ind (f.2 = e.2)
          + w f.1 f.2 * Y w h f * ind (lbl f = lbl e)) =
      C₀ * (24 * (1 / ((n : ℝ) - h.length)) * Z w h
        + ind (rowFree h e.1) * Drow w h e.1 / q n h.length
        + ind (colFree h e.2) * Dcol w h e.2 / q n h.length
        + ind (lblFree h (lbl e)) * Dlbl w h (lbl e) / ql w (lbl e) h.length) := by
    unfold Z
    rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
      ← Finset.mul_sum, dw_row_mass, dw_col_mass, dw_lbl_mass]
  have h1 : |∑ f : Cell n, w f.1 f.2 * c f * Y w h f *
      (dw_dis e f * dw_kap w h.length (lbl f) - 1)| ≤
      C₀ * (24 * (1 / ((n : ℝ) - h.length)) * Z w h
        + ind (rowFree h e.1) * Drow w h e.1 / q n h.length
        + ind (colFree h e.2) * Dcol w h e.2 / q n h.length
        + ind (lblFree h (lbl e)) * Dlbl w h (lbl e) / ql w (lbl e) h.length) := by
    rw [← hsumeq]
    exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun f _ => hterm f)
  have h2 : C₀ * (24 * (1 / ((n : ℝ) - h.length)) * Z w h
        + ind (rowFree h e.1) * Drow w h e.1 / q n h.length
        + ind (colFree h e.2) * Dcol w h e.2 / q n h.length
        + ind (lblFree h (lbl e)) * Dlbl w h (lbl e) / ql w (lbl e) h.length) ≤
      C₀ * (24 * (1 / ((n : ℝ) - h.length)) * (3 / 2 * n) + 3 * (3 / 2 / q n h.length)) := by
    refine mul_le_mul_of_nonneg_left ?_ hC0
    have h3 := mul_le_mul_of_nonneg_left hZ2
      (by positivity : (0 : ℝ) ≤ 24 * (1 / ((n : ℝ) - h.length)))
    linarith
  rw [dw_Wc_diff hw c hk e, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / (n : ℝ))]
  refine (mul_le_mul_of_nonneg_left (h1.trans h2) (by positivity)).trans ?_
  have h4 : 1 / (n : ℝ) * (C₀ * (24 * (1 / ((n : ℝ) - h.length)) * (3 / 2 * n)
      + 3 * (3 / 2 / q n h.length))) = 81 / 2 * C₀ / ((n : ℝ) - h.length) := by
    rw [hqeq]
    field_simp
    ring
  rw [h4]
  exact div_le_div_of_nonneg_right (by linarith) hN0.le

/-! ### The drift bound -/

theorem dw_drift (hw : WeightHyp n w b B γ) (c : Cell n → ℝ) (C₀ : ℝ) (hc : ∀ e, |c e| ≤ C₀)
    {h : List (Cell n)} (hm : IsMatching h) (hk : h.length + 2 ≤ n) {θ : ℝ} (hθ : θ ≤ 1 / 2)
    (hg : Good w h θ) :
    |∑ e : Cell n, greedyP w h e * (Wc w c (e :: h) - Wc w c h)| ≤
      12 * C₀ * (3 * (4 * θ / ((n : ℝ) - h.length))
        + 2 * (2 * B * n / ((n : ℝ) - h.length) ^ 3) + 3 * (1 / ((n : ℝ) - h.length)) ^ 2) := by
  have hk' : h.length < n := by omega
  have hn : 0 < n := by omega
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hn0 : (n : ℝ) ≠ 0 := hn'.ne'
  have hkR : (h.length : ℝ) + 2 ≤ n := by exact_mod_cast hk
  have hN0 : (0 : ℝ) < (n : ℝ) - h.length := by linarith
  have hN0' : (n : ℝ) - h.length ≠ 0 := hN0.ne'
  have hθ0 : 0 ≤ θ := le_trans (abs_nonneg _) (hg.1 ⟨0, hn⟩)
  have hC0 : 0 ≤ C₀ := le_trans (abs_nonneg _) (hc (⟨0, hn⟩, ⟨0, hn⟩))
  have hB : 0 ≤ B := le_trans (mul_nonneg hn'.le (hw.w_pos ⟨0, hn⟩ ⟨0, hn⟩).le)
    (hw.mul_mem hn ⟨0, hn⟩ ⟨0, hn⟩).2
  have hZ := Z_bounds hw hm hk' hg
  have hZ2 : ∑ f : Cell n, w f.1 f.2 * Y w h f ≤ 3 / 2 * n := by
    have h1 : Z w h ≤ 3 / 2 * n := by nlinarith [hZ.2]
    exact h1
  have hq := q_pos hk'
  have hqn : (n : ℝ) * q n h.length = (n : ℝ) - h.length := by
    rw [q_eq hn]
    field_simp
  have hx0 : (0 : ℝ) ≤ 1 / ((n : ℝ) - h.length) := by positivity
  have hx : 1 / ((n : ℝ) - h.length) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ hN0 (by norm_num)]
    linarith
  -- exchange the two sums
  have hsum : ∑ e : Cell n, greedyP w h e * (Wc w c (e :: h) - Wc w c h) =
      1 / (n : ℝ) * ∑ f : Cell n, w f.1 f.2 * c f * Y w h f *
        (dw_kap w h.length (lbl f) * (∑ e : Cell n, greedyP w h e * dw_dis e f) - 1) := by
    calc ∑ e : Cell n, greedyP w h e * (Wc w c (e :: h) - Wc w c h)
        = ∑ e : Cell n, 1 / (n : ℝ) * ∑ f : Cell n, greedyP w h e *
            (w f.1 f.2 * c f * Y w h f * (dw_dis e f * dw_kap w h.length (lbl f) - 1)) := by
          refine Finset.sum_congr rfl fun e _ => ?_
          rw [dw_Wc_diff hw c hk e, mul_left_comm]
          congr 1
          rw [Finset.mul_sum]
      _ = 1 / (n : ℝ) * ∑ f : Cell n, ∑ e : Cell n, greedyP w h e *
            (w f.1 f.2 * c f * Y w h f * (dw_dis e f * dw_kap w h.length (lbl f) - 1)) := by
          rw [← Finset.mul_sum, Finset.sum_comm]
      _ = _ := by
          congr 1
          refine Finset.sum_congr rfl fun f _ => ?_
          have h1 : ∀ e : Cell n, greedyP w h e *
              (w f.1 f.2 * c f * Y w h f * (dw_dis e f * dw_kap w h.length (lbl f) - 1)) =
              w f.1 f.2 * c f * Y w h f * dw_kap w h.length (lbl f) *
                (greedyP w h e * dw_dis e f) - w f.1 f.2 * c f * Y w h f * greedyP w h e :=
            fun e => by ring
          simp_rw [h1]
          rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, greedyP_sum_one hn]
          ring
  -- the probability that `f` survives
  have hP : ∀ f : Cell n, ∑ e : Cell n, greedyP w h e * dw_dis e f =
      1 - ∑ j : Fin n, greedyP w h (f.1, j) - ∑ i : Fin n, greedyP w h (i, f.2)
        - ∑ e : Cell n, (if lbl e = lbl f then greedyP w h e else 0) + 2 * greedyP w h f := by
    intro f
    have h1 : ∀ e : Cell n, greedyP w h e * dw_dis e f =
        greedyP w h e - greedyP w h e * ind (e.1 = f.1) - greedyP w h e * ind (e.2 = f.2)
          - greedyP w h e * ind (lbl e = lbl f) + 2 * (greedyP w h e * ind (e = f)) := by
      intro e
      rw [dw_dis_eq]
      ring
    simp_rw [h1]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
      Finset.sum_sub_distrib, ← Finset.mul_sum, greedyP_sum_one hn,
      dw_sum_ind_row (greedyP w h) f.1, dw_sum_ind_col (greedyP w h) f.2,
      dw_sum_ind_lbl (greedyP w h) (lbl f), dw_sum_ind_eq (greedyP w h) f]
  -- each term
  have hterm : ∀ f : Cell n,
      |w f.1 f.2 * c f * Y w h f *
        (dw_kap w h.length (lbl f) * (∑ e : Cell n, greedyP w h e * dw_dis e f) - 1)| ≤
      w f.1 f.2 * Y w h f * (C₀ * (8 * (3 * (4 * θ / ((n : ℝ) - h.length))
        + 2 * (2 * B * n / ((n : ℝ) - h.length) ^ 3) + 3 * (1 / ((n : ℝ) - h.length)) ^ 2))) := by
    intro f
    have hwY : 0 ≤ w f.1 f.2 * Y w h f := mul_nonneg (hw.w_pos _ _).le (Y_nonneg hw hk' f)
    by_cases hf : rowFree h f.1 ∧ colFree h f.2 ∧ lblFree h (lbl f)
    · obtain ⟨hy0, hy1, hκ⟩ := dw_kap_spec hw hk (lbl f)
      have hR := taken_row hw hm hk hθ hg f.1 hf.1
      have hK := taken_col hw hm hk hθ hg f.2 hf.2.1
      have hL := taken_lbl hw hm hk hθ hg (lbl f) hf.2.2
      have hqs : q n h.length ≤ ql w (lbl f) h.length := q_le_ql hw _ _
      have hL' : |∑ e : Cell n, (if lbl e = lbl f then greedyP w h e else 0)
          - lblWeight w (lbl f) / ((n : ℝ) * ql w (lbl f) h.length)| ≤
          4 * θ / ((n : ℝ) - h.length) := by
        refine hL.trans (div_le_div_of_nonneg_left (by linarith) hN0 ?_)
        rw [← hqn]
        exact mul_le_mul_of_nonneg_left hqs hn'.le
      have hG := greedyP_le hw hm hk hθ hg f
      have hG0 := greedyP_nonneg w h f
      have hmain := dw_real_drift hx0 hx hy0 hy1 hκ hR hK hL' hG0 hG
      rw [hP f]
      calc |w f.1 f.2 * c f * Y w h f * (dw_kap w h.length (lbl f) *
            (1 - ∑ j : Fin n, greedyP w h (f.1, j) - ∑ i : Fin n, greedyP w h (i, f.2)
              - ∑ e : Cell n, (if lbl e = lbl f then greedyP w h e else 0)
              + 2 * greedyP w h f) - 1)|
          = w f.1 f.2 * Y w h f * |c f| * |dw_kap w h.length (lbl f) *
            (1 - ∑ j : Fin n, greedyP w h (f.1, j) - ∑ i : Fin n, greedyP w h (i, f.2)
              - ∑ e : Cell n, (if lbl e = lbl f then greedyP w h e else 0)
              + 2 * greedyP w h f) - 1| := by
            rw [mul_right_comm (w f.1 f.2) (c f) (Y w h f), abs_mul, abs_mul,
              abs_of_nonneg hwY]
        _ ≤ w f.1 f.2 * Y w h f * C₀ * (8 * (3 * (4 * θ / ((n : ℝ) - h.length))
              + 2 * (2 * B * n / ((n : ℝ) - h.length) ^ 3)
              + 3 * (1 / ((n : ℝ) - h.length)) ^ 2)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left (hc f) hwY) hmain (abs_nonneg _)
              (mul_nonneg hwY hC0)
        _ = _ := by ring
    · rw [Y_of_not_free w hf]
      simp
  have hK0 : 0 ≤ C₀ * (8 * (3 * (4 * θ / ((n : ℝ) - h.length))
      + 2 * (2 * B * n / ((n : ℝ) - h.length) ^ 3) + 3 * (1 / ((n : ℝ) - h.length)) ^ 2)) := by
    positivity
  have h1 : |∑ f : Cell n, w f.1 f.2 * c f * Y w h f *
      (dw_kap w h.length (lbl f) * (∑ e : Cell n, greedyP w h e * dw_dis e f) - 1)| ≤
      (∑ f : Cell n, w f.1 f.2 * Y w h f) * (C₀ * (8 * (3 * (4 * θ / ((n : ℝ) - h.length))
        + 2 * (2 * B * n / ((n : ℝ) - h.length) ^ 3)
        + 3 * (1 / ((n : ℝ) - h.length)) ^ 2))) := by
    rw [Finset.sum_mul]
    exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun f _ => hterm f)
  have h2 := mul_le_mul_of_nonneg_right hZ2 hK0
  rw [hsum, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / (n : ℝ))]
  refine (mul_le_mul_of_nonneg_left (h1.trans h2) (by positivity)).trans (le_of_eq ?_)
  field_simp
  ring

/-! ### The theorem -/

theorem drift_Wc (b B γ : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℕ) [LabelRule n] (w : Fin n → Fin n → ℝ), WeightHyp n w b B γ →
      ∀ (c : Cell n → ℝ) (C₀ : ℝ), (∀ e, |c e| ≤ C₀) →
      ∀ h : List (Cell n), IsMatching h → h.length + 2 ≤ n →
      ∀ θ : ℝ, θ ≤ 1 / 2 → Good w h θ →
        |∑ e : Cell n, greedyP w h e * (Wc w c (e :: h) - Wc w c h)| ≤
            C * C₀ * (θ / ((n : ℝ) - h.length) + n / ((n : ℝ) - h.length) ^ 3) ∧
          ∀ e : Cell n, 0 < greedyP w h e →
            |Wc w c (e :: h) - Wc w c h| ≤ C * C₀ * n / ((n : ℝ) - h.length) ^ 2 := by
  refine ⟨200 + 50 * |B|, by positivity, ?_⟩
  intro n _ w hw c C₀ hc h hm hk θ hθ hg
  have hn : 0 < n := by omega
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hkR : (h.length : ℝ) + 2 ≤ n := by exact_mod_cast hk
  have hN0 : (0 : ℝ) < (n : ℝ) - h.length := by linarith
  have hNn : (n : ℝ) - h.length ≤ n := by
    have h0 : (0 : ℝ) ≤ h.length := Nat.cast_nonneg _
    linarith
  have hθ0 : 0 ≤ θ := le_trans (abs_nonneg _) (hg.1 ⟨0, hn⟩)
  have hC0 : 0 ≤ C₀ := le_trans (abs_nonneg _) (hc (⟨0, hn⟩, ⟨0, hn⟩))
  have hAB : 0 ≤ |B| := abs_nonneg B
  have hBle : B ≤ |B| := le_abs_self B
  have hD := dw_drift hw c C₀ hc hm hk hθ hg
  have hI := fun e : Cell n => dw_incr hw c C₀ hc hm hk hθ hg e
  generalize (n : ℝ) - h.length = N at hD hI hN0 hNn ⊢
  constructor
  · refine hD.trans ?_
    have ha : 0 ≤ θ / N := div_nonneg hθ0 hN0.le
    have hd : 0 ≤ (n : ℝ) / N ^ 3 := div_nonneg hn'.le (pow_pos hN0 3).le
    have h1 : 4 * θ / N = 4 * (θ / N) := by ring
    have h2 : 2 * B * n / N ^ 3 = 2 * B * (n / N ^ 3) := by ring
    have h3 : (1 / N) ^ 2 ≤ n / N ^ 3 := by
      rw [div_pow, one_pow, div_le_div_iff₀ (pow_pos hN0 2) (pow_pos hN0 3)]
      nlinarith [mul_nonneg (sq_nonneg N) (sub_nonneg.mpr hNn)]
    rw [h1, h2]
    generalize θ / N = a at ha ⊢
    generalize (n : ℝ) / N ^ 3 = d at hd h3 ⊢
    generalize (1 / N) ^ 2 = t at h3 ⊢
    nlinarith [mul_nonneg hC0 ha, mul_nonneg hC0 hd,
      mul_nonneg (mul_nonneg hC0 hd) (sub_nonneg.mpr hBle), mul_nonneg hC0 (sub_nonneg.mpr h3),
      mul_nonneg (mul_nonneg hC0 ha) hAB, mul_nonneg (mul_nonneg hC0 hd) hAB]
  · intro e _
    refine (hI e).trans ?_
    rw [div_le_div_iff₀ hN0 (pow_pos hN0 2)]
    nlinarith [mul_nonneg (mul_nonneg hC0 hN0.le) (sub_nonneg.mpr hNn),
      mul_nonneg (mul_nonneg hC0 hn'.le) hN0.le,
      mul_nonneg (mul_nonneg (mul_nonneg hC0 hn'.le) hN0.le) hAB]

end Greedy

end A322859
