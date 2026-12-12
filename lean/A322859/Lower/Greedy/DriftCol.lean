import A322859.Lower.Greedy.Basic

/-!
One-step estimates (12) of the notes for the degree `Dcol` of a column (Section 4.2).

In a state `h` that is a matching with `k = h.length ≤ n - 2` cells and in which all tracked
degrees are within `θ ≤ 1/2` of their initial values:

* the conditional expected change of `Dcol` at the next step is at most
  `C (θ/(n-k) + n/(n-k)³)` in absolute value (this is `C (E_k/(nq) + 1/(n²q³))`);
* every possible change is at most `C n/(n-k)²` in absolute value (this is `C/(nq²)`).

The constant `C` depends only on `b, B, γ`.
-/

namespace A322859

namespace Greedy

open Finset

section Helpers

variable {n : ℕ} [LabelRule n] {w : Fin n → Fin n → ℝ} {b B γ : ℝ}

/-! ### Indicators after one more step -/

theorem dcol_ind_and (p q : Prop) : ind (p ∧ q) = ind p * ind q := by
  by_cases hp : p
  · by_cases hq : q
    · rw [ind_of hp, ind_of hq, ind_of ⟨hp, hq⟩, mul_one]
    · rw [ind_of_not hq, ind_of_not (fun h => hq h.2), mul_zero]
  · rw [ind_of_not hp, ind_of_not (fun h => hp h.1), zero_mul]

omit [LabelRule n] in
theorem dcol_ind_rowFree_cons (e : Cell n) (h : List (Cell n)) (i : Fin n) :
    ind (rowFree (e :: h) i) = ind (e.1 ≠ i) * ind (rowFree h i) := by
  rw [← dcol_ind_and]
  exact congrArg ind (propext (rowFree_cons e h i))

theorem dcol_ind_lblFree_cons (e : Cell n) (h : List (Cell n)) (s : ℤ) :
    ind (lblFree (e :: h) s) = ind (lbl e ≠ s) * ind (lblFree h s) := by
  rw [← dcol_ind_and]
  exact congrArg ind (propext (lblFree_cons e h s))

/-! ### `q` and `q_s` after one more step -/

omit [LabelRule n] in
theorem dcol_q_succ {k : ℕ} (hk : k < n) :
    q n (k + 1) = q n k * (1 - 1 / ((n : ℝ) - k)) := by
  have hn : (n : ℝ) ≠ 0 := by
    have h0 : 0 < n := by omega
    exact_mod_cast h0.ne'
  have hkn : (k : ℝ) < n := by exact_mod_cast hk
  have hd : (n : ℝ) - k ≠ 0 := (sub_pos.mpr hkn).ne'
  unfold q
  push_cast
  field_simp
  ring

theorem dcol_ql_succ (hn : 0 < n) (w : Fin n → Fin n → ℝ) (s : ℤ) (k : ℕ)
    (hq : ql w s k ≠ 0) :
    ql w s (k + 1) = ql w s k * (1 - lblWeight w s / ((n : ℝ) * ql w s k)) := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have h1 : ql w s (k + 1) = ql w s k - lblWeight w s / n := by
    unfold ql
    push_cast
    ring
  rw [h1]
  field_simp

/-- `n q_s(k) ≥ n q(k) = n - k`. -/
theorem dcol_N_le (hw : WeightHyp n w b B γ) {k : ℕ} (hk : k < n) (s : ℤ) :
    (n : ℝ) - k ≤ (n : ℝ) * ql w s k := by
  have hn : 0 < n := by omega
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hqn : (n : ℝ) * q n k = (n : ℝ) - k := by
    rw [q_eq hn]
    field_simp
  rw [← hqn]
  exact mul_le_mul_of_nonneg_left (q_le_ql hw s k) hn'.le

omit [LabelRule n] in
theorem dcol_two_le {k : ℕ} (hk : k + 2 ≤ n) : (2 : ℝ) ≤ (n : ℝ) - k := by
  have h1 : ((k + 2 : ℕ) : ℝ) ≤ n := by exact_mod_cast hk
  push_cast at h1
  linarith

/-! ### The terms of `Dcol` -/

/-- The term of the row `i` in `Dcol w h j`. -/
noncomputable def dcol_T (w : Fin n → Fin n → ℝ) (h : List (Cell n)) (j i : Fin n) : ℝ :=
  w i j * (ind (rowFree h i) * ind (lblFree h (lbl (i, j))) /
    (q n h.length * ql w (lbl (i, j)) h.length))

theorem dcol_sum_T (w : Fin n → Fin n → ℝ) (h : List (Cell n)) (j : Fin n) :
    ∑ i : Fin n, dcol_T w h j i = Dcol w h j :=
  rfl

/-- The factor `1 / ((1 - β) (1 - β_s))` by which a surviving term of `Dcol` grows in one
step, where `β = 1/(n-k)` and `β_s = λ_s / (n q_s)`. -/
noncomputable def dcol_kap (w : Fin n → Fin n → ℝ) (k : ℕ) (s : ℤ) : ℝ :=
  1 / ((1 - 1 / ((n : ℝ) - k)) * (1 - lblWeight w s / ((n : ℝ) * ql w s k)))

theorem dcol_T_cons (hw : WeightHyp n w b B γ) {h : List (Cell n)} (hk : h.length + 2 ≤ n)
    (e : Cell n) (j i : Fin n) :
    dcol_T w (e :: h) j i =
      dcol_T w h j i * dcol_kap w h.length (lbl (i, j)) *
        (ind (e.1 ≠ i) * ind (lbl e ≠ lbl (i, j))) := by
  have hk' : h.length < n := by omega
  have hn : 0 < n := by omega
  have hql := (basic_ql_pos hw (lbl (i, j)) hk'.le).ne'
  unfold dcol_T dcol_kap
  rw [dcol_ind_rowFree_cons, dcol_ind_lblFree_cons, List.length_cons, dcol_q_succ hk',
    dcol_ql_succ hn w _ _ hql]
  simp only [div_eq_mul_inv, mul_inv, one_mul]
  ring

theorem dcol_Dcol_cons (hw : WeightHyp n w b B γ) {h : List (Cell n)} (hk : h.length + 2 ≤ n)
    (e : Cell n) (j : Fin n) :
    Dcol w (e :: h) j = ∑ i : Fin n, dcol_T w h j i * dcol_kap w h.length (lbl (i, j)) *
      (ind (e.1 ≠ i) * ind (lbl e ≠ lbl (i, j))) := by
  rw [← dcol_sum_T]
  exact Finset.sum_congr rfl fun i _ => dcol_T_cons hw hk e j i

theorem dcol_T_nonneg (hw : WeightHyp n w b B γ) {h : List (Cell n)} (hk : h.length < n)
    (j i : Fin n) : 0 ≤ dcol_T w h j i := by
  unfold dcol_T
  have hq := q_pos hk
  have hql := basic_ql_pos hw (lbl (i, j)) hk.le
  exact mul_nonneg (hw.w_pos i j).le
    (div_nonneg (mul_nonneg (basic_ind_nonneg _) (basic_ind_nonneg _)) (mul_pos hq hql).le)

theorem dcol_T_le (hw : WeightHyp n w b B γ) {h : List (Cell n)} (hk : h.length < n)
    (j i : Fin n) : dcol_T w h j i ≤ B * n / ((n : ℝ) - h.length) ^ 2 := by
  have hn : 0 < n := by omega
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hkn : (h.length : ℝ) < n := by exact_mod_cast hk
  have hd : (n : ℝ) - h.length ≠ 0 := (sub_pos.mpr hkn).ne'
  have hq := q_pos hk
  have hql := basic_ql_pos hw (lbl (i, j)) hk.le
  have hqql := q_le_ql hw (lbl (i, j)) h.length
  have hw0 := (hw.w_pos i j).le
  have hB : 0 ≤ B := le_trans (mul_nonneg hn'.le hw0) (hw.mul_mem hn i j).2
  have h0 : 0 ≤ ind (rowFree h i) * ind (lblFree h (lbl (i, j))) /
      (q n h.length * ql w (lbl (i, j)) h.length) :=
    div_nonneg (mul_nonneg (basic_ind_nonneg _) (basic_ind_nonneg _)) (mul_pos hq hql).le
  have h1 : ind (rowFree h i) * ind (lblFree h (lbl (i, j))) /
      (q n h.length * ql w (lbl (i, j)) h.length) ≤ 1 / (q n h.length * q n h.length) := by
    refine div_le_div₀ zero_le_one ?_ (mul_pos hq hq) (mul_le_mul_of_nonneg_left hqql hq.le)
    calc ind (rowFree h i) * ind (lblFree h (lbl (i, j))) ≤ 1 * 1 :=
          mul_le_mul (basic_ind_le_one _) (basic_ind_le_one _) (basic_ind_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  unfold dcol_T
  calc w i j * (ind (rowFree h i) * ind (lblFree h (lbl (i, j))) /
        (q n h.length * ql w (lbl (i, j)) h.length))
      ≤ B / n * (1 / (q n h.length * q n h.length)) :=
        mul_le_mul (hw.upper i j) h1 h0 (div_nonneg hB hn'.le)
    _ = B * n / ((n : ℝ) - h.length) ^ 2 := by
        rw [q_eq hn]
        field_simp

theorem dcol_T_free {h : List (Cell n)} {j i : Fin n} (hT : dcol_T w h j i ≠ 0) :
    rowFree h i ∧ lblFree h (lbl (i, j)) := by
  by_contra hne
  apply hT
  unfold dcol_T
  by_cases h1 : rowFree h i
  · have h2 : ¬lblFree h (lbl (i, j)) := fun h2 => hne ⟨h1, h2⟩
    rw [ind_of_not h2, mul_zero, zero_div, mul_zero]
  · rw [ind_of_not h1, zero_mul, zero_div, mul_zero]

/-! ### The growth factor -/

theorem dcol_xy (hw : WeightHyp n w b B γ) {k : ℕ} (hk : k + 2 ≤ n) (s : ℤ) :
    0 ≤ 1 / ((n : ℝ) - k) ∧ 1 / ((n : ℝ) - k) ≤ 1 / 2 ∧
      0 ≤ lblWeight w s / ((n : ℝ) * ql w s k) ∧
      lblWeight w s / ((n : ℝ) * ql w s k) ≤ 1 / ((n : ℝ) - k) := by
  have hk' : k < n := by omega
  have hn : 0 < n := by omega
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hN : (2 : ℝ) ≤ (n : ℝ) - k := dcol_two_le hk
  have hN0 : (0 : ℝ) < (n : ℝ) - k := by linarith
  have hql := basic_ql_pos hw s hk'.le
  refine ⟨one_div_nonneg.mpr hN0.le, ?_, ?_, ?_⟩
  · exact one_div_le_one_div_of_le (by norm_num) hN
  · exact div_nonneg (hw.lblWeight_nonneg s) (mul_pos hn' hql).le
  · exact div_le_div₀ zero_le_one (hw.lblWeight_le_one s) hN0 (dcol_N_le hw hk' s)

theorem dcol_kap_arith {x y : ℝ} (hx0 : 0 ≤ x) (hx : x ≤ 1 / 2) (hy0 : 0 ≤ y) (hy : y ≤ x) :
    1 / 4 ≤ (1 - x) * (1 - y) ∧ (1 - x) * (1 - y) ≤ 1 ∧
      1 / ((1 - x) * (1 - y)) - 1 ≤ 8 * x := by
  have hy2 : y ≤ 1 / 2 := hy.trans hx
  have h1 : 1 / 4 ≤ (1 - x) * (1 - y) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr hy2)]
  have h2 : (1 - x) * (1 - y) ≤ 1 := by
    nlinarith [mul_nonneg hx0 (sub_nonneg.mpr hy2)]
  refine ⟨h1, h2, ?_⟩
  have hpos : 0 < (1 - x) * (1 - y) := by linarith
  rw [sub_le_iff_le_add, div_le_iff₀ hpos]
  nlinarith [mul_nonneg hx0 (sub_nonneg.mpr h1), mul_nonneg hx0 hy0]

theorem dcol_kap_bounds (hw : WeightHyp n w b B γ) {k : ℕ} (hk : k + 2 ≤ n) (s : ℤ) :
    1 ≤ dcol_kap w k s ∧ dcol_kap w k s ≤ 4 ∧ dcol_kap w k s - 1 ≤ 8 / ((n : ℝ) - k) := by
  obtain ⟨hx0, hx, hy0, hy⟩ := dcol_xy hw hk s
  obtain ⟨h1, h2, h3⟩ := dcol_kap_arith hx0 hx hy0 hy
  have hpos : 0 < (1 - 1 / ((n : ℝ) - k)) * (1 - lblWeight w s / ((n : ℝ) * ql w s k)) := by
    linarith
  unfold dcol_kap
  refine ⟨one_le_one_div hpos h2, ?_, ?_⟩
  · rw [div_le_iff₀ hpos]
    linarith
  · calc 1 / ((1 - 1 / ((n : ℝ) - k)) * (1 - lblWeight w s / ((n : ℝ) * ql w s k))) - 1
        ≤ 8 * (1 / ((n : ℝ) - k)) := h3
      _ = 8 / ((n : ℝ) - k) := by ring

/-! ### The probability that neither the row `i` nor the label of `(i, j)` is taken -/

theorem dcol_escape (p : Cell n → ℝ) (hp : ∑ e : Cell n, p e = 1) (i j : Fin n) :
    ∑ e : Cell n, p e * (ind (e.1 ≠ i) * ind (lbl e ≠ lbl (i, j))) =
      1 - ∑ j' : Fin n, p (i, j') - ∑ e : Cell n, (if lbl e = lbl (i, j) then p e else 0)
        + p (i, j) := by
  classical
  have key : ∀ e : Cell n, p e * (ind (e.1 ≠ i) * ind (lbl e ≠ lbl (i, j))) =
      p e - (if e.1 = i then p e else 0) - (if lbl e = lbl (i, j) then p e else 0)
        + (if e = (i, j) then p e else 0) := by
    intro e
    by_cases h1 : e.1 = i
    · by_cases h2 : lbl e = lbl (i, j)
      · have he : e = (i, j) := by
          have h3 : e.2 = j := by
            apply lbl_injective_right i
            show lbl (i, e.2) = lbl (i, j)
            rw [← h2, ← h1]
          exact Prod.ext h1 h3
        rw [ind_of_not (not_not.mpr h1)]
        simp [he]
      · have he : e ≠ (i, j) := fun he => h2 (by rw [he])
        rw [ind_of_not (not_not.mpr h1)]
        simp [h1, h2, he]
    · have he : e ≠ (i, j) := fun he => h1 (by rw [he])
      by_cases h2 : lbl e = lbl (i, j)
      · rw [ind_of_not (not_not.mpr h2)]
        simp [h1, h2, he]
      · rw [ind_of h1, ind_of h2]
        simp [h1, h2, he]
  simp_rw [key]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib, hp]
  have hrow : ∑ e : Cell n, (if e.1 = i then p e else 0) = ∑ j' : Fin n, p (i, j') := by
    rw [Fintype.sum_prod_type, Finset.sum_eq_single i]
    · simp
    · intro a _ ha
      simp [ha]
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  have hcell : ∑ e : Cell n, (if e = (i, j) then p e else 0) = p (i, j) := by
    simp
  rw [hrow, hcell]

/-- Exchanging the order of summation in the expected increment. -/
theorem dcol_swap {ι α : Type*} [Fintype ι] [Fintype α] (p : α → ℝ) (hp : ∑ e : α, p e = 1)
    (T κ : ι → ℝ) (I : α → ι → ℝ) :
    ∑ e : α, p e * (∑ i : ι, T i * κ i * I e i - ∑ i : ι, T i) =
      ∑ i : ι, T i * (κ i * (∑ e : α, p e * I e i) - 1) := by
  have h1 : ∀ e : α, p e * (∑ i : ι, T i * κ i * I e i - ∑ i : ι, T i) =
      ∑ i : ι, (T i * κ i * (p e * I e i) - T i * p e) := by
    intro e
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  simp_rw [h1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hp]
  ring

/-! ### The two estimates -/

theorem dcol_drift_arith {N θ x y a a' p c : ℝ} (hN : 2 ≤ N) (hx : x = 1 / N)
    (hy0 : 0 ≤ y) (hy : y ≤ x) (ha : |a - x| ≤ 4 * θ / N) (ha' : |a' - y| ≤ 4 * θ / N)
    (hp0 : 0 ≤ p) (hpc : p ≤ c) :
    |1 / ((1 - x) * (1 - y)) * (1 - a - a' + p) - 1| ≤
      4 * (8 * θ / N + c + 1 / N ^ 2) := by
  have hN0 : 0 < N := by linarith
  have hx0 : 0 ≤ x := by
    rw [hx]
    positivity
  have hx2 : x ≤ 1 / 2 := by
    rw [hx]
    exact one_div_le_one_div_of_le (by norm_num) hN
  obtain ⟨hD1, hD2, -⟩ := dcol_kap_arith hx0 hx2 hy0 hy
  have hDpos : 0 < (1 - x) * (1 - y) := by linarith
  have h1x : 1 - x ≠ 0 := by
    have : 0 < 1 - x := by linarith
    exact this.ne'
  have h1y : 1 - y ≠ 0 := by
    have : 0 < 1 - y := by linarith
    exact this.ne'
  have hxx : x * y ≤ 1 / N ^ 2 := by
    have h1 : x * y ≤ x * x := mul_le_mul_of_nonneg_left hy hx0
    have h2 : x * x = 1 / N ^ 2 := by
      rw [hx]
      field_simp
    linarith
  have hxy0 : 0 ≤ x * y := mul_nonneg hx0 hy0
  have ha1 := abs_le.mp ha
  have ha2 := abs_le.mp ha'
  have h8 : 8 * θ / N = 4 * θ / N + 4 * θ / N := by ring
  have heq : 1 / ((1 - x) * (1 - y)) * (1 - a - a' + p) - 1 =
      ((x - a) + (y - a') + p - x * y) / ((1 - x) * (1 - y)) := by
    field_simp
    ring
  have hnum : |(x - a) + (y - a') + p - x * y| ≤ 8 * θ / N + c + 1 / N ^ 2 := by
    rw [abs_le]
    constructor <;> linarith [ha1.1, ha1.2, ha2.1, ha2.2]
  rw [heq, abs_div, abs_of_pos hDpos, div_le_iff₀ hDpos]
  obtain ⟨E, hE⟩ : ∃ E : ℝ, E = 8 * θ / N + c + 1 / N ^ 2 := ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ D : ℝ, D = (1 - x) * (1 - y) := ⟨_, rfl⟩
  rw [← hE] at hnum ⊢
  rw [← hD] at hD1 ⊢
  have hE0 : 0 ≤ E := le_trans (abs_nonneg _) hnum
  nlinarith [mul_nonneg hE0 (sub_nonneg.mpr hD1)]

/-- The escape probability of a free row and a free label, multiplied by the growth factor,
is close to `1`. -/
theorem dcol_term_bound (hw : WeightHyp n w b B γ) {h : List (Cell n)} (hm : IsMatching h)
    (hk : h.length + 2 ≤ n) {θ : ℝ} (hθ : θ ≤ 1 / 2) (hg : Good w h θ) (j i : Fin n)
    (hr : rowFree h i) (hl : lblFree h (lbl (i, j))) :
    |dcol_kap w h.length (lbl (i, j)) *
        (∑ e : Cell n, greedyP w h e * (ind (e.1 ≠ i) * ind (lbl e ≠ lbl (i, j)))) - 1| ≤
      4 * (8 * θ / ((n : ℝ) - h.length) + 2 * B * n / ((n : ℝ) - h.length) ^ 3
        + 1 / ((n : ℝ) - h.length) ^ 2) := by
  have hk' : h.length < n := by omega
  have hn : 0 < n := by omega
  have hN : (2 : ℝ) ≤ (n : ℝ) - h.length := dcol_two_le hk
  have hN0 : (0 : ℝ) < (n : ℝ) - h.length := by linarith
  have hθ0 : 0 ≤ θ := le_trans (abs_nonneg _) (hg.2.1 j)
  rw [dcol_escape (greedyP w h) (greedyP_sum_one hn w h) i j]
  obtain ⟨-, -, hy0, hy⟩ := dcol_xy hw hk (lbl (i, j))
  have ha := taken_row hw hm hk hθ hg i hr
  have ha' := taken_lbl hw hm hk hθ hg (lbl (i, j)) hl
  have ha'' : |∑ e : Cell n, (if lbl e = lbl (i, j) then greedyP w h e else 0)
      - lblWeight w (lbl (i, j)) / ((n : ℝ) * ql w (lbl (i, j)) h.length)| ≤
      4 * θ / ((n : ℝ) - h.length) :=
    ha'.trans (div_le_div_of_nonneg_left (by linarith) hN0 (dcol_N_le hw hk' (lbl (i, j))))
  exact dcol_drift_arith hN rfl hy0 hy ha ha'' (greedyP_nonneg w h (i, j))
    (greedyP_le hw hm hk hθ hg (i, j))

/-- The drift bound with an explicit constant. -/
theorem dcol_drift (hw : WeightHyp n w b B γ) {h : List (Cell n)} (hm : IsMatching h)
    (hk : h.length + 2 ≤ n) {θ : ℝ} (hθ : θ ≤ 1 / 2) (hg : Good w h θ) (j : Fin n) :
    |∑ e : Cell n, greedyP w h e * (Dcol w (e :: h) j - Dcol w h j)| ≤
      6 * (8 * θ / ((n : ℝ) - h.length) + (2 * B + 1) * n / ((n : ℝ) - h.length) ^ 3) := by
  have hk' : h.length < n := by omega
  have hn : 0 < n := by omega
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hN : (2 : ℝ) ≤ (n : ℝ) - h.length := dcol_two_le hk
  have hN0 : (0 : ℝ) < (n : ℝ) - h.length := by linarith
  have hlen : (0 : ℝ) ≤ (h.length : ℝ) := Nat.cast_nonneg _
  have hθ0 : 0 ≤ θ := le_trans (abs_nonneg _) (hg.2.1 j)
  have hB : 0 ≤ B := le_trans (mul_nonneg hn'.le (hw.w_pos j j).le) (hw.mul_mem hn j j).2
  have hD : Dcol w h j ≤ 3 / 2 := by
    have h1 := (abs_le.mp (hg.2.1 j)).2
    linarith
  have hsum := greedyP_sum_one hn w h
  have hT0 : ∀ i, 0 ≤ dcol_T w h j i := fun i => dcol_T_nonneg hw hk' j i
  have hrew : ∑ e : Cell n, greedyP w h e * (Dcol w (e :: h) j - Dcol w h j) =
      ∑ i : Fin n, dcol_T w h j i * (dcol_kap w h.length (lbl (i, j)) *
        (∑ e : Cell n, greedyP w h e * (ind (e.1 ≠ i) * ind (lbl e ≠ lbl (i, j)))) - 1) := by
    rw [← dcol_swap (greedyP w h) hsum (fun i => dcol_T w h j i)
      (fun i => dcol_kap w h.length (lbl (i, j)))
      (fun e i => ind (e.1 ≠ i) * ind (lbl e ≠ lbl (i, j)))]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [dcol_Dcol_cons hw hk e j, ← dcol_sum_T w h j]
  rw [hrew]
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = 4 * (8 * θ / ((n : ℝ) - h.length)
      + 2 * B * n / ((n : ℝ) - h.length) ^ 3 + 1 / ((n : ℝ) - h.length) ^ 2) := ⟨_, rfl⟩
  have hM0 : 0 ≤ M := by
    rw [hM]
    have h1 : 0 ≤ 8 * θ / ((n : ℝ) - h.length) := div_nonneg (by linarith) hN0.le
    have h2 : 0 ≤ 2 * B * n / ((n : ℝ) - h.length) ^ 3 :=
      div_nonneg (mul_nonneg (by linarith) hn'.le) (pow_pos hN0 3).le
    have h3 : 0 ≤ 1 / ((n : ℝ) - h.length) ^ 2 := by positivity
    linarith
  have hterm : ∀ i : Fin n, |dcol_T w h j i * (dcol_kap w h.length (lbl (i, j)) *
        (∑ e : Cell n, greedyP w h e * (ind (e.1 ≠ i) * ind (lbl e ≠ lbl (i, j)))) - 1)| ≤
      dcol_T w h j i * M := by
    intro i
    by_cases hT : dcol_T w h j i = 0
    · rw [hT, zero_mul, zero_mul, abs_zero]
    · obtain ⟨hr, hl⟩ := dcol_T_free hT
      rw [abs_mul, abs_of_nonneg (hT0 i), hM]
      exact mul_le_mul_of_nonneg_left (dcol_term_bound hw hm hk hθ hg j i hr hl) (hT0 i)
  calc |∑ i : Fin n, dcol_T w h j i * (dcol_kap w h.length (lbl (i, j)) *
        (∑ e : Cell n, greedyP w h e * (ind (e.1 ≠ i) * ind (lbl e ≠ lbl (i, j)))) - 1)|
      ≤ ∑ i : Fin n, |dcol_T w h j i * (dcol_kap w h.length (lbl (i, j)) *
        (∑ e : Cell n, greedyP w h e * (ind (e.1 ≠ i) * ind (lbl e ≠ lbl (i, j)))) - 1)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : Fin n, dcol_T w h j i * M := Finset.sum_le_sum fun i _ => hterm i
    _ = Dcol w h j * M := by rw [← Finset.sum_mul, dcol_sum_T]
    _ ≤ 3 / 2 * M := mul_le_mul_of_nonneg_right hD hM0
    _ ≤ 6 * (8 * θ / ((n : ℝ) - h.length)
          + (2 * B + 1) * n / ((n : ℝ) - h.length) ^ 3) := by
        rw [hM]
        have h1 : 1 / ((n : ℝ) - h.length) ^ 2 ≤ n / ((n : ℝ) - h.length) ^ 3 := by
          rw [div_le_div_iff₀ (pow_pos hN0 2) (pow_pos hN0 3)]
          nlinarith [pow_pos hN0 2]
        have h2 : (2 * B + 1) * n / ((n : ℝ) - h.length) ^ 3 =
            2 * B * n / ((n : ℝ) - h.length) ^ 3 + n / ((n : ℝ) - h.length) ^ 3 := by
          ring
        rw [h2]
        linarith

/-- The increment bound with an explicit constant (valid for every cell `e`). -/
theorem dcol_increment (hw : WeightHyp n w b B γ) {h : List (Cell n)}
    (hk : h.length + 2 ≤ n) {θ : ℝ} (hθ : θ ≤ 1 / 2) (hg : Good w h θ) (j : Fin n)
    (e : Cell n) :
    |Dcol w (e :: h) j - Dcol w h j| ≤ (12 + 2 * B) * n / ((n : ℝ) - h.length) ^ 2 := by
  classical
  have hk' : h.length < n := by omega
  have hn : 0 < n := by omega
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hN : (2 : ℝ) ≤ (n : ℝ) - h.length := dcol_two_le hk
  have hN0 : (0 : ℝ) < (n : ℝ) - h.length := by linarith
  have hlen : (0 : ℝ) ≤ (h.length : ℝ) := Nat.cast_nonneg _
  have hB : 0 ≤ B := le_trans (mul_nonneg hn'.le (hw.w_pos j j).le) (hw.mul_mem hn j j).2
  have hD : Dcol w h j ≤ 3 / 2 := by
    have h1 := (abs_le.mp (hg.2.1 j)).2
    linarith
  have hT0 : ∀ i, 0 ≤ dcol_T w h j i := fun i => dcol_T_nonneg hw hk' j i
  have hTle : ∀ i, dcol_T w h j i ≤ B * n / ((n : ℝ) - h.length) ^ 2 :=
    fun i => dcol_T_le hw hk' j i
  have hkap : ∀ i, 1 ≤ dcol_kap w h.length (lbl (i, j)) ∧
      dcol_kap w h.length (lbl (i, j)) - 1 ≤ 8 / ((n : ℝ) - h.length) := fun i =>
    ⟨(dcol_kap_bounds hw hk (lbl (i, j))).1, (dcol_kap_bounds hw hk (lbl (i, j))).2.2⟩
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = B * n / ((n : ℝ) - h.length) ^ 2 := ⟨_, rfl⟩
  have hM0 : 0 ≤ M := by
    rw [hM]
    exact div_nonneg (mul_nonneg hB hn'.le) (pow_pos hN0 2).le
  rw [← hM] at hTle
  have hfin : (12 + 2 * B) * n / ((n : ℝ) - h.length) ^ 2 =
      12 * n / ((n : ℝ) - h.length) ^ 2 + 2 * M := by
    rw [hM]
    ring
  have h12 : 0 ≤ 12 * (n : ℝ) / ((n : ℝ) - h.length) ^ 2 :=
    div_nonneg (by linarith) (pow_pos hN0 2).le
  rw [dcol_Dcol_cons hw hk e j, ← dcol_sum_T w h j, ← Finset.sum_sub_distrib, hfin, abs_le]
  constructor
  · -- lower bound: at most two terms are killed
    have hlow : ∀ i : Fin n,
        -M * ((if e.1 = i then (1 : ℝ) else 0) + (if lbl (i, j) = lbl e then (1 : ℝ) else 0)) ≤
          dcol_T w h j i * dcol_kap w h.length (lbl (i, j)) *
            (ind (e.1 ≠ i) * ind (lbl e ≠ lbl (i, j))) - dcol_T w h j i := by
      intro i
      have hT := hT0 i
      have hTM := hTle i
      have hk1 := (hkap i).1
      by_cases h1 : e.1 = i
      · rw [ind_of_not (not_not.mpr h1)]
        by_cases h2 : lbl (i, j) = lbl e
        · simp only [h1, h2, ↓reduceIte]
          linarith
        · simp only [h1, h2, ↓reduceIte]
          linarith
      · by_cases h2 : lbl (i, j) = lbl e
        · rw [ind_of_not (not_not.mpr h2.symm)]
          simp only [h1, h2, ↓reduceIte]
          linarith
        · rw [ind_of h1, ind_of (fun h3 => h2 h3.symm)]
          simp only [h1, h2, ↓reduceIte]
          nlinarith [mul_nonneg hT (sub_nonneg.mpr hk1)]
    have hs1 : ∑ i : Fin n, (if e.1 = i then (1 : ℝ) else 0) = 1 := by
      simp
    have hs2 : ∑ i : Fin n, (if lbl (i, j) = lbl e then (1 : ℝ) else 0) ≤ 1 := by
      rw [Finset.sum_boole]
      have hc : (Finset.univ.filter fun i : Fin n => lbl (i, j) = lbl e).card ≤ 1 := by
        rw [Finset.card_le_one]
        intro a ha c hc
        rw [Finset.mem_filter] at ha hc
        exact lbl_injective_left j (ha.2.trans hc.2.symm)
      exact_mod_cast hc
    calc -(12 * (n : ℝ) / ((n : ℝ) - h.length) ^ 2 + 2 * M)
        ≤ -M * (1 + 1) := by linarith
      _ ≤ -M * (∑ i : Fin n, (if e.1 = i then (1 : ℝ) else 0)
            + ∑ i : Fin n, (if lbl (i, j) = lbl e then (1 : ℝ) else 0)) := by
          rw [hs1]
          nlinarith
      _ = ∑ i : Fin n, -M * ((if e.1 = i then (1 : ℝ) else 0)
            + (if lbl (i, j) = lbl e then (1 : ℝ) else 0)) := by
          rw [← Finset.sum_add_distrib, Finset.mul_sum]
      _ ≤ _ := Finset.sum_le_sum fun i _ => hlow i
  · -- upper bound: the surviving terms grow by a factor at most `1 + 8/(n-k)`
    have hupp : ∀ i : Fin n,
        dcol_T w h j i * dcol_kap w h.length (lbl (i, j)) *
            (ind (e.1 ≠ i) * ind (lbl e ≠ lbl (i, j))) - dcol_T w h j i ≤
          dcol_T w h j i * (8 / ((n : ℝ) - h.length)) := by
      intro i
      have hT := hT0 i
      have hk1 := (hkap i).1
      have hk2 := (hkap i).2
      have hI0 : 0 ≤ ind (e.1 ≠ i) * ind (lbl e ≠ lbl (i, j)) :=
        mul_nonneg (basic_ind_nonneg _) (basic_ind_nonneg _)
      have hI1 : ind (e.1 ≠ i) * ind (lbl e ≠ lbl (i, j)) ≤ 1 := by
        calc ind (e.1 ≠ i) * ind (lbl e ≠ lbl (i, j)) ≤ 1 * 1 :=
              mul_le_mul (basic_ind_le_one _) (basic_ind_le_one _) (basic_ind_nonneg _)
                zero_le_one
          _ = 1 := one_mul 1
      have hTk : 0 ≤ dcol_T w h j i * dcol_kap w h.length (lbl (i, j)) :=
        mul_nonneg hT (by linarith)
      have h3 : dcol_T w h j i * dcol_kap w h.length (lbl (i, j)) *
          (ind (e.1 ≠ i) * ind (lbl e ≠ lbl (i, j))) ≤
          dcol_T w h j i * dcol_kap w h.length (lbl (i, j)) * 1 :=
        mul_le_mul_of_nonneg_left hI1 hTk
      have h4 : dcol_T w h j i * (dcol_kap w h.length (lbl (i, j)) - 1) ≤
          dcol_T w h j i * (8 / ((n : ℝ) - h.length)) :=
        mul_le_mul_of_nonneg_left hk2 hT
      linarith
    calc ∑ i : Fin n, (dcol_T w h j i * dcol_kap w h.length (lbl (i, j)) *
            (ind (e.1 ≠ i) * ind (lbl e ≠ lbl (i, j))) - dcol_T w h j i)
        ≤ ∑ i : Fin n, dcol_T w h j i * (8 / ((n : ℝ) - h.length)) :=
          Finset.sum_le_sum fun i _ => hupp i
      _ = Dcol w h j * (8 / ((n : ℝ) - h.length)) := by rw [← Finset.sum_mul, dcol_sum_T]
      _ ≤ 3 / 2 * (8 / ((n : ℝ) - h.length)) :=
          mul_le_mul_of_nonneg_right hD (div_nonneg (by norm_num) hN0.le)
      _ = 12 * ((n : ℝ) - h.length) / ((n : ℝ) - h.length) ^ 2 := by
          field_simp
          ring
      _ ≤ 12 * n / ((n : ℝ) - h.length) ^ 2 :=
          div_le_div_of_nonneg_right (by linarith) (pow_pos hN0 2).le
      _ ≤ 12 * n / ((n : ℝ) - h.length) ^ 2 + 2 * M := by linarith

end Helpers

theorem drift_Dcol (b B γ : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℕ) [LabelRule n] (w : Fin n → Fin n → ℝ), WeightHyp n w b B γ →
      ∀ h : List (Cell n), IsMatching h → h.length + 2 ≤ n →
      ∀ θ : ℝ, θ ≤ 1 / 2 → Good w h θ → ∀ j : Fin n,
        |∑ e : Cell n, greedyP w h e * (Dcol w (e :: h) j - Dcol w h j)| ≤
            C * (θ / ((n : ℝ) - h.length) + n / ((n : ℝ) - h.length) ^ 3) ∧
          ∀ e : Cell n, 0 < greedyP w h e →
            |Dcol w (e :: h) j - Dcol w h j| ≤ C * n / ((n : ℝ) - h.length) ^ 2 := by
  refine ⟨60 + 12 * |B|, by positivity, ?_⟩
  intro n _ w hw h hm hk θ hθ hg j
  have hn : 0 < n := by omega
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hN : (2 : ℝ) ≤ (n : ℝ) - h.length := dcol_two_le hk
  have hN0 : (0 : ℝ) < (n : ℝ) - h.length := by linarith
  have hθ0 : 0 ≤ θ := le_trans (abs_nonneg _) (hg.2.1 j)
  have hB : B ≤ |B| := le_abs_self B
  have hB0 : 0 ≤ |B| := abs_nonneg B
  constructor
  · refine (dcol_drift hw hm hk hθ hg j).trans ?_
    have h1 : 0 ≤ θ / ((n : ℝ) - h.length) := div_nonneg hθ0 hN0.le
    have h2 : 0 ≤ (n : ℝ) / ((n : ℝ) - h.length) ^ 3 := div_nonneg hn'.le (pow_pos hN0 3).le
    have e1 : 8 * θ / ((n : ℝ) - h.length) = 8 * (θ / ((n : ℝ) - h.length)) := by ring
    have e2 : (2 * B + 1) * n / ((n : ℝ) - h.length) ^ 3 =
        (2 * B + 1) * (n / ((n : ℝ) - h.length) ^ 3) := by ring
    rw [e1, e2]
    obtain ⟨X, hX⟩ : ∃ X : ℝ, X = θ / ((n : ℝ) - h.length) := ⟨_, rfl⟩
    obtain ⟨Y, hY⟩ : ∃ Y : ℝ, Y = (n : ℝ) / ((n : ℝ) - h.length) ^ 3 := ⟨_, rfl⟩
    rw [← hX] at h1 ⊢
    rw [← hY] at h2 ⊢
    nlinarith [mul_nonneg (sub_nonneg.mpr hB) h2, mul_nonneg hB0 h1, mul_nonneg hB0 h2]
  · intro e _
    refine (dcol_increment hw hk hθ hg j e).trans ?_
    refine div_le_div_of_nonneg_right ?_ (pow_pos hN0 2).le
    nlinarith [mul_nonneg (sub_nonneg.mpr hB) hn'.le, mul_nonneg hB0 hn'.le]

end Greedy

end A322859
