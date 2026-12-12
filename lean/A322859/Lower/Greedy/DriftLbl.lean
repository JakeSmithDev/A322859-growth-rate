import A322859.Lower.Greedy.Basic

/-!
One-step estimates (12) of the notes for the degree `Dlbl` of a label (Section 4.2).

In a state `h` that is a matching with `k = h.length ≤ n - 2` cells and in which all tracked
degrees are within `θ ≤ 1/2` of their initial values:

* the conditional expected change of `Dlbl` at the next step is at most
  `C (θ/(n-k) + n/(n-k)³)` in absolute value (this is `C (E_k/(nq) + 1/(n²q³))`);
* every possible change is at most `C n/(n-k)²` in absolute value (this is `C/(nq²)`).

The constant `C` depends only on `b, B, γ`.
-/

namespace A322859

namespace Greedy

open Finset

variable {n : ℕ} [LabelRule n]

/-! ### Indicators -/

theorem dlbl_ind_and (p r : Prop) : ind (p ∧ r) = ind p * ind r := by
  by_cases hp : p
  · by_cases hr : r
    · rw [ind_of hp, ind_of hr, ind_of ⟨hp, hr⟩, mul_one]
    · rw [ind_of_not hr, ind_of_not (fun h => hr h.2), mul_zero]
  · rw [ind_of_not hp, ind_of_not (fun h => hp h.1), zero_mul]

theorem dlbl_ind_ne {α : Type*} (a i : α) : ind (a ≠ i) = 1 - ind (a = i) := by
  by_cases hai : a = i
  · rw [ind_of hai, ind_of_not (fun h => h hai), sub_self]
  · rw [ind_of_not hai, ind_of hai, sub_zero]

omit [LabelRule n] in
theorem dlbl_sum_mul_ind_right (a : Fin n) (f : Fin n → ℝ) :
    ∑ i : Fin n, f i * ind (a = i) = f a := by
  rw [Finset.sum_eq_single a]
  · rw [ind_of rfl, mul_one]
  · intro i _ hi
    rw [ind_of_not (fun h => hi h.symm), mul_zero]
  · intro ha
    exact absurd (Finset.mem_univ a) ha

omit [LabelRule n] in
theorem dlbl_sum_mul_ind_left (a : Fin n) (f : Fin n → ℝ) :
    ∑ i : Fin n, f i * ind (i = a) = f a := by
  rw [Finset.sum_eq_single a]
  · rw [ind_of rfl, mul_one]
  · intro i _ hi
    rw [ind_of_not hi, mul_zero]
  · intro ha
    exact absurd (Finset.mem_univ a) ha

theorem dlbl_ind_mul_le_one (p r : Prop) : ind p * ind r ≤ 1 := by
  have h := mul_le_mul (basic_ind_le_one p) (basic_ind_le_one r) (basic_ind_nonneg r) zero_le_one
  rwa [one_mul] at h

omit [LabelRule n] in
theorem dlbl_ind_rowFree_cons (e : Cell n) (h : List (Cell n)) (i : Fin n) :
    ind (rowFree (e :: h) i) = ind (e.1 ≠ i) * ind (rowFree h i) := by
  rw [← dlbl_ind_and]
  exact congrArg ind (propext (rowFree_cons e h i))

omit [LabelRule n] in
theorem dlbl_ind_colFree_cons (e : Cell n) (h : List (Cell n)) (j : Fin n) :
    ind (colFree (e :: h) j) = ind (e.2 ≠ j) * ind (colFree h j) := by
  rw [← dlbl_ind_and]
  exact congrArg ind (propext (colFree_cons e h j))

/-! ### The terms of `Dlbl` -/

/-- The term of the cell `(i, j)` in `Dlbl w h s`. -/
noncomputable def dlbl_T (w : Fin n → Fin n → ℝ) (h : List (Cell n)) (s : ℤ) (i j : Fin n) : ℝ :=
  if lbl (i, j) = s then w i j * (ind (rowFree h i) * ind (colFree h j) / q n h.length ^ 2)
  else 0

theorem dlbl_Dlbl_eq (w : Fin n → Fin n → ℝ) (h : List (Cell n)) (s : ℤ) :
    Dlbl w h s = ∑ i : Fin n, ∑ j : Fin n, dlbl_T w h s i j :=
  rfl

theorem dlbl_T_nonneg {w : Fin n → Fin n → ℝ} {b B γ : ℝ} (hw : WeightHyp n w b B γ)
    (h : List (Cell n)) (s : ℤ) (i j : Fin n) : 0 ≤ dlbl_T w h s i j := by
  unfold dlbl_T
  split_ifs
  · exact mul_nonneg (hw.w_pos i j).le
      (div_nonneg (mul_nonneg (basic_ind_nonneg _) (basic_ind_nonneg _)) (sq_nonneg _))
  · exact le_rfl

theorem dlbl_T_le {w : Fin n → Fin n → ℝ} {b B γ : ℝ} (hw : WeightHyp n w b B γ)
    {h : List (Cell n)} (hk : h.length < n) (s : ℤ) (i j : Fin n) :
    dlbl_T w h s i j ≤ B * n / ((n : ℝ) - h.length) ^ 2 := by
  have hn : 0 < n := by omega
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hkn : (h.length : ℝ) < n := by exact_mod_cast hk
  have hd : (0 : ℝ) < (n : ℝ) - h.length := by linarith
  have hB : 0 ≤ B :=
    le_trans (mul_nonneg hn'.le (hw.w_pos i j).le) (hw.mul_mem hn i j).2
  have hq := q_pos hk
  unfold dlbl_T
  split_ifs
  · have h1 : ind (rowFree h i) * ind (colFree h j) ≤ 1 :=
      dlbl_ind_mul_le_one _ _
    have h0 : 0 ≤ ind (rowFree h i) * ind (colFree h j) :=
      mul_nonneg (basic_ind_nonneg _) (basic_ind_nonneg _)
    calc w i j * (ind (rowFree h i) * ind (colFree h j) / q n h.length ^ 2)
        ≤ B / n * (1 / q n h.length ^ 2) :=
          mul_le_mul (hw.upper i j) (div_le_div_of_nonneg_right h1 (sq_nonneg _))
            (div_nonneg h0 (sq_nonneg _)) (div_nonneg hB hn'.le)
      _ = B * n / ((n : ℝ) - h.length) ^ 2 := by
          rw [q_eq hn]
          field_simp
  · positivity

theorem dlbl_T_ne_zero {w : Fin n → Fin n → ℝ} {h : List (Cell n)} {s : ℤ} {i j : Fin n}
    (hT : dlbl_T w h s i j ≠ 0) : lbl (i, j) = s ∧ rowFree h i ∧ colFree h j := by
  unfold dlbl_T at hT
  refine ⟨?_, ?_, ?_⟩
  · by_contra hne
    apply hT
    simp [hne]
  · by_contra hne
    apply hT
    rw [ind_of_not hne]
    simp
  · by_contra hne
    apply hT
    rw [ind_of_not hne]
    simp

/-- A sum of terms bounded by `M`, at most one of which is nonzero, is at most `M`. -/
theorem dlbl_sum_le_of_unique {ι : Type*} [Fintype ι] (f : ι → ℝ) (M : ℝ) (hM : 0 ≤ M)
    (hf : ∀ x, f x ≤ M) (huniq : ∀ x y, f x ≠ 0 → f y ≠ 0 → x = y) : ∑ x, f x ≤ M := by
  by_cases hex : ∃ x, f x ≠ 0
  · obtain ⟨x, hx⟩ := hex
    rw [Finset.sum_eq_single x]
    · exact hf x
    · intro y _ hy
      by_contra hne
      exact hy (huniq y x hne hx)
    · intro hx'
      exact absurd (Finset.mem_univ x) hx'
  · have h0 : ∀ x, f x = 0 := fun x => by
      by_contra hx
      exact hex ⟨x, hx⟩
    rw [Finset.sum_eq_zero fun x _ => h0 x]
    exact hM

theorem dlbl_T_row_sum_le {w : Fin n → Fin n → ℝ} {b B γ : ℝ} (hw : WeightHyp n w b B γ)
    {h : List (Cell n)} (hk : h.length < n) (s : ℤ) (i : Fin n) :
    ∑ j : Fin n, dlbl_T w h s i j ≤ B * n / ((n : ℝ) - h.length) ^ 2 := by
  refine dlbl_sum_le_of_unique _ _ ?_ (fun j => dlbl_T_le hw hk s i j) ?_
  · exact le_trans (dlbl_T_nonneg hw h s i i) (dlbl_T_le hw hk s i i)
  · intro j j' hj hj'
    exact lbl_injective_right i ((dlbl_T_ne_zero hj).1.trans (dlbl_T_ne_zero hj').1.symm)

theorem dlbl_T_col_sum_le {w : Fin n → Fin n → ℝ} {b B γ : ℝ} (hw : WeightHyp n w b B γ)
    {h : List (Cell n)} (hk : h.length < n) (s : ℤ) (j : Fin n) :
    ∑ i : Fin n, dlbl_T w h s i j ≤ B * n / ((n : ℝ) - h.length) ^ 2 := by
  refine dlbl_sum_le_of_unique _ _ ?_ (fun i => dlbl_T_le hw hk s i j) ?_
  · exact le_trans (dlbl_T_nonneg hw h s j j) (dlbl_T_le hw hk s j j)
  · intro i i' hi hi'
    exact lbl_injective_left j ((dlbl_T_ne_zero hi).1.trans (dlbl_T_ne_zero hi').1.symm)

/-! ### The state after one more step -/

theorem dlbl_T_cons (w : Fin n → Fin n → ℝ) {h : List (Cell n)} (hk : h.length + 1 < n) (s : ℤ)
    (e : Cell n) (i j : Fin n) :
    dlbl_T w (e :: h) s i j =
      (q n h.length / q n (h.length + 1)) ^ 2 *
        (dlbl_T w h s i j * (ind (e.1 ≠ i) * ind (e.2 ≠ j))) := by
  have hq : q n h.length ≠ 0 := (q_pos (by omega)).ne'
  have hq' : q n (h.length + 1) ≠ 0 := (q_pos hk).ne'
  unfold dlbl_T
  rw [dlbl_ind_rowFree_cons, dlbl_ind_colFree_cons, List.length_cons]
  split_ifs
  · field_simp
  · ring

theorem dlbl_Dlbl_cons (w : Fin n → Fin n → ℝ) {h : List (Cell n)} (hk : h.length + 1 < n)
    (s : ℤ) (e : Cell n) :
    Dlbl w (e :: h) s =
      (q n h.length / q n (h.length + 1)) ^ 2 *
        ∑ i : Fin n, ∑ j : Fin n, dlbl_T w h s i j * (ind (e.1 ≠ i) * ind (e.2 ≠ j)) := by
  rw [dlbl_Dlbl_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => dlbl_T_cons w hk s e i j

omit [LabelRule n] in
/-- The factor `κ = (q(k)/q(k+1))² = N²/(N-1)²` with `N = n - k`. -/
theorem dlbl_kappa_eq {h : List (Cell n)} (hk : h.length + 2 ≤ n) :
    (q n h.length / q n (h.length + 1)) ^ 2 * ((n : ℝ) - h.length - 1) ^ 2 =
      ((n : ℝ) - h.length) ^ 2 := by
  have hn : 0 < n := by omega
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have h2 : ((h.length + 2 : ℕ) : ℝ) ≤ n := by exact_mod_cast hk
  push_cast at h2
  have h3 : (n : ℝ) - h.length - 1 ≠ 0 := by
    have h4 : (0 : ℝ) < (n : ℝ) - h.length - 1 := by linarith
    exact h4.ne'
  have h5 : (n : ℝ) - ((h.length : ℝ) + 1) ≠ 0 := by
    rw [← sub_sub]
    exact h3
  rw [q_eq hn, q_eq hn]
  push_cast
  field_simp
  ring

theorem dlbl_kappa {N κ : ℝ} (hN : 2 ≤ N) (hκ : κ * (N - 1) ^ 2 = N ^ 2) :
    1 ≤ κ ∧ κ ≤ 4 ∧ κ - 1 ≤ 8 / N := by
  have h1 : 0 < (N - 1) ^ 2 := pow_pos (by linarith) 2
  refine ⟨?_, ?_, ?_⟩
  · refine le_of_mul_le_mul_right ?_ h1
    rw [hκ]
    nlinarith
  · refine le_of_mul_le_mul_right ?_ h1
    rw [hκ]
    nlinarith
  · rw [le_div_iff₀ (by linarith)]
    refine le_of_mul_le_mul_right ?_ h1
    have h2 : (κ - 1) * N * (N - 1) ^ 2 = (N ^ 2 - (N - 1) ^ 2) * N := by
      rw [← hκ]
      ring
    rw [h2]
    nlinarith

/-! ### Sums over the next cell -/

omit [LabelRule n] in
/-- The probability that the next cell avoids both the row `i` and the column `j`. -/
theorem dlbl_prob_avoid (p : Cell n → ℝ) (hp : ∑ e : Cell n, p e = 1) (i j : Fin n) :
    ∑ e : Cell n, p e * (ind (e.1 ≠ i) * ind (e.2 ≠ j)) =
      1 - ∑ j' : Fin n, p (i, j') - ∑ i' : Fin n, p (i', j) + p (i, j) := by
  have h1 : ∑ e : Cell n, p e * ind (e.1 = i) = ∑ j' : Fin n, p (i, j') := by
    rw [Fintype.sum_prod_type]
    calc ∑ i' : Fin n, ∑ j' : Fin n, p (i', j') * ind (i' = i)
        = ∑ i' : Fin n, (∑ j' : Fin n, p (i', j')) * ind (i' = i) :=
          Finset.sum_congr rfl fun i' _ => (Finset.sum_mul _ _ _).symm
      _ = ∑ j' : Fin n, p (i, j') :=
          dlbl_sum_mul_ind_left i (fun i' => ∑ j' : Fin n, p (i', j'))
  have h2 : ∑ e : Cell n, p e * ind (e.2 = j) = ∑ i' : Fin n, p (i', j) := by
    rw [Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun i' _ => dlbl_sum_mul_ind_left j (fun j' => p (i', j'))
  have h3 : ∑ e : Cell n, p e * (ind (e.1 = i) * ind (e.2 = j)) = p (i, j) := by
    rw [Fintype.sum_prod_type]
    calc ∑ i' : Fin n, ∑ j' : Fin n, p (i', j') * (ind (i' = i) * ind (j' = j))
        = ∑ i' : Fin n, p (i', j) * ind (i' = i) := by
          refine Finset.sum_congr rfl fun i' _ => ?_
          rw [← dlbl_sum_mul_ind_left j (fun j' => p (i', j') * ind (i' = i))]
          exact Finset.sum_congr rfl fun j' _ => by ring
      _ = p (i, j) := dlbl_sum_mul_ind_left i (fun i' => p (i', j))
  calc ∑ e : Cell n, p e * (ind (e.1 ≠ i) * ind (e.2 ≠ j))
      = ∑ e : Cell n, (p e - p e * ind (e.1 = i) - p e * ind (e.2 = j)
          + p e * (ind (e.1 = i) * ind (e.2 = j))) := by
        refine Finset.sum_congr rfl fun e _ => ?_
        rw [dlbl_ind_ne, dlbl_ind_ne]
        ring
    _ = 1 - ∑ j' : Fin n, p (i, j') - ∑ i' : Fin n, p (i', j) + p (i, j) := by
        rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib, hp, h1, h2,
          h3]

omit [LabelRule n] in
/-- Exchanging the sum over the next cell with the sum over the terms of `Dlbl`. -/
theorem dlbl_exchange (p : Cell n → ℝ) (hp : ∑ e : Cell n, p e = 1) (T : Fin n → Fin n → ℝ)
    (κ : ℝ) :
    ∑ e : Cell n, p e *
        (κ * (∑ i : Fin n, ∑ j : Fin n, T i j * (ind (e.1 ≠ i) * ind (e.2 ≠ j)))
          - ∑ i : Fin n, ∑ j : Fin n, T i j) =
      ∑ i : Fin n, ∑ j : Fin n, T i j *
        (κ * (∑ e : Cell n, p e * (ind (e.1 ≠ i) * ind (e.2 ≠ j))) - 1) := by
  have h1 : ∑ e : Cell n, p e *
        (∑ i : Fin n, ∑ j : Fin n, T i j * (ind (e.1 ≠ i) * ind (e.2 ≠ j))) =
      ∑ i : Fin n, ∑ j : Fin n, T i j *
        ∑ e : Cell n, p e * (ind (e.1 ≠ i) * ind (e.2 ≠ j)) := by
    simp only [Finset.mul_sum]
    refine Finset.sum_comm.trans ?_
    refine Finset.sum_congr rfl fun i _ => ?_
    refine Finset.sum_comm.trans ?_
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun e _ => ?_
    ring
  calc ∑ e : Cell n, p e *
        (κ * (∑ i : Fin n, ∑ j : Fin n, T i j * (ind (e.1 ≠ i) * ind (e.2 ≠ j)))
          - ∑ i : Fin n, ∑ j : Fin n, T i j)
      = ∑ e : Cell n, (κ * (p e *
          (∑ i : Fin n, ∑ j : Fin n, T i j * (ind (e.1 ≠ i) * ind (e.2 ≠ j))))
            - p e * ∑ i : Fin n, ∑ j : Fin n, T i j) := by
        refine Finset.sum_congr rfl fun e _ => ?_
        ring
    _ = κ * (∑ i : Fin n, ∑ j : Fin n, T i j *
          ∑ e : Cell n, p e * (ind (e.1 ≠ i) * ind (e.2 ≠ j)))
            - ∑ i : Fin n, ∑ j : Fin n, T i j := by
        rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul, h1, hp, one_mul]
    _ = ∑ i : Fin n, ∑ j : Fin n, T i j *
          (κ * (∑ e : Cell n, p e * (ind (e.1 ≠ i) * ind (e.2 ≠ j))) - 1) := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        ring

/-! ### The increment -/

omit [LabelRule n] in
theorem dlbl_incr_aux (T : Fin n → Fin n → ℝ) (M κ : ℝ) (hT0 : ∀ i j, 0 ≤ T i j) (hκ : 1 ≤ κ)
    (hrow : ∀ i, ∑ j : Fin n, T i j ≤ M) (hcol : ∀ j, ∑ i : Fin n, T i j ≤ M) (a c : Fin n) :
    |κ * (∑ i : Fin n, ∑ j : Fin n, T i j * (ind (a ≠ i) * ind (c ≠ j)))
        - ∑ i : Fin n, ∑ j : Fin n, T i j| ≤
      (κ - 1) * (∑ i : Fin n, ∑ j : Fin n, T i j) + 2 * M := by
  have h0 : 0 ≤ ∑ i : Fin n, ∑ j : Fin n, T i j * (ind (a ≠ i) * ind (c ≠ j)) :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
      mul_nonneg (hT0 i j) (mul_nonneg (basic_ind_nonneg _) (basic_ind_nonneg _))
  have h1 : ∑ i : Fin n, ∑ j : Fin n, T i j * (ind (a ≠ i) * ind (c ≠ j)) ≤
      ∑ i : Fin n, ∑ j : Fin n, T i j := by
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
    have h := dlbl_ind_mul_le_one (a ≠ i) (c ≠ j)
    calc T i j * (ind (a ≠ i) * ind (c ≠ j)) ≤ T i j * 1 :=
          mul_le_mul_of_nonneg_left h (hT0 i j)
      _ = T i j := mul_one _
  have h2 : ∑ i : Fin n, ∑ j : Fin n, T i j
      - ∑ i : Fin n, ∑ j : Fin n, T i j * (ind (a ≠ i) * ind (c ≠ j)) ≤
        ∑ j : Fin n, T a j + ∑ i : Fin n, T i c := by
    have e1 : ∑ i : Fin n, ∑ j : Fin n, T i j * ind (a = i) = ∑ j : Fin n, T a j := by
      rw [← dlbl_sum_mul_ind_right a (fun i => ∑ j : Fin n, T i j)]
      exact Finset.sum_congr rfl fun i _ => (Finset.sum_mul _ _ _).symm
    have e2 : ∑ i : Fin n, ∑ j : Fin n, T i j * ind (c = j) = ∑ i : Fin n, T i c :=
      Finset.sum_congr rfl fun i _ => dlbl_sum_mul_ind_right c (fun j => T i j)
    rw [← e1, ← e2, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [dlbl_ind_ne, dlbl_ind_ne]
    nlinarith [hT0 i j, basic_ind_nonneg (a = i), basic_ind_nonneg (c = j),
      mul_nonneg (hT0 i j) (mul_nonneg (basic_ind_nonneg (a = i)) (basic_ind_nonneg (c = j)))]
  have h3 := hrow a
  have h4 := hcol c
  have h5 := mul_nonneg (sub_nonneg.mpr hκ) h0
  have h6 := mul_le_mul_of_nonneg_left h1 (sub_nonneg.mpr hκ)
  rw [abs_le]
  constructor <;> nlinarith

/-! ### Real arithmetic -/

theorem dlbl_arith {N nn θ B ai aj pp κ : ℝ} (hN : 2 ≤ N) (hNn : N ≤ nn)
    (hκ : κ * (N - 1) ^ 2 = N ^ 2)
    (hai : |ai - 1 / N| ≤ 4 * θ / N) (haj : |aj - 1 / N| ≤ 4 * θ / N) (hp0 : 0 ≤ pp)
    (hp1 : pp ≤ 2 * B * nn / N ^ 3) :
    |κ * (1 - ai - aj + pp) - 1| ≤ 4 * (8 * θ / N + (2 * B + 1) * nn / N ^ 3) := by
  have hN0 : 0 < N := by linarith
  obtain ⟨hκ1, hκ4, -⟩ := dlbl_kappa hN hκ
  have hai' := abs_le.mp hai
  have haj' := abs_le.mp haj
  have h1 : κ * (1 - 1 / N) ^ 2 = 1 := by
    have h2 : 1 - 1 / N = (N - 1) / N := by
      field_simp
    rw [h2, div_pow, ← mul_div_assoc, hκ, div_self (by positivity)]
  have hsq : (1 / N) ^ 2 = 1 / N ^ 2 := by
    rw [div_pow, one_pow]
  have hsq0 : 0 ≤ 1 / N ^ 2 := by positivity
  have hθN : 4 * θ / N + 4 * θ / N = 8 * θ / N := by ring
  have h3 : 1 / N ^ 2 ≤ nn / N ^ 3 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_nonneg (sq_nonneg N) (sub_nonneg.mpr hNn)]
  have h4 : 2 * B * nn / N ^ 3 + nn / N ^ 3 = (2 * B + 1) * nn / N ^ 3 := by ring
  have hx : |(1 / N - ai) + (1 / N - aj) + pp - (1 / N) ^ 2| ≤
      8 * θ / N + (2 * B + 1) * nn / N ^ 3 := by
    rw [abs_le, hsq]
    constructor <;> linarith [hai'.1, hai'.2, haj'.1, haj'.2]
  have hkey : κ * (1 - ai - aj + pp) - 1 =
      κ * ((1 / N - ai) + (1 / N - aj) + pp - (1 / N) ^ 2) := by
    have h5 : 1 - ai - aj + pp =
        (1 - 1 / N) ^ 2 + ((1 / N - ai) + (1 / N - aj) + pp - (1 / N) ^ 2) := by ring
    rw [h5, mul_add, h1]
    ring
  rw [hkey, abs_mul, abs_of_nonneg (by linarith)]
  exact mul_le_mul hκ4 hx (abs_nonneg _) (by norm_num)

theorem dlbl_final_drift {N nn θ B D : ℝ} (hN : 2 ≤ N) (hθ : 0 ≤ θ) (hB : 0 ≤ B)
    (hnn : 0 ≤ nn) (hD1 : D ≤ 3 / 2) :
    D * (4 * (8 * θ / N + (2 * B + 1) * nn / N ^ 3)) ≤
      (60 + 12 * B) * (θ / N + nn / N ^ 3) := by
  have hN0 : 0 < N := by linarith
  have hx : 0 ≤ θ / N := div_nonneg hθ hN0.le
  have hy : 0 ≤ nn / N ^ 3 := div_nonneg hnn (pow_nonneg hN0.le 3)
  have e1 : 8 * θ / N = 8 * (θ / N) := mul_div_assoc _ _ _
  have e2 : (2 * B + 1) * nn / N ^ 3 = (2 * B + 1) * (nn / N ^ 3) := mul_div_assoc _ _ _
  rw [e1, e2]
  have h1 : 0 ≤ 4 * (8 * (θ / N) + (2 * B + 1) * (nn / N ^ 3)) := by
    have := mul_nonneg hB hy
    nlinarith
  calc D * (4 * (8 * (θ / N) + (2 * B + 1) * (nn / N ^ 3)))
      ≤ 3 / 2 * (4 * (8 * (θ / N) + (2 * B + 1) * (nn / N ^ 3))) :=
        mul_le_mul_of_nonneg_right hD1 h1
    _ ≤ (60 + 12 * B) * (θ / N + nn / N ^ 3) := by
        nlinarith [mul_nonneg hB hx, mul_nonneg hB hy]

theorem dlbl_final_incr {N nn B κ D : ℝ} (hN : 2 ≤ N) (hNn : N ≤ nn) (hB : 0 ≤ B)
    (hκ8 : κ - 1 ≤ 8 / N) (hD0 : 0 ≤ D) (hD1 : D ≤ 3 / 2) :
    (κ - 1) * D + 2 * (B * nn / N ^ 2) ≤ (60 + 12 * B) * nn / N ^ 2 := by
  have hN0 : 0 < N := by linarith
  have hnn : 0 ≤ nn := by linarith
  have h3 : (κ - 1) * D ≤ 8 / N * (3 / 2) := mul_le_mul hκ8 hD1 hD0 (by positivity)
  have h4 : 8 / N * (3 / 2) = 12 * N / N ^ 2 := by
    field_simp
    ring
  have h5 : 12 * N / N ^ 2 ≤ 12 * nn / N ^ 2 :=
    div_le_div_of_nonneg_right (by linarith) (by positivity)
  calc (κ - 1) * D + 2 * (B * nn / N ^ 2) ≤ 12 * nn / N ^ 2 + 2 * (B * nn / N ^ 2) := by
        linarith
    _ = (12 + 2 * B) * nn / N ^ 2 := by ring
    _ ≤ (60 + 12 * B) * nn / N ^ 2 := by
        refine div_le_div_of_nonneg_right ?_ (by positivity)
        nlinarith [mul_nonneg hB hnn]

/-! ### The theorem -/

theorem drift_Dlbl (b B γ : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℕ) [LabelRule n] (w : Fin n → Fin n → ℝ), WeightHyp n w b B γ →
      ∀ h : List (Cell n), IsMatching h → h.length + 2 ≤ n →
      ∀ θ : ℝ, θ ≤ 1 / 2 → Good w h θ → ∀ s : ℤ,
        |∑ e : Cell n, greedyP w h e * (Dlbl w (e :: h) s - Dlbl w h s)| ≤
            C * (θ / ((n : ℝ) - h.length) + n / ((n : ℝ) - h.length) ^ 3) ∧
          ∀ e : Cell n, 0 < greedyP w h e →
            |Dlbl w (e :: h) s - Dlbl w h s| ≤ C * n / ((n : ℝ) - h.length) ^ 2 := by
  refine ⟨60 + 12 * |B|, by positivity, ?_⟩
  intro n _ w hw h hm hk θ hθ hg s
  have hn : 0 < n := by omega
  have hk' : h.length < n := by omega
  have hk1 : h.length + 1 < n := by omega
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hN2 : (2 : ℝ) ≤ (n : ℝ) - h.length := by
    have h2 : ((h.length + 2 : ℕ) : ℝ) ≤ n := by exact_mod_cast hk
    push_cast at h2
    linarith
  have hNn : (n : ℝ) - h.length ≤ n := by
    have h2 : (0 : ℝ) ≤ (h.length : ℝ) := Nat.cast_nonneg _
    linarith
  have hθ0 : 0 ≤ θ := le_trans (abs_nonneg _) (hg.2.2 s)
  have hB : 0 ≤ B :=
    le_trans (mul_nonneg hn'.le (hw.w_pos ⟨0, hn⟩ ⟨0, hn⟩).le) (hw.mul_mem hn ⟨0, hn⟩ ⟨0, hn⟩).2
  rw [abs_of_nonneg hB]
  have hκeq := dlbl_kappa_eq hk
  obtain ⟨hκ1, hκ4, hκ8⟩ := dlbl_kappa hN2 hκeq
  have hD0 : 0 ≤ Dlbl w h s :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => dlbl_T_nonneg hw h s i j
  have hD1 : Dlbl w h s ≤ 3 / 2 := by
    have h1 := (abs_le.mp (hg.2.2 s)).2
    have h2 := hw.lblWeight_le_one s
    linarith
  constructor
  · have hp := greedyP_sum_one hn w h
    have hE : ∑ e : Cell n, greedyP w h e * (Dlbl w (e :: h) s - Dlbl w h s) =
        ∑ i : Fin n, ∑ j : Fin n, dlbl_T w h s i j *
          ((q n h.length / q n (h.length + 1)) ^ 2 *
            (∑ e : Cell n, greedyP w h e * (ind (e.1 ≠ i) * ind (e.2 ≠ j))) - 1) := by
      refine Eq.trans ?_ (dlbl_exchange (greedyP w h) hp (dlbl_T w h s) _)
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [dlbl_Dlbl_cons w hk1 s e, dlbl_Dlbl_eq w h s]
    have hterm : ∀ i j : Fin n,
        |dlbl_T w h s i j * ((q n h.length / q n (h.length + 1)) ^ 2 *
            (∑ e : Cell n, greedyP w h e * (ind (e.1 ≠ i) * ind (e.2 ≠ j))) - 1)| ≤
          dlbl_T w h s i j *
            (4 * (8 * θ / ((n : ℝ) - h.length) +
              (2 * B + 1) * n / ((n : ℝ) - h.length) ^ 3)) := by
      intro i j
      rw [abs_mul, abs_of_nonneg (dlbl_T_nonneg hw h s i j)]
      by_cases hT : dlbl_T w h s i j = 0
      · rw [hT, zero_mul, zero_mul]
      · obtain ⟨-, hi, hj⟩ := dlbl_T_ne_zero hT
        refine mul_le_mul_of_nonneg_left ?_ (dlbl_T_nonneg hw h s i j)
        rw [dlbl_prob_avoid (greedyP w h) hp i j]
        exact dlbl_arith hN2 hNn hκeq (taken_row hw hm hk hθ hg i hi)
          (taken_col hw hm hk hθ hg j hj) (greedyP_nonneg w h (i, j))
          (greedyP_le hw hm hk hθ hg (i, j))
    rw [hE]
    calc |∑ i : Fin n, ∑ j : Fin n, dlbl_T w h s i j *
          ((q n h.length / q n (h.length + 1)) ^ 2 *
            (∑ e : Cell n, greedyP w h e * (ind (e.1 ≠ i) * ind (e.2 ≠ j))) - 1)|
        ≤ ∑ i : Fin n, ∑ j : Fin n, dlbl_T w h s i j *
            (4 * (8 * θ / ((n : ℝ) - h.length) +
              (2 * B + 1) * n / ((n : ℝ) - h.length) ^ 3)) := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
          exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => hterm i j)
      _ = Dlbl w h s * (4 * (8 * θ / ((n : ℝ) - h.length) +
              (2 * B + 1) * n / ((n : ℝ) - h.length) ^ 3)) := by
          rw [dlbl_Dlbl_eq, Finset.sum_mul]
          exact Finset.sum_congr rfl fun i _ => (Finset.sum_mul _ _ _).symm
      _ ≤ (60 + 12 * B) * (θ / ((n : ℝ) - h.length) + n / ((n : ℝ) - h.length) ^ 3) :=
          dlbl_final_drift hN2 hθ0 hB hn'.le hD1
  · intro e _
    rw [dlbl_Dlbl_cons w hk1 s e, dlbl_Dlbl_eq w h s]
    refine (dlbl_incr_aux (dlbl_T w h s) (B * n / ((n : ℝ) - h.length) ^ 2) _
      (dlbl_T_nonneg hw h s) hκ1 (dlbl_T_row_sum_le hw hk' s) (dlbl_T_col_sum_le hw hk' s)
      e.1 e.2).trans ?_
    rw [← dlbl_Dlbl_eq w h s]
    exact dlbl_final_incr hN2 hNn hB hκ8 hD0 hD1

end Greedy

end A322859
