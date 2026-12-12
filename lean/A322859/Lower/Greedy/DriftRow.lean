import A322859.Lower.Greedy.Basic

/-!
One-step estimates (12) of the notes for the degree `Drow` of a row (Section 4.2).

In a state `h` that is a matching with `k = h.length ≤ n - 2` cells and in which all tracked
degrees are within `θ ≤ 1/2` of their initial values:

* the conditional expected change of `Drow` at the next step is at most
  `C (θ/(n-k) + n/(n-k)³)` in absolute value (this is `C (E_k/(nq) + 1/(n²q³))`);
* every possible change is at most `C n/(n-k)²` in absolute value (this is `C/(nq²)`).

The constant `C` depends only on `b, B, γ`.
-/

namespace A322859

namespace Greedy

open Finset

section DrowHelpers

variable {n : ℕ} [LabelRule n] {w : Fin n → Fin n → ℝ} {b B γ : ℝ}

/-! ### Indicators -/

theorem drow_ind_and (p q : Prop) : ind (p ∧ q) = ind p * ind q := by
  by_cases hp : p
  · by_cases hq : q
    · rw [ind_of hp, ind_of hq, ind_of ⟨hp, hq⟩, mul_one]
    · rw [ind_of_not hq, ind_of_not (fun h => hq h.2), mul_zero]
  · rw [ind_of_not hp, ind_of_not (fun h => hp h.1), zero_mul]

/-! ### One more step: `q` and `q_s` -/

omit [LabelRule n] in
theorem drow_q_succ {k : ℕ} (hk : k < n) :
    q n (k + 1) = q n k * (1 - 1 / ((n : ℝ) - k)) := by
  have hk' : (k : ℝ) < n := by exact_mod_cast hk
  have hn : (n : ℝ) ≠ 0 := by
    have h0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    linarith
  have hN : (n : ℝ) - k ≠ 0 := by linarith
  unfold q
  push_cast
  field_simp
  ring

theorem drow_ql_succ (w : Fin n → Fin n → ℝ) (s : ℤ) (k : ℕ) (hn : 0 < n)
    (hql : ql w s k ≠ 0) :
    ql w s (k + 1) = ql w s k * (1 - lblWeight w s / ((n : ℝ) * ql w s k)) := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have h1 : ql w s (k + 1) = ql w s k - lblWeight w s / n := by
    unfold ql
    push_cast
    ring
  rw [h1]
  field_simp

omit [LabelRule n] in
/-- `n q = n - k`. -/
theorem drow_n_mul_q (hn : 0 < n) (k : ℕ) : (n : ℝ) * q n k = (n : ℝ) - k := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [q_eq hn]
  field_simp

/-- `n q_s ≥ n - k`. -/
theorem drow_n_mul_ql_ge (hw : WeightHyp n w b B γ) (hn : 0 < n) (s : ℤ) (k : ℕ) :
    (n : ℝ) - k ≤ (n : ℝ) * ql w s k := by
  rw [← drow_n_mul_q hn k]
  exact mul_le_mul_of_nonneg_left (q_le_ql hw s k) (Nat.cast_nonneg n)

/-- `β_s = λ_s / (n q_s) ∈ [0, 1/(n-k)]`. -/
theorem drow_beta_bounds (hw : WeightHyp n w b B γ) {k : ℕ} (hk : k < n) (s : ℤ) :
    0 ≤ lblWeight w s / ((n : ℝ) * ql w s k) ∧
      lblWeight w s / ((n : ℝ) * ql w s k) ≤ 1 / ((n : ℝ) - k) := by
  have hn : 0 < n := by omega
  have hk' : (k : ℝ) < n := by exact_mod_cast hk
  have hN : (0 : ℝ) < (n : ℝ) - k := by linarith
  have h1 := drow_n_mul_ql_ge hw hn s k
  have h2 : (0 : ℝ) < (n : ℝ) * ql w s k := lt_of_lt_of_le hN h1
  exact ⟨div_nonneg (hw.lblWeight_nonneg s) h2.le,
    div_le_div₀ zero_le_one (hw.lblWeight_le_one s) hN h1⟩

/-! ### The terms of `Drow` and their change in one step -/

/-- The term `T_j = w_ij I_col(j) I_lbl(s_j) / (q q_{s_j})` of `Drow w h i`. -/
noncomputable def drow_T (w : Fin n → Fin n → ℝ) (h : List (Cell n)) (i j : Fin n) : ℝ :=
  w i j * (ind (colFree h j) * ind (lblFree h (lbl (i, j))) /
    (q n h.length * ql w (lbl (i, j)) h.length))

/-- The factor `κ = 1 / ((1 - β)(1 - β_s))` by which a surviving term grows. -/
noncomputable def drow_kap (w : Fin n → Fin n → ℝ) (k : ℕ) (s : ℤ) : ℝ :=
  1 / ((1 - 1 / ((n : ℝ) - k)) * (1 - lblWeight w s / ((n : ℝ) * ql w s k)))

theorem drow_Drow_eq (w : Fin n → Fin n → ℝ) (h : List (Cell n)) (i : Fin n) :
    Drow w h i = ∑ j : Fin n, drow_T w h i j :=
  rfl

theorem drow_T_nonneg (hw : WeightHyp n w b B γ) {h : List (Cell n)} (hk : h.length < n)
    (i j : Fin n) : 0 ≤ drow_T w h i j := by
  unfold drow_T
  have hq := q_pos hk
  have hql := basic_ql_pos hw (lbl (i, j)) hk.le
  exact mul_nonneg (hw.w_pos i j).le
    (div_nonneg (mul_nonneg (basic_ind_nonneg _) (basic_ind_nonneg _)) (mul_pos hq hql).le)

theorem drow_T_of_not_free (w : Fin n → Fin n → ℝ) {h : List (Cell n)} {i j : Fin n}
    (hne : ¬(colFree h j ∧ lblFree h (lbl (i, j)))) : drow_T w h i j = 0 := by
  unfold drow_T
  by_cases h1 : colFree h j
  · have h2 : ¬lblFree h (lbl (i, j)) := fun h2 => hne ⟨h1, h2⟩
    rw [ind_of_not h2, mul_zero, zero_div, mul_zero]
  · rw [ind_of_not h1, zero_mul, zero_div, mul_zero]

/-- `T_j ≤ (B/n) / q² = B n / (n-k)²`. -/
theorem drow_T_le (hw : WeightHyp n w b B γ) {h : List (Cell n)} (hk : h.length < n)
    (i j : Fin n) : drow_T w h i j ≤ B * n / ((n : ℝ) - h.length) ^ 2 := by
  have hn : 0 < n := by omega
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hkn : (h.length : ℝ) < n := by exact_mod_cast hk
  have hN : (0 : ℝ) < (n : ℝ) - h.length := by linarith
  have hq := q_pos hk
  have hqq := q_le_ql hw (lbl (i, j)) h.length
  have hw0 := (hw.w_pos i j).le
  have hwB := hw.upper i j
  have hB : 0 ≤ B := le_trans (mul_nonneg hn'.le hw0) (hw.mul_mem hn i j).2
  have h1 : ind (colFree h j) * ind (lblFree h (lbl (i, j))) ≤ 1 := by
    calc ind (colFree h j) * ind (lblFree h (lbl (i, j))) ≤ 1 * 1 :=
          mul_le_mul (basic_ind_le_one _) (basic_ind_le_one _) (basic_ind_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  have h2 : q n h.length * q n h.length ≤ q n h.length * ql w (lbl (i, j)) h.length :=
    mul_le_mul_of_nonneg_left hqq hq.le
  have h3 : ind (colFree h j) * ind (lblFree h (lbl (i, j))) /
      (q n h.length * ql w (lbl (i, j)) h.length) ≤ 1 / (q n h.length * q n h.length) :=
    div_le_div₀ zero_le_one h1 (mul_pos hq hq) h2
  have h4 : (0 : ℝ) ≤ 1 / (q n h.length * q n h.length) := by positivity
  unfold drow_T
  calc w i j * (ind (colFree h j) * ind (lblFree h (lbl (i, j))) /
        (q n h.length * ql w (lbl (i, j)) h.length))
      ≤ w i j * (1 / (q n h.length * q n h.length)) := mul_le_mul_of_nonneg_left h3 hw0
    _ ≤ B / n * (1 / (q n h.length * q n h.length)) := mul_le_mul_of_nonneg_right hwB h4
    _ = B * n / ((n : ℝ) - h.length) ^ 2 := by
        rw [q_eq hn]
        field_simp

/-- The value of `Drow` after the cell `e` is chosen: the term `T_j` is multiplied by `κ_j`
if neither the column `j` nor the label `s_j` is taken by `e`, and vanishes otherwise. -/
theorem drow_step (hw : WeightHyp n w b B γ) {h : List (Cell n)} (hk : h.length + 2 ≤ n)
    (e : Cell n) (i : Fin n) :
    Drow w (e :: h) i = ∑ j : Fin n, drow_T w h i j *
      (drow_kap w h.length (lbl (i, j)) * (ind (e.2 ≠ j) * ind (lbl e ≠ lbl (i, j)))) := by
  have hk' : h.length < n := by omega
  have hn : 0 < n := by omega
  unfold Drow drow_T drow_kap
  refine Finset.sum_congr rfl fun j _ => ?_
  have hqs := basic_ql_pos hw (lbl (i, j)) hk'.le
  have e1 : ind (colFree (e :: h) j) = ind (e.2 ≠ j) * ind (colFree h j) := by
    rw [colFree_cons, drow_ind_and]
  have e2 : ind (lblFree (e :: h) (lbl (i, j))) =
      ind (lbl e ≠ lbl (i, j)) * ind (lblFree h (lbl (i, j))) := by
    rw [lblFree_cons, drow_ind_and]
  have hden : q n (h.length + 1) * ql w (lbl (i, j)) (h.length + 1) =
      q n h.length * ql w (lbl (i, j)) h.length *
        ((1 - 1 / ((n : ℝ) - h.length)) *
          (1 - lblWeight w (lbl (i, j)) / ((n : ℝ) * ql w (lbl (i, j)) h.length))) := by
    rw [drow_q_succ hk', drow_ql_succ w _ _ hn hqs.ne']
    ring
  have gen : ∀ x I1 I2 I3 I4 A D : ℝ,
      x * (I1 * I2 * (I3 * I4) / (A * D)) = x * (I2 * I4 / A) * (1 / D * (I1 * I3)) := by
    intros
    ring
  rw [e1, e2, List.length_cons, hden]
  exact gen _ _ _ _ _ _ _

/-- The increment of `Drow` when the cell `e` is chosen. -/
theorem drow_incr_eq (hw : WeightHyp n w b B γ) {h : List (Cell n)} (hk : h.length + 2 ≤ n)
    (e : Cell n) (i : Fin n) :
    Drow w (e :: h) i - Drow w h i = ∑ j : Fin n, drow_T w h i j *
      (drow_kap w h.length (lbl (i, j)) * (ind (e.2 ≠ j) * ind (lbl e ≠ lbl (i, j))) - 1) := by
  rw [drow_step hw hk e i, drow_Drow_eq w h i, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

/-! ### The factor `κ` -/

theorem drow_kap_aux {N βs : ℝ} (hN : 2 ≤ N) (h0 : 0 ≤ βs) (h1 : βs ≤ 1 / N) :
    0 < (1 - 1 / N) * (1 - βs) ∧ 1 ≤ 1 / ((1 - 1 / N) * (1 - βs)) ∧
      1 / ((1 - 1 / N) * (1 - βs)) ≤ 4 ∧ 1 / ((1 - 1 / N) * (1 - βs)) - 1 ≤ 8 / N := by
  have hNpos : (0 : ℝ) < N := by linarith
  have hβ0 : (0 : ℝ) < 1 / N := by positivity
  have hβ1 : 1 / N ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hN
  have h8 : 8 / N = 8 * (1 / N) := by ring
  rw [h8]
  generalize 1 / N = β at *
  have hD0 : 0 < (1 - β) * (1 - βs) := mul_pos (by linarith) (by linarith)
  have hD1 : (1 - β) * (1 - βs) ≤ 1 := by nlinarith
  have hD2 : (1 - β) ^ 2 ≤ (1 - β) * (1 - βs) := by nlinarith
  have hD4 : 1 ≤ 4 * ((1 - β) * (1 - βs)) := by nlinarith
  have h3 : 1 ≤ (1 + 8 * β) * (1 - β) ^ 2 := by
    nlinarith [mul_nonneg hβ0.le (sq_nonneg (β - 1 / 2)),
      mul_nonneg hβ0.le (by linarith : (0 : ℝ) ≤ 4 - 7 * β)]
  have h4 : 1 ≤ (1 + 8 * β) * ((1 - β) * (1 - βs)) :=
    h3.trans (mul_le_mul_of_nonneg_left hD2 (by linarith))
  refine ⟨hD0, one_le_one_div hD0 hD1, ?_, ?_⟩
  · rw [div_le_iff₀ hD0]
    exact hD4
  · have h5 : 1 / ((1 - β) * (1 - βs)) ≤ 1 + 8 * β := by
      rw [div_le_iff₀ hD0]
      exact h4
    linarith

/-- `κ (1-β)(1-β_s) = 1`, `1 ≤ κ ≤ 4` and `κ - 1 ≤ 8/(n-k)`. -/
theorem drow_kap_bounds (hw : WeightHyp n w b B γ) {k : ℕ} (hk : k + 2 ≤ n) (s : ℤ) :
    drow_kap w k s *
        ((1 - 1 / ((n : ℝ) - k)) * (1 - lblWeight w s / ((n : ℝ) * ql w s k))) = 1 ∧
      1 ≤ drow_kap w k s ∧ drow_kap w k s ≤ 4 ∧ drow_kap w k s - 1 ≤ 8 / ((n : ℝ) - k) := by
  have hk' : k < n := by omega
  have hkn : ((k + 2 : ℕ) : ℝ) ≤ n := by exact_mod_cast hk
  have hN : (2 : ℝ) ≤ (n : ℝ) - k := by
    push_cast at hkn
    linarith
  obtain ⟨hb0, hb1⟩ := drow_beta_bounds hw hk' s
  obtain ⟨h1, h2, h3, h4⟩ := drow_kap_aux hN hb0 hb1
  exact ⟨one_div_mul_cancel h1.ne', h2, h3, h4⟩

/-! ### Real-number estimates for single terms -/

/-- The estimate for the expected change of one term. -/
theorem drow_drift_aux {N βs κ a a' p θ M : ℝ} (hN : 2 ≤ N) (hκ0 : 0 ≤ κ) (hκ4 : κ ≤ 4)
    (hκ : κ * ((1 - 1 / N) * (1 - βs)) = 1) (h0 : 0 ≤ βs) (h1 : βs ≤ 1 / N)
    (ha : |a - 1 / N| ≤ 4 * θ / N) (ha' : |a' - βs| ≤ 4 * θ / N) (hp0 : 0 ≤ p) (hpM : p ≤ M) :
    |κ * (1 - a - a' + p) - 1| ≤ 4 * (8 * θ / N + M + 1 / N ^ 2) := by
  have hNpos : (0 : ℝ) < N := by linarith
  have heq : κ * (1 - a - a' + p) - 1 =
      κ * ((1 / N - a) + (βs - a') + (p - βs * (1 / N))) := by
    have h2 : κ * (1 - a - a' + p) - 1 =
        κ * (1 - a - a' + p) - κ * ((1 - 1 / N) * (1 - βs)) := by rw [hκ]
    rw [h2]
    ring
  have hb : |(1 / N - a) + (βs - a') + (p - βs * (1 / N))| ≤ 8 * θ / N + M + 1 / N ^ 2 := by
    have h2 := abs_le.mp ha
    have h3 := abs_le.mp ha'
    have h4 : 0 ≤ βs * (1 / N) := mul_nonneg h0 (by positivity)
    have h5 : βs * (1 / N) ≤ 1 / N ^ 2 := by
      calc βs * (1 / N) ≤ 1 / N * (1 / N) := mul_le_mul_of_nonneg_right h1 (by positivity)
        _ = 1 / N ^ 2 := by ring
    have h6 : 8 * θ / N = 4 * θ / N + 4 * θ / N := by ring
    rw [abs_le]
    constructor <;> linarith [h2.1, h2.2, h3.1, h3.2]
  have hnn : 0 ≤ 8 * θ / N + M + 1 / N ^ 2 := le_trans (abs_nonneg _) hb
  rw [heq, abs_mul, abs_of_nonneg hκ0]
  calc κ * |(1 / N - a) + (βs - a') + (p - βs * (1 / N))|
      ≤ κ * (8 * θ / N + M + 1 / N ^ 2) := mul_le_mul_of_nonneg_left hb hκ0
    _ ≤ 4 * (8 * θ / N + M + 1 / N ^ 2) := mul_le_mul_of_nonneg_right hκ4 hnn

/-- The estimate for the change of one term: a surviving term grows by a factor at most
`1 + 8/N`, a killed term is lost. -/
theorem drow_incr_term {T κ N : ℝ} (hT : 0 ≤ T) (hκ1 : 1 ≤ κ) (hκ8 : κ - 1 ≤ 8 / N)
    (hN : 0 < N) (p1 p2 : Prop) :
    -(T * ind p1 + T * ind p2) ≤ T * (κ * (ind (¬p1) * ind (¬p2)) - 1) ∧
      T * (κ * (ind (¬p1) * ind (¬p2)) - 1) ≤ T * (8 / N) := by
  have h8 : 0 ≤ T * (8 / N) := by positivity
  by_cases h1 : p1
  · rw [ind_of h1, ind_of_not (not_not.mpr h1)]
    have h2 : 0 ≤ T * ind p2 := mul_nonneg hT (basic_ind_nonneg p2)
    have h3 : T * (κ * (0 * ind (¬p2)) - 1) = -T := by ring
    rw [h3]
    constructor <;> linarith
  · by_cases h2 : p2
    · rw [ind_of h2, ind_of_not (not_not.mpr h2), ind_of_not h1]
      have h3 : T * (κ * (ind (¬p1) * 0) - 1) = -T := by ring
      rw [h3]
      constructor <;> linarith
    · rw [ind_of_not h1, ind_of_not h2, ind_of h1, ind_of h2]
      have h3 : T * (κ * (1 * 1) - 1) = T * (κ - 1) := by ring
      rw [h3]
      constructor
      · have h4 : 0 ≤ T * (κ - 1) := mul_nonneg hT (by linarith)
        linarith
      · exact mul_le_mul_of_nonneg_left hκ8 hT

omit [LabelRule n] in
/-- A sum in which at most one term survives is bounded by a bound for the single terms. -/
theorem drow_sum_single_le {f : Fin n → ℝ} {M : ℝ} (hM : 0 ≤ M) (hf : ∀ j, f j ≤ M)
    (p : Fin n → Prop) (hp : ∀ j j', p j → p j' → j = j') :
    ∑ j : Fin n, f j * ind (p j) ≤ M := by
  by_cases hex : ∃ j0, p j0
  · obtain ⟨j0, hj0⟩ := hex
    rw [Finset.sum_eq_single j0]
    · rw [ind_of hj0, mul_one]
      exact hf j0
    · intro j _ hne
      rw [ind_of_not (fun hj => hne (hp j j0 hj hj0)), mul_zero]
    · intro hnm
      exact absurd (Finset.mem_univ j0) hnm
  · rw [Finset.sum_eq_zero]
    · exact hM
    · intro j _
      rw [ind_of_not (fun hj => hex ⟨j, hj⟩), mul_zero]

/-! ### The probability that neither the column nor the label of a term is taken -/

/-- Inclusion–exclusion: the probability that the next cell takes neither the column `j` nor
the label of `(i, j)`.  The only cell in the column `j` with the label of `(i, j)` is `(i, j)`
itself. -/
theorem drow_incl_excl (hn : 0 < n) (w : Fin n → Fin n → ℝ) (h : List (Cell n)) (i j : Fin n) :
    ∑ e : Cell n, greedyP w h e * (ind (e.2 ≠ j) * ind (lbl e ≠ lbl (i, j))) =
      1 - ∑ i' : Fin n, greedyP w h (i', j)
        - ∑ e : Cell n, (if lbl e = lbl (i, j) then greedyP w h e else 0)
        + greedyP w h (i, j) := by
  have h1 : ∀ e : Cell n, greedyP w h e * (ind (e.2 ≠ j) * ind (lbl e ≠ lbl (i, j))) =
      greedyP w h e - (if e.2 = j then greedyP w h e else 0)
        - (if lbl e = lbl (i, j) then greedyP w h e else 0)
        + (if e = (i, j) then greedyP w h e else 0) := by
    intro e
    by_cases h2 : e.2 = j
    · have hA : ind (e.2 ≠ j) = 0 := ind_of_not (not_not.mpr h2)
      by_cases h3 : lbl e = lbl (i, j)
      · have h4 : e = (i, j) := by
          obtain ⟨a, c⟩ := e
          have h5 : c = j := h2
          subst h5
          have h6 : a = i := lbl_injective_left c h3
          rw [h6]
        rw [hA, ite_eq_left h2, ite_eq_left h3, ite_eq_left h4]
        ring
      · have h4 : ¬(e = (i, j)) := fun h4 => h3 (by rw [h4])
        rw [hA, ite_eq_left h2, ite_eq_right h3, ite_eq_right h4]
        ring
    · have hA : ind (e.2 ≠ j) = 1 := ind_of h2
      have h4 : ¬(e = (i, j)) := fun h4 => h2 (by rw [h4])
      by_cases h3 : lbl e = lbl (i, j)
      · have hB : ind (lbl e ≠ lbl (i, j)) = 0 := ind_of_not (not_not.mpr h3)
        rw [hA, hB, ite_eq_right h2, ite_eq_left h3, ite_eq_right h4]
        ring
      · have hB : ind (lbl e ≠ lbl (i, j)) = 1 := ind_of h3
        rw [hA, hB, ite_eq_right h2, ite_eq_right h3, ite_eq_right h4]
        ring
  have h2 : ∑ e : Cell n, (if e.2 = j then greedyP w h e else 0) =
      ∑ i' : Fin n, greedyP w h (i', j) := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i' _ => ?_
    simp
  have h3 : ∑ e : Cell n, (if e = (i, j) then greedyP w h e else 0) = greedyP w h (i, j) := by
    simp
  rw [Finset.sum_congr rfl (fun e _ => h1 e), Finset.sum_add_distrib, Finset.sum_sub_distrib,
    Finset.sum_sub_distrib, greedyP_sum_one hn, h2, h3]

/-! ### The two estimates -/

/-- Every possible change of `Drow` is at most `(12 + 2B) n / (n-k)²`. -/
theorem drow_incr_bound (hw : WeightHyp n w b B γ) {h : List (Cell n)} (hk : h.length + 2 ≤ n)
    {θ : ℝ} (hθ : θ ≤ 1 / 2) (hg : Good w h θ) (i : Fin n) (e : Cell n) :
    |Drow w (e :: h) i - Drow w h i| ≤ (12 + 2 * B) * n / ((n : ℝ) - h.length) ^ 2 := by
  have hk' : h.length < n := by omega
  have hn : 0 < n := by omega
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hkn : ((h.length + 2 : ℕ) : ℝ) ≤ n := by exact_mod_cast hk
  have hN2 : (2 : ℝ) ≤ (n : ℝ) - h.length := by
    push_cast at hkn
    linarith
  have hNpos : (0 : ℝ) < (n : ℝ) - h.length := by linarith
  have hNn : (n : ℝ) - h.length ≤ n := by
    have h0 : (0 : ℝ) ≤ h.length := Nat.cast_nonneg _
    linarith
  have hB : 0 ≤ B := le_trans (mul_nonneg hn'.le (hw.w_pos i i).le) (hw.mul_mem hn i i).2
  have hD : Drow w h i ≤ 3 / 2 := by
    have h1 := (abs_le.mp (hg.1 i)).2
    linarith
  have hT0 : ∀ j, 0 ≤ drow_T w h i j := fun j => drow_T_nonneg hw hk' i j
  have hTM : ∀ j, drow_T w h i j ≤ B * n / ((n : ℝ) - h.length) ^ 2 :=
    fun j => drow_T_le hw hk' i j
  have hM0 : 0 ≤ B * n / ((n : ℝ) - h.length) ^ 2 := by positivity
  have hterm : ∀ j : Fin n,
      -(drow_T w h i j * ind (e.2 = j) + drow_T w h i j * ind (lbl e = lbl (i, j))) ≤
          drow_T w h i j * (drow_kap w h.length (lbl (i, j)) *
            (ind (e.2 ≠ j) * ind (lbl e ≠ lbl (i, j))) - 1) ∧
        drow_T w h i j * (drow_kap w h.length (lbl (i, j)) *
            (ind (e.2 ≠ j) * ind (lbl e ≠ lbl (i, j))) - 1) ≤
          drow_T w h i j * (8 / ((n : ℝ) - h.length)) := by
    intro j
    obtain ⟨_, hκ1, _, hκ8⟩ := drow_kap_bounds hw hk (lbl (i, j))
    exact drow_incr_term (hT0 j) hκ1 hκ8 hNpos (e.2 = j) (lbl e = lbl (i, j))
  have hs1 : ∑ j : Fin n, drow_T w h i j * ind (e.2 = j) ≤
      B * n / ((n : ℝ) - h.length) ^ 2 :=
    drow_sum_single_le hM0 hTM (fun j => e.2 = j) (fun j j' h1 h2 => h1.symm.trans h2)
  have hs2 : ∑ j : Fin n, drow_T w h i j * ind (lbl e = lbl (i, j)) ≤
      B * n / ((n : ℝ) - h.length) ^ 2 :=
    drow_sum_single_le hM0 hTM (fun j => lbl e = lbl (i, j))
      (fun j j' h1 h2 => lbl_injective_right i (h1.symm.trans h2))
  have hlow : -(2 * (B * n / ((n : ℝ) - h.length) ^ 2)) ≤
      ∑ j : Fin n, drow_T w h i j * (drow_kap w h.length (lbl (i, j)) *
        (ind (e.2 ≠ j) * ind (lbl e ≠ lbl (i, j))) - 1) := by
    calc -(2 * (B * n / ((n : ℝ) - h.length) ^ 2))
        ≤ -(∑ j : Fin n, drow_T w h i j * ind (e.2 = j) +
            ∑ j : Fin n, drow_T w h i j * ind (lbl e = lbl (i, j))) := by linarith
      _ = ∑ j : Fin n,
            -(drow_T w h i j * ind (e.2 = j) + drow_T w h i j * ind (lbl e = lbl (i, j))) := by
          rw [← Finset.sum_add_distrib, Finset.sum_neg_distrib]
      _ ≤ _ := Finset.sum_le_sum fun j _ => (hterm j).1
  have hupp : ∑ j : Fin n, drow_T w h i j * (drow_kap w h.length (lbl (i, j)) *
        (ind (e.2 ≠ j) * ind (lbl e ≠ lbl (i, j))) - 1) ≤ 12 / ((n : ℝ) - h.length) := by
    calc ∑ j : Fin n, drow_T w h i j * (drow_kap w h.length (lbl (i, j)) *
          (ind (e.2 ≠ j) * ind (lbl e ≠ lbl (i, j))) - 1)
        ≤ ∑ j : Fin n, drow_T w h i j * (8 / ((n : ℝ) - h.length)) :=
          Finset.sum_le_sum fun j _ => (hterm j).2
      _ = Drow w h i * (8 / ((n : ℝ) - h.length)) := by
          rw [drow_Drow_eq, Finset.sum_mul]
      _ ≤ 3 / 2 * (8 / ((n : ℝ) - h.length)) :=
          mul_le_mul_of_nonneg_right hD (by positivity)
      _ = 12 / ((n : ℝ) - h.length) := by ring
  have h12 : 12 / ((n : ℝ) - h.length) ≤ 12 * n / ((n : ℝ) - h.length) ^ 2 := by
    rw [div_le_div_iff₀ hNpos (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right hNn hNpos.le]
  have hfin : (12 + 2 * B) * n / ((n : ℝ) - h.length) ^ 2 =
      12 * n / ((n : ℝ) - h.length) ^ 2 + 2 * (B * n / ((n : ℝ) - h.length) ^ 2) := by ring
  have h120 : (0 : ℝ) ≤ 12 * n / ((n : ℝ) - h.length) ^ 2 := by positivity
  rw [drow_incr_eq hw hk e i, abs_le, hfin]
  constructor <;> linarith

/-- The expected change of `Drow` is at most `6 (8θ/N + 2Bn/N³ + 1/N²)`, `N = n - k`. -/
theorem drow_drift_bound (hw : WeightHyp n w b B γ) {h : List (Cell n)} (hm : IsMatching h)
    (hk : h.length + 2 ≤ n) {θ : ℝ} (hθ : θ ≤ 1 / 2) (hg : Good w h θ) (i : Fin n) :
    |∑ e : Cell n, greedyP w h e * (Drow w (e :: h) i - Drow w h i)| ≤
      6 * (8 * θ / ((n : ℝ) - h.length) + 2 * B * n / ((n : ℝ) - h.length) ^ 3 +
        1 / ((n : ℝ) - h.length) ^ 2) := by
  have hk' : h.length < n := by omega
  have hn : 0 < n := by omega
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hkn : ((h.length + 2 : ℕ) : ℝ) ≤ n := by exact_mod_cast hk
  have hN2 : (2 : ℝ) ≤ (n : ℝ) - h.length := by
    push_cast at hkn
    linarith
  have hNpos : (0 : ℝ) < (n : ℝ) - h.length := by linarith
  have hθ0 : 0 ≤ θ := le_trans (abs_nonneg _) (hg.1 i)
  have hB : 0 ≤ B := le_trans (mul_nonneg hn'.le (hw.w_pos i i).le) (hw.mul_mem hn i i).2
  have hD : Drow w h i ≤ 3 / 2 := by
    have h1 := (abs_le.mp (hg.1 i)).2
    linarith
  have hT0 : ∀ j, 0 ≤ drow_T w h i j := fun j => drow_T_nonneg hw hk' i j
  have hrw : ∑ e : Cell n, greedyP w h e * (Drow w (e :: h) i - Drow w h i) =
      ∑ j : Fin n, drow_T w h i j * (drow_kap w h.length (lbl (i, j)) *
        (∑ e : Cell n, greedyP w h e * (ind (e.2 ≠ j) * ind (lbl e ≠ lbl (i, j)))) - 1) := by
    calc ∑ e : Cell n, greedyP w h e * (Drow w (e :: h) i - Drow w h i)
        = ∑ e : Cell n, ∑ j : Fin n, greedyP w h e * (drow_T w h i j *
            (drow_kap w h.length (lbl (i, j)) *
              (ind (e.2 ≠ j) * ind (lbl e ≠ lbl (i, j))) - 1)) := by
          refine Finset.sum_congr rfl fun e _ => ?_
          rw [drow_incr_eq hw hk e i, Finset.mul_sum]
      _ = ∑ j : Fin n, ∑ e : Cell n, greedyP w h e * (drow_T w h i j *
            (drow_kap w h.length (lbl (i, j)) *
              (ind (e.2 ≠ j) * ind (lbl e ≠ lbl (i, j))) - 1)) := Finset.sum_comm
      _ = _ := by
          refine Finset.sum_congr rfl fun j _ => ?_
          have h1 : ∀ e : Cell n, greedyP w h e * (drow_T w h i j *
              (drow_kap w h.length (lbl (i, j)) *
                (ind (e.2 ≠ j) * ind (lbl e ≠ lbl (i, j))) - 1)) =
              drow_T w h i j * drow_kap w h.length (lbl (i, j)) *
                (greedyP w h e * (ind (e.2 ≠ j) * ind (lbl e ≠ lbl (i, j)))) -
              drow_T w h i j * greedyP w h e := fun e => by ring
          rw [Finset.sum_congr rfl (fun e _ => h1 e), Finset.sum_sub_distrib, ← Finset.mul_sum,
            ← Finset.mul_sum, greedyP_sum_one hn]
          ring
  have hc0 : 0 ≤ 4 * (8 * θ / ((n : ℝ) - h.length) + 2 * B * n / ((n : ℝ) - h.length) ^ 3 +
      1 / ((n : ℝ) - h.length) ^ 2) := by positivity
  have hterm : ∀ j : Fin n, |drow_T w h i j * (drow_kap w h.length (lbl (i, j)) *
        (∑ e : Cell n, greedyP w h e * (ind (e.2 ≠ j) * ind (lbl e ≠ lbl (i, j)))) - 1)| ≤
      drow_T w h i j * (4 * (8 * θ / ((n : ℝ) - h.length) +
        2 * B * n / ((n : ℝ) - h.length) ^ 3 + 1 / ((n : ℝ) - h.length) ^ 2)) := by
    intro j
    by_cases hf : colFree h j ∧ lblFree h (lbl (i, j))
    · obtain ⟨hκe, hκ1, hκ4, _⟩ := drow_kap_bounds hw hk (lbl (i, j))
      obtain ⟨hb0, hb1⟩ := drow_beta_bounds hw hk' (lbl (i, j))
      have hnql := drow_n_mul_ql_ge hw hn (lbl (i, j)) h.length
      have ha := taken_col hw hm hk hθ hg j hf.1
      have ha' : |∑ e : Cell n, (if lbl e = lbl (i, j) then greedyP w h e else 0)
          - lblWeight w (lbl (i, j)) / ((n : ℝ) * ql w (lbl (i, j)) h.length)| ≤
          4 * θ / ((n : ℝ) - h.length) :=
        (taken_lbl hw hm hk hθ hg (lbl (i, j)) hf.2).trans
          (div_le_div_of_nonneg_left (by positivity) hNpos hnql)
      rw [abs_mul, abs_of_nonneg (hT0 j), drow_incl_excl hn w h i j]
      exact mul_le_mul_of_nonneg_left
        (drow_drift_aux hN2 (by linarith) hκ4 hκe hb0 hb1 ha ha' (greedyP_nonneg w h (i, j))
          (greedyP_le hw hm hk hθ hg (i, j))) (hT0 j)
    · simp [drow_T_of_not_free w hf]
  rw [hrw]
  calc |∑ j : Fin n, drow_T w h i j * (drow_kap w h.length (lbl (i, j)) *
        (∑ e : Cell n, greedyP w h e * (ind (e.2 ≠ j) * ind (lbl e ≠ lbl (i, j)))) - 1)|
      ≤ ∑ j : Fin n, |drow_T w h i j * (drow_kap w h.length (lbl (i, j)) *
          (∑ e : Cell n, greedyP w h e * (ind (e.2 ≠ j) * ind (lbl e ≠ lbl (i, j)))) - 1)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j : Fin n, drow_T w h i j * (4 * (8 * θ / ((n : ℝ) - h.length) +
          2 * B * n / ((n : ℝ) - h.length) ^ 3 + 1 / ((n : ℝ) - h.length) ^ 2)) :=
        Finset.sum_le_sum fun j _ => hterm j
    _ = Drow w h i * (4 * (8 * θ / ((n : ℝ) - h.length) +
          2 * B * n / ((n : ℝ) - h.length) ^ 3 + 1 / ((n : ℝ) - h.length) ^ 2)) := by
        rw [drow_Drow_eq, Finset.sum_mul]
    _ ≤ 3 / 2 * (4 * (8 * θ / ((n : ℝ) - h.length) +
          2 * B * n / ((n : ℝ) - h.length) ^ 3 + 1 / ((n : ℝ) - h.length) ^ 2)) :=
        mul_le_mul_of_nonneg_right hD hc0
    _ = 6 * (8 * θ / ((n : ℝ) - h.length) + 2 * B * n / ((n : ℝ) - h.length) ^ 3 +
          1 / ((n : ℝ) - h.length) ^ 2) := by ring

end DrowHelpers

theorem drift_Drow (b B γ : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℕ) [LabelRule n] (w : Fin n → Fin n → ℝ), WeightHyp n w b B γ →
      ∀ h : List (Cell n), IsMatching h → h.length + 2 ≤ n →
      ∀ θ : ℝ, θ ≤ 1 / 2 → Good w h θ → ∀ i : Fin n,
        |∑ e : Cell n, greedyP w h e * (Drow w (e :: h) i - Drow w h i)| ≤
            C * (θ / ((n : ℝ) - h.length) + n / ((n : ℝ) - h.length) ^ 3) ∧
          ∀ e : Cell n, 0 < greedyP w h e →
            |Drow w (e :: h) i - Drow w h i| ≤ C * n / ((n : ℝ) - h.length) ^ 2 := by
  refine ⟨60 + 12 * |B|, by positivity, ?_⟩
  intro n _ w hw h hm hk θ hθ hg i
  have hn : 0 < n := by omega
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hkn : ((h.length + 2 : ℕ) : ℝ) ≤ n := by exact_mod_cast hk
  have hN2 : (2 : ℝ) ≤ (n : ℝ) - h.length := by
    push_cast at hkn
    linarith
  have hNpos : (0 : ℝ) < (n : ℝ) - h.length := by linarith
  have hNn : (n : ℝ) - h.length ≤ n := by
    have h0 : (0 : ℝ) ≤ h.length := Nat.cast_nonneg _
    linarith
  have hθ0 : 0 ≤ θ := le_trans (abs_nonneg _) (hg.1 i)
  have hB : 0 ≤ B := le_trans (mul_nonneg hn'.le (hw.w_pos i i).le) (hw.mul_mem hn i i).2
  rw [abs_of_nonneg hB]
  constructor
  · refine (drow_drift_bound hw hm hk hθ hg i).trans ?_
    have hx : 0 ≤ θ / ((n : ℝ) - h.length) := by positivity
    have hy : 0 ≤ (n : ℝ) / ((n : ℝ) - h.length) ^ 3 := by positivity
    have hz : 1 / ((n : ℝ) - h.length) ^ 2 ≤ (n : ℝ) / ((n : ℝ) - h.length) ^ 3 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_right hNn (sq_nonneg ((n : ℝ) - h.length))]
    have e1 : 8 * θ / ((n : ℝ) - h.length) = 8 * (θ / ((n : ℝ) - h.length)) := by ring
    have e2 : 2 * B * n / ((n : ℝ) - h.length) ^ 3 =
        2 * B * ((n : ℝ) / ((n : ℝ) - h.length) ^ 3) := by ring
    rw [e1, e2]
    nlinarith [mul_nonneg hB hx, mul_nonneg hB hy]
  · intro e _
    refine (drow_incr_bound hw hk hθ hg i e).trans ?_
    exact div_le_div_of_nonneg_right (by nlinarith [mul_nonneg hB hn'.le]) (by positivity)

end Greedy

end A322859
