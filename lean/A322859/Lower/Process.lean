import Mathlib

/-!
Finite-horizon stochastic processes on a finite alphabet, and the Azuma–Hoeffding inequality
(notes, Section 4.3, inequality (13)).

A `TreeProcess α` gives, for every history `h : List α` (most recent choice FIRST), a
probability vector `p h` on `α` for the next choice.  `expect m h F` is the expected value of
`F` evaluated at the history reached after `m` further steps from `h`, and `prob m h A` the
probability that this history lies in `A`.  Everything is a finite sum; no measure theory.

Main results:
* basic properties of `expect` and `prob` (monotonicity, union bound, marginalisation);
* `prob_mono_of_support`: only histories of the right length and positive path probability
  matter;
* `prob_le_card_mul`: an event all of whose paths have probability at most `c` has
  probability at most `(number of paths) * c`;
* `azuma`: the Azuma–Hoeffding tail bound for sums of bounded martingale differences.
-/

namespace A322859

/-- A finite-horizon stochastic process on the finite alphabet `α`: `p h a` is the probability
of choosing `a` next after the history `h` (most recent choice first). -/
structure TreeProcess (α : Type*) [Fintype α] where
  p : List α → α → ℝ
  nonneg : ∀ h a, 0 ≤ p h a
  sum_one : ∀ h, ∑ a, p h a = 1

namespace TreeProcess

variable {α : Type*} [Fintype α] (P : TreeProcess α)

/-- `expect m h F`: the expected value of `F` at the history after `m` more steps from `h`. -/
noncomputable def expect : ℕ → List α → (List α → ℝ) → ℝ
  | 0, h, F => F h
  | m + 1, h, F => ∑ a, P.p h a * expect m (a :: h) F

/-- `prob m h A`: the probability that the history after `m` more steps from `h` lies in `A`. -/
noncomputable def prob (m : ℕ) (h : List α) (A : Set (List α)) : ℝ :=
  P.expect m h (A.indicator fun _ => 1)

/-- The probability of the path `l` (a history, most recent first) started from `[]`. -/
noncomputable def pathProb : List α → ℝ
  | [] => 1
  | a :: h => P.p h a * pathProb h

/-- `sumLast ξ m l = ξ l + ξ l.tail + … ` (`m` terms): the sum of the increments `ξ` over the
last `m` steps of the history `l`. -/
def sumLast (ξ : List α → ℝ) : ℕ → List α → ℝ
  | 0, _ => 0
  | m + 1, l => ξ l + sumLast ξ m l.tail

/-! ### Expectation -/

theorem expect_zero' (h : List α) (F : List α → ℝ) : P.expect 0 h F = F h := rfl

theorem expect_succ' (m : ℕ) (h : List α) (F : List α → ℝ) :
    P.expect (m + 1) h F = ∑ a, P.p h a * P.expect m (a :: h) F := rfl

theorem expect_const (m : ℕ) (h : List α) (c : ℝ) : P.expect m h (fun _ => c) = c := by
  induction m generalizing h with
  | zero => rfl
  | succ m ih =>
    rw [expect_succ']
    simp only [ih]
    rw [← Finset.sum_mul, P.sum_one, one_mul]

theorem expect_add (m : ℕ) (h : List α) (F G : List α → ℝ) :
    P.expect m h (fun l => F l + G l) = P.expect m h F + P.expect m h G := by
  induction m generalizing h with
  | zero => rfl
  | succ m ih =>
    rw [expect_succ', expect_succ', expect_succ', ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [ih, mul_add]

theorem expect_const_mul (m : ℕ) (h : List α) (c : ℝ) (F : List α → ℝ) :
    P.expect m h (fun l => c * F l) = c * P.expect m h F := by
  induction m generalizing h with
  | zero => rfl
  | succ m ih =>
    rw [expect_succ', expect_succ', Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [ih]
    ring

theorem expect_mono (m : ℕ) (h : List α) {F G : List α → ℝ} (hFG : ∀ l, F l ≤ G l) :
    P.expect m h F ≤ P.expect m h G := by
  induction m generalizing h with
  | zero => exact hFG h
  | succ m ih =>
    rw [expect_succ', expect_succ']
    exact Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (ih _) (P.nonneg h a)

/-- `expect m h F` only depends on the values of `F` on the extensions of `h` by `m` choices. -/
theorem expect_congr (m : ℕ) (h : List α) {F G : List α → ℝ}
    (hFG : ∀ l' : List α, l'.length = m → F (l' ++ h) = G (l' ++ h)) :
    P.expect m h F = P.expect m h G := by
  induction m generalizing h with
  | zero =>
    have h1 := hFG [] rfl
    simp only [List.nil_append] at h1
    exact h1
  | succ m ih =>
    rw [expect_succ', expect_succ']
    refine Finset.sum_congr rfl fun a _ => ?_
    congr 1
    apply ih
    intro l' hl'
    have h1 := hFG (l' ++ [a]) (by simp [hl'])
    simpa using h1

/-- Tower property: run `k` steps, then `j` more. -/
theorem expect_add_steps (k j : ℕ) (h : List α) (F : List α → ℝ) :
    P.expect (k + j) h F = P.expect k h (fun l => P.expect j l F) := by
  induction k generalizing h with
  | zero => rw [Nat.zero_add]; rfl
  | succ k ih =>
    rw [show k + 1 + j = (k + j) + 1 by omega, expect_succ', expect_succ']
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [ih]

/-! ### Probability -/

theorem prob_zero' (h : List α) (A : Set (List α)) :
    P.prob 0 h A = A.indicator (fun _ => (1 : ℝ)) h := rfl

theorem prob_succ' (m : ℕ) (h : List α) (A : Set (List α)) :
    P.prob (m + 1) h A = ∑ a, P.p h a * P.prob m (a :: h) A := rfl

theorem prob_nonneg (m : ℕ) (h : List α) (A : Set (List α)) : 0 ≤ P.prob m h A := by
  have h1 := P.expect_mono m h (F := fun _ => (0 : ℝ)) (G := A.indicator fun _ => (1 : ℝ))
    (fun l => Set.indicator_nonneg (fun _ _ => zero_le_one) l)
  rw [expect_const] at h1
  exact h1

theorem prob_le_one (m : ℕ) (h : List α) (A : Set (List α)) : P.prob m h A ≤ 1 := by
  have h1 := P.expect_mono m h (F := A.indicator fun _ => (1 : ℝ)) (G := fun _ => (1 : ℝ))
    (fun l => by by_cases hl : l ∈ A <;> simp [Set.indicator, hl])
  rw [expect_const] at h1
  exact h1

theorem prob_mono (m : ℕ) (h : List α) {A B : Set (List α)} (hAB : A ⊆ B) :
    P.prob m h A ≤ P.prob m h B := by
  unfold prob
  apply expect_mono
  intro l
  by_cases hA : l ∈ A
  · simp [Set.indicator, hA, hAB hA]
  · by_cases hB : l ∈ B <;> simp [Set.indicator, hA, hB]

theorem prob_compl (m : ℕ) (h : List α) (A : Set (List α)) :
    P.prob m h Aᶜ = 1 - P.prob m h A := by
  unfold prob
  have h1 := P.expect_add m h (Aᶜ.indicator fun _ => (1 : ℝ)) (A.indicator fun _ => (1 : ℝ))
  have h2 : (fun l => Aᶜ.indicator (fun _ => (1 : ℝ)) l + A.indicator (fun _ => (1 : ℝ)) l)
      = fun _ => 1 := by
    funext l
    by_cases hA : l ∈ A <;> simp [Set.indicator, hA]
  rw [h2, expect_const] at h1
  linarith

theorem prob_union_le (m : ℕ) (h : List α) (A B : Set (List α)) :
    P.prob m h (A ∪ B) ≤ P.prob m h A + P.prob m h B := by
  unfold prob
  rw [← expect_add]
  apply expect_mono
  intro l
  by_cases hA : l ∈ A <;> by_cases hB : l ∈ B <;> norm_num [Set.indicator, hA, hB]

theorem prob_empty' (m : ℕ) (h : List α) : P.prob m h ∅ = 0 := by
  unfold prob
  rw [Set.indicator_empty]
  exact P.expect_const m h 0

/-- Union bound over a finite family. -/
theorem prob_biUnion_le {ι : Type*} (s : Finset ι) (m : ℕ) (h : List α) (A : ι → Set (List α)) :
    P.prob m h (⋃ i ∈ s, A i) ≤ ∑ i ∈ s, P.prob m h (A i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [prob_empty']
  | insert i s hi ih =>
    rw [Finset.set_biUnion_insert, Finset.sum_insert hi]
    have h1 := P.prob_union_le m h (A i) (⋃ x ∈ s, A x)
    linarith

/-- Marginalisation: an event about the history `j` steps before the end. -/
theorem prob_drop (k j : ℕ) (A : Set (List α)) :
    P.prob (k + j) [] {l | l.drop j ∈ A} = P.prob k [] A := by
  unfold prob
  rw [expect_add_steps]
  congr 1
  funext l
  rw [P.expect_congr j l (G := fun _ => A.indicator (fun _ => (1 : ℝ)) l), expect_const]
  intro l' hl'
  have e : (l' ++ l ∈ {l : List α | l.drop j ∈ A}) ↔ l ∈ A := by
    show (l' ++ l).drop j ∈ A ↔ l ∈ A
    rw [List.drop_left' hl']
  by_cases hA : l ∈ A
  · rw [Set.indicator_of_mem (e.mpr hA), Set.indicator_of_mem hA]
  · rw [Set.indicator_of_notMem (fun h => hA (e.mp h)), Set.indicator_of_notMem hA]

/-- The probability of reaching exactly the path `l` is `pathProb l`. -/
theorem prob_singleton_eq_pathProb (l : List α) : P.prob l.length [] {l} = P.pathProb l := by
  classical
  induction l with
  | nil => simp [prob_zero', pathProb]
  | cons a l₀ ih =>
    unfold prob at ih ⊢
    rw [List.length_cons, expect_add_steps]
    have key : (fun l => P.expect 1 l (Set.indicator {a :: l₀} fun _ => (1 : ℝ))) =
        fun l => P.p l₀ a * Set.indicator {l₀} (fun _ => (1 : ℝ)) l := by
      funext l
      rw [show (1 : ℕ) = 0 + 1 from rfl, expect_succ']
      simp only [expect_zero']
      by_cases hl : l = l₀
      · subst hl
        rw [Finset.sum_eq_single a]
        · simp [Set.indicator]
        · intro b _ hb
          simp [Set.indicator, hb]
        · intro ha
          exact absurd (Finset.mem_univ a) ha
      · simp [Set.indicator, hl]
    rw [key, expect_const_mul, ih, pathProb]

theorem pathProb_nonneg (l : List α) : 0 ≤ P.pathProb l := by
  induction l with
  | nil => simp [pathProb]
  | cons a l ih => rw [pathProb]; exact mul_nonneg (P.nonneg l a) ih

theorem prob_mono_of_support_aux (m : ℕ) (h : List α) {A B : Set (List α)}
    (hpos : 0 < P.pathProb h)
    (hAB : ∀ l' : List α, l'.length = m → 0 < P.pathProb (l' ++ h) → l' ++ h ∈ A → l' ++ h ∈ B) :
    P.prob m h A ≤ P.prob m h B := by
  induction m generalizing h with
  | zero =>
    have h1 := hAB [] rfl (by simpa using hpos)
    rw [prob_zero', prob_zero']
    by_cases hA : h ∈ A
    · have hB : h ∈ B := by simpa using h1 (by simpa using hA)
      simp [Set.indicator, hA, hB]
    · by_cases hB : h ∈ B <;> simp [Set.indicator, hA, hB]
  | succ m ih =>
    rw [prob_succ', prob_succ']
    refine Finset.sum_le_sum fun a _ => ?_
    rcases (P.nonneg h a).eq_or_lt with h0 | hpa
    · rw [← h0, zero_mul, zero_mul]
    · refine mul_le_mul_of_nonneg_left ?_ hpa.le
      apply ih (a :: h) (show 0 < P.p h a * P.pathProb h from mul_pos hpa hpos)
      intro l' hl' hp hA
      have h1 := hAB (l' ++ [a]) (by simp [hl']) (by simpa using hp) (by simpa using hA)
      simpa using h1

/-- Only paths of length `m` with positive probability matter. -/
theorem prob_mono_of_support (m : ℕ) {A B : Set (List α)}
    (hAB : ∀ l : List α, l.length = m → 0 < P.pathProb l → l ∈ A → l ∈ B) :
    P.prob m [] A ≤ P.prob m [] B := by
  apply P.prob_mono_of_support_aux m [] (by simp [pathProb])
  intro l' hl' hp hA
  have h1 := hAB l' hl' (by simpa using hp) (by simpa using hA)
  simpa using h1

/-- An event all of whose paths have probability at most `c` has probability at most
`(number of paths) * c`. -/
theorem prob_le_card_mul (m : ℕ) (A : Set (List α)) (𝒢 : Finset (List α))
    (h𝒢 : ∀ l : List α, l.length = m → 0 < P.pathProb l → l ∈ A → l ∈ 𝒢) (c : ℝ) (hc0 : 0 ≤ c)
    (hc : ∀ l ∈ 𝒢, P.pathProb l ≤ c) :
    P.prob m [] A ≤ (𝒢.card : ℝ) * c := by
  classical
  have h1 : P.prob m [] A ≤
      P.prob m [] (⋃ l ∈ 𝒢.filter (fun l => l.length = m), ({l} : Set (List α))) := by
    apply prob_mono_of_support
    intro l hl hp hA
    exact Set.mem_iUnion₂.mpr ⟨l, Finset.mem_filter.mpr ⟨h𝒢 l hl hp hA, hl⟩, rfl⟩
  have h2 := P.prob_biUnion_le (𝒢.filter (fun l => l.length = m)) m []
    (fun l => ({l} : Set (List α)))
  have h3 : ∑ l ∈ 𝒢.filter (fun l => l.length = m), P.prob m [] {l} ≤
      ∑ _l ∈ 𝒢.filter (fun l => l.length = m), c := by
    refine Finset.sum_le_sum fun l hl => ?_
    obtain ⟨hl𝒢, hlm⟩ := Finset.mem_filter.mp hl
    rw [← hlm, prob_singleton_eq_pathProb]
    exact hc l hl𝒢
  have h4 : ∑ _l ∈ 𝒢.filter (fun l => l.length = m), c ≤ (𝒢.card : ℝ) * c := by
    rw [Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right
      (by exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)) hc0
  linarith

/-- Markov's inequality. -/
theorem prob_le_expect_div (m : ℕ) (h : List α) (F : List α → ℝ) (hF : ∀ l, 0 ≤ F l) (c : ℝ)
    (hc : 0 < c) : P.prob m h {l | c ≤ F l} ≤ P.expect m h F / c := by
  unfold prob
  rw [div_eq_inv_mul, ← expect_const_mul]
  apply expect_mono
  intro l
  by_cases hl : c ≤ F l
  · rw [Set.indicator_of_mem (show l ∈ {l | c ≤ F l} from hl), ← div_eq_inv_mul,
      le_div_iff₀ hc, one_mul]
    exact hl
  · rw [Set.indicator_of_notMem (show l ∉ {l | c ≤ F l} from hl)]
    exact mul_nonneg (inv_nonneg.mpr hc.le) (hF l)

/-! ### Azuma–Hoeffding -/

/-- Convexity of `exp` on the chord from `-D` to `D`. -/
theorem hoeffding_chord_aux {D : ℝ} (hD : 0 < D) (t x : ℝ) (hx : |x| ≤ D) :
    Real.exp (t * x) ≤ Real.cosh (t * D) + x / D * Real.sinh (t * D) := by
  have hx' := abs_le.mp hx
  have hw1 : 0 ≤ (D + x) / (2 * D) := div_nonneg (by linarith) (by linarith)
  have hw2 : 0 ≤ (D - x) / (2 * D) := div_nonneg (by linarith) (by linarith)
  have hw : (D + x) / (2 * D) + (D - x) / (2 * D) = 1 := by
    field_simp
    ring
  have h := convexOn_exp.2 (Set.mem_univ (t * D)) (Set.mem_univ (-(t * D))) hw1 hw2 hw
  simp only [smul_eq_mul] at h
  have e : (D + x) / (2 * D) * (t * D) + (D - x) / (2 * D) * -(t * D) = t * x := by
    field_simp
    ring
  rw [e] at h
  rw [Real.cosh_eq, Real.sinh_eq]
  calc Real.exp (t * x) ≤ _ := h
    _ = _ := by
      field_simp
      ring

/-- Hoeffding's lemma for a finite probability vector. -/
theorem hoeffding_finite_aux (pa x : α → ℝ) (D t : ℝ) (hpa : ∀ a, 0 ≤ pa a)
    (hsum : ∑ a, pa a = 1) (hmean : ∑ a, pa a * x a = 0) (hbd : ∀ a, 0 < pa a → |x a| ≤ D) :
    ∑ a, pa a * Real.exp (t * x a) ≤ Real.exp (t ^ 2 * D ^ 2 / 2) := by
  have hD0 : 0 ≤ D := by
    by_contra hneg
    have hall : ∀ a, pa a = 0 := fun a => by
      by_contra hne
      have h1 := hbd a (lt_of_le_of_ne (hpa a) (Ne.symm hne))
      have h2 := abs_nonneg (x a)
      exact hneg (h2.trans h1)
    simp [hall] at hsum
  rcases hD0.eq_or_lt with hD | hD
  · subst hD
    have hterm : ∀ a, pa a * Real.exp (t * x a) = pa a := fun a => by
      rcases (hpa a).eq_or_lt with h0 | hp
      · rw [← h0, zero_mul]
      · have h1 := hbd a hp
        have hx : x a = 0 := abs_eq_zero.mp (le_antisymm h1 (abs_nonneg _))
        rw [hx, mul_zero, Real.exp_zero, mul_one]
    simp only [hterm, hsum]
    simp
  · have h1 : ∀ a, pa a * Real.exp (t * x a) ≤
        pa a * (Real.cosh (t * D) + x a / D * Real.sinh (t * D)) := fun a => by
      rcases (hpa a).eq_or_lt with h0 | hp
      · rw [← h0, zero_mul, zero_mul]
      · exact mul_le_mul_of_nonneg_left (hoeffding_chord_aux hD t (x a) (hbd a hp)) hp.le
    calc ∑ a, pa a * Real.exp (t * x a)
        ≤ ∑ a, pa a * (Real.cosh (t * D) + x a / D * Real.sinh (t * D)) :=
          Finset.sum_le_sum fun a _ => h1 a
      _ = Real.cosh (t * D) * ∑ a, pa a + Real.sinh (t * D) / D * ∑ a, pa a * x a := by
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun a _ => ?_
          ring
      _ = Real.cosh (t * D) := by rw [hsum, hmean]; ring
      _ ≤ Real.exp ((t * D) ^ 2 / 2) := Real.cosh_le_exp_half_sq _
      _ = Real.exp (t ^ 2 * D ^ 2 / 2) := by rw [mul_pow]

omit [Fintype α] in
theorem sumLast_zero' (ξ : List α → ℝ) (l : List α) : sumLast ξ 0 l = 0 := rfl

omit [Fintype α] in
theorem sumLast_succ' (ξ : List α → ℝ) (m : ℕ) (l : List α) :
    sumLast ξ (m + 1) l = ξ l + sumLast ξ m l.tail := rfl

omit [Fintype α] in
theorem sumLast_succ_drop (ξ : List α → ℝ) (m : ℕ) (l : List α) :
    sumLast ξ (m + 1) l = sumLast ξ m l + ξ (l.drop m) := by
  induction m generalizing l with
  | zero => simp [sumLast_succ', sumLast_zero']
  | succ m ih =>
    rw [sumLast_succ' ξ (m + 1) l, ih l.tail, sumLast_succ' ξ m l, List.drop_tail]
    ring

omit [Fintype α] in
theorem sumLast_neg' (ξ : List α → ℝ) (m : ℕ) (l : List α) :
    sumLast (fun l => -ξ l) m l = -sumLast ξ m l := by
  induction m generalizing l with
  | zero => simp [sumLast_zero']
  | succ m ih =>
    rw [sumLast_succ', sumLast_succ', ih]
    ring

/-- Moment generating function bound for sums of bounded martingale differences. -/
theorem azuma_mgf_aux (ξ : List α → ℝ) (d : ℕ → ℝ)
    (hmean : ∀ h, ∑ a, P.p h a * ξ (a :: h) = 0)
    (hbound : ∀ h a, 0 < P.p h a → |ξ (a :: h)| ≤ d h.length) (t : ℝ) (m : ℕ) (h : List α) :
    P.expect m h (fun l => Real.exp (t * sumLast ξ m l)) ≤
      Real.exp (t ^ 2 * (∑ j ∈ Finset.range m, d (h.length + j) ^ 2) / 2) := by
  induction m generalizing h with
  | zero => simp [expect_zero', sumLast_zero']
  | succ m ih =>
    rw [expect_succ']
    have h1 : ∀ a, P.expect m (a :: h) (fun l => Real.exp (t * sumLast ξ (m + 1) l)) ≤
        Real.exp (t * ξ (a :: h)) *
          Real.exp (t ^ 2 * (∑ j ∈ Finset.range m, d (h.length + 1 + j) ^ 2) / 2) := by
      intro a
      have hc : P.expect m (a :: h) (fun l => Real.exp (t * sumLast ξ (m + 1) l)) =
          P.expect m (a :: h)
            (fun l => Real.exp (t * ξ (a :: h)) * Real.exp (t * sumLast ξ m l)) := by
        apply expect_congr
        intro l' hl'
        rw [sumLast_succ_drop, List.drop_left' hl', mul_add, Real.exp_add, mul_comm]
      rw [hc, expect_const_mul]
      exact mul_le_mul_of_nonneg_left (ih (a :: h)) (Real.exp_pos _).le
    calc ∑ a, P.p h a * P.expect m (a :: h) (fun l => Real.exp (t * sumLast ξ (m + 1) l))
        ≤ ∑ a, P.p h a * (Real.exp (t * ξ (a :: h)) *
            Real.exp (t ^ 2 * (∑ j ∈ Finset.range m, d (h.length + 1 + j) ^ 2) / 2)) :=
          Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (h1 a) (P.nonneg h a)
      _ = (∑ a, P.p h a * Real.exp (t * ξ (a :: h))) *
            Real.exp (t ^ 2 * (∑ j ∈ Finset.range m, d (h.length + 1 + j) ^ 2) / 2) := by
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun a _ => by ring
      _ ≤ Real.exp (t ^ 2 * d h.length ^ 2 / 2) *
            Real.exp (t ^ 2 * (∑ j ∈ Finset.range m, d (h.length + 1 + j) ^ 2) / 2) :=
          mul_le_mul_of_nonneg_right
            (hoeffding_finite_aux (P.p h) (fun a => ξ (a :: h)) (d h.length) t (P.nonneg h)
              (P.sum_one h) (hmean h) (hbound h)) (Real.exp_pos _).le
      _ = Real.exp (t ^ 2 * (∑ j ∈ Finset.range (m + 1), d (h.length + j) ^ 2) / 2) := by
          rw [← Real.exp_add, Finset.sum_range_succ']
          have hidx : ∑ j ∈ Finset.range m, d (h.length + (j + 1)) ^ 2 =
              ∑ j ∈ Finset.range m, d (h.length + 1 + j) ^ 2 :=
            Finset.sum_congr rfl fun j _ => by
              rw [show h.length + (j + 1) = h.length + 1 + j by omega]
          rw [hidx, add_zero]
          congr 1
          ring

/-- One-sided Azuma–Hoeffding (Chernoff bound). -/
theorem azuma_one_sided_aux (ξ : List α → ℝ) (d : ℕ → ℝ)
    (hmean : ∀ h, ∑ a, P.p h a * ξ (a :: h) = 0)
    (hbound : ∀ h a, 0 < P.p h a → |ξ (a :: h)| ≤ d h.length)
    (m : ℕ) (z : ℝ) (hz : 0 < z) :
    P.prob m [] {l | z ≤ sumLast ξ m l} ≤
      Real.exp (-(z ^ 2) / (2 * ∑ k ∈ Finset.range m, d k ^ 2)) := by
  have hσ0 : 0 ≤ ∑ k ∈ Finset.range m, d k ^ 2 := Finset.sum_nonneg fun k _ => sq_nonneg _
  have hmgf : ∀ t : ℝ, P.expect m [] (fun l => Real.exp (t * sumLast ξ m l)) ≤
      Real.exp (t ^ 2 * (∑ k ∈ Finset.range m, d k ^ 2) / 2) := by
    intro t
    have h1 := P.azuma_mgf_aux ξ d hmean hbound t m []
    simp only [List.length_nil, zero_add] at h1
    exact h1
  generalize (∑ k ∈ Finset.range m, d k ^ 2) = σ at hmgf hσ0 ⊢
  rcases hσ0.eq_or_lt with h0 | hpos
  · rw [← h0, mul_zero, div_zero, Real.exp_zero]
    exact P.prob_le_one _ _ _
  · have hsub : {l : List α | z ≤ sumLast ξ m l} ⊆
        {l | Real.exp (z / σ * z) ≤ Real.exp (z / σ * sumLast ξ m l)} := by
      intro l hl
      simp only [Set.mem_ofPred_eq] at hl ⊢
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hl (div_pos hz hpos).le)
    have hmarkov := P.prob_le_expect_div m [] (fun l => Real.exp (z / σ * sumLast ξ m l))
      (fun l => (Real.exp_pos _).le) (Real.exp (z / σ * z)) (Real.exp_pos _)
    calc P.prob m [] {l | z ≤ sumLast ξ m l}
        ≤ P.prob m [] {l | Real.exp (z / σ * z) ≤ Real.exp (z / σ * sumLast ξ m l)} :=
          P.prob_mono m [] hsub
      _ ≤ P.expect m [] (fun l => Real.exp (z / σ * sumLast ξ m l)) / Real.exp (z / σ * z) :=
          hmarkov
      _ ≤ Real.exp ((z / σ) ^ 2 * σ / 2) / Real.exp (z / σ * z) :=
          div_le_div_of_nonneg_right (hmgf (z / σ)) (Real.exp_pos _).le
      _ = Real.exp (-(z ^ 2) / (2 * σ)) := by
          rw [← Real.exp_sub]
          congr 1
          field_simp
          ring

/-- **Azuma–Hoeffding** (inequality (13) of the notes).  If the increments `ξ (a :: h)` have
conditional mean zero given the history `h` and are bounded in absolute value by `d h.length`
on the support of the process, then the sum of the first `m` increments deviates from `0` by at
least `z` with probability at most `2 exp (-z² / (2 ∑_{k<m} d k²))`. -/
theorem azuma (ξ : List α → ℝ) (d : ℕ → ℝ)
    (hmean : ∀ h, ∑ a, P.p h a * ξ (a :: h) = 0)
    (hbound : ∀ h a, 0 < P.p h a → |ξ (a :: h)| ≤ d h.length)
    (m : ℕ) (z : ℝ) (hz : 0 < z) :
    P.prob m [] {l | z ≤ |sumLast ξ m l|} ≤
      2 * Real.exp (-(z ^ 2) / (2 * ∑ k ∈ Finset.range m, d k ^ 2)) := by
  have h1 := P.azuma_one_sided_aux ξ d hmean hbound m z hz
  have h2 := P.azuma_one_sided_aux (fun l => -ξ l) d
    (fun h => by simp only [mul_neg, Finset.sum_neg_distrib, hmean h, neg_zero])
    (fun h a hp => by simpa using hbound h a hp) m z hz
  have hsub : {l : List α | z ≤ |sumLast ξ m l|} ⊆
      {l | z ≤ sumLast ξ m l} ∪ {l | z ≤ sumLast (fun l => -ξ l) m l} := by
    intro l hl
    simp only [Set.mem_ofPred_eq, Set.mem_union, sumLast_neg'] at hl ⊢
    exact le_abs.mp hl
  have h3 := (P.prob_mono m [] hsub).trans (P.prob_union_le m [] _ _)
  linarith

end TreeProcess

end A322859
