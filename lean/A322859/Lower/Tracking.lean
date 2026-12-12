import A322859.Lower.Process

/-!
Two abstract concentration lemmas for a `TreeProcess`, both consequences of `azuma`
(notes, Section 4.3 "Application" and Section 5.1).

* `tracking`: the differential-equation method.  A finite family of tracked variables `X i`
  whose one-step drift is at most `g k * e h + δ k` (with `e h` controlled by the deviations
  of the tracked variables themselves) and whose increments are at most `d k` stays, with high
  probability, within `(z + ∑ δ) * ∏_{k<t} (1 + g k)` of its initial values at every time
  `t ≤ m`, as long as this bound is below the threshold `θ₀` up to which the hypotheses are
  known to propagate.
* `linear_recursion`: a variable whose drift is at least `g₀ k - ρ * N` is, with high
  probability, at least `(1-ρ)^m N₀ + ∑_k (1-ρ)^(m-1-k) g₀ k - z` at time `m`.

Histories are lists with the most recent choice first, so for a final history `l` of length
`m` the history at time `t` is `l.drop (m - t)`.
-/

namespace A322859

namespace TreeProcess

variable {α : Type*} [Fintype α] (P : TreeProcess α)

/-! ### Facts about paths -/

theorem trk_pathProb_nonneg (l : List α) : 0 ≤ P.pathProb l := by
  induction l with
  | nil => exact zero_le_one
  | cons a h ih => exact mul_nonneg (P.nonneg h a) ih

theorem trk_pathProb_cons_pos {a : α} {h : List α} (hpos : 0 < P.pathProb (a :: h)) :
    0 < P.p h a ∧ 0 < P.pathProb h := by
  have h1 : P.pathProb (a :: h) = P.p h a * P.pathProb h := rfl
  rw [h1] at hpos
  constructor
  · refine lt_of_le_of_ne (P.nonneg h a) fun h0 => ?_
    rw [← h0, zero_mul] at hpos
    exact lt_irrefl _ hpos
  · refine lt_of_le_of_ne (P.trk_pathProb_nonneg h) fun h0 => ?_
    rw [← h0, mul_zero] at hpos
    exact lt_irrefl _ hpos

theorem trk_pathProb_drop_pos {l : List α} (hpos : 0 < P.pathProb l) (j : ℕ) :
    0 < P.pathProb (l.drop j) := by
  induction l generalizing j with
  | nil => simpa using hpos
  | cons a h ih =>
    cases j with
    | zero => simpa using hpos
    | succ j =>
      rw [List.drop_succ_cons]
      exact ih (P.trk_pathProb_cons_pos hpos).2 j

omit [Fintype α] in
/-- For a path `l` of length `m`, the history at time `s + 1` is the history at time `s`
extended by one choice. -/
theorem trk_drop_cons {l : List α} {m s : ℕ} (hl : l.length = m) (hs : s < m) :
    ∃ x, l.drop (m - (s + 1)) = x :: l.drop (m - s) := by
  have h1 : m - (s + 1) < l.length := by omega
  refine ⟨l[m - (s + 1)], ?_⟩
  rw [List.drop_eq_getElem_cons h1]
  have h2 : m - (s + 1) + 1 = m - s := by omega
  rw [h2]

omit [Fintype α] in
theorem trk_length_drop {l : List α} {m s : ℕ} (hl : l.length = m) (hs : s ≤ m) :
    (l.drop (m - s)).length = s := by
  rw [List.length_drop]
  omega

omit [Fintype α] in
theorem trk_drop_all {l : List α} {m : ℕ} (hl : l.length = m) : l.drop (m - 0) = [] :=
  List.drop_eq_nil_of_le (by omega)

/-- Every transition along a path of positive probability has positive probability. -/
theorem trk_p_pos {l : List α} {m s : ℕ} {x : α} (hpos : 0 < P.pathProb l)
    (hx : l.drop (m - (s + 1)) = x :: l.drop (m - s)) : 0 < P.p (l.drop (m - s)) x := by
  have h1 := P.trk_pathProb_drop_pos hpos (m - (s + 1))
  rw [hx] at h1
  exact (P.trk_pathProb_cons_pos h1).1

omit [Fintype α] in
theorem trk_sumLast_eq_sum_drop (ξ : List α → ℝ) (n : ℕ) (l : List α) :
    sumLast ξ n l = ∑ j ∈ Finset.range n, ξ (l.drop j) := by
  induction n generalizing l with
  | zero => simp [sumLast]
  | succ n ih =>
    rw [Finset.sum_range_succ', sumLast, ih, add_comm]
    cases l with
    | nil => simp
    | cons a l' => simp

omit [Fintype α] in
/-- The sum of the last `m` increments, indexed by time. -/
theorem trk_sumLast_eq_sum_path (ξ : List α → ℝ) (m : ℕ) (l : List α) :
    sumLast ξ m l = ∑ s ∈ Finset.range m, ξ (l.drop (m - (s + 1))) := by
  rw [trk_sumLast_eq_sum_drop, ← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun s _ => ?_
  have h1 : m - 1 - s = m - (s + 1) := by omega
  rw [h1]

/-! ### Centred increments -/

/-- The one-step drift of `X` at the history `h`. -/
noncomputable def trk_drift (X : List α → ℝ) (h : List α) : ℝ :=
  ∑ a, P.p h a * (X (a :: h) - X h)

open Classical in
/-- The centred increments of `X`, weighted by `w` and stopped when `S` fails or time `t` is
reached. -/
noncomputable def trk_xi (X : List α → ℝ) (S : List α → Prop) (w : ℕ → ℝ) (t : ℕ) :
    List α → ℝ
  | [] => 0
  | a :: h => if S h ∧ h.length < t then
      w h.length * ((X (a :: h) - X h) - P.trk_drift X h) else 0

open Classical in
theorem trk_xi_cons (X : List α → ℝ) (S : List α → Prop) (w : ℕ → ℝ) (t : ℕ) (a : α)
    (h : List α) :
    P.trk_xi X S w t (a :: h) = if S h ∧ h.length < t then
      w h.length * ((X (a :: h) - X h) - P.trk_drift X h) else 0 := rfl

theorem trk_xi_mean (X : List α → ℝ) (S : List α → Prop) (w : ℕ → ℝ) (t : ℕ) (h : List α) :
    ∑ a, P.p h a * P.trk_xi X S w t (a :: h) = 0 := by
  by_cases hc : S h ∧ h.length < t
  · have h1 : ∀ a, P.p h a * P.trk_xi X S w t (a :: h) =
        w h.length * (P.p h a * (X (a :: h) - X h)) -
          w h.length * P.trk_drift X h * P.p h a := by
      intro a
      rw [trk_xi_cons, ite_eq_left hc]
      ring
    simp_rw [h1]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, P.sum_one]
    have h2 : ∑ a, P.p h a * (X (a :: h) - X h) = P.trk_drift X h := rfl
    rw [h2]
    ring
  · have h1 : ∀ a, P.p h a * P.trk_xi X S w t (a :: h) = 0 := by
      intro a
      rw [trk_xi_cons, ite_eq_right hc, mul_zero]
    simp [h1]

theorem trk_drift_abs_le (X : List α → ℝ) (h : List α) (D : ℝ)
    (hD : ∀ a, 0 < P.p h a → |X (a :: h) - X h| ≤ D) : |P.trk_drift X h| ≤ D := by
  unfold trk_drift
  calc |∑ a, P.p h a * (X (a :: h) - X h)|
      ≤ ∑ a, |P.p h a * (X (a :: h) - X h)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ a, P.p h a * D := by
        refine Finset.sum_le_sum fun a _ => ?_
        rw [abs_mul, abs_of_nonneg (P.nonneg h a)]
        rcases (P.nonneg h a).eq_or_lt with h0 | h0
        · rw [← h0, zero_mul, zero_mul]
        · exact mul_le_mul_of_nonneg_left (hD a h0) h0.le
    _ = D := by rw [← Finset.sum_mul, P.sum_one, one_mul]

theorem trk_xi_abs_le (X : List α → ℝ) (S : List α → Prop) (w : ℕ → ℝ) (t : ℕ) (h : List α)
    (a : α) (D : ℝ) (hw : |w h.length| ≤ 1)
    (hD : S h → h.length < t → ∀ a', 0 < P.p h a' → |X (a' :: h) - X h| ≤ D)
    (hpos : 0 < P.p h a) : |P.trk_xi X S w t (a :: h)| ≤ 2 * |D| := by
  by_cases hc : S h ∧ h.length < t
  · rw [trk_xi_cons, ite_eq_left hc]
    have h1 := hD hc.1 hc.2
    have h2 := P.trk_drift_abs_le X h D h1
    have h3 := h1 a hpos
    have h4 : |X (a :: h) - X h - P.trk_drift X h| ≤ D + D :=
      (abs_sub _ _).trans (add_le_add h3 h2)
    rw [abs_mul]
    calc |w h.length| * |X (a :: h) - X h - P.trk_drift X h|
        ≤ 1 * (D + D) := mul_le_mul hw h4 (abs_nonneg _) zero_le_one
      _ ≤ 2 * |D| := by linarith [le_abs_self D]
  · rw [trk_xi_cons, ite_eq_right hc, abs_zero]
    positivity

open Classical in
theorem trk_xi_path (X : List α → ℝ) (S : List α → Prop) (w : ℕ → ℝ) (t : ℕ) {l : List α}
    {m s : ℕ} (hl : l.length = m) (hs : s < m) :
    P.trk_xi X S w t (l.drop (m - (s + 1))) =
      if S (l.drop (m - s)) ∧ s < t then
        w s * ((X (l.drop (m - (s + 1))) - X (l.drop (m - s))) -
          P.trk_drift X (l.drop (m - s)))
      else 0 := by
  obtain ⟨x, hx⟩ := trk_drop_cons hl hs
  rw [hx, trk_xi_cons, trk_length_drop hl hs.le]

/-- The value of the sum of the centred increments along a path on which `S` holds up to
time `t`. -/
theorem trk_sumLast_xi (X : List α → ℝ) (S : List α → Prop) (w : ℕ → ℝ) {t m : ℕ}
    {l : List α} (hl : l.length = m) (ht : t ≤ m) (hS : ∀ s < t, S (l.drop (m - s))) :
    sumLast (P.trk_xi X S w t) m l = ∑ s ∈ Finset.range t,
      w s * ((X (l.drop (m - (s + 1))) - X (l.drop (m - s))) -
        P.trk_drift X (l.drop (m - s))) := by
  classical
  rw [trk_sumLast_eq_sum_path]
  have h1 : ∀ s ∈ Finset.range m, P.trk_xi X S w t (l.drop (m - (s + 1))) =
      if s < t then w s * ((X (l.drop (m - (s + 1))) - X (l.drop (m - s))) -
        P.trk_drift X (l.drop (m - s))) else 0 := by
    intro s hs
    rw [P.trk_xi_path X S w t hl (Finset.mem_range.1 hs)]
    by_cases hst : s < t
    · rw [ite_eq_left (And.intro (hS s hst) hst), ite_eq_left hst]
    · rw [ite_eq_right (fun hh : S (l.drop (m - s)) ∧ s < t => hst hh.2), ite_eq_right hst]
  rw [Finset.sum_congr rfl h1, ← Finset.sum_filter]
  congr 1
  ext s
  simp only [Finset.mem_filter, Finset.mem_range]
  omega

/-! ### Elementary real estimates -/

theorem trk_sum_mul_prod (g : ℕ → ℝ) (n : ℕ) :
    ∑ s ∈ Finset.range n, g s * ∏ k ∈ Finset.range s, (1 + g k) =
      ∏ k ∈ Finset.range n, (1 + g k) - 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, Finset.prod_range_succ]
    ring

theorem trk_prod_mono (g : ℕ → ℝ) (hg : ∀ k, 0 ≤ g k) :
    Monotone fun t => ∏ k ∈ Finset.range t, (1 + g k) := by
  refine monotone_nat_of_le_succ fun n => ?_
  rw [Finset.prod_range_succ]
  have h0 : 0 ≤ ∏ k ∈ Finset.range n, (1 + g k) :=
    Finset.prod_nonneg fun k _ => by linarith [hg k]
  nlinarith [hg n, mul_nonneg h0 (hg n)]

theorem trk_linear_unroll (q : ℝ) (hq : 0 ≤ q) (u c : ℕ → ℝ) (m : ℕ)
    (h : ∀ s < m, q * u s + c s ≤ u (s + 1)) :
    ∀ t ≤ m, q ^ t * u 0 + ∑ k ∈ Finset.range t, q ^ (t - 1 - k) * c k ≤ u t := by
  intro t
  induction t with
  | zero => intro _; simp
  | succ t ih =>
    intro ht
    have h1 := ih (by omega)
    have h2 := h t (by omega)
    have h3 : ∑ k ∈ Finset.range (t + 1), q ^ (t + 1 - 1 - k) * c k =
        q * ∑ k ∈ Finset.range t, q ^ (t - 1 - k) * c k + c t := by
      rw [Finset.sum_range_succ, Finset.mul_sum]
      congr 1
      · refine Finset.sum_congr rfl fun k hk => ?_
        have hk' := Finset.mem_range.1 hk
        have h4 : t + 1 - 1 - k = (t - 1 - k) + 1 := by omega
        rw [h4, pow_succ]
        ring
      · have h4 : t + 1 - 1 - t = 0 := by omega
        rw [h4, pow_zero, one_mul]
    have h5 := mul_le_mul_of_nonneg_left h1 hq
    rw [h3, pow_succ]
    linarith

/-! ### The deterministic part of `tracking` -/

theorem trk_tracking_det {ι : Type*} (X : ι → List α → ℝ) (S : List α → Prop)
    (e : List α → ℝ) (m : ℕ) (g δ : ℕ → ℝ) (θ₀ z : ℝ)
    (hg : ∀ k, 0 ≤ g k) (hδ : ∀ k, 0 ≤ δ k) (hz : 0 < z)
    (hS0 : S [])
    (hdrift : ∀ h, S h → h.length < m → ∀ i,
      |∑ a, P.p h a * (X i (a :: h) - X i h)| ≤ g h.length * e h + δ h.length)
    (he : ∀ h, S h → ∀ θ : ℝ, 0 ≤ θ → (∀ i, |X i h - X i []| ≤ θ) → e h ≤ θ)
    (hcont : ∀ h, S h → h.length < m → ∀ a, 0 < P.p h a →
      (∀ i, |X i (a :: h) - X i []| ≤ θ₀) → S (a :: h))
    (hsmall : (z + ∑ k ∈ Finset.range m, δ k) * ∏ k ∈ Finset.range m, (1 + g k) ≤ θ₀)
    (l : List α) (hl : l.length = m) (hpos : 0 < P.pathProb l)
    (hM : ∀ i, ∀ t < m, |sumLast (P.trk_xi (X i) S (fun _ => 1) (t + 1)) m l| < z) :
    ∀ t ≤ m, S (l.drop (m - t)) ∧ ∀ i, |X i (l.drop (m - t)) - X i []| ≤
      (z + ∑ k ∈ Finset.range m, δ k) * ∏ k ∈ Finset.range t, (1 + g k) := by
  have hδm : 0 ≤ ∑ k ∈ Finset.range m, δ k := Finset.sum_nonneg fun k _ => hδ k
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = z + ∑ k ∈ Finset.range m, δ k := ⟨_, rfl⟩
  rw [← hA] at hsmall ⊢
  have hA0 : 0 < A := by linarith
  have hΓ0 : ∀ t, 0 ≤ ∏ k ∈ Finset.range t, (1 + g k) := fun t =>
    Finset.prod_nonneg fun k _ => by linarith [hg k]
  have hmono := trk_prod_mono g hg
  have h0 : l.drop (m - 0) = [] := trk_drop_all hl
  have hlen : ∀ s ≤ m, (l.drop (m - s)).length = s := fun s hs => trk_length_drop hl hs
  have key : ∀ t, t ≤ m → ∀ s ≤ t, S (l.drop (m - s)) ∧
      ∀ i, |X i (l.drop (m - s)) - X i []| ≤ A * ∏ k ∈ Finset.range s, (1 + g k) := by
    intro t
    induction t with
    | zero =>
      intro _ s hs
      have hs0 : s = 0 := by omega
      subst hs0
      rw [h0]
      refine ⟨hS0, fun i => ?_⟩
      simp [hA0.le]
    | succ t ih =>
      intro ht s hs
      have IH := ih (by omega)
      rcases Nat.lt_or_ge s (t + 1) with hlt | hge
      · exact IH s (by omega)
      have hst : s = t + 1 := by omega
      subst hst
      obtain ⟨x, hx⟩ := trk_drop_cons hl (show t < m by omega)
      have hxpos := P.trk_p_pos hpos hx
      have hbound : ∀ i, |X i (l.drop (m - (t + 1))) - X i []| ≤
          A * ∏ k ∈ Finset.range (t + 1), (1 + g k) := by
        intro i
        have h1 := P.trk_sumLast_xi (X i) S (fun _ => 1) hl ht
          (fun s hs => (IH s (by omega)).1)
        have h2 : ∑ s ∈ Finset.range (t + 1), (1 : ℝ) *
            ((X i (l.drop (m - (s + 1))) - X i (l.drop (m - s))) -
              P.trk_drift (X i) (l.drop (m - s))) =
            X i (l.drop (m - (t + 1))) - X i [] -
              ∑ s ∈ Finset.range (t + 1), P.trk_drift (X i) (l.drop (m - s)) := by
          simp only [one_mul]
          rw [Finset.sum_sub_distrib, Finset.sum_range_sub (fun s => X i (l.drop (m - s))), h0]
        have h3 : ∀ s ∈ Finset.range (t + 1), |P.trk_drift (X i) (l.drop (m - s))| ≤
            g s * (A * ∏ k ∈ Finset.range s, (1 + g k)) + δ s := by
          intro s hs
          have hs' : s ≤ t := by
            have := Finset.mem_range.1 hs
            omega
          obtain ⟨hSs, hXs⟩ := IH s hs'
          have h4 := hdrift _ hSs (by rw [hlen s (by omega)]; omega) i
          rw [hlen s (by omega)] at h4
          have h5 := he _ hSs _ (mul_nonneg hA0.le (hΓ0 s)) hXs
          have h6 := mul_le_mul_of_nonneg_left h5 (hg s)
          have h7 : P.trk_drift (X i) (l.drop (m - s)) =
              ∑ a, P.p (l.drop (m - s)) a * (X i (a :: l.drop (m - s)) - X i (l.drop (m - s))) :=
            rfl
          rw [h7]
          linarith
        have h7 : |∑ s ∈ Finset.range (t + 1), P.trk_drift (X i) (l.drop (m - s))| ≤
            A * (∏ k ∈ Finset.range (t + 1), (1 + g k) - 1) +
              ∑ s ∈ Finset.range (t + 1), δ s := by
          calc |∑ s ∈ Finset.range (t + 1), P.trk_drift (X i) (l.drop (m - s))|
              ≤ ∑ s ∈ Finset.range (t + 1), |P.trk_drift (X i) (l.drop (m - s))| :=
                Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ s ∈ Finset.range (t + 1),
                  (g s * (A * ∏ k ∈ Finset.range s, (1 + g k)) + δ s) := Finset.sum_le_sum h3
            _ = A * (∏ k ∈ Finset.range (t + 1), (1 + g k) - 1) +
                  ∑ s ∈ Finset.range (t + 1), δ s := by
                rw [Finset.sum_add_distrib, ← trk_sum_mul_prod, Finset.mul_sum]
                congr 1
                exact Finset.sum_congr rfl fun s _ => by ring
        have h8 : ∑ s ∈ Finset.range (t + 1), δ s ≤ ∑ s ∈ Finset.range m, δ s :=
          Finset.sum_le_sum_of_subset_of_nonneg
            (fun s hs => Finset.mem_range.2 (by have := Finset.mem_range.1 hs; omega))
            (fun s _ _ => hδ s)
        have h9 := hM i t (by omega)
        rw [h1, h2] at h9
        have h10 := abs_lt.1 h9
        have h11 := abs_le.1 h7
        rw [abs_le]
        constructor
        · linarith [h10.1, h11.1]
        · linarith [h10.2, h11.2]
      refine ⟨?_, hbound⟩
      rw [hx]
      refine hcont _ (IH t le_rfl).1 (by rw [hlen t (by omega)]; omega) x hxpos (fun i => ?_)
      rw [← hx]
      refine (hbound i).trans (le_trans ?_ hsmall)
      exact mul_le_mul_of_nonneg_left (hmono ht) hA0.le
  intro t ht
  exact key t ht t le_rfl

/-- The differential-equation method (notes, (14)). -/
theorem tracking {ι : Type*} [Fintype ι] (X : ι → List α → ℝ) (S : List α → Prop)
    (e : List α → ℝ) (m : ℕ) (g δ d : ℕ → ℝ) (θ₀ z : ℝ)
    (hg : ∀ k, 0 ≤ g k) (hδ : ∀ k, 0 ≤ δ k) (hz : 0 < z)
    (hS0 : S [])
    (hdrift : ∀ h, S h → h.length < m → ∀ i,
      |∑ a, P.p h a * (X i (a :: h) - X i h)| ≤ g h.length * e h + δ h.length)
    (hincr : ∀ h, S h → h.length < m → ∀ i a, 0 < P.p h a →
      |X i (a :: h) - X i h| ≤ d h.length)
    (he : ∀ h, S h → ∀ θ : ℝ, 0 ≤ θ → (∀ i, |X i h - X i []| ≤ θ) → e h ≤ θ)
    (hcont : ∀ h, S h → h.length < m → ∀ a, 0 < P.p h a →
      (∀ i, |X i (a :: h) - X i []| ≤ θ₀) → S (a :: h))
    (hsmall : (z + ∑ k ∈ Finset.range m, δ k) * ∏ k ∈ Finset.range m, (1 + g k) ≤ θ₀) :
    P.prob m [] {l | ¬ ∀ j ≤ m, S (l.drop j) ∧ ∀ i, |X i (l.drop j) - X i []| ≤
        (z + ∑ k ∈ Finset.range m, δ k) * ∏ k ∈ Finset.range (m - j), (1 + g k)} ≤
      2 * (Fintype.card ι : ℝ) * m *
        Real.exp (-(z ^ 2) / (8 * ∑ k ∈ Finset.range m, d k ^ 2)) := by
  have hE : ∀ p ∈ (Finset.univ ×ˢ Finset.range m : Finset (ι × ℕ)),
      P.prob m [] {l | z ≤ |sumLast (P.trk_xi (X p.1) S (fun _ => 1) (p.2 + 1)) m l|} ≤
        2 * Real.exp (-(z ^ 2) / (8 * ∑ k ∈ Finset.range m, d k ^ 2)) := by
    intro p hp
    have hp2 : p.2 < m := Finset.mem_range.1 (Finset.mem_product.1 hp).2
    have h1 : P.prob m [] {l | z ≤ |sumLast (P.trk_xi (X p.1) S (fun _ => 1) (p.2 + 1)) m l|} ≤
        2 * Real.exp (-(z ^ 2) / (2 * ∑ k ∈ Finset.range m, (2 * |d k|) ^ 2)) :=
      P.azuma (P.trk_xi (X p.1) S (fun _ => 1) (p.2 + 1)) (fun k => 2 * |d k|)
        (fun h => P.trk_xi_mean _ _ _ _ h)
        (fun h a hpa => P.trk_xi_abs_le (X p.1) S (fun _ => 1) (p.2 + 1) h a (d h.length)
          (by simp) (fun hS hlt a' ha' => hincr h hS (by omega) p.1 a' ha') hpa) m z hz
    have h2 : (2 : ℝ) * ∑ k ∈ Finset.range m, (2 * |d k|) ^ 2 =
        8 * ∑ k ∈ Finset.range m, d k ^ 2 := by
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [mul_pow, sq_abs]
      ring
    rw [h2] at h1
    exact h1
  calc P.prob m [] {l | ¬ ∀ j ≤ m, S (l.drop j) ∧ ∀ i, |X i (l.drop j) - X i []| ≤
          (z + ∑ k ∈ Finset.range m, δ k) * ∏ k ∈ Finset.range (m - j), (1 + g k)}
      ≤ P.prob m [] (⋃ p ∈ (Finset.univ ×ˢ Finset.range m : Finset (ι × ℕ)),
          {l | z ≤ |sumLast (P.trk_xi (X p.1) S (fun _ => 1) (p.2 + 1)) m l|}) := by
        refine P.prob_mono_of_support m fun l hl hpos hlA => ?_
        by_contra hnot
        apply hlA
        have hM : ∀ i, ∀ t < m,
            |sumLast (P.trk_xi (X i) S (fun _ => 1) (t + 1)) m l| < z := by
          intro i t ht
          by_contra hge
          apply hnot
          rw [Set.mem_iUnion₂]
          exact ⟨(i, t), Finset.mem_product.2 ⟨Finset.mem_univ _, Finset.mem_range.2 ht⟩,
            not_lt.1 hge⟩
        have hdet := P.trk_tracking_det X S e m g δ θ₀ z hg hδ hz hS0 hdrift he hcont hsmall
          l hl hpos hM
        intro j hj
        have h1 := hdet (m - j) (by omega)
        have h2 : m - (m - j) = j := by omega
        rw [h2] at h1
        exact h1
    _ ≤ ∑ p ∈ (Finset.univ ×ˢ Finset.range m : Finset (ι × ℕ)),
          P.prob m [] {l | z ≤ |sumLast (P.trk_xi (X p.1) S (fun _ => 1) (p.2 + 1)) m l|} :=
        P.prob_biUnion_le _ m [] _
    _ ≤ ∑ _p ∈ (Finset.univ ×ˢ Finset.range m : Finset (ι × ℕ)),
          2 * Real.exp (-(z ^ 2) / (8 * ∑ k ∈ Finset.range m, d k ^ 2)) :=
        Finset.sum_le_sum hE
    _ = 2 * (Fintype.card ι : ℝ) * m *
          Real.exp (-(z ^ 2) / (8 * ∑ k ∈ Finset.range m, d k ^ 2)) := by
        rw [Finset.sum_const, Finset.card_product, Finset.card_univ, Finset.card_range,
          nsmul_eq_mul]
        push_cast
        ring

/-- A linear recursion with martingale noise (notes, (15)–(16)). -/
theorem linear_recursion (N : List α → ℝ) (S : List α → Prop) (m : ℕ) (g₀ : ℕ → ℝ)
    (ρ D z : ℝ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (hz : 0 < z)
    (hdrift : ∀ h, S h → h.length < m →
      g₀ h.length - ρ * N h ≤ ∑ a, P.p h a * (N (a :: h) - N h))
    (hincr : ∀ h, S h → h.length < m → ∀ a, 0 < P.p h a → |N (a :: h) - N h| ≤ D) :
    P.prob m [] {l | (∀ j ≤ m, S (l.drop j)) ∧
        N l < (1 - ρ) ^ m * N [] + ∑ k ∈ Finset.range m, (1 - ρ) ^ (m - 1 - k) * g₀ k - z} ≤
      2 * Real.exp (-(z ^ 2) / (8 * D ^ 2 * m)) := by
  obtain ⟨q, hq⟩ : ∃ q : ℝ, q = 1 - ρ := ⟨_, rfl⟩
  rw [← hq]
  have hq0 : 0 ≤ q := by linarith
  have hq1 : q ≤ 1 := by linarith
  have hw : ∀ k, |q ^ (m - 1 - k)| ≤ 1 := fun k => by
    rw [abs_of_nonneg (pow_nonneg hq0 _)]
    exact pow_le_one₀ hq0 hq1
  have h1 : P.prob m [] {l | z ≤ |sumLast (P.trk_xi N S (fun k => q ^ (m - 1 - k)) m) m l|} ≤
      2 * Real.exp (-(z ^ 2) / (2 * ∑ _k ∈ Finset.range m, (2 * |D|) ^ 2)) :=
    P.azuma (P.trk_xi N S (fun k => q ^ (m - 1 - k)) m) (fun _ => 2 * |D|)
      (fun h => P.trk_xi_mean _ _ _ _ h)
      (fun h a hpa => P.trk_xi_abs_le N S (fun k => q ^ (m - 1 - k)) m h a D (hw _)
        (fun hS hlt a' ha' => hincr h hS hlt a' ha') hpa) m z hz
  have h2 : (2 : ℝ) * ∑ _k ∈ Finset.range m, (2 * |D|) ^ 2 = 8 * D ^ 2 * m := by
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_pow, sq_abs]
    ring
  rw [h2] at h1
  refine le_trans (P.prob_mono_of_support m fun l hl _ hlA => ?_) h1
  obtain ⟨hS, hN⟩ := hlA
  have h3 := P.trk_sumLast_xi N S (fun k => q ^ (m - 1 - k)) hl le_rfl
    (fun s _ => hS (m - s) (by omega))
  have hstep : ∀ s < m, q * N (l.drop (m - s)) +
      (g₀ s + ((N (l.drop (m - (s + 1))) - N (l.drop (m - s))) -
        P.trk_drift N (l.drop (m - s)))) ≤ N (l.drop (m - (s + 1))) := by
    intro s hs
    have h5 := hdrift _ (hS (m - s) (by omega)) (by rw [trk_length_drop hl hs.le]; exact hs)
    rw [trk_length_drop hl hs.le] at h5
    have h6 : P.trk_drift N (l.drop (m - s)) =
        ∑ a, P.p (l.drop (m - s)) a * (N (a :: l.drop (m - s)) - N (l.drop (m - s))) := rfl
    rw [← h6] at h5
    have h7 : q * N (l.drop (m - s)) = N (l.drop (m - s)) - ρ * N (l.drop (m - s)) := by
      rw [hq]
      ring
    linarith
  have h4 : q ^ m * N (l.drop (m - 0)) + ∑ k ∈ Finset.range m, q ^ (m - 1 - k) *
      (g₀ k + ((N (l.drop (m - (k + 1))) - N (l.drop (m - k))) -
        P.trk_drift N (l.drop (m - k)))) ≤ N (l.drop (m - m)) :=
    trk_linear_unroll q hq0 (fun s => N (l.drop (m - s)))
      (fun s => g₀ s + ((N (l.drop (m - (s + 1))) - N (l.drop (m - s))) -
        P.trk_drift N (l.drop (m - s)))) m hstep m le_rfl
  have h5 : ∑ k ∈ Finset.range m, q ^ (m - 1 - k) *
      (g₀ k + ((N (l.drop (m - (k + 1))) - N (l.drop (m - k))) -
        P.trk_drift N (l.drop (m - k)))) =
      ∑ k ∈ Finset.range m, q ^ (m - 1 - k) * g₀ k +
        sumLast (P.trk_xi N S (fun k => q ^ (m - 1 - k)) m) m l := by
    rw [h3, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ => by ring
  rw [trk_drop_all hl, Nat.sub_self, List.drop_zero, h5] at h4
  show z ≤ |sumLast (P.trk_xi N S (fun k => q ^ (m - 1 - k)) m) m l|
  rw [le_abs']
  left
  linarith

end TreeProcess

end A322859
