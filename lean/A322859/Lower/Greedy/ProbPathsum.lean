import A322859.Lower.Greedy.Events
import A322859.Lower.Greedy.Basic

/-!
Concentration of the path sum (notes, Section 5.2, first half of (17)).

With probability at least `5/6` (for large `n`), on the tracking event the sum
`∑_k c^{(k)}_{e_k}` along the path is at most its reference value
`∑_{k<m} (1/n) ∑_e w_e c^{(k)}_e` plus `ε n`.

The conditional mean of `c^{(k)}_{e_k}` given the history `h` is `n W_{c^{(k)}}(h) / Z(h)`,
which on the tracking event is close to `W_{c^{(k)}}([])`; the centred observations are
bounded, and `TreeProcess.azuma` controls their sum.
-/

namespace A322859

namespace Greedy

open Finset

section

variable {n : ℕ} [LabelRule n] {w : Fin n → Fin n → ℝ} {b B γ : ℝ}

/-! ### Bounds on `cfun` -/

theorem ps_abs_log_le {a c x : ℝ} (ha : 0 < a) (hax : a ≤ x) (hxc : x ≤ c) :
    |Real.log x| ≤ |Real.log a| + |Real.log c| := by
  have hx : 0 < x := lt_of_lt_of_le ha hax
  have h1 : Real.log a ≤ Real.log x := Real.log_le_log ha hax
  have h2 : Real.log x ≤ Real.log c := Real.log_le_log hx hxc
  have h3 := neg_abs_le (Real.log a)
  have h4 := abs_nonneg (Real.log c)
  have h5 := le_abs_self (Real.log c)
  have h6 := abs_nonneg (Real.log a)
  rw [abs_le]
  constructor <;> linarith

/-- `|c^{(k)}_e| ≤ |log b| + |log B| + |log γ|` for `k ≤ n`. -/
theorem ps_cfun_abs_le (hw : WeightHyp n w b B γ) (hn : 0 < n) {k : ℕ} (hk : k ≤ n)
    (e : Cell n) : |cfun w k e| ≤ |Real.log b| + |Real.log B| + |Real.log γ| := by
  have h1 := hw.mul_mem hn e.1 e.2
  have h2 := ps_abs_log_le hw.b_pos h1.1 h1.2
  have h3 := ps_abs_log_le hw.γ_pos (ql_ge hw (lbl e) hk) (ql_le_one hw (lbl e) k)
  rw [Real.log_one, abs_zero, add_zero] at h3
  unfold cfun
  have h4 := abs_sub (Real.log ((n : ℝ) * w e.1 e.2)) (Real.log (ql w (lbl e) k))
  linarith

theorem ps_sum_w (hw : WeightHyp n w b B γ) : ∑ e : Cell n, w e.1 e.2 = n := by
  rw [Fintype.sum_prod_type]
  simp [hw.row]

/-- `|W_{c^{(k)}}([])| ≤ |log b| + |log B| + |log γ|` for `k ≤ n`. -/
theorem ps_Wc_nil_abs_le (hw : WeightHyp n w b B γ) (hn : 0 < n) {k : ℕ} (hk : k ≤ n) :
    |Wc w (cfun w k) []| ≤ |Real.log b| + |Real.log B| + |Real.log γ| := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [Wc_nil, abs_mul, abs_of_pos (one_div_pos.mpr hn')]
  have h1 : |∑ e : Cell n, w e.1 e.2 * cfun w k e| ≤
      (n : ℝ) * (|Real.log b| + |Real.log B| + |Real.log γ|) := by
    calc |∑ e : Cell n, w e.1 e.2 * cfun w k e|
        ≤ ∑ e : Cell n, |w e.1 e.2 * cfun w k e| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ e : Cell n, w e.1 e.2 * (|Real.log b| + |Real.log B| + |Real.log γ|) := by
          refine Finset.sum_le_sum fun e _ => ?_
          rw [abs_mul, abs_of_pos (hw.w_pos _ _)]
          exact mul_le_mul_of_nonneg_left (ps_cfun_abs_le hw hn hk e) (hw.w_pos _ _).le
      _ = (n : ℝ) * (|Real.log b| + |Real.log B| + |Real.log γ|) := by
          rw [← Finset.sum_mul, ps_sum_w hw]
  calc 1 / (n : ℝ) * |∑ e : Cell n, w e.1 e.2 * cfun w k e|
      ≤ 1 / (n : ℝ) * ((n : ℝ) * (|Real.log b| + |Real.log B| + |Real.log γ|)) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = |Real.log b| + |Real.log B| + |Real.log γ| := by
        field_simp

/-! ### The centred observations -/

/-- The conditional mean of `c^{(k)}_{e_k}` given the history `h` (`k = h.length`). -/
noncomputable def ps_mu (w : Fin n → Fin n → ℝ) (h : List (Cell n)) : ℝ :=
  ∑ e : Cell n, greedyP w h e * cfun w h.length e

open Classical in
/-- The centred observations: `c^{(k)}_{e} - μ(h)` at the step from `h` to `e :: h`, switched off
outside the tracking event. -/
noncomputable def ps_xi (w : Fin n → Fin n → ℝ) (m : ℕ) : List (Cell n) → ℝ
  | [] => 0
  | e :: h =>
    if IsMatching h ∧ Good w h (1 / 2) ∧ h.length < m then cfun w h.length e - ps_mu w h else 0

theorem ps_xi_cons_of (w : Fin n → Fin n → ℝ) (m : ℕ) (e : Cell n) (h : List (Cell n))
    (hc : IsMatching h ∧ Good w h (1 / 2) ∧ h.length < m) :
    ps_xi w m (e :: h) = cfun w h.length e - ps_mu w h := by
  classical
  simp only [ps_xi]
  rw [ite_eq_left hc]

theorem ps_xi_cons_of_not (w : Fin n → Fin n → ℝ) (m : ℕ) (e : Cell n) (h : List (Cell n))
    (hc : ¬(IsMatching h ∧ Good w h (1 / 2) ∧ h.length < m)) :
    ps_xi w m (e :: h) = 0 := by
  classical
  simp only [ps_xi]
  rw [ite_eq_right hc]

theorem ps_xi_mean (hn : 0 < n) (w : Fin n → Fin n → ℝ) (m : ℕ) (h : List (Cell n)) :
    ∑ e : Cell n, greedyP w h e * ps_xi w m (e :: h) = 0 := by
  by_cases hc : IsMatching h ∧ Good w h (1 / 2) ∧ h.length < m
  · have h1 : ∀ e : Cell n, greedyP w h e * ps_xi w m (e :: h) =
        greedyP w h e * cfun w h.length e - greedyP w h e * ps_mu w h := by
      intro e
      rw [ps_xi_cons_of w m e h hc, mul_sub]
    simp_rw [h1]
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, greedyP_sum_one hn, one_mul]
    exact sub_self _
  · have h1 : ∀ e : Cell n, greedyP w h e * ps_xi w m (e :: h) = 0 := by
      intro e
      rw [ps_xi_cons_of_not w m e h hc, mul_zero]
    simp_rw [h1]
    exact Finset.sum_const_zero

theorem ps_mu_abs_le (hw : WeightHyp n w b B γ) (hn : 0 < n) {h : List (Cell n)}
    (hk : h.length ≤ n) : |ps_mu w h| ≤ |Real.log b| + |Real.log B| + |Real.log γ| := by
  unfold ps_mu
  calc |∑ e : Cell n, greedyP w h e * cfun w h.length e|
      ≤ ∑ e : Cell n, |greedyP w h e * cfun w h.length e| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ e : Cell n, greedyP w h e * (|Real.log b| + |Real.log B| + |Real.log γ|) := by
        refine Finset.sum_le_sum fun e _ => ?_
        rw [abs_mul, abs_of_nonneg (greedyP_nonneg w h e)]
        exact mul_le_mul_of_nonneg_left (ps_cfun_abs_le hw hn hk e) (greedyP_nonneg w h e)
    _ = |Real.log b| + |Real.log B| + |Real.log γ| := by
        rw [← Finset.sum_mul, greedyP_sum_one hn, one_mul]

theorem ps_xi_abs_le (hw : WeightHyp n w b B γ) (hn : 0 < n) {m : ℕ} (hm : m ≤ n) (e : Cell n)
    (h : List (Cell n)) :
    |ps_xi w m (e :: h)| ≤ 2 * (|Real.log b| + |Real.log B| + |Real.log γ| + 1) := by
  have hC : 0 ≤ |Real.log b| + |Real.log B| + |Real.log γ| := by positivity
  by_cases hc : IsMatching h ∧ Good w h (1 / 2) ∧ h.length < m
  · rw [ps_xi_cons_of w m e h hc]
    have hk : h.length ≤ n := by omega
    have h1 := ps_cfun_abs_le hw hn hk e
    have h2 := ps_mu_abs_le hw hn hk
    have h3 := abs_sub (cfun w h.length e) (ps_mu w h)
    linarith
  · rw [ps_xi_cons_of_not w m e h hc, abs_zero]
    linarith

/-! ### Path lemmas -/

/-- The sum of the conditional means along the path `l`. -/
noncomputable def ps_muSum (w : Fin n → Fin n → ℝ) : List (Cell n) → ℝ
  | [] => 0
  | _ :: h => ps_mu w h + ps_muSum w h

/-- Along a path all of whose proper suffixes are tracked, the path sum is the sum of the centred
observations plus the sum of the conditional means. -/
theorem ps_pathC_eq (w : Fin n → Fin n → ℝ) (m : ℕ) (l : List (Cell n))
    (hl : ∀ j < l.length, IsMatching (l.drop (j + 1)) ∧ Good w (l.drop (j + 1)) (1 / 2) ∧
      (l.drop (j + 1)).length < m) :
    pathC w l = TreeProcess.sumLast (ps_xi w m) l.length l + ps_muSum w l := by
  induction l with
  | nil => simp [pathC, TreeProcess.sumLast, ps_muSum]
  | cons e h ih =>
    have h0 := hl 0 (by simp)
    simp only [zero_add, List.drop_succ_cons, List.drop_zero] at h0
    have ih' := ih (fun j hj => by
      have h1 := hl (j + 1) (by simp only [List.length_cons]; omega)
      simpa using h1)
    rw [List.length_cons, TreeProcess.sumLast_succ', List.tail_cons, pathC, ps_muSum,
      ps_xi_cons_of w m e h h0, ih']
    ring

theorem ps_muSum_le (w : Fin n → Fin n → ℝ) (V : ℕ → ℝ) (l : List (Cell n))
    (hl : ∀ j < l.length, ps_mu w (l.drop (j + 1)) ≤ V (l.drop (j + 1)).length) :
    ps_muSum w l ≤ ∑ k ∈ Finset.range l.length, V k := by
  induction l with
  | nil => simp [ps_muSum]
  | cons e h ih =>
    have h0 := hl 0 (by simp)
    simp only [zero_add, List.drop_succ_cons, List.drop_zero] at h0
    have ih' := ih (fun j hj => by
      have h1 := hl (j + 1) (by simp only [List.length_cons]; omega)
      simpa using h1)
    rw [ps_muSum, List.length_cons, Finset.sum_range_succ]
    linarith

/-! ### The conditional mean on the tracking event -/

theorem ps_good_mono {h : List (Cell n)} {θ θ' : ℝ} (hθ : θ ≤ θ') (hg : Good w h θ) :
    Good w h θ' :=
  ⟨fun i => (hg.1 i).trans hθ, fun j => (hg.2.1 j).trans hθ, fun s => (hg.2.2 s).trans hθ⟩

/-- In a regular state the conditional mean is `n W_c(h) / Z(h)`. -/
theorem ps_mu_eq (w : Fin n → Fin n → ℝ) (hn : 0 < n) {h : List (Cell n)} (hr : Regular w h) :
    ps_mu w h = (n : ℝ) / Z w h * Wc w (cfun w h.length) h := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hZ : Z w h ≠ 0 := hr.1.ne'
  unfold ps_mu Wc
  simp_rw [greedyP_of_regular hr]
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  field_simp

theorem ps_ratio_aux {N Z θ : ℝ} (hN : 0 < N) (hθ0 : 0 ≤ θ) (hθ : θ ≤ 1 / 2)
    (hZ1 : N * (1 - θ) ≤ Z) (hZ2 : Z ≤ N * (1 + θ)) : |N / Z - 1| ≤ 2 * θ := by
  have hZpos : 0 < Z := by nlinarith [mul_nonneg hN.le (sub_nonneg.mpr hθ)]
  have hNθ : 0 ≤ N * θ := mul_nonneg hN.le hθ0
  rw [abs_le]
  constructor
  · rw [le_sub_iff_add_le, le_div_iff₀ hZpos]
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 1 - 2 * θ) (sub_nonneg.mpr hZ2),
      mul_nonneg hNθ hθ0]
  · rw [sub_le_iff_le_add, div_le_iff₀ hZpos]
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 1 + 2 * θ) (sub_nonneg.mpr hZ1),
      mul_nonneg hNθ (by linarith : (0 : ℝ) ≤ 1 - 2 * θ)]

/-- On the tracking event the conditional mean is at most its reference value plus a small
error. -/
theorem ps_mu_le (hw : WeightHyp n w b B γ) (hn : 0 < n) {h : List (Cell n)}
    (hm : IsMatching h) (hk : h.length < n) {θ ε' : ℝ} (hθ0 : 0 ≤ θ) (hθ : θ ≤ 1 / 2)
    (hg : Good w h θ)
    (hW : |Wc w (cfun w h.length) h - Wc w (cfun w h.length) []| ≤ ε') :
    ps_mu w h ≤ Wc w (cfun w h.length) [] + ε' +
      2 * θ * (|Real.log b| + |Real.log B| + |Real.log γ| + ε') := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hr := regular_of_good hw hm hk (by linarith) hg
  have hZ := Z_bounds hw hm hk hg
  rw [ps_mu_eq w hn hr]
  have hW₀ := ps_Wc_nil_abs_le hw hn hk.le
  have ht := ps_ratio_aux hn' hθ0 hθ hZ.1 hZ.2
  generalize Wc w (cfun w h.length) h = W at hW ⊢
  generalize Wc w (cfun w h.length) [] = W₀ at hW hW₀ ⊢
  generalize (n : ℝ) / Z w h = t at ht ⊢
  generalize |Real.log b| + |Real.log B| + |Real.log γ| = C at hW₀ ⊢
  have hε' : 0 ≤ ε' := le_trans (abs_nonneg _) hW
  have hWabs : |W| ≤ C + ε' := by
    have h1 := abs_sub_abs_le_abs_sub W W₀
    linarith
  have key : t * W = W + (t - 1) * W := by ring
  have h5 : (t - 1) * W ≤ |t - 1| * |W| := by
    rw [← abs_mul]
    exact le_abs_self _
  have h6 : |t - 1| * |W| ≤ 2 * θ * (C + ε') :=
    mul_le_mul ht hWabs (abs_nonneg _) (by linarith)
  have h7 := (abs_le.mp hW).2
  linarith

/-- The deterministic part: on the tracking event the path sum is at most the sum of the centred
observations plus the reference value plus a small error. -/
theorem ps_deterministic (hw : WeightHyp n w b B γ) (hn : 0 < n) {m : ℕ} (hm : m ≤ n)
    {θ ε' : ℝ} (hθ0 : 0 ≤ θ) (hθ : θ ≤ 1 / 2) {l : List (Cell n)} (hl : l.length = m)
    (ht : TrackOK w m θ ε' l) :
    pathC w l ≤ TreeProcess.sumLast (ps_xi w m) m l + refC w m +
      (m : ℝ) * (ε' + 2 * θ * (|Real.log b| + |Real.log B| + |Real.log γ| + ε')) := by
  have hdrop : ∀ j < l.length, (l.drop (j + 1)).length < m := by
    intro j hj
    rw [List.length_drop]
    omega
  have h1 := ps_pathC_eq w m l (fun j hj => by
    obtain ⟨hmat, hgood, -⟩ := ht (j + 1) (by omega)
    exact ⟨hmat, ps_good_mono hθ hgood, hdrop j hj⟩)
  have h2 := ps_muSum_le w
    (fun k => Wc w (cfun w k) [] + ε' +
      2 * θ * (|Real.log b| + |Real.log B| + |Real.log γ| + ε')) l (fun j hj => by
    obtain ⟨hmat, hgood, hWc⟩ := ht (j + 1) (by omega)
    have hlt := hdrop j hj
    exact ps_mu_le hw hn hmat (by omega) hθ0 hθ hgood (hWc _ hlt))
  have h3 : ∑ k ∈ Finset.range l.length, (Wc w (cfun w k) [] + ε' +
      2 * θ * (|Real.log b| + |Real.log B| + |Real.log γ| + ε')) =
      refC w m + (m : ℝ) * (ε' + 2 * θ * (|Real.log b| + |Real.log B| + |Real.log γ| + ε')) := by
    rw [hl, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.sum_const,
      Finset.card_range, nsmul_eq_mul, nsmul_eq_mul]
    have h4 : ∑ k ∈ Finset.range m, Wc w (cfun w k) [] = refC w m := by
      unfold refC
      exact Finset.sum_congr rfl fun k _ => Wc_nil w (cfun w k)
    rw [h4]
    ring
  rw [hl] at h1
  linarith

/-! ### The probabilistic part -/

/-- The probabilistic part, with the numerical inequalities as hypotheses. -/
theorem ps_prob_core (hw : WeightHyp n w b B γ) (hn : 0 < n) {m : ℕ} (hmn : m ≤ n) {ε θ : ℝ}
    (hε : 0 < ε) (hθ0 : 0 ≤ θ) (hθ : θ ≤ 1 / 2)
    (hnum1 : 2 * θ * (|Real.log b| + |Real.log B| + |Real.log γ| + 1 + ε / 4) ≤ ε / 4)
    (hnum2 : 2 * Real.exp (-(ε ^ 2 / (128 * (|Real.log b| + |Real.log B| + |Real.log γ| + 1) ^ 2)
      * n)) ≤ 1 / 6) :
    (greedy hn w).prob m []
      {l | TrackOK w m θ (ε / 4) l ∧ refC w m + ε * n < pathC w l} ≤ 1 / 6 := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hmn' : (m : ℝ) ≤ n := by exact_mod_cast hmn
  have hC : 0 ≤ |Real.log b| + |Real.log B| + |Real.log γ| := by positivity
  generalize hCdef : |Real.log b| + |Real.log B| + |Real.log γ| = C at hnum1 hnum2 hC
  have hz : 0 < ε / 4 * n := by positivity
  have hsub : (greedy hn w).prob m []
      {l | TrackOK w m θ (ε / 4) l ∧ refC w m + ε * n < pathC w l} ≤
      (greedy hn w).prob m [] {l | ε / 4 * n ≤ |TreeProcess.sumLast (ps_xi w m) m l|} := by
    apply TreeProcess.prob_mono_of_support
    intro l hl _ hA
    obtain ⟨ht, hlt⟩ := hA
    show ε / 4 * n ≤ |TreeProcess.sumLast (ps_xi w m) m l|
    by_contra hcon
    rw [not_le] at hcon
    have h1 := ps_deterministic hw hn hmn hθ0 hθ hl ht
    rw [hCdef] at h1
    have h2 := le_abs_self (TreeProcess.sumLast (ps_xi w m) m l)
    have h3 : (m : ℝ) * (ε / 4 + 2 * θ * (C + ε / 4)) ≤ (n : ℝ) * (ε / 2) := by
      have h4 : 0 ≤ ε / 4 + 2 * θ * (C + ε / 4) := by positivity
      have h5 : ε / 4 + 2 * θ * (C + ε / 4) ≤ ε / 2 := by nlinarith
      calc (m : ℝ) * (ε / 4 + 2 * θ * (C + ε / 4))
          ≤ (n : ℝ) * (ε / 4 + 2 * θ * (C + ε / 4)) := mul_le_mul_of_nonneg_right hmn' h4
        _ ≤ (n : ℝ) * (ε / 2) := mul_le_mul_of_nonneg_left h5 hn'.le
    linarith
  have haz := (greedy hn w).azuma (ps_xi w m) (fun _ => 2 * (C + 1)) (ps_xi_mean hn w m)
    (fun h a _ => by
      have h1 := ps_xi_abs_le hw hn hmn a h
      rw [hCdef] at h1
      exact h1) m (ε / 4 * n) hz
  rcases Nat.eq_zero_or_pos m with hm0 | hmpos
  · have hempty : {l : List (Cell n) | ε / 4 * n ≤ |TreeProcess.sumLast (ps_xi w m) m l|} = ∅ := by
      ext l
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
      rw [hm0, TreeProcess.sumLast_zero', abs_zero]
      exact hz
    rw [hempty, TreeProcess.prob_empty'] at hsub
    linarith
  · have hmpos' : (0 : ℝ) < m := by exact_mod_cast hmpos
    have hC1 : (0 : ℝ) < C + 1 := by linarith
    have hsumd : ∑ k ∈ Finset.range m, (fun _ : ℕ => 2 * (C + 1)) k ^ 2 =
        (m : ℝ) * (2 * (C + 1)) ^ 2 := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    rw [hsumd] at haz
    have hD : 0 < 2 * ((m : ℝ) * (2 * (C + 1)) ^ 2) := by positivity
    have hexp : -((ε / 4 * n) ^ 2) / (2 * ((m : ℝ) * (2 * (C + 1)) ^ 2)) ≤
        -(ε ^ 2 / (128 * (C + 1) ^ 2) * n) := by
      rw [neg_div, neg_le_neg_iff, le_div_iff₀ hD]
      have e1 : ε ^ 2 / (128 * (C + 1) ^ 2) * n * (2 * ((m : ℝ) * (2 * (C + 1)) ^ 2)) =
          ε ^ 2 * n * m / 16 := by
        field_simp
        ring
      rw [e1]
      have h1 : ε ^ 2 * n * m ≤ ε ^ 2 * n * n :=
        mul_le_mul_of_nonneg_left hmn' (by positivity)
      nlinarith
    have h4 := Real.exp_le_exp.mpr hexp
    linarith

/-! ### Analytic lemmas -/

theorem ps_eventually_theta {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in Filter.atTop, (n : ℝ) ^ (-(1 / 4 : ℝ)) ≤ δ := by
  have h1 : Filter.Tendsto (fun n : ℕ => (n : ℝ) ^ (-(1 / 4 : ℝ))) Filter.atTop (nhds 0) :=
    (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp tendsto_natCast_atTop_atTop
  exact h1.eventually_le_const hδ

theorem ps_eventually_exp {c : ℝ} (hc : 0 < c) :
    ∀ᶠ n : ℕ in Filter.atTop, 2 * Real.exp (-(c * n)) ≤ 1 / 6 := by
  have h1 : Filter.Tendsto (fun n : ℕ => c * (n : ℝ)) Filter.atTop Filter.atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop hc
  have h2 : Filter.Tendsto (fun n : ℕ => Real.exp (-(c * (n : ℝ)))) Filter.atTop (nhds 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp h1
  have h3 := h2.eventually_le_const (by norm_num : (0 : ℝ) < 1 / 12)
  filter_upwards [h3] with n hn
  linarith

end

/-! ### Assembly -/

theorem prob_pathsum (b B γ ε : ℝ) (hε : 0 < ε) :
    ∃ ε' : ℝ, 0 < ε' ∧ ∃ N : ℕ, ∀ (n : ℕ) [LabelRule n], N ≤ n →
      ∀ (hn : 0 < n) (w : Fin n → Fin n → ℝ), WeightHyp n w b B γ →
      (greedy hn w).prob (mm n) []
        {l | TrackOK w (mm n) ((n : ℝ) ^ (-(1 / 4 : ℝ))) ε' l ∧
          refC w (mm n) + ε * n < pathC w l} ≤ 1 / 6 := by
  refine ⟨ε / 4, by positivity, ?_⟩
  have hC : 0 ≤ |Real.log b| + |Real.log B| + |Real.log γ| := by positivity
  have hD : 0 < 8 * (|Real.log b| + |Real.log B| + |Real.log γ| + 1 + ε / 4) := by positivity
  have hδ : 0 < min (1 / 2 : ℝ)
      (ε / (8 * (|Real.log b| + |Real.log B| + |Real.log γ| + 1 + ε / 4))) :=
    lt_min (by norm_num) (div_pos hε hD)
  have hc : 0 < ε ^ 2 / (128 * (|Real.log b| + |Real.log B| + |Real.log γ| + 1) ^ 2) := by
    positivity
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
    ((ps_eventually_theta hδ).and (ps_eventually_exp hc))
  refine ⟨N, fun n _ hNn hn w hw => ?_⟩
  obtain ⟨h1, h2⟩ := hN n hNn
  have hθ0 : 0 ≤ (n : ℝ) ^ (-(1 / 4 : ℝ)) := Real.rpow_nonneg (Nat.cast_nonneg n) _
  have h3 := h1.trans (min_le_right _ _)
  rw [le_div_iff₀ hD] at h3
  exact ps_prob_core hw hn (Nat.sub_le _ _) hε hθ0 (h1.trans (min_le_left _ _))
    (by linarith) h2

end Greedy

end A322859
