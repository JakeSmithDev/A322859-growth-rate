import A322859.Lower.Greedy.Basic

/-!
The probability of a path of the greedy process (notes, Section 5.2), deterministic part.

* `log_pathProb_le`: along a path `l` of `m < n` steps that is a matching and on which all
  tracked degrees stay within `θ ≤ 1/2`,
  `log π(l) ≤ ∑_k c^{(k)}_{e_k} + 2 θ m - 2 log n! + 2 log (n-m)!`.
* `refC_le`: the reference value of the path sum satisfies
  `∑_{k<m} (1/n) ∑_e w_e c^{(k)}_e ≤ ∑_e w_e log(n w_e) + ∑_s φ(1 - λ_s) + n + (n-m) C₀`.
-/

namespace A322859

namespace Greedy

open Finset

variable {n : ℕ} [LabelRule n] {w : Fin n → Fin n → ℝ} {b B γ : ℝ}

/-! ### The probability of a path -/

/-- `log (1 - θ) ≥ -2θ` for `0 ≤ θ ≤ 1/2`. -/
theorem pp_log_one_sub_ge {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1 / 2) :
    -(2 * θ) ≤ Real.log (1 - θ) := by
  have hpos : (0 : ℝ) < 1 - θ := by linarith
  have h := Real.one_sub_inv_le_log_of_pos hpos
  have h2 : (1 - θ)⁻¹ ≤ 1 + 2 * θ := by
    rw [inv_eq_one_div, div_le_iff₀ hpos]
    nlinarith [mul_nonneg h0 (by linarith : (0 : ℝ) ≤ 1 - 2 * θ)]
  linarith

/-- One step of the process: the logarithm of the transition probability of an available
cell. -/
theorem pp_step (hw : WeightHyp n w b B γ) {h : List (Cell n)} (hm : IsMatching h)
    (hk : h.length < n) {θ : ℝ} (hθ : θ ≤ 1 / 2) (hg : Good w h θ) {e : Cell n}
    (h1 : rowFree h e.1) (h2 : colFree h e.2) (h3 : lblFree h (lbl e)) :
    0 < greedyP w h e ∧
      Real.log (greedyP w h e) ≤
        cfun w h.length e + 2 * θ - 2 * Real.log ((n : ℝ) - h.length) := by
  have hn : 0 < n := by omega
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hθ0 : 0 ≤ θ := le_trans (abs_nonneg _) (hg.1 ⟨0, hn⟩)
  have hr := regular_of_good hw hm hk (by linarith) hg
  have hZ := (Z_bounds hw hm hk hg).1
  have hq := q_pos hk
  have hqs : 0 < ql w (lbl e) h.length := lt_of_lt_of_le hw.γ_pos (ql_ge hw (lbl e) hk.le)
  have hwpos := hw.w_pos e.1 e.2
  have h1θ : (0 : ℝ) < 1 - θ := by linarith
  have hZlow : 0 < (n : ℝ) * (1 - θ) := mul_pos hn' h1θ
  have hZpos : 0 < Z w h := lt_of_lt_of_le hZlow hZ
  have hqn : (n : ℝ) * q n h.length = (n : ℝ) - h.length := by
    rw [q_eq hn]
    field_simp
  rw [greedyP_of_regular hr, Y_of_free w h1 h2 h3]
  have hYpos : 0 < 1 / (q n h.length ^ 2 * ql w (lbl e) h.length) :=
    one_div_pos.mpr (mul_pos (pow_pos hq 2) hqs)
  refine ⟨div_pos (mul_pos hwpos hYpos) hZpos, ?_⟩
  have hlogZ : Real.log n - 2 * θ ≤ Real.log (Z w h) := by
    have h4 : Real.log ((n : ℝ) * (1 - θ)) ≤ Real.log (Z w h) := Real.log_le_log hZlow hZ
    rw [Real.log_mul hn'.ne' h1θ.ne'] at h4
    have h5 := pp_log_one_sub_ge hθ0 hθ
    linarith
  have hlog : Real.log (w e.1 e.2 * (1 / (q n h.length ^ 2 * ql w (lbl e) h.length)) / Z w h) =
      Real.log (w e.1 e.2) - 2 * Real.log (q n h.length) - Real.log (ql w (lbl e) h.length)
        - Real.log (Z w h) := by
    rw [Real.log_div (mul_pos hwpos hYpos).ne' hZpos.ne', Real.log_mul hwpos.ne' hYpos.ne',
      one_div, Real.log_inv, Real.log_mul (pow_pos hq 2).ne' hqs.ne', Real.log_pow]
    push_cast
    ring
  have hc : cfun w h.length e = Real.log n + Real.log (w e.1 e.2)
      - Real.log (ql w (lbl e) h.length) := by
    unfold cfun
    rw [Real.log_mul hn'.ne' hwpos.ne']
  have hnk : Real.log ((n : ℝ) - h.length) = Real.log n + Real.log (q n h.length) := by
    rw [← hqn, Real.log_mul hn'.ne' hq.ne']
  rw [hlog, hc, hnk]
  linarith

omit [LabelRule n] in
/-- `log (n-k)! = log (n-k) + log (n-k-1)!` for `k < n`. -/
theorem pp_log_factorial_sub {k : ℕ} (hk : k < n) :
    Real.log ((n - k).factorial : ℝ) =
      Real.log ((n : ℝ) - k) + Real.log ((n - (k + 1)).factorial : ℝ) := by
  have h1 : n - k = (n - (k + 1)) + 1 := by omega
  have h2 : (n - k).factorial = (n - k) * (n - (k + 1)).factorial := by
    conv_lhs => rw [h1, Nat.factorial_succ]
    rw [← h1]
  have hkn : (k : ℝ) < n := by exact_mod_cast hk
  have h3 : ((n - k).factorial : ℝ) = ((n : ℝ) - k) * ((n - (k + 1)).factorial : ℝ) := by
    rw [h2, Nat.cast_mul, Nat.cast_sub hk.le]
  have h4 : ((n : ℝ) - k) ≠ 0 := by
    have : (0 : ℝ) < (n : ℝ) - k := by linarith
    exact this.ne'
  have h5 : ((n - (k + 1)).factorial : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  rw [h3, Real.log_mul h4 h5]

/-- The bound on the logarithm of the path probability, by induction along the path. -/
theorem pp_log_pathProb_aux (hn : 0 < n) (hw : WeightHyp n w b B γ) {θ : ℝ} (hθ : θ ≤ 1 / 2)
    (l : List (Cell n)) (hlen : l.length ≤ n) (hmatch : IsMatching l)
    (hgood : ∀ j, Good w (l.drop j) θ) :
    0 < (greedy hn w).pathProb l ∧
      Real.log ((greedy hn w).pathProb l) ≤
        pathC w l + 2 * θ * l.length - 2 * Real.log (n.factorial : ℝ)
          + 2 * Real.log ((n - l.length).factorial : ℝ) := by
  induction l with
  | nil =>
    have h1 : (greedy hn w).pathProb [] = 1 := rfl
    have h2 : pathC w ([] : List (Cell n)) = 0 := rfl
    rw [h1, h2, Real.log_one]
    refine ⟨one_pos, ?_⟩
    simp
  | cons e h ih =>
    obtain ⟨hr1, hr2, hr3, hmh⟩ := (isMatching_cons e h).mp hmatch
    have hk : h.length < n := by
      rw [List.length_cons] at hlen
      omega
    have hgh : ∀ j, Good w (h.drop j) θ := fun j => by
      have h4 := hgood (j + 1)
      simpa using h4
    obtain ⟨ihpos, ihlog⟩ := ih hk.le hmh hgh
    have hg0 : Good w h θ := by
      have h4 := hgood 1
      simpa using h4
    obtain ⟨hppos, hplog⟩ := pp_step hw hmh hk hθ hg0 hr1 hr2 hr3
    have hpath : (greedy hn w).pathProb (e :: h) = greedyP w h e * (greedy hn w).pathProb h :=
      rfl
    have hfac := pp_log_factorial_sub hk
    have hpc : pathC w (e :: h) = cfun w h.length e + pathC w h := rfl
    rw [hpath]
    refine ⟨mul_pos hppos ihpos, ?_⟩
    rw [Real.log_mul hppos.ne' ihpos.ne', hpc, List.length_cons]
    push_cast
    linarith

theorem log_pathProb_le (hn : 0 < n) (hw : WeightHyp n w b B γ) {m : ℕ} (hm : m < n)
    (l : List (Cell n)) (hlen : l.length = m) (hmatch : IsMatching l) {θ : ℝ} (hθ : θ ≤ 1 / 2)
    (hgood : ∀ j ≤ m, Good w (l.drop j) θ) :
    Real.log ((greedy hn w).pathProb l) ≤
      pathC w l + 2 * θ * m - 2 * Real.log (n.factorial : ℝ)
        + 2 * Real.log ((n - m).factorial : ℝ) := by
  have hgood' : ∀ j, Good w (l.drop j) θ := by
    intro j
    rcases le_or_gt j m with hj | hj
    · exact hgood j hj
    · have h1 : l.drop j = l.drop m := by
        rw [List.drop_eq_nil_of_le (by omega), List.drop_eq_nil_of_le (by omega)]
      rw [h1]
      exact hgood m le_rfl
  have h := (pp_log_pathProb_aux hn hw hθ l (by omega) hmatch hgood').2
  rw [hlen] at h
  exact h

/-! ### The reference value -/

/-- `∫₀¹ -λ log (1 - tλ) dt = λ + (1-λ) log (1-λ)` for `0 ≤ λ < 1`. -/
theorem pp_integral {lam : ℝ} (h0 : 0 ≤ lam) (h1 : lam < 1) :
    ∫ t in (0 : ℝ)..1, -(lam * Real.log (1 - t * lam)) = lam + xlogx (1 - lam) := by
  have hpos : ∀ t ∈ Set.uIcc (0 : ℝ) 1, 0 < 1 - t * lam := by
    intro t ht
    rw [Set.uIcc_of_le zero_le_one] at ht
    have h2 := mul_le_mul_of_nonneg_right ht.2 h0
    linarith
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun u : ℝ => (1 - u * lam) * Real.log (1 - u * lam) + u * lam)
        (-(lam * Real.log (1 - t * lam))) t := by
    intro t ht
    have hp := hpos t ht
    have hne := hp.ne'
    have hd0 : HasDerivAt (fun u : ℝ => u * lam) lam t := by
      simpa using (hasDerivAt_id t).mul_const lam
    have hd1 : HasDerivAt (fun u : ℝ => 1 - u * lam) (-lam) t := hd0.const_sub 1
    have hd2 : HasDerivAt (fun u : ℝ => Real.log (1 - u * lam)) (-lam / (1 - t * lam)) t :=
      hd1.log hne
    have hd := (hd1.fun_mul hd2).fun_add hd0
    convert hd using 1
    linear_combination lam * mul_inv_cancel₀ hne
  have hint : IntervalIntegrable (fun t : ℝ => -(lam * Real.log (1 - t * lam)))
      MeasureTheory.volume 0 1 := by
    refine ContinuousOn.intervalIntegrable fun t ht => ContinuousAt.continuousWithinAt ?_
    have hp := hpos t ht
    have hc1 : ContinuousAt (fun u : ℝ => 1 - u * lam) t :=
      continuousAt_const.sub (continuousAt_id.mul continuousAt_const)
    exact (continuousAt_const.mul (hc1.log hp.ne')).neg
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp only [xlogx, one_mul, zero_mul, sub_zero, Real.log_one, mul_zero, add_zero]
  ring

omit [LabelRule n] in
/-- The left Riemann sum of the increasing function `-λ log (1 - tλ)` is at most its
integral. -/
theorem pp_riemann (hn : 0 < n) {m : ℕ} (hm : m ≤ n) {lam : ℝ} (h0 : 0 ≤ lam) (h1 : lam < 1) :
    ∑ k ∈ Finset.range m, -(lam * Real.log (1 - (k : ℝ) * lam / n)) ≤
      (n : ℝ) * (lam + xlogx (1 - lam)) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hnne : (n : ℝ) ≠ 0 := hn'.ne'
  have hnonneg : ∀ k ∈ Finset.range n, 0 ≤ -(lam * Real.log (1 - (k : ℝ) * lam / n)) := by
    intro k hk
    have hkn : (k : ℝ) ≤ n := by exact_mod_cast (Finset.mem_range.mp hk).le
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have h2 : 0 ≤ (k : ℝ) * lam / n := div_nonneg (mul_nonneg hk0 h0) hn'.le
    have h3 : (k : ℝ) * lam / n ≤ lam := by
      rw [div_le_iff₀ hn']
      have h4 := mul_le_mul_of_nonneg_right hkn h0
      linarith
    have hlog : Real.log (1 - (k : ℝ) * lam / n) ≤ 0 :=
      Real.log_nonpos (by linarith) (by linarith)
    have h5 := mul_nonneg h0 (neg_nonneg.mpr hlog)
    rwa [mul_neg] at h5
  have hmono : MonotoneOn (fun x : ℝ => -(lam * Real.log (1 - x / (n : ℝ) * lam)))
      (Set.Icc (0 : ℝ) (0 + (n : ℕ))) := by
    intro x _ y hy hxy
    have hy2 : y ≤ n := by
      have h2 := hy.2
      rwa [zero_add] at h2
    have hxn : x / n ≤ y / n := div_le_div_of_nonneg_right hxy hn'.le
    have hyn : y / n ≤ 1 := by
      rw [div_le_one hn']
      exact hy2
    have h2 := mul_le_mul_of_nonneg_right hyn h0
    have h3 := mul_le_mul_of_nonneg_right hxn h0
    have hpos : 0 < 1 - y / n * lam := by linarith
    have hle : 1 - y / n * lam ≤ 1 - x / n * lam := by linarith
    have hlog := Real.log_le_log hpos hle
    exact neg_le_neg (mul_le_mul_of_nonneg_left hlog h0)
  have hle := hmono.sum_le_integral
  have h4 : (∫ x in (0 : ℝ)..0 + (n : ℕ), -(lam * Real.log (1 - x / (n : ℝ) * lam)))
      = (n : ℝ) * (lam + xlogx (1 - lam)) := by
    rw [intervalIntegral.integral_comp_div (fun u => -(lam * Real.log (1 - u * lam))) hnne,
      zero_div, zero_add, div_self hnne, pp_integral h0 h1, smul_eq_mul]
  rw [h4] at hle
  calc ∑ k ∈ Finset.range m, -(lam * Real.log (1 - (k : ℝ) * lam / n))
      ≤ ∑ k ∈ Finset.range n, -(lam * Real.log (1 - (k : ℝ) * lam / n)) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hm)
          (fun k hk _ => hnonneg k hk)
    _ = ∑ i ∈ Finset.range n, -(lam * Real.log (1 - (0 + (i : ℝ)) / (n : ℝ) * lam)) := by
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [zero_add, mul_div_right_comm]
    _ ≤ (n : ℝ) * (lam + xlogx (1 - lam)) := hle

/-- `|log (n w_e)| ≤ |log b| + |log B|`. -/
theorem pp_abs_log_le (hn : 0 < n) (hw : WeightHyp n w b B γ) (i j : Fin n) :
    |Real.log ((n : ℝ) * w i j)| ≤ |Real.log b| + |Real.log B| := by
  obtain ⟨h1, h2⟩ := hw.mul_mem hn i j
  have hb := hw.b_pos
  have hl1 : Real.log b ≤ Real.log ((n : ℝ) * w i j) := Real.log_le_log hb h1
  have hl2 : Real.log ((n : ℝ) * w i j) ≤ Real.log B :=
    Real.log_le_log (lt_of_lt_of_le hb h1) h2
  rw [abs_le]
  constructor
  · linarith [neg_abs_le (Real.log b), abs_nonneg (Real.log B)]
  · linarith [le_abs_self (Real.log B), abs_nonneg (Real.log b)]

/-- `|∑_e w_e log (n w_e)| ≤ n (|log b| + |log B|)`. -/
theorem pp_abs_sum_le (hn : 0 < n) (hw : WeightHyp n w b B γ) :
    |∑ i, ∑ j, w i j * Real.log ((n : ℝ) * w i j)| ≤
      (n : ℝ) * (|Real.log b| + |Real.log B|) := by
  calc |∑ i, ∑ j, w i j * Real.log ((n : ℝ) * w i j)|
      ≤ ∑ i, |∑ j, w i j * Real.log ((n : ℝ) * w i j)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin n, (|Real.log b| + |Real.log B|) := by
        refine Finset.sum_le_sum fun i _ => ?_
        calc |∑ j, w i j * Real.log ((n : ℝ) * w i j)|
            ≤ ∑ j, |w i j * Real.log ((n : ℝ) * w i j)| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ j, w i j * (|Real.log b| + |Real.log B|) := by
              refine Finset.sum_le_sum fun j _ => ?_
              rw [abs_mul, abs_of_pos (hw.w_pos i j)]
              exact mul_le_mul_of_nonneg_left (pp_abs_log_le hn hw i j) (hw.w_pos i j).le
          _ = |Real.log b| + |Real.log B| := by
              rw [← Finset.sum_mul, hw.row i, one_mul]
    _ = (n : ℝ) * (|Real.log b| + |Real.log B|) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- Grouping the cells by label. -/
theorem pp_sum_by_label (w : Fin n → Fin n → ℝ) (k : ℕ) :
    ∑ e : Cell n, w e.1 e.2 * Real.log (ql w (lbl e) k) =
      ∑ s ∈ Finset.Icc (-(n : ℤ)) (2 * (n : ℤ) - 1),
        lblWeight w s * Real.log (ql w s k) := by
  rw [sum_cells_by_label (fun e => w e.1 e.2 * Real.log (ql w (lbl e) k))]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [basic_lblWeight_eq, Fintype.sum_prod_type, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hs : lbl (i, j) = s
  · simp [hs]
  · simp [hs]

/-- The reference value, with the cells grouped by label. -/
theorem pp_refC_eq (w : Fin n → Fin n → ℝ) (m : ℕ) :
    refC w m = (m : ℝ) / n * (∑ i, ∑ j, w i j * Real.log ((n : ℝ) * w i j))
      + (1 / (n : ℝ)) * ∑ s ∈ Finset.Icc (-(n : ℤ)) (2 * (n : ℤ) - 1),
          ∑ k ∈ Finset.range m,
            -(lblWeight w s * Real.log (1 - (k : ℝ) * lblWeight w s / n)) := by
  have hinner : ∀ k : ℕ, ∑ e : Cell n, w e.1 e.2 * cfun w k e =
      (∑ i, ∑ j, w i j * Real.log ((n : ℝ) * w i j))
        - ∑ s ∈ Finset.Icc (-(n : ℤ)) (2 * (n : ℤ) - 1),
            lblWeight w s * Real.log (ql w s k) := by
    intro k
    have h1 : ∑ e : Cell n, w e.1 e.2 * cfun w k e =
        ∑ e : Cell n, w e.1 e.2 * Real.log ((n : ℝ) * w e.1 e.2)
          - ∑ e : Cell n, w e.1 e.2 * Real.log (ql w (lbl e) k) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun e _ => ?_
      unfold cfun
      ring
    rw [h1, pp_sum_by_label, Fintype.sum_prod_type]
  calc refC w m
      = ∑ k ∈ Finset.range m,
          ((1 / (n : ℝ)) * (∑ i, ∑ j, w i j * Real.log ((n : ℝ) * w i j))
            + (1 / (n : ℝ)) * ∑ s ∈ Finset.Icc (-(n : ℤ)) (2 * (n : ℤ) - 1),
                -(lblWeight w s * Real.log (1 - (k : ℝ) * lblWeight w s / n))) := by
        unfold refC
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [hinner k, Finset.sum_neg_distrib]
        unfold ql
        ring
    _ = (m : ℝ) / n * (∑ i, ∑ j, w i j * Real.log ((n : ℝ) * w i j))
          + (1 / (n : ℝ)) * ∑ s ∈ Finset.Icc (-(n : ℤ)) (2 * (n : ℤ) - 1),
              ∑ k ∈ Finset.range m,
                -(lblWeight w s * Real.log (1 - (k : ℝ) * lblWeight w s / n)) := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
          ← Finset.mul_sum, Finset.sum_comm (s := Finset.range m)]
        ring

theorem refC_le (hn : 0 < n) (hw : WeightHyp n w b B γ) {m : ℕ} (hm : m ≤ n) :
    refC w m ≤
      ∑ i, ∑ j, w i j * Real.log ((n : ℝ) * w i j)
        + ∑ s ∈ Finset.Icc (-(n : ℤ)) (2 * (n : ℤ) - 1), xlogx (1 - lblWeight w s)
        + n + ((n : ℝ) - m) * (|Real.log b| + |Real.log B|) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hnne : (n : ℝ) ≠ 0 := hn'.ne'
  have hmn : (m : ℝ) ≤ n := by exact_mod_cast hm
  have hS := pp_abs_sum_le hn hw
  have hlab : ∀ s ∈ Finset.Icc (-(n : ℤ)) (2 * (n : ℤ) - 1),
      ∑ k ∈ Finset.range m,
          -(lblWeight w s * Real.log (1 - (k : ℝ) * lblWeight w s / n)) ≤
        (n : ℝ) * (lblWeight w s + xlogx (1 - lblWeight w s)) := fun s _ =>
    pp_riemann hn hm (hw.lblWeight_nonneg s) (by linarith [hw.cap s, hw.γ_pos])
  have hsum := Finset.sum_le_sum hlab
  rw [← Finset.mul_sum, Finset.sum_add_distrib, sum_lblWeight hw] at hsum
  rw [pp_refC_eq]
  have h2 : (1 / (n : ℝ)) * ∑ s ∈ Finset.Icc (-(n : ℤ)) (2 * (n : ℤ) - 1),
      ∑ k ∈ Finset.range m,
        -(lblWeight w s * Real.log (1 - (k : ℝ) * lblWeight w s / n)) ≤
      (n : ℝ) + ∑ s ∈ Finset.Icc (-(n : ℤ)) (2 * (n : ℤ) - 1),
        xlogx (1 - lblWeight w s) := by
    have h3 := mul_le_mul_of_nonneg_left hsum (one_div_pos.mpr hn').le
    rw [← mul_assoc, one_div, inv_mul_cancel₀ hnne, one_mul] at h3
    rw [one_div]
    exact h3
  obtain ⟨S, hSdef⟩ : ∃ S : ℝ, S = ∑ i, ∑ j, w i j * Real.log ((n : ℝ) * w i j) := ⟨_, rfl⟩
  obtain ⟨C, hCdef⟩ : ∃ C : ℝ, C = |Real.log b| + |Real.log B| := ⟨_, rfl⟩
  rw [← hSdef, ← hCdef] at hS
  rw [← hSdef, ← hCdef]
  have hS' := abs_le.mp hS
  have hfrac : 0 ≤ ((n : ℝ) - m) / n := div_nonneg (by linarith) hn'.le
  have e1 : (m : ℝ) / n * S = S - ((n : ℝ) - m) / n * S := by
    rw [sub_div, div_self hnne]
    ring
  have e2 : ((n : ℝ) - m) / n * ((n : ℝ) * C) = ((n : ℝ) - m) * C := by
    field_simp
  have h3 := mul_le_mul_of_nonneg_left hS'.1 hfrac
  rw [e1]
  linarith

end Greedy

end A322859
