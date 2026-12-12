import A322859.Lower.Tracking
import A322859.Lower.Greedy.Events
import A322859.Lower.Greedy.DriftRow
import A322859.Lower.Greedy.DriftCol
import A322859.Lower.Greedy.DriftLbl
import A322859.Lower.Greedy.DriftW

/-!
Simultaneous concentration of the tracked variables (notes, Section 4.3, (14)).

With probability at least `5/6` (for large `n`), at every time `t ≤ m = n - ⌈n/log² n⌉` the
history is a matching, every tracked degree is within `n^(-1/4)` of its initial value, and
every `W_{c^{(k)}}` is within `ε'` of its initial value.

This is the abstract tracking lemma `TreeProcess.tracking` applied to the family
`Drow`, `Dcol`, `Dlbl` (labels in `[-n, 2n-1]`) and `Wc (cfun w k)` (`k < m`), with the drift
and increment bounds `drift_Drow`, `drift_Dcol`, `drift_Dlbl`, `drift_Wc`.
-/

namespace A322859

namespace Greedy

open Finset

/-! ### The tracked family -/

/-- The labels that can occur on the `n × n` board. -/
abbrev pt_Lab (n : ℕ) : Type := ↥(Finset.Icc (-(n : ℤ)) (2 * (n : ℤ) - 1))

/-- The index type of the tracked degrees: rows, columns and labels. -/
abbrev pt_V (n : ℕ) : Type := Fin n ⊕ Fin n ⊕ pt_Lab n

/-- The index type of all the tracked variables: the degrees and the sums `W_{c^{(k)}}`,
`k < m`. -/
abbrev pt_ι (n m : ℕ) : Type := pt_V n ⊕ Fin m

/-- The tracked degrees. -/
noncomputable def pt_XD {n : ℕ} [LabelRule n] (w : Fin n → Fin n → ℝ) : pt_V n → List (Cell n) → ℝ
  | Sum.inl i, h => Drow w h i
  | Sum.inr (Sum.inl j), h => Dcol w h j
  | Sum.inr (Sum.inr s), h => Dlbl w h s.1

/-- The tracked variables. -/
noncomputable def pt_X {n : ℕ} [LabelRule n] (w : Fin n → Fin n → ℝ) (m : ℕ) :
    pt_ι n m → List (Cell n) → ℝ
  | Sum.inl v, h => pt_XD w v h
  | Sum.inr k, h => Wc w (cfun w k) h

/-- The largest deviation of a tracked degree from its initial value (`E_k` in the notes). -/
noncomputable def pt_e {n : ℕ} [LabelRule n] (w : Fin n → Fin n → ℝ) (h : List (Cell n)) : ℝ :=
  ⨆ v : pt_V n, |pt_XD w v h - pt_XD w v []|

/-- The drift coefficient `C / (n - k)`. -/
noncomputable def pt_g (C : ℝ) (n k : ℕ) : ℝ := C / ((n - k : ℕ) : ℝ)

/-- The drift error `C n / (n - k)³`. -/
noncomputable def pt_δ (C : ℝ) (n k : ℕ) : ℝ := C * n / ((n - k : ℕ) : ℝ) ^ 3

/-- The increment bound `C n / (n - k)²`. -/
noncomputable def pt_d (C : ℝ) (n k : ℕ) : ℝ := C * n / ((n - k : ℕ) : ℝ) ^ 2

theorem pt_card (n m : ℕ) (hm : m ≤ n) : (Fintype.card (pt_ι n m) : ℝ) ≤ 6 * n := by
  have h1 : Fintype.card (pt_ι n m) = n + (n + 3 * n) + m := by
    simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_coe, Int.card_Icc]
    omega
  rw [h1]
  have h2 : (m : ℝ) ≤ n := by exact_mod_cast hm
  push_cast
  linarith

section

variable {n : ℕ} [LabelRule n] {w : Fin n → Fin n → ℝ} {b B γ : ℝ}

theorem pt_good_of_le (hw : WeightHyp n w b B γ) (h : List (Cell n)) {θ : ℝ} (hθ : 0 ≤ θ)
    (hb : ∀ v : pt_V n, |pt_XD w v h - pt_XD w v []| ≤ θ) : Good w h θ := by
  refine ⟨fun i => ?_, fun j => ?_, fun s => ?_⟩
  · have h1 : |Drow w h i - Drow w [] i| ≤ θ := hb (Sum.inl i)
    rwa [Drow_nil hw] at h1
  · have h1 : |Dcol w h j - Dcol w [] j| ≤ θ := hb (Sum.inr (Sum.inl j))
    rwa [Dcol_nil hw] at h1
  · by_cases hs : s ∈ Finset.Icc (-(n : ℤ)) (2 * (n : ℤ) - 1)
    · have h1 : |Dlbl w h s - Dlbl w [] s| ≤ θ := hb (Sum.inr (Sum.inr ⟨s, hs⟩))
      rwa [Dlbl_nil] at h1
    · rw [Dlbl_eq_zero w h hs, lblWeight_eq_zero w hs, sub_zero, abs_zero]
      exact hθ

theorem pt_le_of_good (hw : WeightHyp n w b B γ) (h : List (Cell n)) {θ : ℝ}
    (hg : Good w h θ) (v : pt_V n) : |pt_XD w v h - pt_XD w v []| ≤ θ := by
  rcases v with i | j | s
  · show |Drow w h i - Drow w [] i| ≤ θ
    rw [Drow_nil hw]
    exact hg.1 i
  · show |Dcol w h j - Dcol w [] j| ≤ θ
    rw [Dcol_nil hw]
    exact hg.2.1 j
  · show |Dlbl w h s.1 - Dlbl w [] s.1| ≤ θ
    rw [Dlbl_nil]
    exact hg.2.2 s.1

theorem pt_good_mono {h : List (Cell n)} {θ θ' : ℝ} (hg : Good w h θ) (hθ : θ ≤ θ') :
    Good w h θ' :=
  ⟨fun i => (hg.1 i).trans hθ, fun j => (hg.2.1 j).trans hθ, fun s => (hg.2.2 s).trans hθ⟩

theorem pt_e_nonneg (w : Fin n → Fin n → ℝ) (h : List (Cell n)) : 0 ≤ pt_e w h :=
  Real.iSup_nonneg fun _ => abs_nonneg _

theorem pt_le_e (w : Fin n → Fin n → ℝ) (h : List (Cell n)) (v : pt_V n) :
    |pt_XD w v h - pt_XD w v []| ≤ pt_e w h :=
  Finite.le_ciSup (fun v : pt_V n => |pt_XD w v h - pt_XD w v []|) v

theorem pt_e_le (w : Fin n → Fin n → ℝ) (h : List (Cell n)) {θ : ℝ} (hθ : 0 ≤ θ)
    (hb : ∀ v : pt_V n, |pt_XD w v h - pt_XD w v []| ≤ θ) : pt_e w h ≤ θ :=
  Real.iSup_le hb hθ

theorem pt_good_e (hw : WeightHyp n w b B γ) (h : List (Cell n)) : Good w h (pt_e w h) :=
  pt_good_of_le hw h (pt_e_nonneg w h) (pt_le_e w h)

/-- The arrays `c^{(k)}` are bounded, uniformly in `k ≤ n`. -/
theorem pt_cfun_le (hw : WeightHyp n w b B γ) (hn : 0 < n) {k : ℕ} (hk : k ≤ n) (e : Cell n) :
    |cfun w k e| ≤ |Real.log b| + |Real.log B| + |Real.log γ| + 1 := by
  obtain ⟨h1, h2⟩ := hw.mul_mem hn e.1 e.2
  have hb := hw.b_pos
  have hγ := hw.γ_pos
  have h3 : γ ≤ ql w (lbl e) k := ql_ge hw (lbl e) hk
  have h4 : ql w (lbl e) k ≤ 1 := ql_le_one hw (lbl e) k
  have h5 : Real.log b ≤ Real.log ((n : ℝ) * w e.1 e.2) := Real.log_le_log hb h1
  have h6 : Real.log ((n : ℝ) * w e.1 e.2) ≤ Real.log B :=
    Real.log_le_log (lt_of_lt_of_le hb h1) h2
  have h7 : Real.log γ ≤ Real.log (ql w (lbl e) k) := Real.log_le_log hγ h3
  have h8 : Real.log (ql w (lbl e) k) ≤ 0 :=
    Real.log_nonpos (le_of_lt (lt_of_lt_of_le hγ h3)) h4
  have a1 := neg_abs_le (Real.log b)
  have a2 := le_abs_self (Real.log B)
  have a3 := neg_abs_le (Real.log γ)
  have a4 := abs_nonneg (Real.log B)
  have a5 := abs_nonneg (Real.log b)
  have a6 := abs_nonneg (Real.log γ)
  unfold cfun
  rw [abs_le]
  constructor <;> linarith

end

/-- The drift and increment bounds for the whole tracked family, with a common constant. -/
theorem pt_drift (b B γ : ℝ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (n : ℕ) [LabelRule n] (w : Fin n → Fin n → ℝ), WeightHyp n w b B γ →
      ∀ m : ℕ, m ≤ n → ∀ h : List (Cell n), IsMatching h → h.length + 2 ≤ n →
      ∀ θ : ℝ, 0 ≤ θ → θ ≤ 1 / 2 → Good w h θ → ∀ i : pt_ι n m,
        |∑ e : Cell n, greedyP w h e * (pt_X w m i (e :: h) - pt_X w m i h)| ≤
            C * (θ / ((n : ℝ) - h.length) + n / ((n : ℝ) - h.length) ^ 3) ∧
          ∀ e : Cell n, 0 < greedyP w h e →
            |pt_X w m i (e :: h) - pt_X w m i h| ≤ C * n / ((n : ℝ) - h.length) ^ 2 := by
  obtain ⟨C₁, hC₁, H₁⟩ := drift_Drow b B γ
  obtain ⟨C₂, hC₂, H₂⟩ := drift_Dcol b B γ
  obtain ⟨C₃, hC₃, H₃⟩ := drift_Dlbl b B γ
  obtain ⟨C₄, hC₄, H₄⟩ := drift_Wc b B γ
  obtain ⟨C₀, hC₀⟩ : ∃ C₀ : ℝ, C₀ = |Real.log b| + |Real.log B| + |Real.log γ| + 1 := ⟨_, rfl⟩
  have hC₀pos : 0 ≤ C₀ := by
    rw [hC₀]
    positivity
  have hCC := mul_nonneg hC₄ hC₀pos
  obtain ⟨C, hCdef⟩ : ∃ C : ℝ, C = 1 + C₁ + C₂ + C₃ + C₄ * C₀ := ⟨_, rfl⟩
  refine ⟨C, by linarith, ?_⟩
  intro n _ w hw m hmn h hm hk θ hθ0 hθ hg i
  have hn : 0 < n := by omega
  have hD : (0 : ℝ) < (n : ℝ) - h.length := by
    have h1 : ((h.length + 2 : ℕ) : ℝ) ≤ n := by exact_mod_cast hk
    push_cast at h1
    linarith
  have hX : 0 ≤ θ / ((n : ℝ) - h.length) + n / ((n : ℝ) - h.length) ^ 3 := by positivity
  have hY : 0 ≤ (n : ℝ) / ((n : ℝ) - h.length) ^ 2 := by positivity
  have key : ∀ (C' x : ℝ), C' ≤ C →
      x ≤ C' * (θ / ((n : ℝ) - h.length) + n / ((n : ℝ) - h.length) ^ 3) →
      x ≤ C * (θ / ((n : ℝ) - h.length) + n / ((n : ℝ) - h.length) ^ 3) :=
    fun C' x hC' hx => hx.trans (mul_le_mul_of_nonneg_right hC' hX)
  have key2 : ∀ (C' x : ℝ), C' ≤ C → x ≤ C' * n / ((n : ℝ) - h.length) ^ 2 →
      x ≤ C * n / ((n : ℝ) - h.length) ^ 2 := by
    intro C' x hC' hx
    rw [mul_div_assoc] at hx ⊢
    exact hx.trans (mul_le_mul_of_nonneg_right hC' hY)
  rcases i with (i | j | s) | k
  · obtain ⟨h1, h2⟩ := H₁ n w hw h hm hk θ hθ hg i
    exact ⟨key C₁ _ (by linarith) h1, fun e he => key2 C₁ _ (by linarith) (h2 e he)⟩
  · obtain ⟨h1, h2⟩ := H₂ n w hw h hm hk θ hθ hg j
    exact ⟨key C₂ _ (by linarith) h1, fun e he => key2 C₂ _ (by linarith) (h2 e he)⟩
  · obtain ⟨h1, h2⟩ := H₃ n w hw h hm hk θ hθ hg s.1
    exact ⟨key C₃ _ (by linarith) h1, fun e he => key2 C₃ _ (by linarith) (h2 e he)⟩
  · have hk' : (k : ℕ) ≤ n := le_trans k.isLt.le hmn
    obtain ⟨h1, h2⟩ := H₄ n w hw (cfun w k) C₀
      (fun e => by rw [hC₀]; exact pt_cfun_le hw hn hk' e) h hm hk θ hθ hg
    exact ⟨key (C₄ * C₀) _ (by linarith) h1,
      fun e he => key2 (C₄ * C₀) _ (by linarith) (h2 e he)⟩

/-! ### Application of the tracking lemma -/

/-- The tracking lemma applied to the greedy process, with the smallness conditions as
hypotheses. -/
theorem pt_apply {b B γ : ℝ} {n : ℕ} [LabelRule n] (hn : 0 < n) {w : Fin n → Fin n → ℝ}
    (hw : WeightHyp n w b B γ) (C : ℝ) (hC : 0 ≤ C)
    (hdr : ∀ h : List (Cell n), IsMatching h → h.length + 2 ≤ n →
      ∀ θ : ℝ, 0 ≤ θ → θ ≤ 1 / 2 → Good w h θ → ∀ i : pt_ι n (mm n),
        |∑ e : Cell n, greedyP w h e * (pt_X w (mm n) i (e :: h) - pt_X w (mm n) i h)| ≤
            C * (θ / ((n : ℝ) - h.length) + n / ((n : ℝ) - h.length) ^ 3) ∧
          ∀ e : Cell n, 0 < greedyP w h e →
            |pt_X w (mm n) i (e :: h) - pt_X w (mm n) i h| ≤
              C * n / ((n : ℝ) - h.length) ^ 2)
    (hr : 2 ≤ rr n) (z θ ε' : ℝ) (hz : 0 < z) (hθ : 0 ≤ θ)
    (h1 : (z + ∑ k ∈ range (mm n), pt_δ C n k) * ∏ k ∈ range (mm n), (1 + pt_g C n k) ≤ 1 / 2)
    (h2 : (z + ∑ k ∈ range (mm n), pt_δ C n k) * ∏ k ∈ range (mm n), (1 + pt_g C n k) ≤ θ)
    (h3 : (z + ∑ k ∈ range (mm n), pt_δ C n k) * ∏ k ∈ range (mm n), (1 + pt_g C n k) ≤ ε')
    (h4 : 2 * (6 * (n : ℝ)) * (mm n) *
      Real.exp (-(z ^ 2) / (8 * ∑ k ∈ range (mm n), pt_d C n k ^ 2)) ≤ 1 / 6) :
    (greedy hn w).prob (mm n) [] {l | ¬TrackOK w (mm n) θ ε' l} ≤ 1 / 6 := by
  have hmn : mm n ≤ n := Nat.sub_le _ _
  have hlen : ∀ h : List (Cell n), h.length < mm n → h.length + 2 ≤ n := by
    intro h hh
    unfold mm at hh
    omega
  have hcast : ∀ k : ℕ, k < mm n → ((n - k : ℕ) : ℝ) = (n : ℝ) - k := by
    intro k hk
    rw [Nat.cast_sub (by omega)]
  have hg : ∀ k, 0 ≤ pt_g C n k := fun k => div_nonneg hC (Nat.cast_nonneg _)
  have hδ : ∀ k, 0 ≤ pt_δ C n k := fun k => by
    unfold pt_δ
    positivity
  have hS0 : IsMatching ([] : List (Cell n)) ∧ Good w [] (1 / 2) :=
    ⟨isMatching_nil, pt_good_mono (good_nil hw) (by norm_num)⟩
  have hdrift : ∀ h : List (Cell n), IsMatching h ∧ Good w h (1 / 2) → h.length < mm n →
      ∀ i : pt_ι n (mm n),
      |∑ a, (greedy hn w).p h a * (pt_X w (mm n) i (a :: h) - pt_X w (mm n) i h)| ≤
        pt_g C n h.length * pt_e w h + pt_δ C n h.length := by
    intro h hS hk i
    have he12 : pt_e w h ≤ 1 / 2 := pt_e_le w h (by norm_num) (pt_le_of_good hw h hS.2)
    obtain ⟨d1, -⟩ := hdr h hS.1 (hlen h hk) (pt_e w h) (pt_e_nonneg w h) he12
      (pt_good_e hw h) i
    refine le_of_le_of_eq d1 ?_
    unfold pt_g pt_δ
    rw [hcast _ hk]
    ring
  have hincr : ∀ h : List (Cell n), IsMatching h ∧ Good w h (1 / 2) → h.length < mm n →
      ∀ (i : pt_ι n (mm n)) (a : Cell n), 0 < (greedy hn w).p h a →
      |pt_X w (mm n) i (a :: h) - pt_X w (mm n) i h| ≤ pt_d C n h.length := by
    intro h hS hk i a ha
    have he12 : pt_e w h ≤ 1 / 2 := pt_e_le w h (by norm_num) (pt_le_of_good hw h hS.2)
    obtain ⟨-, d2⟩ := hdr h hS.1 (hlen h hk) (pt_e w h) (pt_e_nonneg w h) he12
      (pt_good_e hw h) i
    refine le_of_le_of_eq (d2 a ha) ?_
    unfold pt_d
    rw [hcast _ hk]
  have he : ∀ h : List (Cell n), IsMatching h ∧ Good w h (1 / 2) → ∀ θ : ℝ, 0 ≤ θ →
      (∀ i : pt_ι n (mm n), |pt_X w (mm n) i h - pt_X w (mm n) i []| ≤ θ) → pt_e w h ≤ θ :=
    fun h _ θ hθ hb => pt_e_le w h hθ (fun v => hb (Sum.inl v))
  have hcont : ∀ h : List (Cell n), IsMatching h ∧ Good w h (1 / 2) → h.length < mm n →
      ∀ a : Cell n, 0 < (greedy hn w).p h a →
      (∀ i : pt_ι n (mm n), |pt_X w (mm n) i (a :: h) - pt_X w (mm n) i []| ≤ 1 / 2) →
      IsMatching (a :: h) ∧ Good w (a :: h) (1 / 2) := by
    intro h hS hk a ha hb
    have hlt : h.length < n := by
      have := hlen h hk
      omega
    have hreg : Regular w h := regular_of_good hw hS.1 hlt (by norm_num) hS.2
    exact ⟨isMatching_cons_of_pos hreg hS.1 ha,
      pt_good_of_le hw _ (by norm_num) (fun v => hb (Sum.inl v))⟩
  have htr := (greedy hn w).tracking (pt_X w (mm n))
    (fun h => IsMatching h ∧ Good w h (1 / 2)) (pt_e w) (mm n) (pt_g C n) (pt_δ C n)
    (pt_d C n) (1 / 2) z hg hδ hz hS0 hdrift hincr he hcont h1
  have hA : 0 ≤ z + ∑ k ∈ range (mm n), pt_δ C n k :=
    add_nonneg hz.le (Finset.sum_nonneg fun k _ => hδ k)
  refine le_trans ((greedy hn w).prob_mono (mm n) [] ?_) (le_trans htr ?_)
  · intro l hl hall
    apply hl
    intro j hj
    obtain ⟨hSj, hbj⟩ := hall j hj
    have hΓ : ∏ k ∈ range (mm n - j), (1 + pt_g C n k) ≤
        ∏ k ∈ range (mm n), (1 + pt_g C n k) :=
      TreeProcess.trk_prod_mono (pt_g C n) hg (Nat.sub_le _ _)
    have hbd : ∀ i : pt_ι n (mm n), |pt_X w (mm n) i (l.drop j) - pt_X w (mm n) i []| ≤
        (z + ∑ k ∈ range (mm n), pt_δ C n k) * ∏ k ∈ range (mm n), (1 + pt_g C n k) :=
      fun i => (hbj i).trans (mul_le_mul_of_nonneg_left hΓ hA)
    exact ⟨hSj.1, pt_good_of_le hw _ hθ (fun v => (hbd (Sum.inl v)).trans h2),
      fun k hk => (hbd (Sum.inr ⟨k, hk⟩)).trans h3⟩
  · refine le_trans ?_ h4
    have hcard := pt_card n (mm n) hmn
    have hexp := (Real.exp_pos (-(z ^ 2) / (8 * ∑ k ∈ range (mm n), pt_d C n k ^ 2))).le
    have hm0 : (0 : ℝ) ≤ (mm n : ℝ) := Nat.cast_nonneg _
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcard (by norm_num)) hm0) hexp

/-! ### Analytic estimates -/

/-- Before step `m = n - r`, at least `r ≥ n / log² n` rows are free. -/
theorem pt_sub_ge {n k : ℕ} (hk : k < mm n) :
    (n : ℝ) / Real.log n ^ 2 ≤ ((n - k : ℕ) : ℝ) := by
  have h1 : (n : ℝ) / Real.log n ^ 2 ≤ rr n := Nat.le_ceil _
  have h2 : rr n ≤ n - k := by
    unfold mm at hk
    omega
  have h3 : (rr n : ℝ) ≤ ((n - k : ℕ) : ℝ) := by exact_mod_cast h2
  exact h1.trans h3

/-- `∑_{k<m} C n / (n-k)³ ≤ C log⁶ n / n`. -/
theorem pt_sum_δ_le {C : ℝ} (hC : 0 ≤ C) {n : ℕ} (hn : 0 < n) (hl : 0 < Real.log n) :
    ∑ k ∈ range (mm n), pt_δ C n k ≤ C * Real.log n ^ 6 / n := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hρ : 0 < (n : ℝ) / Real.log n ^ 2 := by positivity
  have hterm : ∀ k ∈ range (mm n),
      pt_δ C n k ≤ C * n / ((n : ℝ) / Real.log n ^ 2) ^ 3 := by
    intro k hk
    have hx := pt_sub_ge (Finset.mem_range.1 hk)
    unfold pt_δ
    exact div_le_div_of_nonneg_left (by positivity) (by positivity)
      (pow_le_pow_left₀ hρ.le hx 3)
  have h1 := Finset.sum_le_card_nsmul _ _ _ hterm
  rw [Finset.card_range, nsmul_eq_mul] at h1
  have hmn : (mm n : ℝ) ≤ n := by exact_mod_cast Nat.sub_le n (rr n)
  have h2 : (mm n : ℝ) * (C * n / ((n : ℝ) / Real.log n ^ 2) ^ 3) ≤
      n * (C * n / ((n : ℝ) / Real.log n ^ 2) ^ 3) :=
    mul_le_mul_of_nonneg_right hmn (by positivity)
  have h3 : (n : ℝ) * (C * n / ((n : ℝ) / Real.log n ^ 2) ^ 3) = C * Real.log n ^ 6 / n := by
    field_simp
  linarith

/-- `∑_{k<m} (C n / (n-k)²)² ≤ C² log⁸ n / n`. -/
theorem pt_sum_d_le {C : ℝ} (hC : 0 ≤ C) {n : ℕ} (hn : 0 < n) (hl : 0 < Real.log n) :
    ∑ k ∈ range (mm n), pt_d C n k ^ 2 ≤ C ^ 2 * Real.log n ^ 8 / n := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hρ : 0 < (n : ℝ) / Real.log n ^ 2 := by positivity
  have hterm : ∀ k ∈ range (mm n),
      pt_d C n k ^ 2 ≤ (C * n / ((n : ℝ) / Real.log n ^ 2) ^ 2) ^ 2 := by
    intro k hk
    have hx := pt_sub_ge (Finset.mem_range.1 hk)
    have hpos : 0 < ((n - k : ℕ) : ℝ) := lt_of_lt_of_le hρ hx
    unfold pt_d
    exact pow_le_pow_left₀ (by positivity)
      (div_le_div_of_nonneg_left (by positivity) (by positivity)
        (pow_le_pow_left₀ hρ.le hx 2)) 2
  have h1 := Finset.sum_le_card_nsmul _ _ _ hterm
  rw [Finset.card_range, nsmul_eq_mul] at h1
  have hmn : (mm n : ℝ) ≤ n := by exact_mod_cast Nat.sub_le n (rr n)
  have h2 : (mm n : ℝ) * (C * n / ((n : ℝ) / Real.log n ^ 2) ^ 2) ^ 2 ≤
      n * (C * n / ((n : ℝ) / Real.log n ^ 2) ^ 2) ^ 2 :=
    mul_le_mul_of_nonneg_right hmn (by positivity)
  have h3 : (n : ℝ) * (C * n / ((n : ℝ) / Real.log n ^ 2) ^ 2) ^ 2 =
      C ^ 2 * Real.log n ^ 8 / n := by
    field_simp
  linarith

theorem pt_sum_d_pos {C : ℝ} (hC : 0 < C) {n : ℕ} (hm : 0 < mm n) :
    0 < ∑ k ∈ range (mm n), pt_d C n k ^ 2 := by
  apply Finset.sum_pos
  · intro k hk
    have hk' := Finset.mem_range.1 hk
    have h1 : 0 < n - k := by
      unfold mm at hk'
      omega
    have h2 : (0 : ℝ) < ((n - k : ℕ) : ℝ) := by exact_mod_cast h1
    have h3 : (0 : ℝ) < n := by
      have h4 : 0 < n := by omega
      exact_mod_cast h4
    unfold pt_d
    positivity
  · exact ⟨0, Finset.mem_range.2 hm⟩

/-- `1/i ≤ log i - log (i-1)`. -/
theorem pt_inv_le_log {i : ℕ} (hi : 2 ≤ i) :
    1 / (i : ℝ) ≤ Real.log i - Real.log ((i - 1 : ℕ) : ℝ) := by
  have h1 : ((i - 1 : ℕ) : ℝ) = (i : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega)]
    simp
  have h2 : (2 : ℝ) ≤ i := by exact_mod_cast hi
  have hi0 : (0 : ℝ) < i := by linarith
  have hi1 : (0 : ℝ) < (i : ℝ) - 1 := by linarith
  have h3 := Real.log_le_sub_one_of_pos (div_pos hi1 hi0)
  rw [Real.log_div hi1.ne' hi0.ne'] at h3
  have h4 : ((i : ℝ) - 1) / i - 1 = -(1 / (i : ℝ)) := by
    field_simp
    ring
  rw [h1]
  linarith

/-- `∑_{k<m} 1/(n-k) = ∑_{i=r+1}^n 1/i ≤ log n - log r`. -/
theorem pt_harmonic {n : ℕ} (hr1 : 1 ≤ rr n) (hrn : rr n ≤ n) :
    ∑ k ∈ range (mm n), 1 / ((n - k : ℕ) : ℝ) ≤ Real.log n - Real.log (rr n) := by
  have hterm : ∀ k ∈ range (mm n), 1 / ((n - k : ℕ) : ℝ) ≤
      Real.log ((n - k : ℕ) : ℝ) - Real.log ((n - (k + 1) : ℕ) : ℝ) := by
    intro k hk
    have hk' := Finset.mem_range.1 hk
    have h1 : 2 ≤ n - k := by
      unfold mm at hk'
      omega
    have h2 := pt_inv_le_log h1
    have h3 : n - k - 1 = n - (k + 1) := by omega
    rwa [h3] at h2
  have h1 := Finset.sum_le_sum hterm
  have h2 : ∑ k ∈ range (mm n),
      (Real.log ((n - k : ℕ) : ℝ) - Real.log ((n - (k + 1) : ℕ) : ℝ)) =
      Real.log ((n - 0 : ℕ) : ℝ) - Real.log ((n - mm n : ℕ) : ℝ) :=
    Finset.sum_range_sub' (fun k => Real.log ((n - k : ℕ) : ℝ)) (mm n)
  have h3 : n - mm n = rr n := by
    unfold mm
    omega
  rw [h2, h3, Nat.sub_zero] at h1
  exact h1

/-- `∏_{k<m} (1 + C/(n-k)) ≤ (log n)^(2C)`. -/
theorem pt_prod_g_le {C : ℝ} (hC : 0 ≤ C) {n : ℕ} (hl : 0 < Real.log n) (hr1 : 1 ≤ rr n)
    (hrn : rr n ≤ n) :
    ∏ k ∈ range (mm n), (1 + pt_g C n k) ≤ Real.log n ^ (2 * C) := by
  have hg : ∀ k, 0 ≤ pt_g C n k := fun k => div_nonneg hC (Nat.cast_nonneg _)
  have h1 : ∏ k ∈ range (mm n), (1 + pt_g C n k) ≤
      ∏ k ∈ range (mm n), Real.exp (pt_g C n k) :=
    Finset.prod_le_prod₀ (fun k _ => by linarith [hg k])
      (fun k _ => by linarith [Real.add_one_le_exp (pt_g C n k)])
  rw [← Real.exp_sum] at h1
  have h2 : ∑ k ∈ range (mm n), pt_g C n k =
      C * ∑ k ∈ range (mm n), 1 / ((n - k : ℕ) : ℝ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    unfold pt_g
    ring
  have hn0 : 0 < n := by omega
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn0
  have hr' : (0 : ℝ) < rr n := by exact_mod_cast hr1
  have hl2 : 0 < Real.log n ^ 2 := by positivity
  have h3 : Real.log n - Real.log (rr n) ≤ 2 * Real.log (Real.log n) := by
    have h5 : Real.log (Real.log n ^ 2) = 2 * Real.log (Real.log n) := by
      rw [Real.log_pow]
      norm_num
    rw [← Real.log_div hn'.ne' hr'.ne', ← h5]
    apply Real.log_le_log (div_pos hn' hr')
    rw [div_le_iff₀ hr']
    have h6 : (n : ℝ) / Real.log n ^ 2 ≤ rr n := Nat.le_ceil _
    rw [div_le_iff₀ hl2] at h6
    linarith
  have h4 := pt_harmonic hr1 hrn
  calc ∏ k ∈ range (mm n), (1 + pt_g C n k)
      ≤ Real.exp (∑ k ∈ range (mm n), pt_g C n k) := h1
    _ ≤ Real.exp (Real.log (Real.log n) * (2 * C)) := by
        apply Real.exp_le_exp.2
        rw [h2]
        have h7 := mul_le_mul_of_nonneg_left (h4.trans h3) hC
        linarith
    _ = Real.log n ^ (2 * C) := (Real.rpow_def_of_pos hl _).symm

/-- The smallness conditions of `pt_apply`, from explicit growth conditions on `n`. -/
theorem pt_numeric {C : ℝ} (hC : 1 ≤ C) {n : ℕ} (ha : 2 ≤ Real.log n)
    (hb : 2 * Real.log n ^ 2 ≤ (n : ℝ))
    (hc : C * Real.log n ^ 6 ≤ (n : ℝ) ^ (2 / 3 : ℝ))
    (hd : 2 * Real.log n ^ (2 * C) ≤ (n : ℝ) ^ (1 / 24 : ℝ))
    (hf : 24 * C ^ 2 * Real.log n ^ 9 ≤ (n : ℝ) ^ (1 / 3 : ℝ))
    (hg : 72 ≤ n) :
    2 ≤ rr n ∧
    ((n : ℝ) ^ (-(1 / 3 : ℝ)) + ∑ k ∈ range (mm n), pt_δ C n k) *
        ∏ k ∈ range (mm n), (1 + pt_g C n k) ≤ (n : ℝ) ^ (-(1 / 4 : ℝ)) ∧
    2 * (6 * (n : ℝ)) * (mm n) * Real.exp (-(((n : ℝ) ^ (-(1 / 3 : ℝ))) ^ 2) /
        (8 * ∑ k ∈ range (mm n), pt_d C n k ^ 2)) ≤ 1 / 6 := by
  have hn0 : 0 < n := by omega
  have hx72 : (72 : ℝ) ≤ n := by exact_mod_cast hg
  have hx : (0 : ℝ) < n := by linarith
  have hx1 : (1 : ℝ) ≤ n := by linarith
  have hl : 0 < Real.log n := by linarith
  have hC0 : 0 ≤ C := by linarith
  have hl2 : 0 < Real.log n ^ 2 := by positivity
  have hr2 : 2 ≤ rr n := by
    have h1 : ((1 : ℕ) : ℝ) < (n : ℝ) / Real.log n ^ 2 := by
      rw [lt_div_iff₀ hl2]
      push_cast
      linarith
    exact Nat.lt_ceil.2 h1
  have hrn : rr n ≤ n := by
    apply Nat.ceil_le.2
    rw [div_le_iff₀ hl2]
    have h1 : 1 ≤ Real.log n ^ 2 := by nlinarith
    exact le_mul_of_one_le_right hx.le h1
  have e1 : (n : ℝ) ^ (2 / 3 : ℝ) = (n : ℝ) ^ (-(1 / 3 : ℝ)) * n := by
    rw [← Real.rpow_add_one hx.ne']
    congr 1
    norm_num
  have e2 : (n : ℝ) ^ (1 / 3 : ℝ) = ((n : ℝ) ^ (-(1 / 3 : ℝ))) ^ 2 * n := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx.le, ← Real.rpow_add_one hx.ne']
    congr 1
    norm_num
  have hz : 0 < (n : ℝ) ^ (-(1 / 3 : ℝ)) := Real.rpow_pos_of_pos hx _
  refine ⟨hr2, ?_, ?_⟩
  · have hA : ∑ k ∈ range (mm n), pt_δ C n k ≤ (n : ℝ) ^ (-(1 / 3 : ℝ)) := by
      refine (pt_sum_δ_le hC0 hn0 hl).trans ?_
      rw [div_le_iff₀ hx, ← e1]
      exact hc
    have hΓ := pt_prod_g_le hC0 hl (by omega) hrn
    have hΓ0 : 0 ≤ ∏ k ∈ range (mm n), (1 + pt_g C n k) :=
      Finset.prod_nonneg fun k _ => by
        have h1 : 0 ≤ pt_g C n k := div_nonneg hC0 (Nat.cast_nonneg _)
        linarith
    calc ((n : ℝ) ^ (-(1 / 3 : ℝ)) + ∑ k ∈ range (mm n), pt_δ C n k) *
          ∏ k ∈ range (mm n), (1 + pt_g C n k)
        ≤ (2 * (n : ℝ) ^ (-(1 / 3 : ℝ))) * Real.log n ^ (2 * C) :=
          mul_le_mul (by linarith) hΓ hΓ0 (by positivity)
      _ = (n : ℝ) ^ (-(1 / 3 : ℝ)) * (2 * Real.log n ^ (2 * C)) := by ring
      _ ≤ (n : ℝ) ^ (-(1 / 3 : ℝ)) * (n : ℝ) ^ (1 / 24 : ℝ) :=
          mul_le_mul_of_nonneg_left hd hz.le
      _ = (n : ℝ) ^ (-(1 / 3 : ℝ) + 1 / 24) := (Real.rpow_add hx _ _).symm
      _ ≤ (n : ℝ) ^ (-(1 / 4 : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)
  · rcases Nat.eq_zero_or_pos (mm n) with hm | hm
    · rw [hm]
      norm_num
    · have hσ := pt_sum_d_pos (lt_of_lt_of_le one_pos hC) hm
      have hσle := pt_sum_d_le hC0 hn0 hl
      obtain ⟨σ, hσdef⟩ : ∃ σ : ℝ, σ = ∑ k ∈ range (mm n), pt_d C n k ^ 2 := ⟨_, rfl⟩
      rw [← hσdef] at hσ hσle ⊢
      have h1 : 3 * Real.log n ≤ ((n : ℝ) ^ (-(1 / 3 : ℝ))) ^ 2 / (8 * σ) := by
        rw [le_div_iff₀ (by positivity)]
        have h2 : 24 * Real.log n * σ ≤ 24 * Real.log n * (C ^ 2 * Real.log n ^ 8 / n) :=
          mul_le_mul_of_nonneg_left hσle (by positivity)
        have h3 : 24 * Real.log n * (C ^ 2 * Real.log n ^ 8 / n) =
            (24 * C ^ 2 * Real.log n ^ 9) / n := by ring
        have h4 : (24 * C ^ 2 * Real.log n ^ 9) / n ≤ ((n : ℝ) ^ (-(1 / 3 : ℝ))) ^ 2 := by
          rw [div_le_iff₀ hx, ← e2]
          exact hf
        linarith
      have h5 : Real.exp (-(((n : ℝ) ^ (-(1 / 3 : ℝ))) ^ 2) / (8 * σ)) ≤ ((n : ℝ) ^ 3)⁻¹ := by
        rw [neg_div]
        calc Real.exp (-(((n : ℝ) ^ (-(1 / 3 : ℝ))) ^ 2 / (8 * σ)))
            ≤ Real.exp (-(3 * Real.log n)) := Real.exp_le_exp.2 (by linarith)
          _ = ((n : ℝ) ^ 3)⁻¹ := by
              rw [Real.exp_neg]
              congr 1
              have h6 := Real.exp_nat_mul (Real.log n) 3
              rw [Real.exp_log hx] at h6
              exact_mod_cast h6
      have hmn : (mm n : ℝ) ≤ n := by exact_mod_cast Nat.sub_le n (rr n)
      calc 2 * (6 * (n : ℝ)) * (mm n) *
            Real.exp (-(((n : ℝ) ^ (-(1 / 3 : ℝ))) ^ 2) / (8 * σ))
          ≤ 2 * (6 * (n : ℝ)) * n * ((n : ℝ) ^ 3)⁻¹ :=
            mul_le_mul (mul_le_mul_of_nonneg_left hmn (by positivity)) h5
              (Real.exp_pos _).le (by positivity)
        _ = 12 / n := by
            field_simp
            ring
        _ ≤ 1 / 6 := by
            rw [div_le_div_iff₀ hx (by norm_num)]
            linarith

/-! ### Eventual growth conditions -/

/-- Every power of `log n` is eventually smaller than every positive power of `n`. -/
theorem pt_ev_log_rpow (K c : ℝ) {α : ℝ} (hα : 0 < α) :
    ∀ᶠ n : ℕ in Filter.atTop, K * Real.log n ^ c ≤ (n : ℝ) ^ α := by
  have h1 := (isLittleO_log_rpow_rpow_atTop c hα).def (c := 1 / (|K| + 1)) (by positivity)
  have h2 := tendsto_natCast_atTop_atTop.eventually h1
  filter_upwards [h2, Filter.eventually_ge_atTop 1] with n hn hn1
  have hx : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hlog : 0 ≤ Real.log n := Real.log_nonneg hx
  have hlc : 0 ≤ Real.log n ^ c := Real.rpow_nonneg hlog c
  rw [Real.norm_of_nonneg hlc, Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) α)] at hn
  have hK : 0 < |K| + 1 := by positivity
  have h3 : (|K| + 1) * Real.log n ^ c ≤ (n : ℝ) ^ α := by
    have h4 := mul_le_mul_of_nonneg_left hn hK.le
    rwa [← mul_assoc, mul_one_div_cancel hK.ne', one_mul] at h4
  have h5 : K * Real.log n ^ c ≤ (|K| + 1) * Real.log n ^ c :=
    mul_le_mul_of_nonneg_right (by linarith [le_abs_self K]) hlc
  linarith

theorem pt_ev_log_pow (K : ℝ) (p : ℕ) {α : ℝ} (hα : 0 < α) :
    ∀ᶠ n : ℕ in Filter.atTop, K * Real.log n ^ p ≤ (n : ℝ) ^ α :=
  (pt_ev_log_rpow K (p : ℝ) hα).mono fun n hn => by rwa [Real.rpow_natCast] at hn

theorem pt_eventually (C ε' : ℝ) (hε' : 0 < ε') :
    ∀ᶠ n : ℕ in Filter.atTop, 2 ≤ Real.log n ∧ 2 * Real.log n ^ 2 ≤ (n : ℝ) ∧
      C * Real.log n ^ 6 ≤ (n : ℝ) ^ (2 / 3 : ℝ) ∧
      2 * Real.log n ^ (2 * C) ≤ (n : ℝ) ^ (1 / 24 : ℝ) ∧
      (n : ℝ) ^ (-(1 / 4 : ℝ)) ≤ 1 / 2 ∧ (n : ℝ) ^ (-(1 / 4 : ℝ)) ≤ ε' ∧
      24 * C ^ 2 * Real.log n ^ 9 ≤ (n : ℝ) ^ (1 / 3 : ℝ) ∧ 72 ≤ n := by
  have ha : ∀ᶠ n : ℕ in Filter.atTop, 2 ≤ Real.log n :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 2
  have hb := pt_ev_log_pow 2 2 (α := 1) one_pos
  have hc := pt_ev_log_pow C 6 (α := 2 / 3) (by norm_num)
  have hd := pt_ev_log_rpow 2 (2 * C) (α := 1 / 24) (by norm_num)
  have ht : Filter.Tendsto (fun n : ℕ => (n : ℝ) ^ (-(1 / 4 : ℝ))) Filter.atTop (nhds 0) :=
    (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp
      tendsto_natCast_atTop_atTop
  have he1 := ht.eventually (eventually_le_nhds (by norm_num : (0 : ℝ) < 1 / 2))
  have he2 := ht.eventually (eventually_le_nhds hε')
  have hf := pt_ev_log_pow (24 * C ^ 2) 9 (α := 1 / 3) (by norm_num)
  filter_upwards [ha, hb, hc, hd, he1, he2, hf, Filter.eventually_ge_atTop 72] with
    n ha hb hc hd he1 he2 hf hg
  exact ⟨ha, by rwa [Real.rpow_one] at hb, hc, hd, he1, he2, hf, hg⟩

/-! ### The theorem -/

theorem prob_track (b B γ ε' : ℝ) (hε' : 0 < ε') :
    ∃ N : ℕ, ∀ (n : ℕ) [LabelRule n], N ≤ n → ∀ (hn : 0 < n) (w : Fin n → Fin n → ℝ), WeightHyp n w b B γ →
      (greedy hn w).prob (mm n) []
        {l | ¬TrackOK w (mm n) ((n : ℝ) ^ (-(1 / 4 : ℝ))) ε' l} ≤ 1 / 6 := by
  obtain ⟨C, hC1, hdr⟩ := pt_drift b B γ
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 (pt_eventually C ε' hε')
  refine ⟨N, fun n _ hNn hn w hw => ?_⟩
  obtain ⟨ha, hb, hc, hd, he1, he2, hf, hg⟩ := hN n hNn
  obtain ⟨hr, hAΓ, hexp⟩ := pt_numeric hC1 ha hb hc hd hf hg
  have hx : (0 : ℝ) < n := by exact_mod_cast hn
  exact pt_apply hn hw C (by linarith) (hdr n w hw (mm n) (Nat.sub_le _ _)) hr
    ((n : ℝ) ^ (-(1 / 3 : ℝ))) ((n : ℝ) ^ (-(1 / 4 : ℝ))) ε' (Real.rpow_pos_of_pos hx _)
    (Real.rpow_nonneg hx.le _) (hAΓ.trans he1) hAΓ (hAΓ.trans he2) hexp

end Greedy

end A322859
