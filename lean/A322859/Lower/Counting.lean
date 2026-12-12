import A322859.Upper.Analysis
import A322859.Lower.Greedy.Switch
import A322859.Lower.Greedy.PathProb
import A322859.Lower.Greedy.ProbTrack
import A322859.Lower.Greedy.ProbCand
import A322859.Lower.Greedy.ProbPathsum

/-!
The counting lemma (notes, Sections 4 and 5, inequality (8)).

The lemma is proved for an arbitrary *label rule* (`LabelRule n`, see
`Lower/Greedy/Defs.lean`): an integer label for every cell of the `n × n` board, distinct along
every row and along every column, with all labels in `[-n, 2n - 1]`.  For weights `w` on the
board with `b/n ≤ w ≤ B/n`, all row and column sums `1` and all label weights at most `1 - γ`,

    log #{p : labels of the cells (i, p i) pairwise distinct}
        ≥ n log n - 2n - ∑_e w_e log (n w_e) - ∑_s φ(1 - λ_s) - o(n),

where the `o(n)` depends only on `b, B, γ` (in particular not on the rule).

The proof in the notes runs a weighted random greedy process for `n - ⌈n / log² n⌉` steps
(Section 4), completes the partial matching by switches (Section 5.1), and counts typical
paths (Section 5.2).

This file is the final assembly:

* `cnt_core`: the counting argument for a fixed `n`, with the three probability bounds
  (`Greedy.prob_track`, `Greedy.prob_cand`, `Greedy.prob_pathsum`) and the numerical conditions
  on `n` as hypotheses;
* `cnt_eventually`: the numerical conditions hold for all large `n`;
* `counting_lemma_rule`: the assembly, for an arbitrary label rule;
* `rule21`, `counting_lemma`: the rule `2j - i` of A322859 and the counting lemma for `a n`.
-/

namespace A322859

open Finset

open scoped Topology

/-- `Good` is monotone in the tolerance. -/
theorem cnt_good_mono {n : ℕ} [LabelRule n] {w : Fin n → Fin n → ℝ} {h : List (Greedy.Cell n)} {θ θ' : ℝ}
    (hg : Greedy.Good w h θ) (hθ : θ ≤ θ') : Greedy.Good w h θ' :=
  ⟨fun i => (hg.1 i).trans hθ, fun j => (hg.2.1 j).trans hθ, fun s => (hg.2.2 s).trans hθ⟩

/-- The counting argument for a fixed `n` (notes, Section 5.2, "From paths to permutations"):
the good event has probability at least `1/2`, each of its paths has probability at most
`exp Λ`, and the number of its paths is at most `(n - r)! n^(2r) a(n)`. -/
theorem cnt_core {n : ℕ} [LabelRule n] (hn : 0 < n) {w : Fin n → Fin n → ℝ} {b B γ : ℝ}
    (hw : Greedy.WeightHyp n w b B γ) {δ ε' c₂ : ℝ}
    (hr1 : 1 ≤ Greedy.rr n) (hrn : Greedy.rr n ≤ n)
    (hθ : (n : ℝ) ^ (-(1 / 4 : ℝ)) ≤ 1 / 2)
    (hc : 5 * (Greedy.rr n : ℝ) ≤ c₂ * n)
    (h1 : (Greedy.greedy hn w).prob (Greedy.mm n) []
        {l | ¬Greedy.TrackOK w (Greedy.mm n) ((n : ℝ) ^ (-(1 / 4 : ℝ))) ε' l} ≤ 1 / 6)
    (h2 : (Greedy.greedy hn w).prob (Greedy.mm n) []
        {l | (∀ j ≤ Greedy.mm n,
            Greedy.IsMatching (l.drop j) ∧ Greedy.Good w (l.drop j) (1 / 2)) ∧
          ∃ i j : Fin n, (Greedy.candCount l i j : ℝ) < c₂ * n} ≤ 1 / 6)
    (h3 : (Greedy.greedy hn w).prob (Greedy.mm n) []
        {l | Greedy.TrackOK w (Greedy.mm n) ((n : ℝ) ^ (-(1 / 4 : ℝ))) ε' l ∧
          Greedy.refC w (Greedy.mm n) + δ * n < Greedy.pathC w l} ≤ 1 / 6) :
    (n : ℝ) * Real.log n - 2 * n - ∑ i, ∑ j, w i j * Real.log ((n : ℝ) * w i j)
        - ∑ k ∈ Finset.Icc (-(n : ℤ)) (2 * (n : ℤ) - 1), xlogx (1 - Greedy.lblWeight w k)
        - (Real.log 2 + 4 * (Greedy.rr n : ℝ) * Real.log n
            + (Greedy.rr n : ℝ) * (|Real.log b| + |Real.log B|) + δ * n
            + 2 * (n : ℝ) ^ (-(1 / 4 : ℝ)) * n) ≤ Real.log ((Greedy.lblPerms n).card : ℝ) := by
  classical
  -- abbreviations
  obtain ⟨r, hr⟩ : ∃ r : ℕ, r = Greedy.rr n := ⟨_, rfl⟩
  obtain ⟨m, hm⟩ : ∃ m : ℕ, m = Greedy.mm n := ⟨_, rfl⟩
  obtain ⟨θ, hθd⟩ : ∃ θ : ℝ, θ = (n : ℝ) ^ (-(1 / 4 : ℝ)) := ⟨_, rfl⟩
  obtain ⟨P, hP⟩ : ∃ P : TreeProcess (Greedy.Cell n), P = Greedy.greedy hn w := ⟨_, rfl⟩
  have hmr : m = n - r := by rw [hm, hr]; rfl
  have hθ0 : 0 ≤ θ := by rw [hθd]; exact Real.rpow_nonneg (Nat.cast_nonneg n) _
  rw [← hr] at hr1 hrn hc ⊢
  rw [← hm] at h1 h2 h3
  rw [← hθd] at hθ h1 h3 ⊢
  rw [← hP] at h1 h2 h3
  have hmn : m < n := by omega
  have hnm : n - m = r := by omega
  have hmcast : (m : ℝ) = (n : ℝ) - r := by rw [hmr, Nat.cast_sub hrn]
  have hmle : (m : ℝ) ≤ n := by exact_mod_cast hmn.le
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  -- the good event
  obtain ⟨G, hG⟩ : ∃ G : Set (List (Greedy.Cell n)), G = {l | Greedy.TrackOK w m θ ε' l ∧
      (∀ i j : Fin n, c₂ * n ≤ (Greedy.candCount l i j : ℝ)) ∧
      Greedy.pathC w l ≤ Greedy.refC w m + δ * n} := ⟨_, rfl⟩
  have hGmem : ∀ l, l ∈ G ↔ (Greedy.TrackOK w m θ ε' l ∧
      (∀ i j : Fin n, c₂ * n ≤ (Greedy.candCount l i j : ℝ)) ∧
      Greedy.pathC w l ≤ Greedy.refC w m + δ * n) := by
    intro l
    rw [hG]
    rfl
  have hsub : Gᶜ ⊆ ({l | ¬Greedy.TrackOK w m θ ε' l} ∪
      {l | (∀ j ≤ m, Greedy.IsMatching (l.drop j) ∧ Greedy.Good w (l.drop j) (1 / 2)) ∧
          ∃ i j : Fin n, (Greedy.candCount l i j : ℝ) < c₂ * n}) ∪
      {l | Greedy.TrackOK w m θ ε' l ∧ Greedy.refC w m + δ * n < Greedy.pathC w l} := by
    intro l hl
    have hl' : ¬ l ∈ G := hl
    rw [hGmem] at hl'
    by_cases ht : Greedy.TrackOK w m θ ε' l
    · by_cases hcand : ∀ i j : Fin n, c₂ * n ≤ (Greedy.candCount l i j : ℝ)
      · refine Or.inr ⟨ht, ?_⟩
        by_contra hlt
        exact hl' ⟨ht, hcand, not_lt.mp hlt⟩
      · refine Or.inl (Or.inr ⟨fun j hj => ⟨(ht j hj).1, cnt_good_mono (ht j hj).2.1 hθ⟩, ?_⟩)
        by_contra hne
        apply hcand
        intro i j
        by_contra hlt
        exact hne ⟨i, j, not_le.mp hlt⟩
    · exact Or.inl (Or.inl ht)
  have hGprob : 1 / 2 ≤ P.prob m [] G := by
    have e1 := P.prob_mono m [] hsub
    have e2 := P.prob_union_le m [] ({l | ¬Greedy.TrackOK w m θ ε' l} ∪
      {l | (∀ j ≤ m, Greedy.IsMatching (l.drop j) ∧ Greedy.Good w (l.drop j) (1 / 2)) ∧
          ∃ i j : Fin n, (Greedy.candCount l i j : ℝ) < c₂ * n})
      {l | Greedy.TrackOK w m θ ε' l ∧ Greedy.refC w m + δ * n < Greedy.pathC w l}
    have e3 := P.prob_union_le m [] {l | ¬Greedy.TrackOK w m θ ε' l}
      {l | (∀ j ≤ m, Greedy.IsMatching (l.drop j) ∧ Greedy.Good w (l.drop j) (1 / 2)) ∧
          ∃ i j : Fin n, (Greedy.candCount l i j : ℝ) < c₂ * n}
    have e4 := P.prob_compl m [] G
    linarith
  -- the probability of a path of the good event
  obtain ⟨Λ, hΛ⟩ : ∃ Λ : ℝ, Λ = ∑ i, ∑ j, w i j * Real.log ((n : ℝ) * w i j)
      + ∑ k ∈ Finset.Icc (-(n : ℤ)) (2 * (n : ℤ) - 1), xlogx (1 - Greedy.lblWeight w k)
      + n + (r : ℝ) * (|Real.log b| + |Real.log B|) + δ * n + 2 * θ * n
      - 2 * Real.log (n.factorial : ℝ) + 2 * Real.log (r.factorial : ℝ) := ⟨_, rfl⟩
  have hpath : ∀ l : List (Greedy.Cell n), l.length = m → l ∈ G →
      P.pathProb l ≤ Real.exp Λ := by
    intro l hlen hl
    rw [hGmem] at hl
    obtain ⟨ht, -, hpc⟩ := hl
    rcases (P.pathProb_nonneg l).eq_or_lt with h0 | hpos
    · rw [← h0]
      exact (Real.exp_pos _).le
    · rw [← Real.log_le_iff_le_exp hpos]
      have hmatch : Greedy.IsMatching l := by
        have := (ht 0 (Nat.zero_le _)).1
        rwa [List.drop_zero] at this
      have e1 := Greedy.log_pathProb_le hn hw hmn l hlen hmatch hθ (fun j hj => (ht j hj).2.1)
      have e2 := Greedy.refC_le hn hw hmn.le
      rw [hnm, ← hP] at e1
      have hnmr : (n : ℝ) - m = r := by rw [hmcast]; ring
      rw [hnmr] at e2
      have e3 : 2 * θ * (m : ℝ) ≤ 2 * θ * n :=
        mul_le_mul_of_nonneg_left hmle (by linarith)
      rw [hΛ]
      linarith
  -- the set of paths of the good event
  obtain ⟨𝒢, h𝒢⟩ : ∃ 𝒢 : Finset (List (Greedy.Cell n)), ∀ l, l ∈ 𝒢 ↔ l.length = m ∧ l ∈ G :=
    ⟨(List.finite_length_eq (Greedy.Cell n) m).toFinset.filter (fun l => l ∈ G), fun l => by
      rw [Finset.mem_filter, Set.Finite.mem_toFinset]
      rfl⟩
  have hcard := P.prob_le_card_mul m G 𝒢 (fun l hlen _ hl => (h𝒢 l).mpr ⟨hlen, hl⟩)
    (Real.exp Λ) (Real.exp_pos _).le
    (fun l hl => hpath l ((h𝒢 l).mp hl).1 ((h𝒢 l).mp hl).2)
  have hsw : 𝒢.card ≤ (n - r).factorial * n ^ (2 * r) * (Greedy.lblPerms n).card := by
    apply Greedy.switch_count r hrn 𝒢
    intro l hl
    obtain ⟨hlen, hlG⟩ := (h𝒢 l).mp hl
    rw [hGmem] at hlG
    obtain ⟨ht, hcand, -⟩ := hlG
    refine ⟨by rw [hlen, hmr], ?_, fun i j => ?_⟩
    · have := (ht 0 (Nat.zero_le _)).1
      rwa [List.drop_zero] at this
    · have h5 : ((5 * r : ℕ) : ℝ) ≤ (Greedy.candCount l i j : ℝ) := by
        push_cast
        exact hc.trans (hcand i j)
      exact_mod_cast h5
  rw [← hmr] at hsw
  have hsw' : (𝒢.card : ℝ) ≤ (m.factorial : ℝ) * (n : ℝ) ^ (2 * r) * ((Greedy.lblPerms n).card : ℝ) := by
    exact_mod_cast hsw
  have hmain : 1 / 2 ≤ (m.factorial : ℝ) * (n : ℝ) ^ (2 * r) * ((Greedy.lblPerms n).card : ℝ) * Real.exp Λ :=
    calc (1 : ℝ) / 2 ≤ P.prob m [] G := hGprob
      _ ≤ (𝒢.card : ℝ) * Real.exp Λ := hcard
      _ ≤ (m.factorial : ℝ) * (n : ℝ) ^ (2 * r) * ((Greedy.lblPerms n).card : ℝ) * Real.exp Λ :=
        mul_le_mul_of_nonneg_right hsw' (Real.exp_pos _).le
  have han : 0 < ((Greedy.lblPerms n).card : ℝ) := by
    rcases Nat.eq_zero_or_pos (Greedy.lblPerms n).card with h0 | hpos
    · rw [h0] at hmain
      norm_num at hmain
    · exact_mod_cast hpos
  have hmf : 0 < (m.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos m
  have hnf : 0 < (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos n
  have hrf : 0 < (r.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos r
  have hpow : 0 < (n : ℝ) ^ (2 * r) := pow_pos hn' _
  have hlog : Real.log (1 / 2) ≤ Real.log (m.factorial : ℝ) + ((2 * r : ℕ) : ℝ) * Real.log n
      + Real.log ((Greedy.lblPerms n).card : ℝ) + Λ := by
    have h := Real.log_le_log (by norm_num : (0 : ℝ) < 1 / 2) hmain
    rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_mul (by positivity) han.ne',
      Real.log_mul hmf.ne' hpow.ne', Real.log_exp, Real.log_pow] at h
    exact h
  have hhalf : Real.log (1 / 2) = -Real.log 2 := by
    rw [one_div, Real.log_inv]
  -- the factorial estimates
  have hf1 : Real.log (m.factorial : ℝ) ≤ Real.log (n.factorial : ℝ) :=
    Real.log_le_log hmf (by exact_mod_cast Nat.factorial_le hmn.le)
  have hf2 := log_factorial_ge n
  have hf3 : Real.log (r.factorial : ℝ) ≤ (r : ℝ) * Real.log n := by
    have h6 : r.factorial ≤ n ^ r := (Nat.factorial_le_pow r).trans (Nat.pow_le_pow_left hrn r)
    have h7 : (r.factorial : ℝ) ≤ (n : ℝ) ^ r := by exact_mod_cast h6
    have h8 := Real.log_le_log hrf h7
    rwa [Real.log_pow] at h8
  rw [hhalf, hΛ] at hlog
  push_cast at hlog
  linarith

/-! ### The numerical conditions hold for large `n` -/

/-- `r = ⌈n / log² n⌉ < n / log² n + 1`. -/
theorem cnt_rr_lt (n : ℕ) :
    (Greedy.rr n : ℝ) < (n : ℝ) * ((Real.log n)⁻¹) ^ 2 + 1 := by
  have e : (n : ℝ) / Real.log n ^ 2 = (n : ℝ) * ((Real.log n)⁻¹) ^ 2 := by
    rw [div_eq_mul_inv, inv_pow]
  have h := Nat.ceil_lt_add_one (R := ℝ) (a := (n : ℝ) / Real.log n ^ 2)
    (div_nonneg (Nat.cast_nonneg n) (sq_nonneg _))
  unfold Greedy.rr
  linarith

/-- `1 ≤ r ≤ n` as soon as `log n ≥ 1`. -/
theorem cnt_rr_bounds {n : ℕ} (hn : 0 < n) (hlog : 1 ≤ Real.log n) :
    1 ≤ Greedy.rr n ∧ Greedy.rr n ≤ n := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hsq : (1 : ℝ) ≤ Real.log n ^ 2 := by nlinarith
  constructor
  · have h : 0 < Greedy.rr n := by
      unfold Greedy.rr
      rw [Nat.ceil_pos]
      exact div_pos hn' (by linarith)
    exact h
  · unfold Greedy.rr
    rw [Nat.ceil_le, div_le_iff₀ (by linarith)]
    nlinarith

/-- The error terms of the counting lemma, divided by `n`, tend to `0`. -/
theorem cnt_tendsto (C₀ : ℝ) :
    Filter.Tendsto (fun n : ℕ => Real.log 2 * (n : ℝ)⁻¹
        + 4 * ((Real.log n)⁻¹ + Real.log n * (n : ℝ)⁻¹)
        + C₀ * (((Real.log n)⁻¹) ^ 2 + (n : ℝ)⁻¹) + 2 * (n : ℝ) ^ (-(1 / 4 : ℝ)))
      Filter.atTop (𝓝 0) := by
  have hcast : Filter.Tendsto (fun n : ℕ => (n : ℝ)) Filter.atTop Filter.atTop :=
    tendsto_natCast_atTop_atTop
  have h1 : Filter.Tendsto (fun n : ℕ => (n : ℝ)⁻¹) Filter.atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hcast
  have h2 : Filter.Tendsto (fun n : ℕ => (Real.log n)⁻¹) Filter.atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (Real.tendsto_log_atTop.comp hcast)
  have h3 : Filter.Tendsto (fun n : ℕ => Real.log n * (n : ℝ)⁻¹) Filter.atTop (𝓝 0) := by
    have h := (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp hcast
    refine h.congr fun n => ?_
    simp [Function.comp, div_eq_mul_inv]
  have h4 : Filter.Tendsto (fun n : ℕ => (n : ℝ) ^ (-(1 / 4 : ℝ))) Filter.atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp hcast
  have h := (((h1.const_mul (Real.log 2)).add ((h2.add h3).const_mul 4)).add
    (((h2.pow 2).add h1).const_mul C₀)).add (h4.const_mul 2)
  have e : Real.log 2 * 0 + 4 * (0 + 0) + C₀ * (0 ^ 2 + 0) + 2 * 0 = (0 : ℝ) := by ring
  rw [e] at h
  exact h

/-- The numerical conditions of `cnt_core` hold for all large `n`. -/
theorem cnt_eventually (C₀ c₂ ε : ℝ) (hC₀ : 0 ≤ C₀) (hc₂ : 0 < c₂) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in Filter.atTop, 0 < n ∧ 1 ≤ Greedy.rr n ∧ Greedy.rr n ≤ n ∧
      (n : ℝ) ^ (-(1 / 4 : ℝ)) ≤ 1 / 2 ∧ 5 * (Greedy.rr n : ℝ) ≤ c₂ * n ∧
      Real.log 2 + 4 * (Greedy.rr n : ℝ) * Real.log n + (Greedy.rr n : ℝ) * C₀
        + 2 * (n : ℝ) ^ (-(1 / 4 : ℝ)) * n ≤ ε * n := by
  have hcast : Filter.Tendsto (fun n : ℕ => (n : ℝ)) Filter.atTop Filter.atTop :=
    tendsto_natCast_atTop_atTop
  have hlog : ∀ᶠ n : ℕ in Filter.atTop, 1 ≤ Real.log n :=
    (Real.tendsto_log_atTop.comp hcast).eventually_ge_atTop 1
  have hT := (cnt_tendsto C₀).eventually_le_const hε
  have hH := (cnt_tendsto 5).eventually_le_const (lt_min hc₂ one_pos)
  filter_upwards [Filter.eventually_ge_atTop 1, hlog, hT, hH] with n hn1 hl hT hH
  have hn0 : 0 < n := hn1
  have hx : (0 : ℝ) < n := by exact_mod_cast hn0
  have hxi : (n : ℝ) * (n : ℝ)⁻¹ = 1 := mul_inv_cancel₀ hx.ne'
  have hℓ0 : 0 < Real.log n := by linarith
  have hLℓ : Real.log n * (Real.log n)⁻¹ = 1 := mul_inv_cancel₀ hℓ0.ne'
  have hL0 : 0 < (Real.log n)⁻¹ := inv_pos.mpr hℓ0
  have hxi0 : 0 < (n : ℝ)⁻¹ := inv_pos.mpr hx
  have hθ0 : 0 ≤ (n : ℝ) ^ (-(1 / 4 : ℝ)) := Real.rpow_nonneg hx.le _
  have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hr := cnt_rr_lt n
  obtain ⟨hr1, hrn⟩ := cnt_rr_bounds hn0 hl
  have hH1 := hH.trans (min_le_left _ _)
  have hH2 := hH.trans (min_le_right _ _)
  -- nonnegativity of the pieces
  have p1 : 0 ≤ Real.log 2 * (n : ℝ)⁻¹ := mul_nonneg hlog2 hxi0.le
  have p2 : 0 ≤ Real.log n * (n : ℝ)⁻¹ := mul_nonneg hℓ0.le hxi0.le
  have p3 : 0 ≤ ((Real.log n)⁻¹) ^ 2 := sq_nonneg _
  refine ⟨hn0, hr1, hrn, by linarith, ?_, ?_⟩
  · -- `5 r ≤ c₂ n`
    have h5 : 5 * (((Real.log n)⁻¹) ^ 2 + (n : ℝ)⁻¹) ≤ c₂ := by linarith
    have h6 := mul_le_mul_of_nonneg_right h5 hx.le
    have h7 : 5 * (((Real.log n)⁻¹) ^ 2 + (n : ℝ)⁻¹) * (n : ℝ)
        = 5 * ((n : ℝ) * ((Real.log n)⁻¹) ^ 2 + (n : ℝ) * (n : ℝ)⁻¹) := by ring
    rw [h7, hxi] at h6
    linarith
  · -- the error term
    have e1 : (Greedy.rr n : ℝ) * Real.log n
        ≤ ((n : ℝ) * ((Real.log n)⁻¹) ^ 2 + 1) * Real.log n :=
      mul_le_mul_of_nonneg_right hr.le hℓ0.le
    have e1' : ((n : ℝ) * ((Real.log n)⁻¹) ^ 2 + 1) * Real.log n
        = (n : ℝ) * (Real.log n)⁻¹ * (Real.log n * (Real.log n)⁻¹) + Real.log n := by ring
    rw [e1', hLℓ] at e1
    have e2 : (Greedy.rr n : ℝ) * C₀ ≤ ((n : ℝ) * ((Real.log n)⁻¹) ^ 2 + 1) * C₀ :=
      mul_le_mul_of_nonneg_right hr.le hC₀
    have e3 := mul_le_mul_of_nonneg_right hT hx.le
    have e4 : (Real.log 2 * (n : ℝ)⁻¹ + 4 * ((Real.log n)⁻¹ + Real.log n * (n : ℝ)⁻¹)
        + C₀ * (((Real.log n)⁻¹) ^ 2 + (n : ℝ)⁻¹) + 2 * (n : ℝ) ^ (-(1 / 4 : ℝ))) * (n : ℝ)
        = Real.log 2 * ((n : ℝ) * (n : ℝ)⁻¹)
          + 4 * ((n : ℝ) * (Real.log n)⁻¹ + Real.log n * ((n : ℝ) * (n : ℝ)⁻¹))
          + C₀ * ((n : ℝ) * ((Real.log n)⁻¹) ^ 2 + (n : ℝ) * (n : ℝ)⁻¹)
          + 2 * (n : ℝ) ^ (-(1 / 4 : ℝ)) * n := by ring
    rw [e4, hxi] at e3
    linarith

/-- **Counting lemma (8)** for an arbitrary label rule.  The threshold `N` depends only on
`b, B, γ, ε`. -/
theorem counting_lemma_rule (b B γ : ℝ) (hb : 0 < b) (hB : b ≤ B) (hγ : 0 < γ) (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ (n : ℕ) [LabelRule n], N ≤ n → ∀ w : Fin n → Fin n → ℝ,
      (∀ i j, b / n ≤ w i j) → (∀ i j, w i j ≤ B / n) →
      (∀ i, ∑ j, w i j = 1) → (∀ j, ∑ i, w i j = 1) →
      (∀ k : ℤ, Greedy.lblWeight w k ≤ 1 - γ) →
      (n : ℝ) * Real.log n - 2 * n - ∑ i, ∑ j, w i j * Real.log ((n : ℝ) * w i j)
          - ∑ k ∈ Finset.Icc (-(n : ℤ)) (2 * (n : ℤ) - 1), xlogx (1 - Greedy.lblWeight w k)
          - ε * n ≤ Real.log ((Greedy.lblPerms n).card : ℝ) := by
  obtain ⟨ε', hε', N₁, h₁⟩ := Greedy.prob_pathsum b B γ (ε / 4) (by linarith)
  obtain ⟨N₂, h₂⟩ := Greedy.prob_track b B γ ε' hε'
  obtain ⟨c₂, hc₂, N₃, h₃⟩ := Greedy.prob_cand b B γ
  obtain ⟨N₄, h₄⟩ := Filter.eventually_atTop.mp
    (cnt_eventually (|Real.log b| + |Real.log B|) c₂ (3 * ε / 4) (by positivity) hc₂
      (by linarith))
  have _hB := hB
  refine ⟨N₁ + N₂ + N₃ + N₄, fun n _ hn w hlo hup hrow hcol hcap => ?_⟩
  have hw : Greedy.WeightHyp n w b B γ := ⟨hb, hγ, hlo, hup, hrow, hcol, hcap⟩
  obtain ⟨hn0, hr1, hrn, hθ, hc, hE⟩ := h₄ n (by omega)
  have key := cnt_core hn0 hw hr1 hrn hθ hc (h₂ n (by omega) hn0 w hw)
    (h₃ n (by omega) hn0 w hw) (h₁ n (by omega) hn0 w hw)
  linarith

/-! ### The rule `2 p(i) - i` (A322859) -/

/-- The label rule of A322859: the cell `(i, j)` has the label `2j - i`. -/
@[reducible] def rule21 (n : ℕ) : LabelRule n where
  lab e := 2 * ((e.2 : ℕ) : ℤ) - ((e.1 : ℕ) : ℤ)
  inj_right i j j' h := by
    simp only at h
    exact Fin.ext (by omega)
  inj_left j i i' h := by
    simp only at h
    exact Fin.ext (by omega)
  mem_Icc e := by
    have h1 := e.1.isLt
    have h2 := e.2.isLt
    simp only [Finset.mem_Icc]
    omega

theorem lblWeight_rule21 {n : ℕ} (w : Fin n → Fin n → ℝ) (k : ℤ) :
    @Greedy.lblWeight n (rule21 n) w k = labelWeight w k :=
  rfl

theorem lblPerms_rule21 (n : ℕ) : @Greedy.lblPerms n (rule21 n) = validPerms n :=
  rfl

/-- **Counting lemma (8)** for the rule `2 p(i) - i`: the instance `rule21` of
`counting_lemma_rule`. -/
theorem counting_lemma (b B γ : ℝ) (hb : 0 < b) (hB : b ≤ B) (hγ : 0 < γ) (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ w : Fin n → Fin n → ℝ,
      (∀ i j, b / n ≤ w i j) → (∀ i j, w i j ≤ B / n) →
      (∀ i, ∑ j, w i j = 1) → (∀ j, ∑ i, w i j = 1) →
      (∀ k : ℤ, labelWeight w k ≤ 1 - γ) →
      (n : ℝ) * Real.log n - 2 * n - ∑ i, ∑ j, w i j * Real.log ((n : ℝ) * w i j)
          - ∑ k ∈ Finset.Icc (-(n : ℤ)) (2 * (n : ℤ) - 1), xlogx (1 - labelWeight w k)
          - ε * n ≤ Real.log (a n : ℝ) := by
  obtain ⟨N, hN⟩ := counting_lemma_rule b B γ hb hB hγ ε hε
  refine ⟨N, fun n hn w hlo hup hrow hcol hcap => ?_⟩
  have h := @hN n (rule21 n) hn w hlo hup hrow hcol hcap
  simp only [lblWeight_rule21, lblPerms_rule21, card_validPerms] at h
  exact h

end A322859
