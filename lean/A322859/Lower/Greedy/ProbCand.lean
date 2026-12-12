import A322859.Lower.Tracking
import A322859.Lower.Greedy.Cand

/-!
Every pair keeps linearly many switch candidates (notes, Section 5.1, (16)).

With probability at least `5/6` (for large `n`), on the paths that stay matchings with all
tracked degrees within `1/2`, every pair (row `i`, column `j`) has at least `c₂ n` candidates
at time `m = n - ⌈n/log² n⌉`.

This is `TreeProcess.linear_recursion` applied to `candCount · i j` with the drift bound
`cand_drift`, followed by a union bound over the `n²` pairs.
-/

namespace A322859

namespace Greedy

open Finset

/-! ### Elementary real estimates -/

/-- `exp (-2x) ≤ 1 - x` for `0 ≤ x ≤ 1/2`. -/
theorem pc_exp_le_one_sub (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    Real.exp (-(2 * x)) ≤ 1 - x := by
  have h1 : 1 + 2 * x ≤ Real.exp (2 * x) := by
    have := Real.add_one_le_exp (2 * x)
    linarith
  have h2 : 0 < 1 + 2 * x := by linarith
  rw [Real.exp_neg]
  have h3 : (Real.exp (2 * x))⁻¹ ≤ (1 + 2 * x)⁻¹ := inv_anti₀ h2 h1
  have h4 : (1 + 2 * x)⁻¹ ≤ 1 - x := by
    rw [inv_le_iff_one_le_mul₀ h2]
    nlinarith
  linarith

/-- `exp (-2C) ≤ (1 - C/n)^n` as soon as `2C ≤ n`. -/
theorem pc_exp_le_pow (C : ℝ) (n : ℕ) (hn : 0 < n) (hC0 : 0 ≤ C) (hC : 2 * C ≤ n) :
    Real.exp (-(2 * C)) ≤ (1 - C / n) ^ n := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hx0 : 0 ≤ C / n := div_nonneg hC0 hn'.le
  have hx1 : C / n ≤ 1 / 2 := by
    rw [div_le_iff₀ hn']
    linarith
  have h1 := pc_exp_le_one_sub (C / n) hx0 hx1
  have h2 : Real.exp (-(2 * (C / n))) ^ n ≤ (1 - C / n) ^ n :=
    pow_le_pow_left₀ (Real.exp_pos _).le h1 n
  rw [← Real.exp_nat_mul] at h2
  have h3 : (n : ℝ) * -(2 * (C / n)) = -(2 * C) := by
    field_simp
  rw [h3] at h2
  exact h2

/-- The deterministic part of the recursion: the weighted sum of the drifts is at least
`q^n c₀ n / 10`. -/
theorem pc_sum_ge (q c₀ : ℝ) (n m : ℕ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hc₀ : 0 ≤ c₀)
    (hmn : m ≤ n) (hm : n ≤ 10 * m) :
    q ^ n * c₀ * (n / 10) ≤
      ∑ k ∈ Finset.range m, q ^ (m - 1 - k) * (if 10 * k < n then c₀ else 0) := by
  have ht : (n + 9) / 10 ≤ m := by omega
  have hsub : Finset.range ((n + 9) / 10) ⊆ Finset.range m := Finset.range_subset_range.2 ht
  have h0 : 0 ≤ q ^ n * c₀ := mul_nonneg (pow_nonneg hq0 _) hc₀
  calc q ^ n * c₀ * (n / 10) ≤ ∑ _k ∈ Finset.range ((n + 9) / 10), q ^ n * c₀ := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        have h1 : (n : ℝ) / 10 ≤ ((n + 9) / 10 : ℕ) := by
          rw [div_le_iff₀ (by norm_num)]
          have h2 : n ≤ (n + 9) / 10 * 10 := by omega
          exact_mod_cast h2
        nlinarith
    _ ≤ ∑ k ∈ Finset.range ((n + 9) / 10),
          q ^ (m - 1 - k) * (if 10 * k < n then c₀ else 0) := by
        refine Finset.sum_le_sum fun k hk => ?_
        have hk' := Finset.mem_range.1 hk
        have h1 : 10 * k < n := by omega
        rw [ite_eq_left h1]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hq0 hq1 (by omega)) hc₀
    _ ≤ ∑ k ∈ Finset.range m, q ^ (m - 1 - k) * (if 10 * k < n then c₀ else 0) := by
        refine Finset.sum_le_sum_of_subset_of_nonneg hsub fun k _ _ => ?_
        refine mul_nonneg (pow_nonneg hq0 _) ?_
        split_ifs
        · exact hc₀
        · exact le_rfl

/-- `log n ≥ 2` for `n ≥ 8`. -/
theorem pc_two_le_log (n : ℕ) (hn : 8 ≤ n) : 2 ≤ Real.log n := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  rw [Real.le_log_iff_exp_le hn']
  have h1 : Real.exp 2 = Real.exp 1 ^ 2 := by
    rw [← Real.exp_nat_mul]
    norm_num
  have h2 := Real.exp_one_lt_d9
  have h3 : Real.exp 1 ^ 2 < 8 := by nlinarith [Real.exp_pos 1]
  have h4 : (8 : ℝ) ≤ n := by exact_mod_cast hn
  linarith

/-- At least one cell is left unmatched by the greedy phase. -/
theorem pc_rr_pos (n : ℕ) (hn : 8 ≤ n) : 1 ≤ rr n := by
  have h2 := pc_two_le_log n hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have h3 : 0 < rr n := by
    unfold rr
    rw [Nat.ceil_pos]
    exact div_pos hn' (pow_pos (by linarith) 2)
  exact h3

/-- The greedy phase lasts at least `n / 10` steps. -/
theorem pc_mm_ge (n : ℕ) (hn : 8 ≤ n) : n ≤ 10 * mm n := by
  have h2 := pc_two_le_log n hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hlog : (4 : ℝ) ≤ Real.log n ^ 2 := by nlinarith
  have h1 : (n : ℝ) / Real.log n ^ 2 ≤ n / 4 := by
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]
    nlinarith
  have h3 : (rr n : ℝ) < n / Real.log n ^ 2 + 1 :=
    Nat.ceil_lt_add_one (div_nonneg hn'.le (by linarith))
  have h4 : (4 : ℝ) * rr n < n + 4 := by linarith
  have h5 : 4 * rr n < n + 4 := by exact_mod_cast h4
  unfold mm
  omega

/-- The union bound over the `n²` pairs is at most `1/6` for large `n`. -/
theorem pc_final (c₂ : ℝ) (hc₂ : 0 < c₂) (n m : ℕ) (hm0 : 0 < m) (hmn : m ≤ n)
    (hn : 72 ≤ (c₂ ^ 2 / 32) ^ 3 * n) :
    (n : ℝ) ^ 2 * (2 * Real.exp (-((c₂ * n) ^ 2) / (8 * 2 ^ 2 * (m : ℝ)))) ≤ 1 / 6 := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm0
  have hmn' : (m : ℝ) ≤ n := by exact_mod_cast hmn
  have hn' : (0 : ℝ) < n := lt_of_lt_of_le hm' hmn'
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = c₂ ^ 2 / 32 := ⟨_, rfl⟩
  rw [← ha] at hn
  have ha0 : 0 < a := by rw [ha]; positivity
  have h1 : -((c₂ * n) ^ 2) / (8 * 2 ^ 2 * (m : ℝ)) ≤ -(a * n) := by
    rw [neg_div, neg_le_neg_iff, le_div_iff₀ (by positivity), ha]
    have h : c₂ ^ 2 * n * m ≤ c₂ ^ 2 * n * n :=
      mul_le_mul_of_nonneg_left hmn' (by positivity)
    nlinarith
  have h2 : Real.exp (-((c₂ * n) ^ 2) / (8 * 2 ^ 2 * (m : ℝ))) ≤ Real.exp (-(a * n)) :=
    Real.exp_le_exp.2 h1
  have h3 : (a * n) ^ 3 / 6 ≤ Real.exp (a * n) := by
    have h := Real.pow_div_factorial_le_exp (x := a * n) (by positivity) 3
    have h6 : ((Nat.factorial 3 : ℕ) : ℝ) = 6 := by norm_num [Nat.factorial]
    rw [h6] at h
    exact h
  have h4 : 12 * (n : ℝ) ^ 2 ≤ Real.exp (a * n) := by
    have h : 72 * (n : ℝ) ^ 2 ≤ (a * n) ^ 3 := by
      have h' := mul_le_mul_of_nonneg_right hn (sq_nonneg (n : ℝ))
      nlinarith
    linarith
  rw [Real.exp_neg] at h2
  have h5 : (Real.exp (a * n))⁻¹ ≤ (12 * (n : ℝ) ^ 2)⁻¹ := inv_anti₀ (by positivity) h4
  calc (n : ℝ) ^ 2 * (2 * Real.exp (-((c₂ * n) ^ 2) / (8 * 2 ^ 2 * (m : ℝ))))
      ≤ (n : ℝ) ^ 2 * (2 * (12 * (n : ℝ) ^ 2)⁻¹) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (h2.trans h5) (by norm_num))
          (by positivity)
    _ = 1 / 6 := by
        field_simp
        norm_num

/-! ### The probabilistic part -/

theorem pc_candCount_nil {n : ℕ} [LabelRule n] (i j : Fin n) :
    candCount ([] : List (Cell n)) i j = 0 := by
  classical
  simp [candCount]

/-- The probabilistic part: `linear_recursion` for every pair and the union bound, with the
numerical conditions on `n` as hypotheses. -/
theorem pc_main (n : ℕ) [LabelRule n] (hn : 0 < n) (w : Fin n → Fin n → ℝ) (c₀ C₁ c₂ : ℝ)
    (hc₀ : 0 < c₀) (hC₁ : 0 ≤ C₁) (hc₂ : 0 < c₂) (hC₁n : 2 * C₁ ≤ n)
    (hr : 1 ≤ rr n) (hm : n ≤ 10 * mm n)
    (hc : 20 * c₂ ≤ c₀ * Real.exp (-(2 * C₁)))
    (hdrift : ∀ h : List (Cell n), IsMatching h → h.length + 2 ≤ n → Good w h (1 / 2) →
      ∀ i j : Fin n,
        (if 10 * h.length < n then c₀ else 0) - C₁ / n * (candCount h i j : ℝ) ≤
            ∑ e : Cell n, greedyP w h e * ((candCount (e :: h) i j : ℝ) - candCount h i j) ∧
          ∀ e : Cell n, 0 < greedyP w h e →
            |(candCount (e :: h) i j : ℝ) - candCount h i j| ≤ 2) :
    (greedy hn w).prob (mm n) []
        {l | (∀ j ≤ mm n, IsMatching (l.drop j) ∧ Good w (l.drop j) (1 / 2)) ∧
          ∃ i j : Fin n, (candCount l i j : ℝ) < c₂ * n} ≤
      (n : ℝ) ^ 2 * (2 * Real.exp (-((c₂ * n) ^ 2) / (8 * 2 ^ 2 * (mm n : ℝ)))) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hρ0 : 0 ≤ C₁ / n := div_nonneg hC₁ hn'.le
  have hρ1 : C₁ / n ≤ 1 := by
    rw [div_le_one hn']
    linarith
  have hz : 0 < c₂ * n := mul_pos hc₂ hn'
  have hmn : mm n ≤ n := Nat.sub_le _ _
  have hlen : ∀ h : List (Cell n), h.length < mm n → h.length + 2 ≤ n := by
    intro h hh
    unfold mm at hh
    omega
  -- the event of `linear_recursion` for the pair `p`
  obtain ⟨A, hA⟩ : ∃ A : Fin n × Fin n → Set (List (Cell n)), A = fun p =>
      {l | (∀ j ≤ mm n, IsMatching (l.drop j) ∧ Good w (l.drop j) (1 / 2)) ∧
        (candCount l p.1 p.2 : ℝ) <
          (1 - C₁ / n) ^ mm n * (candCount ([] : List (Cell n)) p.1 p.2 : ℝ) +
            ∑ k ∈ Finset.range (mm n),
              (1 - C₁ / n) ^ (mm n - 1 - k) * (if 10 * k < n then c₀ else 0) - c₂ * n} :=
    ⟨_, rfl⟩
  have hpair : ∀ p : Fin n × Fin n, (greedy hn w).prob (mm n) [] (A p) ≤
      2 * Real.exp (-((c₂ * n) ^ 2) / (8 * 2 ^ 2 * (mm n : ℝ))) := by
    intro p
    rw [hA]
    exact (greedy hn w).linear_recursion (fun h => (candCount h p.1 p.2 : ℝ))
      (fun h => IsMatching h ∧ Good w h (1 / 2)) (mm n) (fun k => if 10 * k < n then c₀ else 0)
      (C₁ / n) 2 (c₂ * n) hρ0 hρ1 hz
      (fun h hS hh => (hdrift h hS.1 (hlen h hh) hS.2 p.1 p.2).1)
      (fun h hS hh a ha => (hdrift h hS.1 (hlen h hh) hS.2 p.1 p.2).2 a ha)
  -- the threshold of `linear_recursion` is at least `c₂ n`
  have hthr : ∀ i j : Fin n, c₂ * n ≤
      (1 - C₁ / n) ^ mm n * (candCount ([] : List (Cell n)) i j : ℝ) +
        ∑ k ∈ Finset.range (mm n),
          (1 - C₁ / n) ^ (mm n - 1 - k) * (if 10 * k < n then c₀ else 0) - c₂ * n := by
    intro i j
    rw [pc_candCount_nil, Nat.cast_zero, mul_zero, zero_add]
    have h1 := pc_sum_ge (1 - C₁ / n) c₀ n (mm n) (by linarith) (by linarith) hc₀.le hmn hm
    have h2 := pc_exp_le_pow C₁ n hn hC₁ hC₁n
    have h3 : Real.exp (-(2 * C₁)) * (c₀ * (n / 10)) ≤ (1 - C₁ / n) ^ n * (c₀ * (n / 10)) :=
      mul_le_mul_of_nonneg_right h2 (by positivity)
    have h4 : 20 * c₂ * (n / 10) ≤ c₀ * Real.exp (-(2 * C₁)) * (n / 10) :=
      mul_le_mul_of_nonneg_right hc (by positivity)
    have h5 : 20 * c₂ * ((n : ℝ) / 10) = 2 * (c₂ * n) := by ring
    have h6 : c₀ * Real.exp (-(2 * C₁)) * ((n : ℝ) / 10) =
        Real.exp (-(2 * C₁)) * (c₀ * (n / 10)) := by ring
    have h7 : (1 - C₁ / n) ^ n * c₀ * ((n : ℝ) / 10) = (1 - C₁ / n) ^ n * (c₀ * (n / 10)) := by
      ring
    linarith
  have hsub : {l | (∀ j ≤ mm n, IsMatching (l.drop j) ∧ Good w (l.drop j) (1 / 2)) ∧
      ∃ i j : Fin n, (candCount l i j : ℝ) < c₂ * n} ⊆
      ⋃ p ∈ (Finset.univ : Finset (Fin n × Fin n)), A p := by
    rintro l ⟨hS, i, j, hij⟩
    rw [Set.mem_iUnion₂]
    refine ⟨(i, j), Finset.mem_univ _, ?_⟩
    rw [hA]
    exact ⟨hS, lt_of_lt_of_le hij (hthr i j)⟩
  calc (greedy hn w).prob (mm n) []
        {l | (∀ j ≤ mm n, IsMatching (l.drop j) ∧ Good w (l.drop j) (1 / 2)) ∧
          ∃ i j : Fin n, (candCount l i j : ℝ) < c₂ * n}
      ≤ (greedy hn w).prob (mm n) [] (⋃ p ∈ (Finset.univ : Finset (Fin n × Fin n)), A p) :=
        (greedy hn w).prob_mono (mm n) [] hsub
    _ ≤ ∑ p ∈ (Finset.univ : Finset (Fin n × Fin n)), (greedy hn w).prob (mm n) [] (A p) :=
        (greedy hn w).prob_biUnion_le _ (mm n) [] A
    _ ≤ ∑ _p ∈ (Finset.univ : Finset (Fin n × Fin n)),
          2 * Real.exp (-((c₂ * n) ^ 2) / (8 * 2 ^ 2 * (mm n : ℝ))) :=
        Finset.sum_le_sum fun p _ => hpair p
    _ = (n : ℝ) ^ 2 * (2 * Real.exp (-((c₂ * n) ^ 2) / (8 * 2 ^ 2 * (mm n : ℝ)))) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
          nsmul_eq_mul]
        push_cast
        ring

/-! ### Assembly -/

theorem prob_cand (b B γ : ℝ) :
    ∃ c₂ : ℝ, 0 < c₂ ∧ ∃ N : ℕ, ∀ (n : ℕ) [LabelRule n], N ≤ n →
      ∀ (hn : 0 < n) (w : Fin n → Fin n → ℝ), WeightHyp n w b B γ →
      (greedy hn w).prob (mm n) []
        {l | (∀ j ≤ mm n, IsMatching (l.drop j) ∧ Good w (l.drop j) (1 / 2)) ∧
          ∃ i j : Fin n, (candCount l i j : ℝ) < c₂ * n} ≤ 1 / 6 := by
  obtain ⟨c₀, hc₀, C₁, hC₁, N₀, hN₀⟩ := cand_drift b B γ
  obtain ⟨c₂, hc₂def⟩ : ∃ c₂ : ℝ, c₂ = c₀ * Real.exp (-(2 * C₁)) / 20 := ⟨_, rfl⟩
  have hc₂ : 0 < c₂ := by
    rw [hc₂def]
    exact div_pos (mul_pos hc₀ (Real.exp_pos _)) (by norm_num)
  have ha : 0 < (c₂ ^ 2 / 32) ^ 3 := by positivity
  refine ⟨c₂, hc₂, max (max N₀ 8) (max ⌈2 * C₁⌉₊ ⌈72 / (c₂ ^ 2 / 32) ^ 3⌉₊), ?_⟩
  intro n _ hN hn w hw
  simp only [max_le_iff] at hN
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hN
  have h3' : 2 * C₁ ≤ n := Nat.ceil_le.1 h3
  have h4' : 72 ≤ (c₂ ^ 2 / 32) ^ 3 * n := by
    have h := Nat.ceil_le.1 h4
    rwa [div_le_iff₀' ha] at h
  have hm := pc_mm_ge n h2
  have hmain := pc_main n hn w c₀ C₁ c₂ hc₀ hC₁ hc₂ h3' (pc_rr_pos n h2) hm
    (by rw [hc₂def]; linarith) (hN₀ n h1 w hw)
  exact hmain.trans (pc_final c₂ hc₂ n (mm n) (by omega) (Nat.sub_le _ _) h4')

end Greedy

end A322859
