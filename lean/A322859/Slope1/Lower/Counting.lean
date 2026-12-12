import A322859.Lower.Counting
import A322859.Slope1.Upper.Basic

/-!
The counting lemma for the slope-1 rule `p(i) - i`.

The counting lemma `counting_lemma_rule` of `A322859/Lower/Counting.lean` holds for every label
rule (`LabelRule n`: labels distinct along rows and along columns, all labels in
`[-n, 2n - 1]`).  The slope-1 labels `j - i` form such a rule (`rule11`): every row and every
column meets every score line at most once, and the labels lie in `[-(n-1), n-1]`.  This gives
`counting_lemma11`, the slope-1 analogue of `counting_lemma`.
-/

namespace A322859

open Finset

/-- The slope-1 label rule (A099152): the cell `(i, j)` has the label `j - i`. -/
@[reducible] def rule11 (n : ℕ) : LabelRule n where
  lab e := ((e.2 : ℕ) : ℤ) - ((e.1 : ℕ) : ℤ)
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

theorem lblWeight_rule11 {n : ℕ} (w : Fin n → Fin n → ℝ) (k : ℤ) :
    @Greedy.lblWeight n (rule11 n) w k = labelWeight1 w k :=
  rfl

theorem lblPerms_rule11 (n : ℕ) : @Greedy.lblPerms n (rule11 n) = validPerms1 n :=
  rfl

/-- No cell of the `n × n` board has a slope-1 label `≥ n`. -/
theorem labelWeight1_eq_zero_of_le {n : ℕ} (w : Fin n → Fin n → ℝ) {k : ℤ} (hk : (n : ℤ) ≤ k) :
    labelWeight1 w k = 0 := by
  unfold labelWeight1
  refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
  have h1 := i.isLt
  have h2 := j.isLt
  have hne : ¬(((j : ℕ) : ℤ) - ((i : ℕ) : ℤ) = k) := by omega
  simp [hne]

/-- The labels `n, …, 2n - 1` carry no weight, so the sum over the `3n` labels of the general
counting lemma is the sum over the `2n` labels `-n, …, n - 1`. -/
theorem sum_Icc_labelWeight1 {n : ℕ} (w : Fin n → Fin n → ℝ) :
    ∑ k ∈ Finset.Icc (-(n : ℤ)) (2 * (n : ℤ) - 1), xlogx (1 - labelWeight1 w k) =
      ∑ k ∈ Finset.Icc (-(n : ℤ)) ((n : ℤ) - 1), xlogx (1 - labelWeight1 w k) := by
  symm
  apply Finset.sum_subset
  · intro k hk
    rw [Finset.mem_Icc] at hk ⊢
    omega
  · intro k hk hk'
    rw [Finset.mem_Icc] at hk hk'
    have hkn : (n : ℤ) ≤ k := by omega
    rw [labelWeight1_eq_zero_of_le w hkn]
    simp [xlogx]

/-- **Counting lemma** for the rule `p(i) - i`: the instance `rule11` of
`counting_lemma_rule`. -/
theorem counting_lemma11 (b B γ : ℝ) (hb : 0 < b) (hB : b ≤ B) (hγ : 0 < γ) (ε : ℝ)
    (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ w : Fin n → Fin n → ℝ,
      (∀ i j, b / n ≤ w i j) → (∀ i j, w i j ≤ B / n) →
      (∀ i, ∑ j, w i j = 1) → (∀ j, ∑ i, w i j = 1) →
      (∀ k : ℤ, labelWeight1 w k ≤ 1 - γ) →
      (n : ℝ) * Real.log n - 2 * n - ∑ i, ∑ j, w i j * Real.log ((n : ℝ) * w i j)
          - ∑ k ∈ Finset.Icc (-(n : ℤ)) ((n : ℤ) - 1), xlogx (1 - labelWeight1 w k)
          - ε * n ≤ Real.log (a1 n : ℝ) := by
  obtain ⟨N, hN⟩ := counting_lemma_rule b B γ hb hB hγ ε hε
  refine ⟨N, fun n hn w hlo hup hrow hcol hcap => ?_⟩
  have h := @hN n (rule11 n) hn w hlo hup hrow hcol hcap
  simp only [lblWeight_rule11, lblPerms_rule11, card_validPerms1] at h
  rw [sum_Icc_labelWeight1] at h
  exact h

end A322859
