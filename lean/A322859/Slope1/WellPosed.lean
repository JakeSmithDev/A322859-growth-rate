import A322859.WellPosed
import A322859.Slope1.Defs

/-!
Well-posedness of the slope-1 statement.

* `a1_pos`, `P1_pos`: `a1 n > 0` (the reversal `i ↦ n - 1 - i` has pairwise distinct scores
  `n - 1 - 2 i`), so `log (P1 n)` is the logarithm of a positive number.
* `PhiValues11_nonempty`, `PhiValues11_bddAbove`, `isLUB_V11`: the set of values of `Φ₁₁` is
  nonempty and bounded above, so that `V11 = sSup PhiValues11` is a genuine least upper bound.
-/

open MeasureTheory Set

namespace A322859

/-! ### Positivity of `a1 n` -/

theorem score1_revPerm {n : ℕ} (i : Fin n) :
    score1 (Fin.revPerm : Equiv.Perm (Fin n)) i = (n : ℤ) - 1 - 2 * ((i : ℕ) : ℤ) := by
  have := i.isLt
  simp only [score1, Fin.revPerm_apply, Fin.val_rev]
  omega

theorem injective_score1_revPerm (n : ℕ) :
    Function.Injective (score1 (Fin.revPerm : Equiv.Perm (Fin n))) := by
  intro i j h
  rw [score1_revPerm, score1_revPerm] at h
  exact Fin.ext (by omega)

theorem a1_pos (n : ℕ) : 0 < a1 n := by
  unfold a1
  have : Nonempty {p : Equiv.Perm (Fin n) // Function.Injective (score1 p)} :=
    ⟨⟨Fin.revPerm, injective_score1_revPerm n⟩⟩
  exact Nat.card_pos

theorem P1_pos (n : ℕ) : 0 < P1 n := by
  unfold P1
  have h1 : (0 : ℝ) < a1 n := by exact_mod_cast a1_pos n
  have h2 : (0 : ℝ) < n.factorial := by exact_mod_cast n.factorial_pos
  positivity

/-! ### The uniform density is feasible -/

theorem T11_uniformDensity_nonneg (s : ℝ) : 0 ≤ T11 uniformDensity s :=
  intervalIntegral.integral_nonneg (μ := volume) (a := 0) (b := 1)
    (f := fun x : ℝ => uniformDensity (x, s + x)) zero_le_one
    (fun _ _ => uniformDensity_nonneg _)

theorem T11_uniformDensity_le_one (s : ℝ) : T11 uniformDensity s ≤ 1 := by
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := 1) (C := 1)
    (f := fun x : ℝ => uniformDensity (x, s + x))
    (fun x _ => by
      rw [Real.norm_eq_abs, abs_of_nonneg (uniformDensity_nonneg _)]
      exact uniformDensity_le_one _)
  rw [Real.norm_eq_abs] at h
  have h' := (abs_le.mp h).2
  unfold T11
  norm_num at h' ⊢
  linarith

theorem feasible11_uniformDensity : Feasible11 uniformDensity where
  measurable := feasible_uniformDensity.measurable
  nonneg := uniformDensity_nonneg
  support := feasible_uniformDensity.support
  marginal_fst := feasible_uniformDensity.marginal_fst
  marginal_snd := feasible_uniformDensity.marginal_snd
  capacity := Filter.Eventually.of_forall T11_uniformDensity_le_one

theorem PhiValues11_nonempty : PhiValues11.Nonempty :=
  ⟨Phi11 uniformDensity, uniformDensity, feasible11_uniformDensity,
    finiteEntropy_uniformDensity, rfl⟩

/-! ### `Φ₁₁` is bounded above -/

/-- A crude upper bound: `Φ₁₁(g) ≤ 2` for every feasible `g` of finite entropy. -/
theorem Phi11_le_two {g : ℝ × ℝ → ℝ} (hg : Feasible11 g) (hent : FiniteEntropy g) :
    Phi11 g ≤ 2 := by
  -- the board term
  have h1 : -1 ≤ ∫ p in unitSquare, xlogx (g p) := by
    have hconst : ∫ _p in unitSquare, (-1 : ℝ) = -1 := by
      rw [setIntegral_const, volume_real_unitSquare]
      simp
    rw [← hconst]
    exact setIntegral_mono_on (integrableOn_const (by simp [volume_unitSquare])) hent
      measurableSet_unitSquare fun p _ => neg_one_le_xlogx (hg.nonneg p)
  -- the score term
  have h2 : -2 ≤ ∫ s in (-1 : ℝ)..1, xlogx (1 - T11 g s) := by
    by_cases hint : IntervalIntegrable (fun s => xlogx (1 - T11 g s)) volume (-1) 1
    · have hconst : ∫ _s in (-1 : ℝ)..1, (-1 : ℝ) = -2 := by
        simp
        norm_num
      rw [← hconst]
      refine intervalIntegral.integral_mono_ae (by norm_num) intervalIntegrable_const hint ?_
      filter_upwards [hg.capacity] with s hs
      exact neg_one_le_xlogx (by linarith)
    · rw [intervalIntegral.integral_undef hint]
      norm_num
  unfold Phi11
  linarith

theorem PhiValues11_bddAbove : BddAbove PhiValues11 := by
  refine ⟨2, ?_⟩
  rintro v ⟨g, hg, hent, rfl⟩
  exact Phi11_le_two hg hent

/-- `V11` is the least upper bound of the values of `Φ₁₁`. -/
theorem isLUB_V11 : IsLUB PhiValues11 V11 :=
  isLUB_csSup PhiValues11_nonempty PhiValues11_bddAbove

theorem Phi11_le_V11 {g : ℝ × ℝ → ℝ} (hg : Feasible11 g) (hent : FiniteEntropy g) :
    Phi11 g ≤ V11 :=
  isLUB_V11.1 ⟨g, hg, hent, rfl⟩

end A322859
