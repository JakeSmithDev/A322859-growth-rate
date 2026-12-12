import A322859.Slope1.Lower.ApproxMix
import A322859.Slope1.Lower.ApproxTrunc
import A322859.Slope1.Lower.ApproxSmooth

/-!
Approximating a slope-1 target from the interior (the analogue of `A322859/Lower/Approx.lean`;
notes-slope, Section 13.1, "Interior approximation").

The supremum `V11` is approached by Lipschitz densities bounded between positive constants and
with slack in the capacity constraint.  The three steps are in `ApproxMix.lean` (mix with the
profile `g₀ = 1 - (1/2)(2x-1)(2y-1)`), `ApproxTrunc.lean` (truncate, keeping uniform marginals)
and `ApproxSmooth.lean` (average over wrapped translates).
-/

namespace A322859

open MeasureTheory Set

/-- For every `ε > 0` there is a good slope-1 target `g` (Lipschitz, bounded between positive
constants, `T11 g ≤ 1 - η`) with `Φ₁₁(g) ≥ V11 - ε`. -/
theorem exists_goodTarget11 (ε : ℝ) (hε : 0 < ε) :
    ∃ (g : ℝ × ℝ → ℝ) (b B η L : ℝ), GoodTarget11 g b B η L ∧ V11 - ε ≤ Phi11 g := by
  obtain ⟨g, δ, hδ, hδ1, hg, hent, hlow, hcap, hΦ⟩ := exists_interior11 (ε / 3) (by positivity)
  obtain ⟨u, B, hu, hulow, huup, hucap, hΦu⟩ :=
    exists_bounded11 hδ hδ1 hg hent hlow hcap (ε / 3) (by positivity)
  obtain ⟨v, L, hv, hΦv⟩ :=
    exists_lipschitz11 (c := δ / 2) (B := B) (η := δ / 4) (by positivity) (by positivity) hu
      hulow huup (by filter_upwards [hucap] with s hs; linarith) (ε / 3) (by positivity)
  exact ⟨v, δ / 2, B, δ / 4 / 2, L, hv, by linarith⟩

end A322859
