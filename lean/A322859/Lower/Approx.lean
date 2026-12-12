import A322859.Lower.ApproxMix
import A322859.Lower.ApproxTrunc
import A322859.Lower.ApproxSmooth

/-!
Approximating a target from the interior (notes, Section 3, Lemma).

The supremum `V` is approached by Lipschitz densities bounded between positive constants and
with slack in the capacity constraint.  The three steps are in `ApproxMix.lean` (mix with the
uniform density), `ApproxTrunc.lean` (truncate, keeping uniform marginals) and
`ApproxSmooth.lean` (average over wrapped translates).
-/

namespace A322859

open MeasureTheory Set

/-- **Section 3, Lemma.**  For every `ε > 0` there is a good target `g` (Lipschitz, bounded
between positive constants, `T g ≤ 1 - η`) with `Φ(g) ≥ V - ε`. -/
theorem exists_goodTarget (ε : ℝ) (hε : 0 < ε) :
    ∃ (g : ℝ × ℝ → ℝ) (b B η L : ℝ), GoodTarget g b B η L ∧ V - ε ≤ Phi g := by
  obtain ⟨g, δ, hδ, hδ1, hg, hent, hlow, hcap, hΦ⟩ := exists_interior (ε / 3) (by positivity)
  obtain ⟨u, B, hu, hulow, huup, hucap, hΦu⟩ :=
    exists_bounded hδ hδ1 hg hent hlow hcap (ε / 3) (by positivity)
  obtain ⟨v, L, hv, hΦv⟩ :=
    exists_lipschitz (c := δ / 2) (B := B) (η := δ / 4) (by positivity) (by positivity) hu
      hulow huup (by filter_upwards [hucap] with s hs; linarith) (ε / 3) (by positivity)
  exact ⟨v, δ / 2, B, δ / 4 / 2, L, hv, by linarith⟩

end A322859
