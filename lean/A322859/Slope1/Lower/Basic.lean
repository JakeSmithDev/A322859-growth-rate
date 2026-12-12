import A322859.Lower.Basic
import A322859.Slope1.Upper.Basic

/-!
Shared definitions for the slope-1 lower bound (the analogue of `A322859/Lower/Basic.lean`).

* `GoodTarget11 g b B η L`: the slope-1 target densities: feasible for `T11`, Lipschitz on the
  unit square with constant `L`, bounded between `b > 0` and `B` there, and with slack `η > 0`
  in the capacity constraint `T11 g ≤ 1`.
* `GoodTarget11.board`: such a target is a `BoardTarget`, so the lemmas on the cell weights
  `cellWeight g n i j` in `A322859/Lower/DiscretizeBoard.lean` apply to it.
-/

namespace A322859

open MeasureTheory Set

/-- The slope-1 target densities. -/
structure GoodTarget11 (g : ℝ × ℝ → ℝ) (b B η L : ℝ) : Prop where
  /-- `g` is feasible. -/
  feasible : Feasible11 g
  b_pos : 0 < b
  η_pos : 0 < η
  /-- `b ≤ g` on the unit square. -/
  lower : ∀ p ∈ unitSquare, b ≤ g p
  /-- `g ≤ B` on the unit square. -/
  upper : ∀ p ∈ unitSquare, g p ≤ B
  /-- `g` is Lipschitz on the unit square. -/
  lipschitz : ∀ p ∈ unitSquare, ∀ q ∈ unitSquare,
    |g p - g q| ≤ L * (|p.1 - q.1| + |p.2 - q.2|)
  /-- `T11 g ≤ 1 - η` everywhere. -/
  slack : ∀ s : ℝ, T11 g s ≤ 1 - η

theorem GoodTarget11.board {g : ℝ × ℝ → ℝ} {b B η L : ℝ} (hg : GoodTarget11 g b B η L) :
    BoardTarget g b B L where
  measurable := hg.feasible.measurable
  nonneg := hg.feasible.nonneg
  marginal_fst := hg.feasible.marginal_fst
  marginal_snd := hg.feasible.marginal_snd
  b_pos := hg.b_pos
  lower := hg.lower
  upper := hg.upper
  lipschitz := hg.lipschitz

end A322859
