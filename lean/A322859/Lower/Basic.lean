import A322859.Upper.Basic

/-!
Shared definitions for the lower bound (notes, Sections 3 to 5).

* `GoodTarget g b B η L`: the target densities (5) of the notes: feasible, Lipschitz on the unit
  square with constant `L`, bounded between `b > 0` and `B` there, and with slack `η > 0` in the
  capacity constraint.
* `BoardTarget g b B L`: the part of a good target that does not involve the scoring rule
  (measurable, nonnegative, marginals `1`, bounds, Lipschitz); `GoodTarget.board`.
* `cellWeight g n i j = n ∫_{cell (i,j)} g`: the fractional weights of Section 3.1.
-/

namespace A322859

open MeasureTheory Set

/-- The target densities (5) of the notes. -/
structure GoodTarget (g : ℝ × ℝ → ℝ) (b B η L : ℝ) : Prop where
  /-- `g` is feasible. -/
  feasible : Feasible g
  b_pos : 0 < b
  η_pos : 0 < η
  /-- `b ≤ g` on the unit square. -/
  lower : ∀ p ∈ unitSquare, b ≤ g p
  /-- `g ≤ B` on the unit square. -/
  upper : ∀ p ∈ unitSquare, g p ≤ B
  /-- `g` is Lipschitz on the unit square. -/
  lipschitz : ∀ p ∈ unitSquare, ∀ q ∈ unitSquare,
    |g p - g q| ≤ L * (|p.1 - q.1| + |p.2 - q.2|)
  /-- `T g ≤ 1 - η` everywhere. -/
  slack : ∀ s : ℝ, T g s ≤ 1 - η

/-- The part of a target density that does not involve the scoring rule (it is shared by the
rules `2 p(i) - i` and `p(i) - i`): measurable, nonnegative, both marginals `1`, bounded between
`b > 0` and `B` on the unit square and Lipschitz there with constant `L`.  The lemmas on the
cell weights in `Lower/DiscretizeBoard.lean` only use these properties. -/
structure BoardTarget (g : ℝ × ℝ → ℝ) (b B L : ℝ) : Prop where
  measurable : Measurable g
  nonneg : ∀ p, 0 ≤ g p
  marginal_fst : ∀ᵐ x : ℝ, x ∈ Icc (0 : ℝ) 1 → ∫ y in (0 : ℝ)..1, g (x, y) = 1
  marginal_snd : ∀ᵐ y : ℝ, y ∈ Icc (0 : ℝ) 1 → ∫ x in (0 : ℝ)..1, g (x, y) = 1
  b_pos : 0 < b
  /-- `b ≤ g` on the unit square. -/
  lower : ∀ p ∈ unitSquare, b ≤ g p
  /-- `g ≤ B` on the unit square. -/
  upper : ∀ p ∈ unitSquare, g p ≤ B
  /-- `g` is Lipschitz on the unit square. -/
  lipschitz : ∀ p ∈ unitSquare, ∀ q ∈ unitSquare,
    |g p - g q| ≤ L * (|p.1 - q.1| + |p.2 - q.2|)

theorem GoodTarget.board {g : ℝ × ℝ → ℝ} {b B η L : ℝ} (hg : GoodTarget g b B η L) :
    BoardTarget g b B L where
  measurable := hg.feasible.measurable
  nonneg := hg.feasible.nonneg
  marginal_fst := hg.feasible.marginal_fst
  marginal_snd := hg.feasible.marginal_snd
  b_pos := hg.b_pos
  lower := hg.lower
  upper := hg.upper
  lipschitz := hg.lipschitz

/-- The fractional weight of the cell `(i, j)` of the `n × n` board:
`n` times the integral of `g` over `[i/n, (i+1)/n] × [j/n, (j+1)/n]`. -/
noncomputable def cellWeight (g : ℝ × ℝ → ℝ) (n : ℕ) (i j : Fin n) : ℝ :=
  (n : ℝ) * ∫ p in Icc (((i : ℕ) : ℝ) / n) ((((i : ℕ) : ℝ) + 1) / n) ×ˢ
      Icc (((j : ℕ) : ℝ) / n) ((((j : ℕ) : ℝ) + 1) / n), g p

end A322859
