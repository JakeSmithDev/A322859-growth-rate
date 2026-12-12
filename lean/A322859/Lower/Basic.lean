import A322859.Upper.Basic

/-!
Shared definitions for the lower bound (notes, Sections 3 to 5).

* `GoodTarget g b B η L`: the target densities (5) of the notes: feasible, Lipschitz on the unit
  square with constant `L`, bounded between `b > 0` and `B` there, and with slack `η > 0` in the
  capacity constraint.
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

/-- The fractional weight of the cell `(i, j)` of the `n × n` board:
`n` times the integral of `g` over `[i/n, (i+1)/n] × [j/n, (j+1)/n]`. -/
noncomputable def cellWeight (g : ℝ × ℝ → ℝ) (n : ℕ) (i j : Fin n) : ℝ :=
  (n : ℝ) * ∫ p in Icc (((i : ℕ) : ℝ) / n) ((((i : ℕ) : ℝ) + 1) / n) ×ˢ
      Icc (((j : ℕ) : ℝ) / n) ((((j : ℕ) : ℝ) + 1) / n), g p

end A322859
