import A322859.Lower.Greedy.Defs

/-!
The tracking event of the greedy process (notes, (14)): at every time `t ≤ m` the history is a
matching, all tracked degrees are within `θ` of their initial values, and every weighted sum
`W_{c^{(k)}}`, `k < m`, is within `ε'` of its initial value.

For a final history `l` of length `m` (most recent first), `l.drop j` is the history at time
`m - j`.
-/

namespace A322859

namespace Greedy

variable {n : ℕ} [LabelRule n]

/-- The tracking event (14) for a path `l` of `m` steps. -/
def TrackOK (w : Fin n → Fin n → ℝ) (m : ℕ) (θ ε' : ℝ) (l : List (Cell n)) : Prop :=
  ∀ j ≤ m, IsMatching (l.drop j) ∧ Good w (l.drop j) θ ∧
    ∀ k < m, |Wc w (cfun w k) (l.drop j) - Wc w (cfun w k) []| ≤ ε'

end Greedy

end A322859
