import A322859.Slope1.UpperBound
import A322859.Slope1.LowerBound

/-!
The slope-1 main theorem: the exact exponential growth rate of OEIS A099152.

With `a1 n` the number of permutations `p` of `{0, …, n-1}` whose scores `p(i) - i` are
pairwise distinct and `P1 n = a1 n / n!`,

    (1/n) * log (P1 n)  ⟶  V11      as n → ∞,

where `V11 = sup_g Φ₁₁(g)` is defined in `A322859/Slope1/Defs.lean`.

To check what the theorem *says*, only `A322859/Slope1/Defs.lean` (together with the three
shared definitions `xlogx`, `unitSquare`, `FiniteEntropy` of `A322859/Defs.lean`) and the
statement of `main_theorem11` below have to be read (see `STATEMENT.md`).  The two imports are
needed only for the proof: `upper_bound11` (`A322859/Slope1/UpperBound.lean`) and
`lower_bound11` (`A322859/Slope1/LowerBound.lean`).
-/

open Filter Topology

namespace A322859

/-- **Main theorem for slope 1** (exact growth rate of A099152):
`log (P1 n) / n` converges to `V11` as `n → ∞`. -/
theorem main_theorem11 :
    Tendsto (fun n : ℕ => Real.log (P1 n) / (n : ℝ)) atTop (𝓝 V11) := by
  rw [tendsto_order]
  constructor
  · intro v hv
    filter_upwards [lower_bound11 ((V11 - v) / 2) (by linarith)] with n hn
    linarith
  · intro v hv
    filter_upwards [upper_bound11 ((v - V11) / 2) (by linarith)] with n hn
    linarith

end A322859
