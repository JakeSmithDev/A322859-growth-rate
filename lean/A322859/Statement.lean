import A322859.UpperBound
import A322859.LowerBound

/-!
The main theorem: the exact exponential growth rate of OEIS A322859.

With `a n` the number of permutations `p` of `{0, …, n-1}` whose scores `2 p(i) - i` are
pairwise distinct and `P n = a n / n!`,

    (1/n) * log (P n)  ⟶  V      as n → ∞,

where `V = sup_g Φ(g)` is defined in `A322859/Defs.lean`.

To check what the theorem *says*, only `A322859/Defs.lean` and the statement of
`main_theorem` below have to be read (see `STATEMENT.md`).  The two imports are needed only
for the proof: `upper_bound` (`A322859/UpperBound.lean`) and `lower_bound`
(`A322859/LowerBound.lean`).
-/

open Filter Topology

namespace A322859

/-- **Main theorem** (exact growth rate of A322859):
`log (P n) / n` converges to `V` as `n → ∞`. -/
theorem main_theorem :
    Tendsto (fun n : ℕ => Real.log (P n) / (n : ℝ)) atTop (𝓝 V) := by
  rw [tendsto_order]
  constructor
  · intro v hv
    filter_upwards [lower_bound ((V - v) / 2) (by linarith)] with n hn
    linarith
  · intro v hv
    filter_upwards [upper_bound ((v - V) / 2) (by linarith)] with n hn
    linarith

end A322859
