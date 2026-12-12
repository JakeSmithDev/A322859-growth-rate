import Mathlib

/-!
Definitions for the growth-rate theorem of OEIS A322859.

Everything a reader has to check in order to trust the *statement* of the main theorem
is in this file and in `A322859/Statement.lean`.  A plain-language walk-through of every
definition is in `STATEMENT.md` at the root of the project.
-/

open MeasureTheory Set

namespace A322859

/-! ## The sequence -/

/-- The *score* of position `i` under the permutation `p` of `{0, …, n-1}`:
the integer `2 * p(i) - i`. -/
def score {n : ℕ} (p : Equiv.Perm (Fin n)) (i : Fin n) : ℤ :=
  2 * ((p i : ℕ) : ℤ) - ((i : ℕ) : ℤ)

/-- `a n` is the number of permutations `p` of `{0, …, n-1}` for which the `n` integers
`2 * p(i) - i` are pairwise distinct.  This is OEIS A322859 (the OEIS uses the index set
`{1, …, n}`, which changes every score by the same constant `1`). -/
noncomputable def a (n : ℕ) : ℕ :=
  Nat.card {p : Equiv.Perm (Fin n) // Function.Injective (score p)}

/-- `P n = a(n) / n!`: the probability that a uniformly random permutation of `n` points
has pairwise distinct scores. -/
noncomputable def P (n : ℕ) : ℝ :=
  (a n : ℝ) / (n.factorial : ℝ)

/-! ## The variational problem -/

/-- `xlogx w = w * log w` (natural logarithm).  Since `Real.log 0 = 0` in Mathlib, this
gives `xlogx 0 = 0`, i.e. the convention `0 log 0 = 0`. -/
noncomputable def xlogx (w : ℝ) : ℝ :=
  w * Real.log w

/-- The closed unit square `[0,1] × [0,1]`. -/
def unitSquare : Set (ℝ × ℝ) :=
  Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1

/-- The score-density operator: `(T g)(s) = (1/2) ∫₀¹ g(x, (s + x)/2) dx`.

Densities are functions on the whole plane that vanish outside the unit square
(see `Feasible.support`), which is the "extension by zero" of the paper. -/
noncomputable def T (g : ℝ × ℝ → ℝ) (s : ℝ) : ℝ :=
  (1 / 2) * ∫ x in (0 : ℝ)..1, g (x, (s + x) / 2)

/-- The feasible densities of the variational problem: nonnegative measurable functions on
the unit square (extended by zero to the plane) whose two coordinate marginals are equal
to `1` (almost everywhere) and whose score density `T g` is at most `1` almost everywhere. -/
structure Feasible (g : ℝ × ℝ → ℝ) : Prop where
  /-- `g` is (Borel) measurable. -/
  measurable : Measurable g
  /-- `g` is nonnegative. -/
  nonneg : ∀ p, 0 ≤ g p
  /-- `g` vanishes outside the unit square. -/
  support : ∀ p, p ∉ unitSquare → g p = 0
  /-- The first marginal is `1`: `∫₀¹ g(x, y) dy = 1` for almost every `x ∈ [0,1]`. -/
  marginal_fst : ∀ᵐ x : ℝ, x ∈ Icc (0 : ℝ) 1 → ∫ y in (0 : ℝ)..1, g (x, y) = 1
  /-- The second marginal is `1`: `∫₀¹ g(x, y) dx = 1` for almost every `y ∈ [0,1]`. -/
  marginal_snd : ∀ᵐ y : ℝ, y ∈ Icc (0 : ℝ) 1 → ∫ x in (0 : ℝ)..1, g (x, y) = 1
  /-- The capacity constraint: `(T g)(s) ≤ 1` for almost every `s`. -/
  capacity : ∀ᵐ s : ℝ, T g s ≤ 1

/-- `g` has finite entropy: `g log g` is integrable on the unit square.  (For a nonnegative
`g` the negative part of `g log g` is bounded, so this says exactly that
`∫∫ g log g < +∞`.) -/
def FiniteEntropy (g : ℝ × ℝ → ℝ) : Prop :=
  IntegrableOn (fun p => xlogx (g p)) unitSquare

/-- The functional
`Φ(g) = -∫∫_{[0,1]²} g log g - 1 - ∫_{-1}^{2} (1 - T g) log (1 - T g)`.
It is only used for feasible `g` of finite entropy (see `PhiValues`). -/
noncomputable def Phi (g : ℝ × ℝ → ℝ) : ℝ :=
  -(∫ p in unitSquare, xlogx (g p)) - 1 - ∫ s in (-1 : ℝ)..2, xlogx (1 - T g s)

/-- The set of values `Φ(g)` over feasible densities `g` of finite entropy.  (Densities of
infinite entropy have `Φ = -∞` in the paper and do not contribute to the supremum.) -/
def PhiValues : Set ℝ :=
  {v | ∃ g : ℝ × ℝ → ℝ, Feasible g ∧ FiniteEntropy g ∧ Phi g = v}

/-- `V = sup Φ(g)`, the growth-rate constant.  `A322859/WellPosed.lean` proves that
`PhiValues` is nonempty and bounded above, so that this real supremum is a genuine least
upper bound (`isLUB_V`). -/
noncomputable def V : ℝ :=
  sSup PhiValues

end A322859
