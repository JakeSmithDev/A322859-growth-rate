import A322859.Defs

/-!
Definitions for the growth-rate theorem of OEIS A099152 (the slope-1 scoring rule
`p(i) - i`).

Everything a reader has to check in order to trust the *statement* of `main_theorem11` is in
this file, in the three shared definitions `xlogx`, `unitSquare`, `FiniteEntropy` of
`A322859/Defs.lean`, and in `A322859/Slope1/Statement.lean`.  A plain-language walk-through is
in `STATEMENT.md` at the root of the project (section "Slope 1").

The definitions are the ones of `A322859/Defs.lean` with the score `2 p(i) - i` replaced by
`p(i) - i`: the score-density operator becomes `(T11 g)(s) = ∫₀¹ g(x, s + x) dx` and the score
interval becomes `[-1, 1]`.
-/

open MeasureTheory Set

namespace A322859

/-! ## The sequence -/

/-- The slope-1 *score* of position `i` under the permutation `p` of `{0, …, n-1}`:
the integer `p(i) - i`. -/
def score1 {n : ℕ} (p : Equiv.Perm (Fin n)) (i : Fin n) : ℤ :=
  ((p i : ℕ) : ℤ) - ((i : ℕ) : ℤ)

/-- `a1 n` is the number of permutations `p` of `{0, …, n-1}` for which the `n` integers
`p(i) - i` are pairwise distinct.  This is OEIS A099152 (using the index set `{1, …, n}`
instead does not change any score). -/
noncomputable def a1 (n : ℕ) : ℕ :=
  Nat.card {p : Equiv.Perm (Fin n) // Function.Injective (score1 p)}

/-- `P1 n = a1(n) / n!`: the probability that a uniformly random permutation of `n` points
has pairwise distinct slope-1 scores. -/
noncomputable def P1 (n : ℕ) : ℝ :=
  (a1 n : ℝ) / (n.factorial : ℝ)

/-! ## The variational problem -/

/-- The slope-1 score-density operator: `(T11 g)(s) = ∫₀¹ g(x, s + x) dx`.

Densities are functions on the whole plane that vanish outside the unit square
(see `Feasible11.support`), which is the "extension by zero" of the paper. -/
noncomputable def T11 (g : ℝ × ℝ → ℝ) (s : ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..1, g (x, s + x)

/-- The feasible densities of the slope-1 variational problem: nonnegative measurable
functions on the unit square (extended by zero to the plane) whose two coordinate marginals
are equal to `1` (almost everywhere) and whose score density `T11 g` is at most `1` almost
everywhere. -/
structure Feasible11 (g : ℝ × ℝ → ℝ) : Prop where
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
  /-- The capacity constraint: `(T11 g)(s) ≤ 1` for almost every `s`. -/
  capacity : ∀ᵐ s : ℝ, T11 g s ≤ 1

/-- The slope-1 functional
`Φ₁₁(g) = -∫∫_{[0,1]²} g log g - 1 - ∫_{-1}^{1} (1 - T11 g) log (1 - T11 g)`.
It is only used for feasible `g` of finite entropy (see `PhiValues11`). -/
noncomputable def Phi11 (g : ℝ × ℝ → ℝ) : ℝ :=
  -(∫ p in unitSquare, xlogx (g p)) - 1 - ∫ s in (-1 : ℝ)..1, xlogx (1 - T11 g s)

/-- The set of values `Φ₁₁(g)` over feasible densities `g` of finite entropy. -/
def PhiValues11 : Set ℝ :=
  {v | ∃ g : ℝ × ℝ → ℝ, Feasible11 g ∧ FiniteEntropy g ∧ Phi11 g = v}

/-- `V11 = sup Φ₁₁(g)`, the slope-1 growth-rate constant.
`A322859/Slope1/WellPosed.lean` proves that `PhiValues11` is nonempty and bounded above, so
that this real supremum is a genuine least upper bound (`isLUB_V11`). -/
noncomputable def V11 : ℝ :=
  sSup PhiValues11

end A322859
