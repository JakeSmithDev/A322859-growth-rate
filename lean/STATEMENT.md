# What the Lean statement says

This file explains, in plain words, every definition that the main theorem depends on, so
that a person can confirm that the Lean statement says what the written proof
(`notes/01-audit.md`) says. Only two Lean files have to be read to trust the *statement*:

- `A322859/Defs.lean` (all definitions, about 90 lines)
- `A322859/Statement.lean` (the statement of `main_theorem`; its two `import` lines and its
  short proof body only bring in the proofs of the upper and lower bounds and do not affect
  what the theorem says)

Two more files give independent evidence that the definitions mean what they should:

- `A322859/Values.lean` checks a(0), ..., a(8) against the OEIS data.
- `A322859/WellPosed.lean` proves that a(n) > 0 and that the supremum V is a genuine
  least upper bound.
- `A322859/Value/Uniform.lean` proves `Phi uniformDensity = -1/4`, the value computed by
  hand in the notes (Section 1, "Uniform test"). This checks the normalisation of `T` and
  `Phi`. `A322859/Value/Dual.lean` proves `V ≤ -0.2376`, so `-0.25 ≤ V ≤ -0.2376` is
  formally verified; the sharp value `V ≈ -0.242466474` of the notes is not.

## The theorem

```lean
theorem main_theorem :
    Tendsto (fun n : ℕ => Real.log (P n) / (n : ℝ)) atTop (𝓝 V)
```

In words: the sequence `log(P n) / n` converges to the real number `V` as `n → ∞`.
`Tendsto f atTop (𝓝 V)` is Mathlib's way of writing `lim_{n→∞} f(n) = V`. `Real.log` is the
natural logarithm.

The term with `n = 0` is `log(1)/0`, which Lean evaluates to `0` (division by zero is `0`);
a single term does not affect a limit.

## The sequence

```lean
def score {n : ℕ} (p : Equiv.Perm (Fin n)) (i : Fin n) : ℤ :=
  2 * ((p i : ℕ) : ℤ) - ((i : ℕ) : ℤ)

noncomputable def a (n : ℕ) : ℕ :=
  Nat.card {p : Equiv.Perm (Fin n) // Function.Injective (score p)}

noncomputable def P (n : ℕ) : ℝ :=
  (a n : ℝ) / (n.factorial : ℝ)
```

- `Fin n` is the set `{0, 1, ..., n-1}`. `Equiv.Perm (Fin n)` is the type of bijections of
  that set to itself, i.e. permutations.
- `score p i` is the integer `2·p(i) − i`, computed in `ℤ` (so there is no truncated
  subtraction).
- `Function.Injective (score p)` says that `score p i = score p j` implies `i = j`, i.e. the
  `n` scores are pairwise distinct.
- `a n` is the number of permutations with that property (`Nat.card` is the number of
  elements of a finite type).
- `P n = a(n) / n!`.

**0-based versus 1-based.** The OEIS entry uses permutations of `{1, ..., n}` and the
numbers `2p(i) − i`. Writing `i = i' + 1`, `p(i) = p'(i') + 1` gives
`2p(i) − i = (2p'(i') − i') + 1`: every score moves by the same constant `1`, so the scores
are pairwise distinct in one indexing exactly when they are in the other. The count is the
same.

**Checked values.** `Values.lean` proves, for all `n`, that `a n` equals the output of a small
backtracking program `count n` (theorem `a_eq_count`), and then evaluates that program inside
the Lean kernel:

| n | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 |
|---|---|---|---|---|---|---|---|---|---|
| a(n) | 1 | 1 | 2 | 4 | 14 | 52 | 256 | 1396 | 9064 |

(theorems `a_zero`, ..., `a_eight`). These are the OEIS values. The proofs use `decide +kernel`,
which is checked by the Lean kernel itself; no `native_decide`, and `#print axioms` shows only
the three standard axioms.

## The constant V

### The function w log w

```lean
noncomputable def xlogx (w : ℝ) : ℝ := w * Real.log w
```

This is `φ(w) = w log w` of the notes. In Mathlib `Real.log 0 = 0`, so `xlogx 0 = 0`: the
convention `0 log 0 = 0` is automatic. (`Real.log` of a negative number is `log |w|`; the
function is only ever applied to numbers that are `≥ 0` almost everywhere, see below.)

### Densities and the unit square

```lean
def unitSquare : Set (ℝ × ℝ) := Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1
```

The closed square `[0,1] × [0,1]`. A density is a function `g : ℝ × ℝ → ℝ` on the whole
plane; the condition `Feasible.support` below forces it to be zero outside the square. This is
the "extended by zero outside the unit square" of the notes.

### The score density T g

```lean
noncomputable def T (g : ℝ × ℝ → ℝ) (s : ℝ) : ℝ :=
  (1 / 2) * ∫ x in (0 : ℝ)..1, g (x, (s + x) / 2)
```

`(T g)(s) = (1/2) ∫₀¹ g(x, (s+x)/2) dx`, exactly the formula in the notes. Because `g` vanishes
outside the square, the integrand is zero unless `0 ≤ (s+x)/2 ≤ 1`, and `T g` vanishes for
`s` outside `[−1, 2]`.

### Feasible densities

```lean
structure Feasible (g : ℝ × ℝ → ℝ) : Prop where
  measurable : Measurable g
  nonneg : ∀ p, 0 ≤ g p
  support : ∀ p, p ∉ unitSquare → g p = 0
  marginal_fst : ∀ᵐ x : ℝ, x ∈ Icc (0 : ℝ) 1 → ∫ y in (0 : ℝ)..1, g (x, y) = 1
  marginal_snd : ∀ᵐ y : ℝ, y ∈ Icc (0 : ℝ) 1 → ∫ x in (0 : ℝ)..1, g (x, y) = 1
  capacity : ∀ᵐ s : ℝ, T g s ≤ 1
```

`g` is feasible when

1. it is Borel measurable,
2. it is nonnegative,
3. it is zero outside the unit square,
4. for almost every `x` in `[0,1]`, `∫₀¹ g(x,y) dy = 1` (first marginal is 1),
5. for almost every `y` in `[0,1]`, `∫₀¹ g(x,y) dx = 1` (second marginal is 1),
6. for almost every `s`, `(T g)(s) ≤ 1` (capacity).

`∀ᵐ` means "for almost every" with respect to Lebesgue measure.

Points a careful reader should know about:

- **Lean integrals of non-integrable functions are 0.** So an equation `∫ ... = 1` in items 4
  and 5 can only hold when the integrand is genuinely integrable; no junk value can satisfy
  it. In item 6, at an `s` where the section of `g` is not integrable Lean's `T g s` is `0`
  instead of `+∞`; such `s` form a null set (because `∫ T g = ∫∫ g = 1 < ∞`), and null sets do
  not matter for an almost-everywhere condition or for the integral in `Phi`.
- **"Marginals equal to 1" is read almost everywhere.** A density is only defined up to null
  sets, so this is the standard reading and it is the one the proof uses. It gives the same
  supremum as the reading "for every `x`": a density satisfying 4 and 5 almost everywhere can
  be changed to the value `1` on `N₁ × [0,1] ∪ [0,1] × N₂` (the exceptional null sets), which
  makes both marginals equal to 1 everywhere and changes neither `∫∫ g log g` nor `T g(s)`
  for any `s` (each line `y = (s+x)/2` meets the changed set in a null set). This equivalence
  is not formalized; it is recorded here as a remark.
- **Capacity on all of ℝ.** Item 6 is stated for almost every real `s`. Outside `[−1, 2]`
  `T g` is zero, so this is the same as asking it on `[−1, 2]`.
- Pointwise nonnegativity (item 2) and Borel measurability (item 1) rather than their
  almost-everywhere versions: again this does not change the supremum, since every
  almost-everywhere class has such a representative.

### Finite entropy, Φ and V

```lean
def FiniteEntropy (g : ℝ × ℝ → ℝ) : Prop :=
  IntegrableOn (fun p => xlogx (g p)) unitSquare

noncomputable def Phi (g : ℝ × ℝ → ℝ) : ℝ :=
  -(∫ p in unitSquare, xlogx (g p)) - 1 - ∫ s in (-1 : ℝ)..2, xlogx (1 - T g s)

def PhiValues : Set ℝ :=
  {v | ∃ g : ℝ × ℝ → ℝ, Feasible g ∧ FiniteEntropy g ∧ Phi g = v}

noncomputable def V : ℝ := sSup PhiValues
```

- `FiniteEntropy g`: the function `g log g` is Lebesgue integrable on the square. For `g ≥ 0`
  the negative part of `g log g` is bounded by `1/e`, so this says exactly `∫∫ g log g < +∞`.
  The notes set `Φ(g) = −∞` when `∫∫ g log g = +∞`; such `g` never affect a supremum, and
  here they are simply left out.
- `Phi g = −∫∫_{[0,1]²} g log g − 1 − ∫_{−1}^{2} (1 − T g) log(1 − T g) ds`. The first
  integral is the two-dimensional Lebesgue integral over the unit square; the second is an
  ordinary integral over `[−1, 2]`.
- `PhiValues` is the set of all numbers `Φ(g)` with `g` feasible and of finite entropy.
- `V` is the supremum of that set.

**Why the supremum is trustworthy.** In Lean, `sSup` of a set of reals that is empty or
unbounded is the junk value `0`. `WellPosed.lean` rules this out:

- `PhiValues_nonempty`: the uniform density is feasible (so the set is not empty),
- `PhiValues_bddAbove`: `Φ(g) ≤ 3` for every feasible `g` of finite entropy,
- `isLUB_V : IsLUB PhiValues V`: hence `V` is the least upper bound in the usual sense.

The same file proves `a_pos : 0 < a n`, so `P n > 0` and `log (P n)` is the logarithm of a
positive number for every `n`.

## Change log for the statement

| Date | Change | Reason |
|---|---|---|
| 12 Dec 2026 | Initial version. | |

No definition has been changed since the initial version: `A322859/Defs.lean` is identical
to its first commit, and `main_theorem` is stated exactly as shown above.

## Status of the proof

`main_theorem` is proved in Lean with no `sorry`. After a clean build,
`#print axioms A322859.main_theorem` reports `[propext, Classical.choice, Quot.sound]`, the
three standard axioms of Lean and Mathlib. See `PROGRESS.md` for the list of files and for
what is not covered (in particular the numerical value of `V`).
