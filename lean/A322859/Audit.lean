import A322859.Values
import A322859.WellPosed
import A322859.Value.Uniform
import A322859.Value.Dual
import A322859.Statement

/-!
Axiom audit.  Building this file prints, for each key theorem, the axioms it depends on.
A finished theorem shows only `propext`, `Classical.choice`, `Quot.sound` (the three
standard axioms of Lean/Mathlib).  `sorryAx` means the proof is incomplete;
`Lean.ofReduceBool` / `Lean.trustCompiler` would mean `native_decide` was used.
-/

open A322859

/-! Milestone 1: the definition is pinned and the supremum is well posed. -/
#print axioms a_eq_count
#print axioms a_zero
#print axioms a_one
#print axioms a_two
#print axioms a_three
#print axioms a_four
#print axioms a_five
#print axioms a_six
#print axioms a_seven
#print axioms a_eight
#print axioms a_pos
#print axioms isLUB_V

/-! Milestone 4a: the uniform test. -/
#print axioms Phi_uniformDensity
#print axioms neg_quarter_le_V
#print axioms V_le_decimal

/-! Milestone 2: the upper bound. -/
#print axioms upper_bound

/-! Milestone 3: the lower bound and its three ingredients. -/
#print axioms exists_goodTarget
#print axioms tendsto_board
#print axioms tendsto_score
#print axioms counting_lemma
#print axioms lower_bound

/-! The main theorem. -/
#print axioms main_theorem
