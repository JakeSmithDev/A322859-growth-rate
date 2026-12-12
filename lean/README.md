# A322859 and A099152: exact exponential growth rates, formalized in Lean 4

A Lean 4 / Mathlib formalization of two theorems of the same shape.

**Rule 2p(i) - i (OEIS A322859).** With a(n) the number of permutations p of {1..n} with the
integers 2p(i) - i pairwise distinct,

    (1/n) log (a(n) / n!)  ->  V     as n -> infinity        (main_theorem)

**Rule p(i) - i (OEIS A099152).** With a1(n) the number of permutations p of {1..n} with the
integers p(i) - i pairwise distinct,

    (1/n) log (a1(n) / n!)  ->  V11   as n -> infinity        (main_theorem11)

V and V11 are the suprema of explicit entropy functionals.

- `STATEMENT.md`: what the two Lean statements say, definition by definition.
- `PROGRESS.md`: what is proved, file by file, and what remains.
- `A322859/Defs.lean`, `A322859/Statement.lean`: definitions and main theorem for 2p(i) - i.
- `A322859/Slope1/Defs.lean`, `A322859/Slope1/Statement.lean`: the same for p(i) - i.
- The written proofs being formalized. `STATEMENT.md` and `PROGRESS.md` call them `notes/` and
  `notes-slope/`. In this repository they are `../notes/` (the rule 2p(i) - i) and
  `../slopes/notes/` (Section 13.1 of `13-slopes.md`, the rule p(i) - i), with the published
  terms of A099152 in `../slopes/data/A099152-terms.txt`.

Build with `lake build` in this folder (Lean 4.36.0, Mathlib v4.36.0; `lake` downloads
Mathlib on first use). The file `A322859/Audit.lean` prints the axioms each key theorem
depends on. A finished build includes the lines

    'A322859.main_theorem' depends on axioms: [propext, Classical.choice, Quot.sound]
    'A322859.main_theorem11' depends on axioms: [propext, Classical.choice, Quot.sound]

Do not run `lake clean`: with this Lake version it also deletes the compiled Mathlib
(restore it with `lake exe cache get`).

Status: `main_theorem` and `main_theorem11` are proved with no `sorry`. The formalization was
written by AI systems. The numerical values are not formalized beyond `-1/4 ≤ V ≤ -0.2376`
and `-1/2 ≤ V11 ≤ -0.4085`. The statement for general scoring rules u p(i) - v i is not
formalized. A human should still compare the Lean statements with the written ones;
`STATEMENT.md` is written for that.
