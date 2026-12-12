# A322859: exact exponential growth rate, formalized in Lean 4

A Lean 4 / Mathlib formalization of the theorem

    (1/n) log (a(n) / n!)  ->  V     as n -> infinity,

where a(n) = OEIS A322859 is the number of permutations p of {1..n} with the integers
2p(i) - i pairwise distinct, and V is the supremum of an explicit entropy functional.

- `STATEMENT.md`: what the Lean statement says, definition by definition.
- `PROGRESS.md`: what is proved, file by file, and what remains.
- `A322859/Defs.lean`, `A322859/Statement.lean`: the definitions and the main theorem.
- `../notes/`: the written proof being formalized (`STATEMENT.md` and `PROGRESS.md` refer to
  it as `notes/`).

Build with `lake build` in this folder (Lean 4.36.0, Mathlib v4.36.0; `lake` downloads
Mathlib on first use). The file `A322859/Audit.lean` prints the axioms each key theorem
depends on. A finished build ends with

    'A322859.main_theorem' depends on axioms: [propext, Classical.choice, Quot.sound]

Status: `main_theorem` is proved with no `sorry`. The formalization was written by AI
systems. The numerical value of V is not formalized beyond `-1/4 ≤ V ≤ -0.2376`. A human
should still compare the Lean statement with the paper; `STATEMENT.md` is written for that.
