# The exponential growth rate of OEIS A322859

[OEIS A322859](https://oeis.org/A322859) counts the permutations p of {1, ..., n} for which the numbers 2p(i) - i are all different. Call that count a(n).

This repository contains a proof that the limit

    rho = lim (a(n)/n!)^(1/n)

exists, a description of rho as the value of an explicit optimisation problem, and a computer-assisted evaluation:

    rho = 0.784690054561067457641304...

The paper is [paper/A322859-growth-rate.pdf](paper/A322859-growth-rate.pdf) (PDF), with the same text as Markdown in [paper/A322859-growth-rate.md](paper/A322859-growth-rate.md) and as LaTeX in [paper/A322859-growth-rate.tex](paper/A322859-growth-rate.tex).

**Extension (12 December 2026).** The same theorem is claimed for every scoring rule u p(i) - v i, including p(i) - i ([OEIS A099152](https://oeis.org/A099152), semi-queens on an ordinary board), where the rate is 0.655453185868347409... Two AI referees found no error in this extension. The case p(i) - i is also formalized in Lean (`main_theorem11`); the statement for general u, v is not machine-checked. See [slopes/](slopes/README.md).

**Also on certXiv.** The paper is posted as [certXiv:2612.00062](https://certxiv.org/abs/certxiv:2612.00062), and a separate paper on the semi-queens case p(i) - i as [certXiv:2612.00063](https://certxiv.org/abs/certxiv:2612.00063). Neither has been refereed by a human specialist.

**Archived copies.** Each tagged release of this repository is archived at Zenodo. All versions: [doi:10.5281/zenodo.25126322](https://doi.org/10.5281/zenodo.25126322). Release v1.0.0 (12 December 2026): [doi:10.5281/zenodo.25126323](https://doi.org/10.5281/zenodo.25126323).

## Status: read this first

- **The proof and the computations were produced with AI systems** (OpenAI ChatGPT and Anthropic Claude), working for Jacob Oakwood.
- **No human specialist has refereed the argument yet.** Treat it as an unrefereed preprint.
- Two independent AI referee passes, each instructed to look for errors, found no fatal error. Their reports are in [reviews/](reviews/). The clarifications they asked for are incorporated in the paper.
- The numerical certificate was re-run independently and reproduced the recorded output exactly.
- **The main theorem (existence and identification of the limit) is formalized in Lean 4 with Mathlib**, in [lean/](lean/). `main_theorem` compiles with no `sorry` and depends only on the three standard axioms (`propext`, `Classical.choice`, `Quot.sound`). The formalization was also written by AI systems. What Lean does not settle: whether the Lean statement says what the paper says (a human should compare them; [lean/STATEMENT.md](lean/STATEMENT.md) is written for that), and the numerical value, which is formalized only as far as -1/4 <= V <= -0.2376.
- Corrections are welcome: please open an issue.

## What is and is not claimed

Claimed: the limit rho exists, it equals exp(V) where V is the supremum of a concave functional over densities on the unit square (Theorem 1.1 of the paper), and V and rho lie in the intervals stated in Theorem 1.2.

Not claimed:

- Any formula of the form a(n) ~ c * n! * rho^n, any polynomial factor, or any bound for a particular n. The error terms in the proof are ineffective.
- The first disproof of the OEIS entry's conjecture n! ~ n^(1+o(1)) a(n). Exponential decay of a(n)/n! was shown earlier by others; see Section 1.4 of the paper for credit.
- A new method. The argument follows the scheme Simkin used for the n-queens problem, with Luria's entropy bound; it is simpler here because fewer than half of the score lines are occupied.

## Contents

| Path | What it is |
|---|---|
| `paper/A322859-growth-rate.md` | The paper (source text). |
| `paper/A322859-growth-rate.pdf`, `.tex` | The paper typeset with LaTeX, generated from the Markdown file by `paper/tools/md2tex.js`. |
| `paper/CHANGES.md` | Every edit made when the six original proof notes were consolidated into the paper. |
| `notes/` | The six original proof notes, unedited, as the referees read them. |
| `certificate/code/certify.py` | Exact rational-arithmetic verifier for the value of V (Python standard library only). |
| `certificate/code/spectral.py` | Floating-point solver that proposed the witness (uses NumPy). |
| `certificate/data/witness.json` | The rational witness the verifier checks. |
| `certificate/data/certify.txt` | Output recorded by the author of the certificate. |
| `certificate/data/rerun-output.txt` | Output of an independent re-run of the verifier. |
| `certificate/data/spectral.txt` | Output of the floating-point solver. |
| `reviews/` | The two AI referee reports. |
| `lean/` | The Lean 4 formalization of the main theorem and of the same theorem for p(i) - i (about 21,000 lines). Start with `lean/STATEMENT.md`. Build with `lake build` inside `lean/` (Lean 4.36.0, Mathlib v4.36.0). |
| `counts/recount.js` | An independently written program that recomputes a(0), ..., a(22) (Node.js). |
| `slopes/` | Extension to general scoring rules u p(i) - v i, including OEIS A099152: statement, proof notes, certificate and two AI referee reports. Only the case p(i) - i is machine-checked. Start with `slopes/README.md`. |
| `working-notes/` | Dated snapshot of raw, unverified AI output with further claims. See the last section below. |

## Checking the certificate yourself

With Python 3.9 or newer:

    python certificate/code/certify.py certificate/data/witness.json

It takes a few seconds and should print the same lines as `certificate/data/certify.txt`, ending with the enclosures of V and rho.

## Recomputing the counts

With Node.js:

    node counts/recount.js 16 11

recomputes a(0), ..., a(16) in under a second and compares them with a direct enumeration up to n = 11. Replacing 16 by 22 reproduces all values in Appendix B of the paper; that takes a few minutes on a many-core machine.

## Author

Jacob Oakwood. See "Acknowledgments and AI disclosure" in the paper.

## Notes on the referee material

The referee reports call the original notes `proof-snapshot/`; that folder is `notes/` here. The scripts the referees wrote for their own checks are in `reviews/review-fable-checks/` and `reviews/review-opus-scripts/`; a few of them expect to be run from a folder that also contains `counts/checks.js`.

## Unchecked working notes

The folder `working-notes/` is a dated snapshot of the raw, unverified output of the AI system that produced the original notes, including further claims (a unified growth-rate theorem for all scoring rules u p(i) - v i, a sharper asymptotic formula, and more exact values). It is published to record when those claims were made. Apart from the growth-rate theorem for general scoring rules, whose reviewed version is in `slopes/`, none of it should be treated as established; see `working-notes/README.md` for what has and has not been checked.
