# Unchecked working notes

**Nothing in this folder has been verified, except where stated below. Do not cite it as established.**

This folder is a snapshot of the raw output of an AI system (OpenAI ChatGPT) that was left running overnight on questions around OEIS A322859. It is published as it stands, to put a date on the claims. It is not a paper.

Three snapshots have been taken, all on 12 December 2026. The first, at about 08:27 EST, is the state archived in releases v1.0.0 and v1.1.0. The second, at about 09:27 EST, replaced it here with the system's complete files at that time (releases v1.2.0 and v1.3.0): five new notes, new programs and outputs, small changes to three earlier notes, and the system's own `job-README.md`, `COMMANDS.md` and `paper/` typesetting files, which the first snapshot left out. The third, at about 17:05 EST, was taken after the system finished its run at about 16:50 EST and is what this folder now holds (release v1.4.0): 132 notes, about 54 of them new since the second snapshot, with the programs and outputs that go with them.

## How to read it

- The words **PROVED**, **NUMERICAL**, **CITED** and **HEURISTIC** in the notes are labels the AI system attached to its own output. They are not an assessment by anyone else. A paragraph tagged PROVED may be wrong.
- The notes were still being written when the snapshot was taken, so they may be incomplete or inconsistent with one another.
- Local file paths in two log files were replaced by a placeholder. Nothing else was edited.

## What has been checked, and where

- An earlier version of notes `01` to `06` (the exponential growth rate for the scoring rule 2p(i) - i) was reviewed by two independent AI referees and formalized in Lean. The checked versions, the paper built from them, the referee reports and the Lean proof are in the top-level folders of this repository (`paper/`, `notes/`, `reviews/`, `lean/`). The copies of `01` to `06` in this folder are later revisions and have not been re-checked.
- Section 13.1 of `research/13-slopes.md` (the growth rate for general scoring rules u p(i) - v i, including the semi-queens case p(i) - i, OEIS A099152) was under independent review at the time of the snapshot. Update, later on 12 December 2026: two AI referees reported no mathematical error; the reviewed material and their reports are in the top-level folder `slopes/`. The case p(i) - i has since been formalized in Lean (`lean/`); the statement for general u, v is not machine-checked.
- Everything else is unreviewed.

## Main claims made in the notes (all unverified unless listed above)

- A single theorem giving the exponential growth rate for every scoring rule u p(i) - v i with coprime positive integers u, v, as the value of one variational problem, with numerical values for all pairs with coefficients up to 10 (`research/13-slopes.md`, `research/13c-rate-table.md`). For p(i) - i the claimed rate is 0.65545318586834740913...
- A sharper asymptotic formula for A322859, of the form a(n) = (C + o(1)) n! rho^n with C about 1.58227, and an expansion in powers of 1/n whose coefficients depend on n modulo small numbers (notes `07` to `12`, `14` to `36`).
- Exact values of a(n) for A322859 beyond n = 22 (tables in `data/`; the largest reaches n = 36). Only a(0) to a(22) have been independently recomputed.
- Statistics of permutations with a prescribed number of repeated scores, and an interpolation between the restricted and unrestricted counts (notes `37` to `41`).
- Added in the second snapshot: an exact counting algorithm that needs only polynomial working space (note `12c`), a faster count of the full distribution of repeated scores (note `39h`), and a comparison of the claimed leading constants across scoring rules u p(i) - v i (notes `42`, `42b`, `42c`).
- Added in the third snapshot: further notes on general scoring rules (`13d` to `13h`), on the periodic corrections (`35c` to `35g`), on the two parity classes and how many choices they leave (`37b` to `37k`, `38e` to `38g`), on building valid permutations by insertion and deletion (`43` to `43h`), on prescribed local patterns (`44` to `44k`), and on the rate at which a parity class is left with no legal choice (`45` to `45f`). The system's own summary of all of this is `job-README.md`. None of it has been reviewed.

## Contents

- `research/`: the notes.
- `code/`: the programs the system wrote (Python, C, CUDA).
- `data/`: outputs of those programs, including rational certificates.
- `job-README.md`, `COMMANDS.md`: the system's own overview and reproduction guide. They describe PDF and single-file versions under `output/`, which did not exist yet when the snapshot was taken, and they repeat the system's own PROVED labels.
- `paper/`: the system's reading guide and typesetting files.
