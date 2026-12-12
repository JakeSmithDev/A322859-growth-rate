# CHANGES: from the six proof notes to `A322859-growth-rate.md`

This file lists every difference between the paper `paper/A322859-growth-rate.md` and the six notes `proof-snapshot/01-audit.md` to `06-value.md`. No mathematical argument was changed, no step inside a proof was reordered, and no symbol was renamed.

## 0. Summary

| Kind of change | Count |
|---|---:|
| REMOVED BLOCK | 3 |
| ADDED BLOCK | 21 |
| RELABELLED (status tag removed) | 39 |
| ADDED SENTENCE | 7 |
| HEADING RENUMBERED | 19 |
| PROOF MARKER ADDED | 7 |
| END-OF-PROOF MARK ADDED | 5 |
| CROSS-REFERENCE RENUMBERED | 5 |
| SENTENCE DELETED | 1 |
| PARAGRAPH MOVED | 7 |
| LABEL ADDED | 1 |
| Total numbered changes | 115 |

In addition there are four global conventions, G1 to G4 (Section 2). They are applied uniformly and are not repeated in the numbered list:

- G1: sections renumbered (old 2 to 6 become 3 to 7; old 1 is divided between Section 2 and Appendix A). Equation numbers (1) to (21) are unchanged.
- G2: all 40 status tags (PROVED, NUMERICAL, HEURISTIC, CITED) removed and replaced by theorem / lemma / proof / remark / computation / check labels.
- G3: each of the 54 displayed formulas is set off by blank lines.
- G4: 69 LaTeX tokens in 41 formulas are respelt so that GitHub's Markdown layer cannot alter them (for example `\{` becomes `\lbrace`). The rendered formulas are the same. Section 6 lists every instance.

Of the 80 blank-line-separated blocks of the notes, 15 are copied with no numbered change at all, and 3 are removed (the old title, the paragraph that explains the status tags, and the old Section 1 heading). Apart from those three blocks, the only sentence of the notes that is removed is the unsourced remark deleted in C86 (referee Opus, finding F6).

## 1. How the paper was assembled, and how to audit it

The paper was assembled by a script. Every paragraph and every formula of the notes was copied by the script from the snapshot files; nothing was retyped. Copied text is altered only by the numbered changes of Section 5, each of which is an exact replacement ("Old" becomes "New") or an insertion at the start or end of a block, and by the conventions G1 to G4.

After assembly the following checks were run on the finished file. All passed.

1. Coverage. Each of the 80 blocks of the notes is used exactly once or is listed as removed. One block (01#5) is used as two complementary halves. The table in Section 3 shows where each block went.
2. Formulas. The notes contain 689 formulas (54 displayed, 635 inline). After undoing the respellings of G4 and ignoring spaces outside `\text{...}`, every one of them occurs in the paper token for token, with one exception: the number in the sentence deleted in C86.
3. Sentences. Every sentence of the notes occurs word for word in the paper, except the sentences touched by a numbered change.
4. Equation numbers. The tags (1) to (21) occur once each, in the original order, on the same formulas.
5. Tags. No PROVED, NUMERICAL, HEURISTIC or CITED tag remains.

Two limits of these checks should be stated. They compare text, so they say nothing about whether the mathematics is right. And the paper has not been viewed on GitHub: this job did not use the network, so G4 is a precaution based on how GitHub is known to treat backslashes, asterisks, underscores and brackets inside `$...$`, not the result of a rendering test.

The scripts used for assembly and checking are not part of the deliverable.

To audit by hand: read Section 3 to see where a paragraph of the notes went, then read the numbered changes listed against it. A block marked "none (copied)" differs from the notes only by G3 and G4.

## 2. Global conventions

### G1. Section numbers and titles

| In the notes | In the paper |
|---|---|
| Title "A variational formula for A322859" | Title "The exponential growth rate of OEIS A322859", author line, date |
| (none) | Abstract; 1. Introduction (1.1 to 1.5) |
| Main theorem and conventions (before old Section 1) | Theorem 1.1 in Section 1.2; the conventions paragraph is replaced |
| 1. Audit of the candidate | 2. Setup and elementary facts (what the proof uses) and Appendix A. Sanity checks (the rest) |
| 2. Upper bound by exposing vacant scores; 2.1, 2.2, 2.3 | 3. Upper bound; 3.1, 3.2, 3.3 |
| 3. Approximating a target from the interior; 3.1 | 4. Approximating a target from the interior; 4.1 |
| 4. A weighted random greedy process; 4.1, 4.2, 4.3 | 5. The weighted random greedy process; 5.1, 5.2, 5.3 |
| 5. Completion and the number of paths; 5.1, 5.2, 5.3 | 6. Completion and counting; 6.1, 6.2, 6.3 |
| 6. Independent optimization and a rational certificate; 6.1 to 6.4 | 7. The numerical value; 7.1 to 7.4 |
| (none) | Appendix B. Exact values; Acknowledgments and AI disclosure; References |

Subsection titles are unchanged. The four section titles that differ from the notes (3, 5, 6, 7) are the titles given in the brief. The notes contain five references to section numbers, in three places; each is updated and listed as "CROSS-REFERENCE RENUMBERED" in Section 5. References to equations by number needed no change.

### G2. Status tags and the labels that replace them

The notes tag 40 blocks. Each tag is removed. The table says how each tagged block is labelled in the paper. An untitled tag at the start of a subsection that merely continues a proof is deleted without a replacement, because the subsection heading already introduces the block.

| Note block | Tag in the notes | Label in the paper | Change |
|---|---|---|---|
| 01#1 | PROVED · Main theorem. | Theorem 1.1 (main theorem). | C5 |
| 01#2 | PROVED · Conventions. | (paragraph removed) | C8 |
| 01#4 | PROVED · Geometry. | Lemma 2.1 (geometry and strict concavity). | C15 |
| 01#5 | PROVED · Elementary estimates used below. | Lemma 2.2 (factorial estimate). | C17 |
| 01#7 | PROVED · Uniform test. | Lemma 2.3 (uniform density). | C19 |
| 02#1 | PROVED · Proposition. | Proposition 3.1 (upper bound). | C23 |
| 02#5 | PROVED. | Lemma 3.2 (weighted exposure inequality). | C26 |
| 02#8 | PROVED. | (no label: the block continues a proof under its subsection heading) | C30 |
| 02#12 | PROVED. | (no label: the block continues a proof under its subsection heading) | C33 |
| 02#13 | PROVED · Stress test. | Remark 3.3 (stress test). | C35 |
| 03#1 | PROVED · Lemma. | Lemma 4.1 (approximation from the interior). | C37 |
| 03#3 | PROVED · Truncation with exactly uniform marginals. | Truncation with exactly uniform marginals. | C39 |
| 03#4 | PROVED · Smoothing at the boundary. | Smoothing at the boundary. | C41 |
| 03#7 | PROVED. | Lemma 4.2 (fractional weights on the finite board). | C44 |
| 04#1 | PROVED · Counting lemma. | Lemma 5.1 (counting lemma). | C46 |
| 04#3 | PROVED. | Proof of Lemma 5.1. | C51 |
| 04#6 | PROVED. | (no label: the block continues a proof under its subsection heading) | C53 |
| 04#10 | PROVED · Tail inequality. | Lemma 5.3 (tail inequality). | C55 |
| 04#11 | PROVED · Application. | Application (proof of Lemma 5.1, continued). | C58 |
| 05#2 | PROVED. | Proof of Lemma 5.1, continued. | C61 |
| 05#6 | PROVED · Switch and inverse. | Switch and inverse. | C63 |
| 05#8 | PROVED. | (no label: the block continues a proof under its subsection heading) | C66 |
| 05#10 | PROVED · From paths to permutations. | From paths to permutations. | C67 |
| 05#12 | PROVED. | Proof of Theorem 1.1. | C70 |
| 05#13 | PROVED · Stress test. | Remark 6.1 (stress test). | C75 |
| 06#2 | PROVED. | Lemma 7.1 (primal and dual pair). | C79 |
| 06#5 | PROVED · Discretization. | Computation 7.2 (Galerkin solve of the reduced dual; computer-assisted). Discretization (description of the program). | C83 |
| 06#7 | NUMERICAL · Selected rows of the raw output. | Selected rows of the raw output. | C84 |
| 06#9 | NUMERICAL. | Sampled values. | C85 |
| 06#11 | PROVED. | Lemma 7.3 (from small residuals to an error bound). | C88 |
| 06#13 | PROVED · Polynomial identities. | Lemma 7.4 (polynomial identities). | C90 |
| 06#14 | PROVED · Range and series bounds. | Lemma 7.5 (range and series bounds). | C91 |
| 06#16 | NUMERICAL · Exact-arithmetic output. | Computation 7.7 (exact-arithmetic output; computer-assisted). | C93 |
| 06#17 | PROVED · Stress test. | Remark 7.8 (stress test). | C94 |
| 01#5 (second half) | (covered by the tag of the first half: PROVED · Elementary estimates used below.) | Check A.1 (heuristic derivation; not used in the proof). An exact count for box densities. | C97 |
| 01#6 | HEURISTIC · Where the score term comes from. | Where the score term comes from (heuristic). | C99 |
| 01#8 | PROVED · Toroidal test. | Check A.2 (toroidal test; not used in the proof). | C103 |
| 01#9 | CITED · Odd sizes. | Cited result (odd sizes). | C105 |
| 01#10 | PROVED · Normalization. | Normalization. | C107 |
| 01#11 | CITED · Two diagonal families. | Check A.3 (queens test; not used in the proof). Cited result (two diagonal families). | C110 |
| 01#12 | PROVED · Queens test. | The test. | C112 |

Environments are numbered within sections: Theorem 1.1, 1.2; Lemma 2.1, 2.2, 2.3; Proposition 3.1, Lemma 3.2, Remark 3.3; Lemma 4.1, 4.2; Lemma 5.1, Remark 5.2, Lemma 5.3; Remark 6.1; Lemma 7.1, Computation 7.2, Lemma 7.3, 7.4, 7.5, Remark 7.6, Computation 7.7, Remark 7.8; Check A.1, A.2, A.3. Theorem 1.2, Remark 5.2 and Remark 7.6 are new text.

Several blocks of the notes interleave a claim with its justification (now Lemmas 2.1, 2.2, 2.3, 4.2, 7.3, 7.4, 7.5). They are labelled as lemmas but are not split into a statement and a proof, because that would mean reordering sentences. The new "Conventions" paragraph in Section 1.2 tells the reader this. Where the notes already pass cleanly from a statement to its proof (Lemmas 3.2, 5.3, 7.1), a "Proof." marker is inserted at that point; these insertions are listed as "PROOF MARKER ADDED". End-of-proof marks are listed as "END-OF-PROOF MARK ADDED".

### G3. Displayed formulas set off by blank lines

In the notes a displayed formula follows its lead-in text on the next line, and the text continues on the line after it. In the paper every `$$ ... $$` block has a blank line before and after it. This applies to all 54 displayed formulas of the notes. The lines between the `$$` markers are copied unchanged apart from G4. Trailing spaces at line ends are removed.

### G4. LaTeX respellings for GitHub

GitHub can run its Markdown processing over the text inside `$...$` before the formula reaches MathJax. In that case a backslash followed by punctuation loses the backslash (`\{` becomes `{`, `\,` becomes a comma, `\\` becomes `\`), a pair of asterisks or of certain underscores turns into italics, and `[a](b)` turns into a link. To make the paper safe whichever way GitHub handles a formula, the constructs below are written in an equivalent spelling that contains none of these character sequences. Each replacement is standard LaTeX, is accepted by MathJax and KaTeX, and prints the same symbol or the same space. The two last rows only insert spaces, which TeX ignores in math mode.

| Respelling | 01 | 02 | 03 | 04 | 05 | 06 | Total |
|---|---:|---:|---:|---:|---:|---:|---:|
| `\{` → `\lbrace` | 2 | 1 | 2 | 1 | 0 | 0 | 6 |
| `\}` → `\rbrace` | 2 | 1 | 2 | 1 | 0 | 0 | 6 |
| `\|` → `\Vert` | 8 | 0 | 2 | 0 | 0 | 2 | 12 |
| `\,` → `\thinspace` | 7 | 4 | 0 | 0 | 2 | 4 | 17 |
| `\!` → `\negthinspace` | 0 | 0 | 0 | 0 | 0 | 2 | 2 |
| `\\` (row break) → `\cr` | 0 | 1 | 0 | 0 | 1 | 4 | 6 |
| `*` → `\ast` | 0 | 0 | 0 | 2 | 0 | 11 | 13 |
| `](` → `] (` (a space) | 0 | 0 | 0 | 0 | 0 | 5 | 5 |
| `_` after `)` or `}` → ` _ ` (spaces) | 0 | 1 | 0 | 0 | 1 | 0 | 2 |
| All | 19 | 8 | 6 | 4 | 4 | 28 | 69 |

The same spellings are used in new text. Section 6 lists every formula of the notes whose spelling differs in the paper, with both spellings.

## 3. Where each block of the notes went

Blocks are the blank-line-separated pieces of each note, numbered from 0. "01#4" is block 4 of `01-audit.md`.

| Note block | Begins | Location in the paper | Changes |
|---|---|---|---|
| 01#0 | `` # A variational formula for A322859 `` … | — (removed) | C1 |
| 01#1 | `` **PROVED · Main theorem.** Let $a(n)$ count `` … | §1.2 (Theorem 1.1) | C5, C6 |
| 01#2 | `` **PROVED · Conventions.** A tag at the start `` … | — (removed) | C8 |
| 01#3 | `` ## 1. Audit of the candidate `` … | — (removed) | C13 |
| 01#4 | `` **PROVED · Geometry.** For a bounded test fu `` … | §2.1 (Lemma 2.1) | C15 |
| 01#5 | `` **PROVED · Elementary estimates used below.* `` … | §2.2 (Lemma 2.2) [first half of the block]; Appendix A.1 (Check A.1) [second half of the block, moved] | C17, C96, C97 |
| 01#6 | `` **HEURISTIC · Where the score term comes fro `` … | Appendix A.1 (Check A.1, continued) | C98, C99, C100 |
| 01#7 | `` **PROVED · Uniform test.** For $g=1$, the de `` … | §2.3 (Lemma 2.3) | C19, C20 |
| 01#8 | `` **PROVED · Toroidal test.** For toroidal sem `` … | Appendix A.2 (Check A.2) | C102, C103 |
| 01#9 | `` **CITED · Odd sizes.** [Eberhard, Manners an `` … | Appendix A.2 (Check A.2, continued) | C104, C105 |
| 01#10 | `` **PROVED · Normalization.** Reindex any firs `` … | Appendix A.2 (Check A.2, continued) | C106, C107 |
| 01#11 | `` **CITED · Two diagonal families.** In [Simki `` … | Appendix A.3 (Check A.3) | C109, C110 |
| 01#12 | `` **PROVED · Queens test.** Each vacancy densi `` … | Appendix A.3 (Check A.3, continued) | C111, C112 |
| 02#0 | `` ## 2. Upper bound by exposing vacant scores `` … | §3 heading | C22 |
| 02#1 | `` **PROVED · Proposition.** $\limsup n^{-1}\lo `` … | §3 (Proposition 3.1) | C23 |
| 02#2 | `` Fix $n\ge2$. Take a uniform valid permutatio `` … | §3 (start of the proof of Proposition 3.1) | C24 |
| 02#3 | `` Let $p_{ij}=\Pr(p(i)=j)$, $\sigma(i,j)=2j-i$ `` … | §3 | none (copied) |
| 02#4 | `` ### 2.1. A weighted exposure inequality `` … | §3.1 heading | C25 |
| 02#5 | `` **PROVED.** For a discrete law $q$, put $H(q `` … | §3.1 (Lemma 3.2 and its proof; then the proof of Proposition 3.1 continues) | C26, C27, C28 |
| 02#6 | `` Apply the last observation first to the real `` … | §3.1 | none (copied) |
| 02#7 | `` ### 2.2. Independent clocks, including the a `` … | §3.2 heading | C29 |
| 02#8 | `` **PROVED.** Assign independent uniform times `` … | §3.2 | C30 |
| 02#9 | `` To bound the first term, fix the entire comp `` … | §3.2 | none (copied) |
| 02#10 | `` This integral is at most $-d+(3+\log 2)\sqrt `` … | §3.2 | C31 |
| 02#11 | `` ### 2.3. An exact comparison with the contin `` … | §3.3 heading | C32 |
| 02#12 | `` **PROVED.** Give the cell $[i/n,(i+1)/n)\tim `` … | §3.3 (end of the proof of Proposition 3.1) | C33, C34 |
| 02#13 | `` **PROVED · Stress test.** The probability $( `` … | §3.3 (Remark 3.3) | C35 |
| 03#0 | `` ## 3. Approximating a target from the interi `` … | §4 heading | C36 |
| 03#1 | `` **PROVED · Lemma.** In (1) the same supremum `` … | §4 (Lemma 4.1) | C37 |
| 03#2 | `` Take a feasible density of finite entropy. F `` … | §4 (start of the proof of Lemma 4.1) | C38 |
| 03#3 | `` **PROVED · Truncation with exactly uniform m `` … | §4 (proof of Lemma 4.1, truncation step) | C39, C40 |
| 03#4 | `` **PROVED · Smoothing at the boundary.** Fix `` … | §4 (proof of Lemma 4.1, smoothing step) | C41 |
| 03#5 | `` Use zero extensions to the plane to compare `` … | §4 (end of the proof of Lemma 4.1) | C42 |
| 03#6 | `` ### 3.1. Fractional weights on the finite bo `` … | §4.1 heading | C43 |
| 03#7 | `` **PROVED.** Fix $g$ satisfying (5). For each `` … | §4.1 (Lemma 4.2) | C44 |
| 04#0 | `` ## 4. A weighted random greedy process `` … | §5 heading | C45 |
| 04#1 | `` **PROVED · Counting lemma.** Consider an $n$ `` … | §5 (Lemma 5.1) | C46, C47, C48 |
| 04#2 | `` ### 4.1. Variables and stopping `` … | §5.1 heading | C50 |
| 04#3 | `` **PROVED.** Regard a cell $e$ as a triple of `` … | §5.1 (start of the proof of Lemma 5.1) | C51 |
| 04#4 | `` Let $E_k=\max_v\|D_v(k)-\lambda_v\|$ and stop `` … | §5.1 | none (copied) |
| 04#5 | `` ### 4.2. Conditional changes `` … | §5.2 heading | C52 |
| 04#6 | `` **PROVED.** Let $\mathcal F_k$ be the histor `` … | §5.2 | C53 |
| 04#7 | `` For $\|U\|\le3$ we now obtain $$  \left\|\mathb `` … | §5.2 | none (copied) |
| 04#8 | `` For later use let $(c_e)$ be any determinist `` … | §5.2 | none (copied) |
| 04#9 | `` ### 4.3. Simultaneous concentration `` … | §5.3 heading | C54 |
| 04#10 | `` **PROVED · Tail inequality.** If successive `` … | §5.3 (Lemma 5.3 and its proof) | C55, C56, C57 |
| 04#11 | `` **PROVED · Application.** Track all $D_v$ an `` … | §5.3 | C58 |
| 04#12 | `` On that event, for $k\le\tau$, (12) gives $$ `` … | §5.3 | none (copied) |
| 05#0 | `` ## 5. Completion and the number of paths `` … | §6 heading | C59 |
| 05#1 | `` ### 5.1. A replacement for every pair `` … | §6.1 heading | C60 |
| 05#2 | `` **PROVED.** Fix a row $i$ and column $j$, wh `` … | §6.1 | C61, C62 |
| 05#3 | `` Before stopping, any free label has conditio `` … | §6.1 | none (copied) |
| 05#4 | `` There is a positive lower bound on the chanc `` … | §6.1 | none (copied) |
| 05#5 | `` Set $C_1=6/\gamma$ and $N=N_{ij}$. We have p `` … | §6.1 | none (copied) |
| 05#6 | `` **PROVED · Switch and inverse.** For a free `` … | §6.1 | C63, C64 |
| 05#7 | `` ### 5.2. Probability of a typical ordered pa `` … | §6.2 heading | C65 |
| 05#8 | `` **PROVED.** For each $0\le k<m$ define a det `` … | §6.2 | C66 |
| 05#9 | `` The probability $\pi$ of any specific ordere `` … | §6.2 | none (copied) |
| 05#10 | `` **PROVED · From paths to permutations.** The `` … | §6.2 (end of the proof of Lemma 5.1) | C67, C68 |
| 05#11 | `` ### 5.3. Conclusion and checks on the proof `` … | §6.3 heading | C69 |
| 05#12 | `` **PROVED.** The A322859 labels have the requ `` … | §6.3 (proof of Theorem 1.1) | C70, C71, C72, C73, C74 |
| 05#13 | `` **PROVED · Stress test.** The weakest part o `` … | §6.3 (Remark 6.1) | C75 |
| 06#0 | `` ## 6. Independent optimization and a rationa `` … | §7 heading | C76 |
| 06#1 | `` ### 6.1. A primal and dual pair `` … | §7.1 heading | C78 |
| 06#2 | `` **PROVED.** Let $A(x),B(y),H(s)$ be positive `` … | §7.1 (Lemma 7.1 and its proof) | C79, C80, C81 |
| 06#3 | `` For fixed $A,B$, write $c=T(AB)$. The part o `` … | §7.1 | none (copied) |
| 06#4 | `` ### 6.2. Galerkin calculation `` … | §7.2 heading | C82 |
| 06#5 | `` **PROVED · Discretization.** Fix the gauge $ `` … | §7.2 (Computation 7.2) | C83 |
| 06#6 | `` Split the score into three unit intervals. A `` … | §7.2 | none (copied) |
| 06#7 | `` **NUMERICAL · Selected rows of the raw outpu `` … | §7.2 | C84 |
| 06#8 | `` \| Degree $d$ \| Nodes $q$ \| Dual value \| Expo `` … | §7.2 (table) | none (copied) |
| 06#9 | `` **NUMERICAL.** The reported $-0.24246647$ ag `` … | §7.2 | C85, C86 |
| 06#10 | `` ### 6.3. Turning small residuals into a rigo `` … | §7.3 heading | C87 |
| 06#11 | `` **PROVED.** Suppose row and column integrals `` … | §7.3 (Lemma 7.3) | C88 |
| 06#12 | `` ### 6.4. Reproducing the certificate using i `` … | §7.4 heading | C89 |
| 06#13 | `` **PROVED · Polynomial identities.** In this `` … | §7.4 (Lemma 7.4) | C90 |
| 06#14 | `` **PROVED · Range and series bounds.** The fi `` … | §7.4 (Lemma 7.5) | C91 |
| 06#15 | `` For a positive rational center $b$, put $q=( `` … | §7.4 (Lemma 7.5, second paragraph) | none (copied) |
| 06#16 | `` **NUMERICAL · Exact-arithmetic output.** The `` … | §7.4 (Computation 7.7) | C93 |
| 06#17 | `` **PROVED · Stress test.** A small gradient i `` … | §7.4 (Remark 7.8) | C94 |

## 4. Moved paragraphs

All blocks keep their original relative order, with these exceptions.

- 01#1 (main theorem) now stands in Section 1.2, after the new Section 1.1 and before the rest of the new introduction. It was already the first paragraph of the notes.
- 01#5, second half (the count of permutations in a rectangular partition): moved from old Section 1 to Appendix A.1.
- 01#6 (heuristic for the score term): moved from old Section 1 to Appendix A.1.
- 01#8, 01#9, 01#10 (toroidal test, cited result for odd sizes, normalization): moved from old Section 1 to Appendix A.2.
- 01#11, 01#12 (cited result on two diagonal families, queens test): moved from old Section 1 to Appendix A.3.

Within Appendix A the moved paragraphs are in their original order. As a result 01#7 (the uniform density, now Lemma 2.3) follows 01#5 (first half) directly in Section 2. No paragraph of notes 02 to 06 is moved, and no sentence is moved inside any paragraph.

## 5. Numbered changes, in the order of the paper

In the "Old" and "New" boxes the LaTeX is shown as it is spelt in the notes, before G4.

### C1. REMOVED BLOCK — note block 01#0

Title of the notes ("# A variational formula for A322859") replaced by the title block of the paper.

Removed text:

```text
# A variational formula for A322859
```

### C2. ADDED BLOCK — front matter

Title, author line and date, as specified in the brief. New text, 12 words; no counterpart in the notes. Requested by: brief.

### C3. ADDED BLOCK — Abstract

Abstract (new text; states the result, the computer-assisted enclosure, the scope, that exponential decay was known, and the AI disclosure). New text, 128 words; no counterpart in the notes. Requested by: Fable 2; Fable 4; Opus F3; brief.

### C4. ADDED BLOCK — §1.1

Section heading and "The problem" (new text: definition of a(n), the two conjectures of the OEIS entry). New text, 135 words; no counterpart in the notes. Requested by: brief.

### C5. RELABELLED (status tag removed) — §1.2 (Theorem 1.1)

Note block 01#1 (begins `` **PROVED · Main theorem.** Let $a(n)$ count perm `` …). Tag "PROVED · Main theorem" replaced by the label "Theorem 1.1 (main theorem)".

Old:

```text
**PROVED · Main theorem.**
```

New:

```text
**Theorem 1.1 (main theorem).**
```

### C6. ADDED SENTENCE — §1.2 (Theorem 1.1)

Note block 01#1 (begins `` **PROVED · Main theorem.** Let $a(n)$ count perm `` …). Added sentence defining rho explicitly as lim (a(n)/n!)^(1/n) = e^V (the notes first use rho, undefined, at the end of old §5.3). Requested by: Fable 2; Opus F3; brief.

Inserted at the end of the block:

```text
(paragraph break)
In terms of $a(n)$ itself: the limit
$$
\rho:=\lim_{n\to\infty}\left(\frac{a(n)}{n!}\right)^{1/n}
$$
exists, and $\rho=e^V$.
```

### C7. ADDED BLOCK — §1.2

Theorem 1.2 (new statement block): the enclosure of V and rho, copied from the display of old §6.4 "Exact-arithmetic output", labelled computer-assisted, with a pointer to Section 7. New text, 76 words; no counterpart in the notes. Requested by: brief.

### C8. REMOVED BLOCK — note block 01#2

"PROVED · Conventions" paragraph removed: it explains the PROVED / CITED / NUMERICAL / HEURISTIC tags, which the brief says to remove from the body. Replaced by the new "Conventions" paragraph below.

Removed text:

```text
**PROVED · Conventions.** A tag at the start of an argument covers the argument until the next tag. *PROVED* is a mathematical deduction. *CITED* identifies a result checked in the source. *NUMERICAL* records a computation, including computations with exact integers. *HEURISTIC* is motivation or extrapolation only. The numerical appendix includes a rational certificate and the separate proof of what it certifies.
```

### C9. ADDED BLOCK — §1.2

"Conventions" paragraph (new text) explaining the theorem / lemma / proof / remark / computation / check labels that replace the tags. New text, 97 words; no counterpart in the notes. Requested by: brief.

### C10. ADDED BLOCK — §1.3

"Scope" paragraph (new text): only the limit is proved; every o(n) is ineffective; no finite-n bound; no formula a(n) ~ c n! rho^n; parity oscillation in the data; no closed form. New text, 121 words; no counterpart in the notes. Requested by: Fable 2; Fable 4; Opus F3; brief.

### C11. ADDED BLOCK — §1.4

"Prior work and credit" (new text, following the credit list in the brief and in oeis-theorem-edit-STAGED.md; two items carry the marker "[reference to be confirmed]"). New text, 255 words; no counterpart in the notes. Requested by: brief.

### C12. ADDED BLOCK — §1.5

"Outline" (new text). New text, 164 words; no counterpart in the notes. Requested by: brief.

### C13. REMOVED BLOCK — note block 01#3

Heading "## 1. Audit of the candidate" removed: its content is divided between Section 2 (what the proof uses) and Appendix A (sanity checks).

Removed text:

```text
## 1. Audit of the candidate
```

### C14. ADDED BLOCK — §2

Section heading and one lead-in sentence (new text) fixing the word "feasible". New text, 54 words; no counterpart in the notes. Requested by: brief.

### C15. RELABELLED (status tag removed) — §2.1 (Lemma 2.1)

Note block 01#4 (begins `` **PROVED · Geometry.** For a bounded test functi `` …). Tag "PROVED · Geometry" replaced by the label "Lemma 2.1 (geometry and strict concavity)".

Old:

```text
**PROVED · Geometry.**
```

New:

```text
**Lemma 2.1 (geometry and strict concavity).**
```

### C16. ADDED BLOCK — §2.2

Subsection heading (new). New text, 5 words; no counterpart in the notes. Requested by: brief.

### C17. RELABELLED (status tag removed) — §2.2 (Lemma 2.2)

Note block 01#5 (begins `` **PROVED · Elementary estimates used below.** Fo `` …). Tag "PROVED · Elementary estimates used below" replaced by the label "Lemma 2.2 (factorial estimate)". Only the factorial estimate is kept here; the second half of this paragraph (the rectangular-partition count, which the proof never uses) is moved to Appendix A.1. Requested by: Fable 5; Opus F7; brief ("keep only what the proof uses here").

Old:

```text
**PROVED · Elementary estimates used below.**
```

New:

```text
**Lemma 2.2 (factorial estimate).**
```

### C18. ADDED BLOCK — §2.3

Subsection heading (new). New text, 5 words; no counterpart in the notes. Requested by: brief.

### C19. RELABELLED (status tag removed) — §2.3 (Lemma 2.3)

Note block 01#7 (begins `` **PROVED · Uniform test.** For $g=1$, the densit `` …). Tag "PROVED · Uniform test" replaced by the label "Lemma 2.3 (uniform density)". The paragraph stays in Section 2 because the proof uses Phi(1) = -1/4. Requested by: Opus F7; brief.

Old:

```text
**PROVED · Uniform test.**
```

New:

```text
**Lemma 2.3 (uniform density).**
```

### C20. ADDED SENTENCE — §2.3 (Lemma 2.3)

Note block 01#7 (begins `` **PROVED · Uniform test.** For $g=1$, the densit `` …). Added sentence saying where Lemma 2.3 is used (V >= -1/4 in Section 3.1; the function K again in Section 3.3). Requested by: Opus F7.

Inserted at the end of the block:

```text
 Since the uniform density is feasible, this gives $V\ge-1/4$, which is used in Section 3.1; the function $K$ is used again in Section 3.3.
```

### C21. ADDED BLOCK — §2.4

"Notation by section" (new text): lists the reused letters flagged in Fable finding 6, with the new section numbers; no symbol is renamed anywhere. New text, 344 words; no counterpart in the notes. Requested by: Fable 6; brief.

### C22. HEADING RENUMBERED — §3 heading

Note block 02#0 (begins `` ## 2. Upper bound by exposing vacant scores `` …). Section renumbered 2 → 3 and retitled as in the brief (old title: "Upper bound by exposing vacant scores").

Old:

```text
## 2. Upper bound by exposing vacant scores
```

New:

```text
## 3. Upper bound
```

### C23. RELABELLED (status tag removed) — §3 (Proposition 3.1)

Note block 02#1 (begins `` **PROVED · Proposition.** $\limsup n^{-1}\log P_ `` …). Tag "PROVED · Proposition" replaced by the label "Proposition 3.1 (upper bound)".

Old:

```text
**PROVED · Proposition.**
```

New:

```text
**Proposition 3.1 (upper bound).**
```

### C24. PROOF MARKER ADDED — §3 (start of the proof of Proposition 3.1)

Note block 02#2 (begins `` Fix $n\ge2$. Take a uniform valid permutation. T `` …). Proof marker and one signpost sentence added at the start of the proof of Proposition 3.1.

Inserted at the start of the block:

```text
*Proof.* The argument runs to the end of Section 3.3.
```

### C25. HEADING RENUMBERED — §3.1 heading

Note block 02#4 (begins `` ### 2.1. A weighted exposure inequality `` …). Subsection renumbered 2.1 → 3.1.

Old:

```text
### 2.1. A weighted exposure inequality
```

New:

```text
### 3.1. A weighted exposure inequality
```

### C26. RELABELLED (status tag removed) — §3.1 (Lemma 3.2 and its proof; then the proof of Proposition 3.1 continues)

Note block 02#5 (begins `` **PROVED.** For a discrete law $q$, put $H(q)=-\ `` …). Untitled tag "PROVED" replaced by the label "Lemma 3.2 (weighted exposure inequality)" for the statement of (2).

Old:

```text
**PROVED.** For a discrete law
```

New:

```text
**Lemma 3.2 (weighted exposure inequality).** For a discrete law
```

### C27. PROOF MARKER ADDED — §3.1 (Lemma 3.2 and its proof; then the proof of Proposition 3.1 continues)

Note block 02#5 (begins `` **PROVED.** For a discrete law $q$, put $H(q)=-\ `` …). Proof marker inserted where the notes pass from the statement (2) to its justification.

Old:

```text
Indeed, apply concavity
```

New:

```text
*Proof.* Indeed, apply concavity
```

### C28. PROOF MARKER ADDED — §3.1 (Lemma 3.2 and its proof; then the proof of Proposition 3.1 continues)

Note block 02#5 (begins `` **PROVED.** For a discrete law $q$, put $H(q)=-\ `` …). End-of-proof mark for Lemma 3.2 and a paragraph break inserted; the following sentences continue the proof of Proposition 3.1 (no words changed, order unchanged).

Old:

```text
Zero-probability terms are omitted throughout. For any fixed row order
```

New:

```text
Zero-probability terms are omitted throughout. $\square$
(paragraph break)
For any fixed row order
```

### C29. HEADING RENUMBERED — §3.2 heading

Note block 02#7 (begins `` ### 2.2. Independent clocks, including the auxil `` …). Subsection renumbered 2.2 → 3.2.

Old:

```text
### 2.2. Independent clocks, including the auxiliary rows
```

New:

```text
### 3.2. Independent clocks, including the auxiliary rows
```

### C30. RELABELLED (status tag removed) — §3.2

Note block 02#8 (begins `` **PROVED.** Assign independent uniform times in `` …). Untitled tag "PROVED" deleted; the block continues the proof of Proposition 3.1 under the subsection heading.

Old:

```text
**PROVED.** Assign independent
```

New:

```text
Assign independent
```

### C31. ADDED SENTENCE — §3.2

Note block 02#10 (begins `` This integral is at most $-d+(3+\log 2)\sqrt m$. `` …). Added sentence for the case d = 1 (auxiliary rows): log(1+m/u) <= log(1+m/u^2) on (0,1], and the estimate uses m <= 1. Requested by: Fable 3; Opus F4; brief.

Old:

```text
bound the difference by $\int_0^1\log(1+m/u^2)\,du$. On $[0,\sqrt m]$
```

New:

```text
bound the difference by $\int_0^1\log(1+m/u^2)\,du$. For $d=1$ the difference is $\int_0^1\log(1+m/u)\,du$, which is at most the same integral because $\log(1+m/u)\le\log(1+m/u^2)$ on $(0,1]$; the estimate also uses $m\le1$. On $[0,\sqrt m]$
```

### C32. HEADING RENUMBERED — §3.3 heading

Note block 02#11 (begins `` ### 2.3. An exact comparison with the continuum `` …). Subsection renumbered 2.3 → 3.3.

Old:

```text
### 2.3. An exact comparison with the continuum
```

New:

```text
### 3.3. An exact comparison with the continuum
```

### C33. RELABELLED (status tag removed) — §3.3 (end of the proof of Proposition 3.1)

Note block 02#12 (begins `` **PROVED.** Give the cell $[i/n,(i+1)/n)\times[j `` …). Untitled tag "PROVED" deleted; the block concludes the proof of Proposition 3.1 under the subsection heading.

Old:

```text
**PROVED.** Give the cell
```

New:

```text
Give the cell
```

### C34. END-OF-PROOF MARK ADDED — §3.3 (end of the proof of Proposition 3.1)

Note block 02#12 (begins `` **PROVED.** Give the cell $[i/n,(i+1)/n)\times[j `` …). End-of-proof mark for Proposition 3.1.

Inserted at the end of the block:

```text
 $\square$
```

### C35. RELABELLED (status tag removed) — §3.3 (Remark 3.3)

Note block 02#13 (begins `` **PROVED · Stress test.** The probability $(1-t) `` …). Tag "PROVED · Stress test" replaced by the label "Remark 3.3 (stress test)"; the paragraph is commentary on the proof.

Old:

```text
**PROVED · Stress test.**
```

New:

```text
**Remark 3.3 (stress test).**
```

### C36. HEADING RENUMBERED — §4 heading

Note block 03#0 (begins `` ## 3. Approximating a target from the interior `` …). Section renumbered 3 → 4 (title unchanged).

Old:

```text
## 3. Approximating a target from the interior
```

New:

```text
## 4. Approximating a target from the interior
```

### C37. RELABELLED (status tag removed) — §4 (Lemma 4.1)

Note block 03#1 (begins `` **PROVED · Lemma.** In (1) the same supremum is `` …). Tag "PROVED · Lemma" replaced by the label "Lemma 4.1 (approximation from the interior)".

Old:

```text
**PROVED · Lemma.**
```

New:

```text
**Lemma 4.1 (approximation from the interior).**
```

### C38. PROOF MARKER ADDED — §4 (start of the proof of Lemma 4.1)

Note block 03#2 (begins `` Take a feasible density of finite entropy. First `` …). Proof marker added at the start of the proof of Lemma 4.1.

Inserted at the start of the block:

```text
*Proof.*
```

### C39. RELABELLED (status tag removed) — §4 (proof of Lemma 4.1, truncation step)

Note block 03#3 (begins `` **PROVED · Truncation with exactly uniform margi `` …). Tag "PROVED · Truncation with exactly uniform marginals" replaced by the italic step title "Truncation with exactly uniform marginals" inside the proof of Lemma 4.1.

Old:

```text
**PROVED · Truncation with exactly uniform marginals.**
```

New:

```text
*Truncation with exactly uniform marginals.*
```

### C40. ADDED SENTENCE — §4 (proof of Lemma 4.1, truncation step)

Note block 03#3 (begins `` **PROVED · Truncation with exactly uniform margi `` …). Added sentence stating the thresholds that "for large M" leaves implicit: d <= delta/2, d <= delta/6, M >= max(1, delta). Requested by: Fable 7; brief.

Old:

```text
Thus $Tu\le1-\delta/2+3d/2\le1-\delta/4$ for large $M$. Further,
```

New:

```text
Thus $Tu\le1-\delta/2+3d/2\le1-\delta/4$ for large $M$. Explicitly, the bounds $\delta/2\le u\le M+2$ hold once $d\le\delta/2$, and the bound on $Tu$ holds once $d\le\delta/6$ (with $M\ge\max(1,\delta)$ in both cases). Further,
```

### C41. RELABELLED (status tag removed) — §4 (proof of Lemma 4.1, smoothing step)

Note block 03#4 (begins `` **PROVED · Smoothing at the boundary.** Fix this `` …). Tag "PROVED · Smoothing at the boundary" replaced by the italic step title "Smoothing at the boundary" inside the proof of Lemma 4.1.

Old:

```text
**PROVED · Smoothing at the boundary.**
```

New:

```text
*Smoothing at the boundary.*
```

### C42. END-OF-PROOF MARK ADDED — §4 (end of the proof of Lemma 4.1)

Note block 03#5 (begins `` Use zero extensions to the plane to compare a wr `` …). End-of-proof mark for Lemma 4.1.

Inserted at the end of the block:

```text
 $\square$
```

### C43. HEADING RENUMBERED — §4.1 heading

Note block 03#6 (begins `` ### 3.1. Fractional weights on the finite board `` …). Subsection renumbered 3.1 → 4.1.

Old:

```text
### 3.1. Fractional weights on the finite board
```

New:

```text
### 4.1. Fractional weights on the finite board
```

### C44. RELABELLED (status tag removed) — §4.1 (Lemma 4.2)

Note block 03#7 (begins `` **PROVED.** Fix $g$ satisfying (5). For each cel `` …). Untitled tag "PROVED" replaced by the label "Lemma 4.2 (fractional weights on the finite board)".

Old:

```text
**PROVED.** Fix $g$ satisfying (5).
```

New:

```text
**Lemma 4.2 (fractional weights on the finite board).** Fix $g$ satisfying (5).
```

### C45. HEADING RENUMBERED — §5 heading

Note block 04#0 (begins `` ## 4. A weighted random greedy process `` …). Section renumbered 4 → 5 and retitled as in the brief (old title: "A weighted random greedy process").

Old:

```text
## 4. A weighted random greedy process
```

New:

```text
## 5. The weighted random greedy process
```

### C46. RELABELLED (status tag removed) — §5 (Lemma 5.1)

Note block 04#1 (begins `` **PROVED · Counting lemma.** Consider an $n$ by `` …). Tag "PROVED · Counting lemma" replaced by the label "Lemma 5.1 (counting lemma)".

Old:

```text
**PROVED · Counting lemma.**
```

New:

```text
**Lemma 5.1 (counting lemma).**
```

### C47. ADDED SENTENCE — §5 (Lemma 5.1)

Note block 04#1 (begins `` **PROVED · Counting lemma.** Consider an $n$ by `` …). Statement of the counting lemma now says "for all n >= n_0", with n_0 depending only on b, B, gamma and the label ratio. Requested by: Fable 8; brief.

Old:

```text
Let $A_n$ count permutations using distinct labels. Then
```

New:

```text
Let $A_n$ count permutations using distinct labels. Then there is $n_0$, depending only on $b$, $B$, $\gamma$ and the bound on the number of labels divided by $n$ (the label ratio), such that for all $n\ge n_0$
```

### C48. CROSS-REFERENCE RENUMBERED — §5 (Lemma 5.1)

Note block 04#1 (begins `` **PROVED · Counting lemma.** Consider an $n$ by `` …). Cross-reference renumbered: "Section 5" → "Section 6".

Old:

```text
finish the proof in Section 5.
```

New:

```text
finish the proof in Section 6.
```

### C49. ADDED BLOCK — §5 (Remark 5.2)

Remark 5.2 (new text): where "n large" in the form r >= 2 and the O(n) label hypothesis are used. New text, 127 words; no counterpart in the notes. Requested by: Fable 8; brief.

### C50. HEADING RENUMBERED — §5.1 heading

Note block 04#2 (begins `` ### 4.1. Variables and stopping `` …). Subsection renumbered 4.1 → 5.1.

Old:

```text
### 4.1. Variables and stopping
```

New:

```text
### 5.1. Variables and stopping
```

### C51. RELABELLED (status tag removed) — §5.1 (start of the proof of Lemma 5.1)

Note block 04#3 (begins `` **PROVED.** Regard a cell $e$ as a triple of ver `` …). Untitled tag "PROVED" replaced by the proof marker "Proof of Lemma 5.1"; the proof runs to the end of Section 6.2.

Old:

```text
**PROVED.** Regard a cell
```

New:

```text
*Proof of Lemma 5.1.* Regard a cell
```

### C52. HEADING RENUMBERED — §5.2 heading

Note block 04#5 (begins `` ### 4.2. Conditional changes `` …). Subsection renumbered 4.2 → 5.2.

Old:

```text
### 4.2. Conditional changes
```

New:

```text
### 5.2. Conditional changes
```

### C53. RELABELLED (status tag removed) — §5.2

Note block 04#6 (begins `` **PROVED.** Let $\mathcal F_k$ be the history th `` …). Untitled tag "PROVED" deleted; the block continues the proof of Lemma 5.1 under the subsection heading.

Old:

```text
**PROVED.** Let $\mathcal F_k$
```

New:

```text
Let $\mathcal F_k$
```

### C54. HEADING RENUMBERED — §5.3 heading

Note block 04#9 (begins `` ### 4.3. Simultaneous concentration `` …). Subsection renumbered 4.3 → 5.3.

Old:

```text
### 4.3. Simultaneous concentration
```

New:

```text
### 5.3. Simultaneous concentration
```

### C55. RELABELLED (status tag removed) — §5.3 (Lemma 5.3 and its proof)

Note block 04#10 (begins `` **PROVED · Tail inequality.** If successive rand `` …). Tag "PROVED · Tail inequality" replaced by the label "Lemma 5.3 (tail inequality)".

Old:

```text
**PROVED · Tail inequality.**
```

New:

```text
**Lemma 5.3 (tail inequality).**
```

### C56. PROOF MARKER ADDED — §5.3 (Lemma 5.3 and its proof)

Note block 04#10 (begins `` **PROVED · Tail inequality.** If successive rand `` …). Proof marker inserted where the notes pass from the statement (13) to its proof.

Old:

```text
If every $d_j$ vanishes the sum is zero.
```

New:

```text
*Proof.* If every $d_j$ vanishes the sum is zero.
```

### C57. END-OF-PROOF MARK ADDED — §5.3 (Lemma 5.3 and its proof)

Note block 04#10 (begins `` **PROVED · Tail inequality.** If successive rand `` …). End-of-proof mark for Lemma 5.3.

Inserted at the end of the block:

```text
 $\square$
```

### C58. RELABELLED (status tag removed) — §5.3

Note block 04#11 (begins `` **PROVED · Application.** Track all $D_v$ and an `` …). Tag "PROVED · Application" replaced by the italic step title "Application (proof of Lemma 5.1, continued)".

Old:

```text
**PROVED · Application.**
```

New:

```text
*Application (proof of Lemma 5.1, continued).*
```

### C59. HEADING RENUMBERED — §6 heading

Note block 05#0 (begins `` ## 5. Completion and the number of paths `` …). Section renumbered 5 → 6 and retitled as in the brief (old title: "Completion and the number of paths").

Old:

```text
## 5. Completion and the number of paths
```

New:

```text
## 6. Completion and counting
```

### C60. HEADING RENUMBERED — §6.1 heading

Note block 05#1 (begins `` ### 5.1. A replacement for every pair `` …). Subsection renumbered 5.1 → 6.1.

Old:

```text
### 5.1. A replacement for every pair
```

New:

```text
### 6.1. A replacement for every pair
```

### C61. RELABELLED (status tag removed) — §6.1

Note block 05#2 (begins `` **PROVED.** Fix a row $i$ and column $j$, whethe `` …). Untitled tag "PROVED" replaced by the proof marker "Proof of Lemma 5.1, continued".

Old:

```text
**PROVED.** Fix a row
```

New:

```text
*Proof of Lemma 5.1, continued.* Fix a row
```

### C62. ADDED SENTENCE — §6.1

Note block 05#2 (begins `` **PROVED.** Fix a row $i$ and column $j$, whethe `` …). Added sentence: in the switching phase the definition of a candidate (hence N_ij) is applied to the current matching and the current set of used labels. Requested by: Fable 9; brief.

Old:

```text
frozen from $\tau$ onward. For any fixed new label,
```

New:

```text
frozen from $\tau$ onward. In the switching phase at the end of this subsection, the same definition is applied to the current matching and the current set of used labels. For any fixed new label,
```

### C63. RELABELLED (status tag removed) — §6.1

Note block 05#6 (begins `` **PROVED · Switch and inverse.** For a free row `` …). Tag "PROVED · Switch and inverse" replaced by the italic step title "Switch and inverse" inside the proof of Lemma 5.1.

Old:

```text
**PROVED · Switch and inverse.**
```

New:

```text
*Switch and inverse.*
```

### C64. ADDED SENTENCE — §6.1

Note block 05#6 (begins `` **PROVED · Switch and inverse.** For a free row `` …). Added sentence: the completion map is fixed by the deterministic orders before the preimage count. The sentence "Resolve all choices by fixed orders." is not moved (the brief forbids reordering); the added sentence makes its role explicit. Requested by: Fable 9; brief.

Old:

```text
Resolve all choices by fixed orders. A full matching has
```

New:

```text
Resolve all choices by fixed orders. This fixes the completion as a deterministic map from partial matchings to full matchings before any preimages are counted, and the count that follows refers to this map. A full matching has
```

### C65. HEADING RENUMBERED — §6.2 heading

Note block 05#7 (begins `` ### 5.2. Probability of a typical ordered path `` …). Subsection renumbered 5.2 → 6.2.

Old:

```text
### 5.2. Probability of a typical ordered path
```

New:

```text
### 6.2. Probability of a typical ordered path
```

### C66. RELABELLED (status tag removed) — §6.2

Note block 05#8 (begins `` **PROVED.** For each $0\le k<m$ define a determi `` …). Untitled tag "PROVED" deleted; the block continues the proof of Lemma 5.1 under the subsection heading.

Old:

```text
**PROVED.** For each $0\le k<m$
```

New:

```text
For each $0\le k<m$
```

### C67. RELABELLED (status tag removed) — §6.2 (end of the proof of Lemma 5.1)

Note block 05#10 (begins `` **PROVED · From paths to permutations.** The eve `` …). Tag "PROVED · From paths to permutations" replaced by the italic step title "From paths to permutations" inside the proof of Lemma 5.1.

Old:

```text
**PROVED · From paths to permutations.**
```

New:

```text
*From paths to permutations.*
```

### C68. END-OF-PROOF MARK ADDED — §6.2 (end of the proof of Lemma 5.1)

Note block 05#10 (begins `` **PROVED · From paths to permutations.** The eve `` …). End-of-proof mark for Lemma 5.1.

Inserted at the end of the block:

```text
 $\square$
```

### C69. HEADING RENUMBERED — §6.3 heading

Note block 05#11 (begins `` ### 5.3. Conclusion and checks on the proof `` …). Subsection renumbered 5.3 → 6.3.

Old:

```text
### 5.3. Conclusion and checks on the proof
```

New:

```text
### 6.3. Conclusion and checks on the proof
```

### C70. RELABELLED (status tag removed) — §6.3 (proof of Theorem 1.1)

Note block 05#12 (begins `` **PROVED.** The A322859 labels have the required `` …). Untitled tag "PROVED" replaced by the proof marker "Proof of Theorem 1.1".

Old:

```text
**PROVED.** The A322859 labels
```

New:

```text
*Proof of Theorem 1.1.* The A322859 labels
```

### C71. CROSS-REFERENCE RENUMBERED — §6.3 (proof of Theorem 1.1)

Note block 05#12 (begins `` **PROVED.** The A322859 labels have the required `` …). Cross-reference renumbered: "the weights of Section 3" → "the weights of Section 4".

Old:

```text
Apply (8) to the weights of Section 3 with
```

New:

```text
Apply (8) to the weights of Section 4 with
```

### C72. CROSS-REFERENCE RENUMBERED — §6.3 (proof of Theorem 1.1)

Note block 05#12 (begins `` **PROVED.** The A322859 labels have the required `` …). Cross-reference renumbered: "Section 3 then gives" → "Section 4 then gives".

Old:

```text
Section 3 then gives
```

New:

```text
Section 4 then gives
```

### C73. CROSS-REFERENCE RENUMBERED — §6.3 (proof of Theorem 1.1)

Note block 05#12 (begins `` **PROVED.** The A322859 labels have the required `` …). Cross-reference renumbered: "Together with Section 2" → "Together with Section 3".

Old:

```text
Together with Section 2 this proves (1)
```

New:

```text
Together with Section 3 this proves (1)
```

### C74. END-OF-PROOF MARK ADDED — §6.3 (proof of Theorem 1.1)

Note block 05#12 (begins `` **PROVED.** The A322859 labels have the required `` …). End-of-proof mark for Theorem 1.1.

Inserted at the end of the block:

```text
 $\square$
```

### C75. RELABELLED (status tag removed) — §6.3 (Remark 6.1)

Note block 05#13 (begins `` **PROVED · Stress test.** The weakest part of th `` …). Tag "PROVED · Stress test" replaced by the label "Remark 6.1 (stress test)"; the paragraph is commentary on the proof.

Old:

```text
**PROVED · Stress test.**
```

New:

```text
**Remark 6.1 (stress test).**
```

### C76. HEADING RENUMBERED — §7 heading

Note block 06#0 (begins `` ## 6. Independent optimization and a rational ce `` …). Section renumbered 6 → 7 and retitled as in the brief (old title: "Independent optimization and a rational certificate").

Old:

```text
## 6. Independent optimization and a rational certificate
```

New:

```text
## 7. The numerical value
```

### C77. ADDED BLOCK — §7 (introduction)

Two paragraphs (new text): which parts of Section 7 are proofs and which are computer-assisted; the certificate files are shipped in certificate/; an independent re-run reproduced the recorded output exactly. New text, 149 words; no counterpart in the notes. Requested by: Fable 1; Fable 10; Opus F1; brief.

### C78. HEADING RENUMBERED — §7.1 heading

Note block 06#1 (begins `` ### 6.1. A primal and dual pair `` …). Subsection renumbered 6.1 → 7.1.

Old:

```text
### 6.1. A primal and dual pair
```

New:

```text
### 7.1. A primal and dual pair
```

### C79. RELABELLED (status tag removed) — §7.1 (Lemma 7.1 and its proof)

Note block 06#2 (begins `` **PROVED.** Let $A(x),B(y),H(s)$ be positive bou `` …). Untitled tag "PROVED" replaced by the label "Lemma 7.1 (primal and dual pair)" for the statement (18)–(19).

Old:

```text
**PROVED.** Let $A(x),B(y),H(s)$
```

New:

```text
**Lemma 7.1 (primal and dual pair).** Let $A(x),B(y),H(s)$
```

### C80. PROOF MARKER ADDED — §7.1 (Lemma 7.1 and its proof)

Note block 06#2 (begins `` **PROVED.** Let $A(x),B(y),H(s)$ be positive bou `` …). Proof marker inserted where the notes pass from the statement (19) to its justification.

Old:

```text
The first inequality uses
```

New:

```text
*Proof.* The first inequality uses
```

### C81. PROOF MARKER ADDED — §7.1 (Lemma 7.1 and its proof)

Note block 06#2 (begins `` **PROVED.** Let $A(x),B(y),H(s)$ be positive bou `` …). End-of-proof mark for Lemma 7.1 and a paragraph break inserted; the two sentences that follow state consequences (no words changed, order unchanged).

Old:

```text
and the two masses total 3. Hence $D$ is always an upper bound.
```

New:

```text
and the two masses total 3. $\square$
(paragraph break)
Hence $D$ is always an upper bound.
```

### C82. HEADING RENUMBERED — §7.2 heading

Note block 06#4 (begins `` ### 6.2. Galerkin calculation `` …). Subsection renumbered 6.2 → 7.2.

Old:

```text
### 6.2. Galerkin calculation
```

New:

```text
### 7.2. Galerkin calculation
```

### C83. RELABELLED (status tag removed) — §7.2 (Computation 7.2)

Note block 06#5 (begins `` **PROVED · Discretization.** Fix the gauge $\int `` …). Tag "PROVED · Discretization" replaced by the label "Computation 7.2 (Galerkin solve of the reduced dual; computer-assisted)" with the italic title "Discretization (description of the program)": the paragraph describes a program, not a deduction. Requested by: Fable 10; brief.

Old:

```text
**PROVED · Discretization.**
```

New:

```text
**Computation 7.2 (Galerkin solve of the reduced dual; computer-assisted).** *Discretization (description of the program).*
```

### C84. RELABELLED (status tag removed) — §7.2

Note block 06#7 (begins `` **NUMERICAL · Selected rows of the raw output.** `` …). Tag "NUMERICAL · Selected rows of the raw output" replaced by the italic title "Selected rows of the raw output" inside Computation 7.2.

Old:

```text
**NUMERICAL · Selected rows of the raw output.**
```

New:

```text
*Selected rows of the raw output.*
```

### C85. RELABELLED (status tag removed) — §7.2

Note block 06#9 (begins `` **NUMERICAL.** The reported $-0.24246647$ agrees `` …). Untitled tag "NUMERICAL" replaced by the italic title "Sampled values" inside Computation 7.2.

Old:

```text
**NUMERICAL.**
```

New:

```text
*Sampled values.*
```

### C86. SENTENCE DELETED — §7.2

Note block 06#9 (begins `` **NUMERICAL.** The reported $-0.24246647$ agrees `` …). Sentence "The reported $-0.24246647$ agrees on rounding." deleted: no source is given for the "reported" value, and the referee's repair is "cite the source or delete the sentence". Requested by: Opus F6.

Old:

```text
The reported $-0.24246647$ agrees on rounding. Sampling the last solution
```

New:

```text
Sampling the last solution
```

### C87. HEADING RENUMBERED — §7.3 heading

Note block 06#10 (begins `` ### 6.3. Turning small residuals into a rigorous `` …). Subsection renumbered 6.3 → 7.3.

Old:

```text
### 6.3. Turning small residuals into a rigorous error bound
```

New:

```text
### 7.3. Turning small residuals into a rigorous error bound
```

### C88. RELABELLED (status tag removed) — §7.3 (Lemma 7.3)

Note block 06#11 (begins `` **PROVED.** Suppose row and column integrals of `` …). Untitled tag "PROVED" replaced by the label "Lemma 7.3 (from small residuals to an error bound)".

Old:

```text
**PROVED.** Suppose row and column
```

New:

```text
**Lemma 7.3 (from small residuals to an error bound).** Suppose row and column
```

### C89. HEADING RENUMBERED — §7.4 heading

Note block 06#12 (begins `` ### 6.4. Reproducing the certificate using integ `` …). Subsection renumbered 6.4 → 7.4.

Old:

```text
### 6.4. Reproducing the certificate using integers
```

New:

```text
### 7.4. Reproducing the certificate using integers
```

### C90. RELABELLED (status tag removed) — §7.4 (Lemma 7.4)

Note block 06#13 (begins `` **PROVED · Polynomial identities.** In this para `` …). Tag "PROVED · Polynomial identities" replaced by the label "Lemma 7.4 (polynomial identities)".

Old:

```text
**PROVED · Polynomial identities.**
```

New:

```text
**Lemma 7.4 (polynomial identities).**
```

### C91. RELABELLED (status tag removed) — §7.4 (Lemma 7.5)

Note block 06#14 (begins `` **PROVED · Range and series bounds.** The file ` `` …). Tag "PROVED · Range and series bounds" replaced by the label "Lemma 7.5 (range and series bounds)".

Old:

```text
**PROVED · Range and series bounds.**
```

New:

```text
**Lemma 7.5 (range and series bounds).**
```

### C92. ADDED BLOCK — §7.4 (Remark 7.6)

Remark 7.6 (new text, written from a reading of certificate-snapshot/code/certify.py): the verifier checks A = A* and M = M* exactly; how it obtains g_0 and h_0; how D is enclosed and rounded. New text, 419 words; no counterpart in the notes. Requested by: Opus F2; brief.

### C93. RELABELLED (status tag removed) — §7.4 (Computation 7.7)

Note block 06#16 (begins `` **NUMERICAL · Exact-arithmetic output.** The sta `` …). Tag "NUMERICAL · Exact-arithmetic output" replaced by the label "Computation 7.7 (exact-arithmetic output; computer-assisted)". Requested by: brief.

Old:

```text
**NUMERICAL · Exact-arithmetic output.**
```

New:

```text
**Computation 7.7 (exact-arithmetic output; computer-assisted).**
```

### C94. RELABELLED (status tag removed) — §7.4 (Remark 7.8)

Note block 06#17 (begins `` **PROVED · Stress test.** A small gradient in a `` …). Tag "PROVED · Stress test" replaced by the label "Remark 7.8 (stress test)"; the paragraph is commentary.

Old:

```text
**PROVED · Stress test.**
```

New:

```text
**Remark 7.8 (stress test).**
```

### C95. ADDED BLOCK — Appendix A

Appendix heading and introduction (new text) saying that the checks are not used by any proof. New text, 83 words; no counterpart in the notes. Requested by: Fable 5; Opus F7; brief.

### C96. PARAGRAPH MOVED — Appendix A.1 (Check A.1)

Note block 01#5 (begins `` In a fixed rectangular partition with row counts `` …). The second half of the paragraph "PROVED · Elementary estimates used below" (the count of permutations in a rectangular partition, which the proof never uses) is moved from old Section 1 to Appendix A.1. The words are unchanged. Requested by: Fable 5; Opus F7; brief.

### C97. LABEL ADDED — Appendix A.1 (Check A.1)

Note block 01#5 (begins `` In a fixed rectangular partition with row counts `` …). The moved half-paragraph is given the label "Check A.1 (heuristic derivation; not used in the proof)" and the italic title "An exact count for box densities". Requested by: Fable 5; Opus F7.

Inserted at the start of the block:

```text
**Check A.1 (heuristic derivation; not used in the proof).** *An exact count for box densities.*
```

### C98. PARAGRAPH MOVED — Appendix A.1 (Check A.1, continued)

Note block 01#6 (begins `` **HEURISTIC · Where the score term comes from.** `` …). Paragraph moved from old Section 1 to Appendix A.1 (words unchanged apart from the two changes that follow). Requested by: brief.

### C99. RELABELLED (status tag removed) — Appendix A.1 (Check A.1, continued)

Note block 01#6 (begins `` **HEURISTIC · Where the score term comes from.** `` …). Tag "HEURISTIC · Where the score term comes from" replaced by the italic title "Where the score term comes from (heuristic)" inside Check A.1. Requested by: brief.

Old:

```text
**HEURISTIC · Where the score term comes from.**
```

New:

```text
*Where the score term comes from (heuristic).*
```

### C100. CROSS-REFERENCE RENUMBERED — Appendix A.1 (Check A.1, continued)

Note block 01#6 (begins `` **HEURISTIC · Where the score term comes from.** `` …). Cross-reference renumbered: "Sections 2 to 5" → "Sections 3 to 6".

Old:

```text
Sections 2 to 5 prove the formula
```

New:

```text
Sections 3 to 6 prove the formula
```

### C101. ADDED BLOCK — Appendix A.2

Subsection heading (new). New text, 5 words; no counterpart in the notes. Requested by: brief.

### C102. PARAGRAPH MOVED — Appendix A.2 (Check A.2)

Note block 01#8 (begins `` **PROVED · Toroidal test.** For toroidal semique `` …). Paragraph moved from old Section 1 to Appendix A.2 (words unchanged apart from the label). Requested by: Fable 5; Opus F7; brief.

### C103. RELABELLED (status tag removed) — Appendix A.2 (Check A.2)

Note block 01#8 (begins `` **PROVED · Toroidal test.** For toroidal semique `` …). Tag "PROVED · Toroidal test" replaced by the label "Check A.2 (toroidal test; not used in the proof)". Requested by: Fable 5; Opus F7; brief.

Old:

```text
**PROVED · Toroidal test.**
```

New:

```text
**Check A.2 (toroidal test; not used in the proof).**
```

### C104. PARAGRAPH MOVED — Appendix A.2 (Check A.2, continued)

Note block 01#9 (begins `` **CITED · Odd sizes.** [Eberhard, Manners and Mr `` …). Paragraph moved from old Section 1 to Appendix A.2 (words unchanged apart from the label). Requested by: Fable 5; Opus F7; brief.

### C105. RELABELLED (status tag removed) — Appendix A.2 (Check A.2, continued)

Note block 01#9 (begins `` **CITED · Odd sizes.** [Eberhard, Manners and Mr `` …). Tag "CITED · Odd sizes" replaced by the italic title "Cited result (odd sizes)" inside Check A.2.

Old:

```text
**CITED · Odd sizes.**
```

New:

```text
*Cited result (odd sizes).*
```

### C106. PARAGRAPH MOVED — Appendix A.2 (Check A.2, continued)

Note block 01#10 (begins `` **PROVED · Normalization.** Reindex any first bi `` …). Paragraph moved from old Section 1 to Appendix A.2 (words unchanged apart from the label). Requested by: Fable 5; Opus F7; brief.

### C107. RELABELLED (status tag removed) — Appendix A.2 (Check A.2, continued)

Note block 01#10 (begins `` **PROVED · Normalization.** Reindex any first bi `` …). Tag "PROVED · Normalization" replaced by the italic title "Normalization" inside Check A.2. Requested by: Fable 5; Opus F7.

Old:

```text
**PROVED · Normalization.**
```

New:

```text
*Normalization.*
```

### C108. ADDED BLOCK — Appendix A.3

Subsection heading (new). New text, 5 words; no counterpart in the notes. Requested by: brief.

### C109. PARAGRAPH MOVED — Appendix A.3 (Check A.3)

Note block 01#11 (begins `` **CITED · Two diagonal families.** In [Simkin, D `` …). Paragraph moved from old Section 1 to Appendix A.3 (words unchanged apart from the label). Requested by: Fable 5; Opus F7; brief.

### C110. RELABELLED (status tag removed) — Appendix A.3 (Check A.3)

Note block 01#11 (begins `` **CITED · Two diagonal families.** In [Simkin, D `` …). Tag "CITED · Two diagonal families" replaced by the label "Check A.3 (queens test; not used in the proof)" followed by the italic title "Cited result (two diagonal families)". Requested by: Fable 5; Opus F7; brief.

Old:

```text
**CITED · Two diagonal families.**
```

New:

```text
**Check A.3 (queens test; not used in the proof).** *Cited result (two diagonal families).*
```

### C111. PARAGRAPH MOVED — Appendix A.3 (Check A.3, continued)

Note block 01#12 (begins `` **PROVED · Queens test.** Each vacancy density $ `` …). Paragraph moved from old Section 1 to Appendix A.3 (words unchanged apart from the label). Requested by: Fable 5; Opus F7; brief.

### C112. RELABELLED (status tag removed) — Appendix A.3 (Check A.3, continued)

Note block 01#12 (begins `` **PROVED · Queens test.** Each vacancy density $ `` …). Tag "PROVED · Queens test" replaced by the italic title "The test" inside Check A.3. Requested by: Fable 5; Opus F7.

Old:

```text
**PROVED · Queens test.**
```

New:

```text
*The test.*
```

### C113. ADDED BLOCK — Appendix B

Appendix B (new): exact values a(0..22) as given in the brief, with the note on their provenance. New text, 146 words; no counterpart in the notes. Requested by: brief.

### C114. ADDED BLOCK — Acknowledgments

"Acknowledgments and AI disclosure" (new text, as specified in the brief). New text, 80 words; no counterpart in the notes. Requested by: brief.

### C115. ADDED BLOCK — References

Reference list (new), exactly the eight items given in the brief. New text, 108 words; no counterpart in the notes. Requested by: brief.

## 6. Every formula whose LaTeX spelling differs (G4, instance by instance)

Each entry gives the spelling in the notes and the spelling in the paper. Line breaks inside displayed formulas are shown as spaces here; in the paper they are kept as in the notes.

R1. Block 01#1, display formula.

```text
notes: \lim_{n\to\infty}\frac{\log P_n}{n} = V := \sup_g \left\{-\int_{[0,1]^2}g\log g-1 -\int_{-1}^2 (1-Tg)\log(1-Tg)\right\}. \tag{1}
paper: \lim_{n\to\infty}\frac{\log P_n}{n} = V := \sup_g \left\lbrace-\int_{[0,1]^2}g\log g-1 -\int_{-1}^2 (1-Tg)\log(1-Tg)\right\rbrace. \tag{1}
```

R2. Block 01#1, display formula.

```text
notes: (Tg)(s)=\frac12\int_0^1 g(x,(s+x)/2)\,dx.
paper: (Tg)(s)=\frac12\int_0^1 g(x,(s+x)/2)\thinspace dx.
```

R3. Block 01#4, inline formula.

```text
notes: \int b(s)Tg(s)\,ds=\int b(2y-x)g(x,y)\,dx\,dy
paper: \int b(s)Tg(s)\thinspace ds=\int b(2y-x)g(x,y)\thinspace dx\thinspace dy
```

R4. Block 01#4, inline formula.

```text
notes: \|Tu\|_1\leq\|u\|_1
paper: \Vert Tu\Vert_1\leq\Vert u\Vert_1
```

R5. Block 01#4, inline formula.

```text
notes: \|Tu\|_\infty\leq\|u\|_\infty/2
paper: \Vert Tu\Vert_\infty\leq\Vert u\Vert_\infty/2
```

R6. Block 01#5, inline formula.

```text
notes: \int_1^m\log x\,dx
paper: \int_1^m\log x\thinspace dx
```

R7. Block 01#6, display formula.

```text
notes: -m\{z+(1-z)\log(1-z)\}+O(\log(m+1)),\qquad z=k/m.
paper: -m\lbrace z+(1-z)\log(1-z)\rbrace+O(\log(m+1)),\qquad z=k/m.
```

R8. Block 01#7, display formula.

```text
notes: \int_{-1}^2\varphi(1-K)=4\int_{1/2}^1w\log w\,dw+\tfrac12\log(\tfrac12)=-\tfrac34,
paper: \int_{-1}^2\varphi(1-K)=4\int_{1/2}^1w\log w\thinspace dw+\tfrac12\log(\tfrac12)=-\tfrac34,
```

R9. Block 01#12, inline formula.

```text
notes: 2\int_0^1 w\log w\,dw=-1/2
paper: 2\int_0^1 w\log w\thinspace dw=-1/2
```

R10. Block 02#2, inline formula.

```text
notes: S_n=\{-n,\ldots,2n-1\}
paper: S_n=\lbrace-n,\ldots,2n-1\rbrace
```

R11. Block 02#3, inline formula.

```text
notes: (h_k/(2n))_k
paper: (h_k/(2n)) _ k
```

R12. Block 02#9, display formula.

```text
notes: \int_0^1\log(u^d+m)\,du,
paper: \int_0^1\log(u^d+m)\thinspace du,
```

R13. Block 02#10, inline formula.

```text
notes: \int_0^1d\log u\,du=-d
paper: \int_0^1d\log u\thinspace du=-d
```

R14. Block 02#10, inline formula.

```text
notes: \int_0^1\log(1+m/u^2)\,du
paper: \int_0^1\log(1+m/u^2)\thinspace du
```

R15. Block 02#10, display formula.

```text
notes: \begin{aligned} \log a(n)+\log((2n)!) &\leq n\log n-nD_n +2n\log(2n)\\ &\quad-\sum_{k\in S_n}h_k\log h_k-4n+o(n). \end{aligned}
paper: \begin{aligned} \log a(n)+\log((2n)!) &\leq n\log n-nD_n +2n\log(2n)\cr &\quad-\sum_{k\in S_n}h_k\log h_k-4n+o(n). \end{aligned}
```

R16. Block 02#12, display formula.

```text
notes: \int_{-1}^2\varphi(1-Tg_n)\leq \int_{\mathbb R}\sum_k K(ns-k)\varphi(h_k)\,ds =\frac1n\sum_{k\in S_n}\varphi(h_k).
paper: \int_{-1}^2\varphi(1-Tg_n)\leq \int_{\mathbb R}\sum_k K(ns-k)\varphi(h_k)\thinspace ds =\frac1n\sum_{k\in S_n}\varphi(h_k).
```

R17. Block 03#3, inline formula.

```text
notes: \|g-u\|_1\le4d
paper: \Vert g-u\Vert_1\le4d
```

R18. Block 03#3, inline formula.

```text
notes: \int_{\{g>M\}}g\log g
paper: \int_{\lbrace g>M\rbrace}g\log g
```

R19. Block 03#3, inline formula.

```text
notes: d\log M\le\int_{\{g>M\}}g\log g
paper: d\log M\le\int_{\lbrace g>M\rbrace}g\log g
```

R20. Block 04#3, display formula.

```text
notes: Y_U(k)=\prod_{v\in U}\frac{I_v}{q_v(k)},\quad D_v(k)=\sum_{e\ni v}w_e Y_{e\setminus\{v\}}(k),\quad Z(k)=\sum_e w_e Y_e(k).
paper: Y_U(k)=\prod_{v\in U}\frac{I_v}{q_v(k)},\quad D_v(k)=\sum_{e\ni v}w_e Y_{e\setminus\lbrace v\rbrace}(k),\quad Z(k)=\sum_e w_e Y_e(k).
```

R21. Block 04#11, inline formula.

```text
notes: 2\exp(-c_* n^{1/3}/L^8)
paper: 2\exp(-c_\ast n^{1/3}/L^8)
```

R22. Block 04#11, inline formula.

```text
notes: c_*>0
paper: c_\ast>0
```

R23. Block 05#5, display formula.

```text
notes: \mathbb E[\Delta N\mid\mathcal F_k]\ge c_0\,{\bf1}_{k<k_0}-(C_1/n)N(k) \quad (k<\tau). \tag{15}
paper: \mathbb E[\Delta N\mid\mathcal F_k]\ge c_0\thinspace{\bf1} _ {k<k_0}-(C_1/n)N(k) \quad (k<\tau). \tag{15}
```

R24. Block 05#8, display formula.

```text
notes: \sum_{k<m}c_{e_k}^{(k)} =\sum_e w_e\log(nw_e) -\sum_s\int_0^1\lambda_s\log(1-t\lambda_s)\,dt+o(n). \tag{17}
paper: \sum_{k<m}c_{e_k}^{(k)} =\sum_e w_e\log(nw_e) -\sum_s\int_0^1\lambda_s\log(1-t\lambda_s)\thinspace dt+o(n). \tag{17}
```

R25. Block 05#9, display formula.

```text
notes: \begin{aligned} \log\pi &=\sum_{k<m}\big[c_{e_k}^{(k)}-\log n-2\log q(k)-\log Z(k)\big]\\ &=-2n\log n+3n+\sum_e w_e\log(nw_e) +\sum_s\varphi(1-\lambda_s)+o(n). \end{aligned}
paper: \begin{aligned} \log\pi &=\sum_{k<m}\big[c_{e_k}^{(k)}-\log n-2\log q(k)-\log Z(k)\big]\cr &=-2n\log n+3n+\sum_e w_e\log(nw_e) +\sum_s\varphi(1-\lambda_s)+o(n). \end{aligned}
```

R26. Block 06#13, inline formula.

```text
notes: L,M,L^*
paper: L,M,L^\ast
```

R27. Block 06#13, inline formula.

```text
notes: p^*(t)=p(1-t)
paper: p^\ast(t)=p(1-t)
```

R28. Block 06#13, inline formula.

```text
notes: A=A^*
paper: A=A^\ast
```

R29. Block 06#13, inline formula.

```text
notes: M=M^*
paper: M=M^\ast
```

R30. Block 06#13, display formula.

```text
notes: [p,q](t)=\int_0^{1-t}p(x)q(t+x)\,dx,\qquad S(p)=(p+p^*)/2.
paper: [p,q] (t)=\int_0^{1-t}p(x)q(t+x)\thinspace dx,\qquad S(p)=(p+p^\ast)/2.
```

R31. Block 06#13, inline formula.

```text
notes: \int_0^x B_0(z)L(1-x+z)\,dz=[B_0,L]^*(x)
paper: \int_0^x B_0(z)L(1-x+z)\thinspace dz=[B_0,L]^\ast(x)
```

R32. Block 06#13, inline formula.

```text
notes: [M,B_0](x)
paper: [M,B_0] (x)
```

R33. Block 06#13, display formula.

```text
notes: R=A\, S([B_0,L]^*+[M,B_0]).
paper: R=A\thinspace S([B_0,L]^\ast+[M,B_0]).
```

R34. Block 06#13, inline formula.

```text
notes: B_0(z)\int_0^z A(x)M(z-x)\,dx
paper: B_0(z)\int_0^z A(x)M(z-x)\thinspace dx
```

R35. Block 06#13, display formula.

```text
notes: C(z/2)=B_0(z)\big([A,M^*]^*(z)+[L^*,A](z)\big).
paper: C(z/2)=B_0(z)\big([A,M^\ast]^\ast(z)+[L^\ast,A] (z)\big).
```

R36. Block 06#13, inline formula.

```text
notes: c(t-1)=[B_0,A]^*(t)/2
paper: c(t-1)=[B_0,A]^\ast(t)/2
```

R37. Block 06#13, inline formula.

```text
notes: [A,B_0](t)/2
paper: [A,B_0] (t)/2
```

R38. Block 06#13, inline formula.

```text
notes: [A,B_0](1-t)/2
paper: [A,B_0] (1-t)/2
```

R39. Block 06#15, inline formula.

```text
notes: \|q\|_\infty\le r<1
paper: \Vert q\Vert_\infty\le r<1
```

R40. Block 06#15, display formula.

```text
notes: \int_0^1\log p = 2\!\!\sum_{\substack{j\le K\\j\ \mathrm{odd}}}\frac{t^j}{j} +\sum_{j=1}^K\frac{(-1)^{j+1}}j\int_0^1 q^j +E,\qquad |E|\le\frac{r^{K+1}/(1-r)+2|t|^{K+1}/(1-|t|)}{K+1}.
paper: \int_0^1\log p = 2\negthinspace\negthinspace\sum_{\substack{j\le K\cr j\ \mathrm{odd}}}\frac{t^j}{j} +\sum_{j=1}^K\frac{(-1)^{j+1}}j\int_0^1 q^j +E,\qquad |E|\le\frac{r^{K+1}/(1-r)+2|t|^{K+1}/(1-|t|)}{K+1}.
```

R41. Block 06#16, display formula.

```text
notes: \begin{aligned} -0.242466474121626914440943029 &\le V\\ &\le -0.242466474121626914440942909,\\ 0.784690054561067457641304236 &\le \rho\\ &\le 0.784690054561067457641304330. \end{aligned}
paper: \begin{aligned} -0.242466474121626914440943029 &\le V\cr &\le -0.242466474121626914440942909,\cr 0.784690054561067457641304236 &\le \rho\cr &\le 0.784690054561067457641304330. \end{aligned}
```

## 7. Referee findings and where each was handled

| Finding | Severity (referee) | Repair asked for | What was done | Changes |
|---|---|---|---|---|
| Fable 1 | needs repair | Ship the five certificate files with the write-up and have someone other than the author re-run `certify.py` | The introduction to Section 7 says that the files are shipped in `certificate/` and that an independent re-run reproduced the recorded output exactly. This job did not copy the files (Section 10, item 1) | C77 |
| Fable 2 | needs repair (wording) | Define rho in the main theorem; say what is and is not proved; "exact" means a variational characterisation, not a closed form | rho defined in Theorem 1.1; Scope (Section 1.3); abstract | C3, C6, C10 |
| Fable 3 | cosmetic | Add the missing sentence for d = 1 in old §2.2 | Sentence added in Section 3.2 | C31 |
| Fable 4 | cosmetic | Say that every o(n) is ineffective and that no finite-n bound is claimed | Scope (Section 1.3); abstract | C3, C10 |
| Fable 5 | cosmetic | Relabel the toroidal, normalization and queens paragraphs as checks; delete or mark the unused estimate | Moved to Appendix A as Checks A.1 to A.3, each labelled "not used in the proof"; the unused rectangular-partition count is moved there too | C17, C95, C96, C97, C102, C103, C104, C106, C107, C109, C110, C111, C112 |
| Fable 6 | cosmetic | Notation collisions (m, d, B, C, L, r, b, h) | Section 2.4 "Notation by section"; no symbol renamed | C21 |
| Fable 7 | cosmetic | State the thresholds d <= delta/2, d <= delta/6, M >= max(1, delta) | Sentence added in Section 4 | C40 |
| Fable 8 | cosmetic | Counting lemma "for all n >= n_0"; say where r >= 2 and the O(n) label hypothesis are used | Statement of Lemma 5.1 amended; Remark 5.2 added (see also Section 10, item 2) | C47, C49 |
| Fable 9 | cosmetic | N_ij is applied to the current matching and used labels; the completion map must be deterministic before the preimage count | Two sentences added in Section 6.1 | C62, C64 |
| Fable 10 | cosmetic | Old §6.2 "PROVED · Discretization" describes a program, not a deduction | Relabelled as Computation 7.2 (computer-assisted); status paragraph at the start of Section 7 | C77, C83 |
| Opus F1 | needs repair | Add the five files and have someone other than the author re-run `certify.py`; until then quote about 14 digits | As for Fable 1. The 27-digit interval is kept because the re-run exists (`certificate-snapshot/rerun-output.txt`, identical to `data/certify.txt`) | C77 |
| Opus F2 | needs repair | Say how g_0 and h_0 are obtained, that A = A* and M = M* hold exactly, and that D is rounded upward | Remark 7.6 (new), written from a reading of `certify.py` | C92 |
| Opus F3 | needs repair (wording) | State only the limit; define rho; never write a(n) ~ c n! rho^n | rho defined in Theorem 1.1; Scope (Section 1.3); abstract | C3, C6, C10 |
| Opus F4 | cosmetic | Add the clause for d = 1 | Sentence added in Section 3.2 | C31 |
| Opus F5 | cosmetic | "None needed, or replace with the sharper bound" (the L^6/n term in old §4.3 is an overestimate) | Not applied (Section 9) | — |
| Opus F6 | cosmetic | Cite the source of "the reported -0.24246647" or delete the sentence | Sentence deleted | C86 |
| Opus F7 | cosmetic | Mark the consistency checks as such, so that the proof is not read as depending on the cited papers | Appendix A; Lemma 2.3 says where Phi(1) = -1/4 is used | C17, C19, C20, C95, C96, C97, C102, C103, C104, C106, C107, C109, C110, C111, C112 |
| Opus F8 | cosmetic | Optional: quote Simkin's Theorem 1.1 in its own form | Not applied (Section 9) | — |

## 8. Additions that go beyond the explicit list in the brief

These are all in the numbered list above. They are collected here so that they can be struck out easily if they are not wanted.

1. Theorem 1.2 in Section 1.2: a statement block for the numerical enclosure, with the intervals copied from the display of old §6.4. It is there so that the introduction states both results that are claimed as new.
2. The "Conventions" paragraph in Section 1.2, which replaces the paragraph of the notes that explained the status tags.
3. The definition of "feasible" at the start of Section 2. The notes use the word without defining it.
4. The last sentence of Lemma 2.3, which says where $\Phi(1)=-1/4$ and $K$ are used.
5. The signpost sentence "The argument runs to the end of Section 3.3." after the proof marker of Proposition 3.1.
6. In Section 2.4 ("Notation by section"): besides the uses named in Fable finding 6, the list mentions further uses of the same letters ($m$ in Lemma 2.2 and Appendix A.1, $d_j$ in Lemma 5.3, the panel index $r$ in Section 7.2, $b$ in Section 2.1 and $b_i$ in Section 7.4, $h=1-f$ and $h_0$, and $C(y)$ in Section 4). The single item "B, C" of the referee is given as two list items. Other reused letters that the referee did not flag ($p$, $q$, $a$, $K$, $D$, $R$, $c$) are not listed.
7. In Section 1.3 (Scope): the four ratios $a(n)/(n a(n-1))$ for $n=19,\ldots,22$ and the value of $(1/n)\log P_n$ at $n=22$. They were computed for this paper from the values in Appendix B, and they agree with the figures in the referee reports where those overlap ($n=19$, $n=20$, and the value at $n=22$). They support the statement that the data show a parity oscillation.
8. In Section 1.4: one sentence citing [6], [7], [8] as further work on the $n$-queens problem, and one sentence saying that [4] is used only in Appendix A.2. They are there so that every item of the reference list is cited.
9. In Remark 5.2: the clause saying that the $o(n)$ in (8) depends on the same quantities as $n_0$, and the mention of the second place where the $O(n)$ label hypothesis is used (Section 10, item 2).
10. The deletion of "The reported $-0.24246647$ agrees on rounding." (C86). Referee Opus asked for it (F6), but the brief does not mention it. The "reported" value appears to be the result of the earlier grid computation described in `chatgpt-rate-prompt.md`; if the author prefers to keep the sentence, it should name that source.
11. In the introduction to Section 7: the statement that the log of the re-run is the file `rerun-output.txt` "shipped with the certificate" (Section 10, item 1).

## 9. Referee findings not applied

- Opus F5. The sentence "The $L^6/n$ term bounds the sum of $1/(n^2q^3)$ over all steps." (old §4.3, now Section 5.3) is unchanged. The referee says the true bound is smaller, about $L^4/(2n)$, that the stated bound is a harmless overestimate, and that no repair is needed. Replacing it would be a change to the mathematics.
- Opus F8. The referee confirms the citations and suggests, as an option, quoting Simkin's Theorem 1.1 in its own form. The paragraph (now in Appendix A.3) is unchanged.
- Fable 1 and Opus F1, in part. The paper now says that the certificate files are shipped and were re-run. The files themselves were not copied by this job (Section 10, item 1).

## 10. Not changed, flagged

I found nothing in the notes that I believe to be mathematically wrong. This was an editing pass and not a third referee reading, so that statement is weak evidence. The points below are recorded for the author. None of them was acted on in the proofs.

1. Where the certificate lives. The paper says that the programs and data are shipped with it "in the folder `certificate/`", and that the log of the re-run is "the file `rerun-output.txt` shipped with the certificate". This job created only the two files in `paper/` and copied no certificate files. While it was running, a folder `repo-staging/certificate/` appeared in the working folder; this job did not create it and did not touch it. Its five program and data files are byte-identical to those in `certificate-snapshot/`, and it holds the re-run log as `data/rerun-output.txt`. The wording of the paper fits that layout if the paper and `certificate/` end up side by side. If they do not, change the second paragraph of Section 7. I compared the 12 output lines of the re-run log with `data/certify.txt`; they are identical.
2. Where the $O(n)$ label hypothesis is used. Fable finding 8 says it is used "only for the union bound in §4.3". The notes also use it in old §5.2, in the proof of (17): "There are $O(n)$ labels." Remark 5.2 therefore names both places and does not say "only". The proof text is unchanged.
3. Where $r\ge2$ is used. Fable finding 8 attributes the unstated use of $1/(nq)\le1/2$ to the proof of (11). The proof of (12), in the next paragraph, uses the same condition ("by integrating the derivative on $[0,1/2]$"). Remark 5.2 mentions (11) only, as the referee did.
4. A redundant threshold. The condition $M\ge\max(1,\delta)$, added in Section 4 as the referee listed it, already follows from the standing assumptions $M>1$ and $\delta\in(0,1)$.
5. Lemma 5.1 and "for all $n\ge n_0$". The phrase was added as requested. Because the conclusion (8) contains an $o(n)$ term, its precise meaning is that there are $n_0$ and a function $\varepsilon(n)\to0$, both depending only on $b$, $B$, $\gamma$ and the label ratio, such that (8) holds with $n\varepsilon(n)$ in place of $o(n)$ for all $n\ge n_0$. Remark 5.2 says that the $o(n)$ depends on the same quantities; the statement was not formalised further.
6. Lemma 7.1 does not say what $g$ is in (19). Any feasible density is meant. The notes leave this implicit and the paper does too.
7. "The verifier uses $D_0=256$" (Lemma 7.5) is kept. In `certify.py` the Bernstein degree is `max(256, deg p)`. The polynomials whose range is enclosed for this witness have degree at most 55 (the four witness polynomials have degree 18, the four residual polynomials degree at most 55), so the two agree.
8. Lemmas that interleave statement and proof (2.1, 2.2, 2.3, 4.2, 7.3, 7.4, 7.5) were not split, as explained under G2. A formaliser will want them split.
9. Prior work. Section 1.4 states the credit items as the brief gives them. I could not check any of them. Two carry the marker "[reference to be confirmed]". The others should also be confirmed before posting: that the decay follows from Perarnau and Serra after a short reduction, the pull request number 41921 and its date, and what the closing remarks of Simkin's paper say. The reference list gives surnames only, as supplied. The values in Appendix B are the ones given in the brief; $a(0)$ to $a(20)$ agree with the list in `checks.js` in the working folder, and the statement about how $a(19)$ to $a(22)$ were computed is the brief's.
10. How large $n$ must be. Fable finding 4 notes that with the constants as written the lower-bound argument only starts to apply for astronomically large $n$, and that in simulations up to $n=6000$ the stopping rule of Section 5.1 would fire. This does not contradict the proof. The Scope paragraph (Section 1.3) says that every $o(n)$ is ineffective; nothing in the proof was changed.
11. The second OEIS conjecture. As the brief specifies, the paper mentions only the counterexample at $n=4$ to the upper bound. From the values in Appendix B the lower bound $(n-2)a(n-1)\le a(n)$ also fails, at $n=9$ and for $11\le n\le22$; I re-checked this arithmetic. If the conjecture is read for all $n\ge1$, the upper bound also fails at $n=1$ and $n=2$. None of this was added to the paper.
12. Rendering. The paper was not viewed on GitHub (Section 1). If a formula renders wrongly there, the cause is most likely in the Markdown layer and not in the LaTeX, which is the notes' LaTeX apart from G4.

## Addendum after publication (12 Dec 2026)

- G5: each `\tag{N}` (N = 1, ..., 21) was replaced by `\qquad (N)` at the end of the same displayed formula, because GitHub's math renderer laid out tagged formulas incorrectly. The equation numbers are unchanged.
- Section 1.4 was revised after the two pull requests it cites were read directly: the statement about jatin6's pull request now gives its bound, the n = 4 counterexample is credited to both pull requests, the lower-inequality failures (n = 9 and 11 <= n <= 22) are stated, and references [9] and [10] were added. The sentence about Perarnau and Serra now says the reduction has not been checked in detail.
- The acknowledgments now state which parts of the Lean formalization compile at the time of writing.
- After the Lean formalization of Theorem 1.1 was completed (and rebuilt from scratch as a check), the abstract and the acknowledgments were updated to say that the limit statement is machine-checked and the numerical enclosure is not.

## Addendum, 12 December 2026 (later): PDF edition and Remark 1.3

Changes to `A322859-growth-rate.md`:

- Added Remark 1.3 at the end of Section 1.3. It records, as commentary only, that the same statement is claimed for the scores u p(i) - v i, where that material is archived, and how far it has been checked. Nothing in the paper relies on it.
- Acknowledgments: one sentence added naming the Zenodo archive and the repository.
- Date line changed from "December 2026" to "12 December 2026".
- References [4] and [5]: page ranges written with an en dash.

New files:

- `A322859-growth-rate.tex` and `A322859-growth-rate.pdf`, generated from the Markdown file by `tools/md2tex.js` (which calls pandoc) and compiled with Tectonic 0.17.0 (XeTeX). The script changes notation and layout only: equation numbers become `\tag`, `\cr` becomes `\`, hand-typed section numbers are left to LaTeX (the numbering is unchanged), quotation marks are typeset, and spacing is added before statements and proofs. It adds a subject classification line and a keyword line under the abstract. It changes no other wording.
- The preamble also contains a branch for pdfLaTeX. That branch has not been compiled.
