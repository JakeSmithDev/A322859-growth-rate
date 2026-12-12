# A322859 research files

**PROVED.** For a uniform permutation let $P_n$ be the probability that all scores $2p(i)-i$ are distinct. Sections 1–5 of the core proof establish
$$
 \lim_{n\to\infty} P_n^{1/n}=\rho
 =\exp\!\left(\sup_g\big[-\iint g\log g-1-\int(1-Tg)\log(1-Tg)\big]\right),
$$
where $g$ is a probability density on the unit square with uniform coordinate marginals, extended by zero, $Tg(s)=\frac12\int_0^1g(x,(s+x)/2)\,dx$, and $Tg\le1$. The score interval is $[-1,2]$. The full study also proves $P_n\sim C\rho^n$, with **one positive $C$ and $\beta=0$**, and gives the parity correction, a rational series and results on other slopes. Section 35 proves that the least common period through the sixth inverse power is 24. There are exactly twelve frequencies through this order. Any polynomial-coefficient linear recurrence for the counts has order at least twelve. Section 35.20 gives short differences of the log probabilities with proved eventual signs. Section 13 compares the rates for every positive primitive pair and proves finite and eventual orderings of their counts. Section 40 extends these comparisons to pair penalties. Section 36 proves $P_n\le\rho^{n-2\log_2 n}$ for every $n\ge2$, with equality only at 2. Sections 37 and 38 analyze the two factors in the parity decomposition and give the limiting likelihood ratio for the selected values. For all sufficiently large $n$, the maximum product equals $a(\lceil n/2\rceil)a(\lfloor n/2\rfloor)$ and occurs only at alternating values. Sections 39 and 40 treat score repetitions, from rare events to the mean. Section 41 gives the smallest product and the asymptotic spacing near it. Section 42 proves that $(2,1)$ has the smallest prefactor among all positive primitive pairs up to interchange, and that their supremum is $\sqrt e$. Sections 34 and 42.5 give polynomial bit cost in the precision and the coefficient bit lengths for both the rate and the prefactor. The manuscripts are research drafts for independent review.

**PROVED.** Given the set of even-position values in a permutation of size $2k$, the two parities succeed independently. Without that information, multiplying their success probabilities overestimates $P_{2k}$ by an exponential factor. Sections 37.5–11 compute both marginal and conditional rates and the leading constants for both even and odd sizes.

**PROVED.** For a successful injection in one parity, Sections 37.12–18 count the unused columns available at the next slot. The count concentrates, has a normal limit on the square-root scale, and can vanish at $n=2k$ precisely for $k\equiv0,1\pmod4$. The zero case counts Skolem pairings. Section 37.17 gives the full support and the numbered existence results used there.

**PROVED.** Section 43 grows a valid permutation by appending the next value and optionally exchanging it with an existing one. The possible numbers of legal moves fill the explicit interval (446), whose endpoints are $n/6+O(1)$ and $3n/4+O(1)$. The number has a normal limit after centering and scaling. The ratio of the limiting probabilities of legal insertion and legal deletion equals $\rho$. See `data/insert-bound.txt` for the certificates of both probabilities and the limiting variance per row.

**PROVED.** Section 44 gives a second rate proof with local restrictions on the joint patterns of the column classes and score indicators. For both a successful parity and a complete valid permutation it gives a strictly convex large deviation rate for the available-column count. Sections 44.10–11 treat the cost of leaving an arbitrarily small fraction available at the next slot. That limit gives an upper bound on the exponential count of exact obstructions. The order of the limits in (483) matters.

**NUMERICAL.** For one successful parity, the limiting probability root in (483) is about $0.1635891114973135$. See `data/pair-check.txt` for the rational certificate calculations.


**NUMERICAL.** The $k$-th root for success within one parity tends to about $0.786538296158641$. Given success in the other parity it tends to about $0.782846156041281$. The finite arithmetic and comparisons are in `data/group-check.txt`, `data/group-constant.txt` and `data/group-width.txt`.

**PROVED.** Appendix B tests the independence heuristic in the uniform valid permutation. The score occupancies on any deterministic set of $d$ labels are asymptotically independent in total variation exactly when $d=o(n)$. For the relative probability of simultaneous vacancies the uniform range is $d=o(\sqrt n)$. Equations (B.31)–(B.34) give covariance limits and the correction at the square-root scale.


**NUMERICAL.** To 40 decimal places, the certified rate is `0.7846900545610674576413043297901882369031` and its log is `-0.2424664741216269144409429092432040892521`. The two main certificates use exact arithmetic and have different error estimates. The short corner check gives 120 rounded places and its integral correction gives 256 on the same input. The larger check in `data/double2560-check.txt` gives 4,096 places. With this input `data/height4096-check.txt` gives the lower bound $2^{277}$ on the integer coefficient height for an eventual polynomial recurrence of order at most 1,023. See `data/edge-check.txt`, `data/certify-deep.txt` and Section 6 for the interpretation of the intervals. The unrounded series sum and its independent error bound can be computed from scratch.

## Start here

Run commands **from the directory containing this README** after extracting the archive. Use an ordinary Python 3.12 interpreter with assertions enabled. Each command below runs offline with the standard library.

~~~text
python code/edge.py
python code/recheck.py
python code/recheck.py series
python code/recheck.py arithmetic
~~~

- `edge.py` checks the degree-160 trial on entire intervals. It prints the 120-place answers. Use `python code/edge.py --corrected --places 256` for 256 places.
- `recheck.py` checks the archive hashes if present, repeats the supplied verification and runs the Bernstein, corner and both dual calculations. It tests that the tighter intervals are contained in the other two.
- `recheck.py series` uses no trial data in the calculation. It reconstructs the uniform-density expansion in Section 33 through order 64, tests the rational inequalities on the complex disk and compares the results with the archived logs.
- `recheck.py arithmetic` compares the archived counts and checks the other stored arithmetic certificates, including the recurrence height tests and final integrations **from the stored integer sums**. It does not repeat the searches or reconstruct those large sums.
- `recheck.py kernels` also needs NumPy and python-flint. It recomputes the determinant bounds, integral inverse checks, likelihood projection, degree bounds, marked grids and the comparison between the two series generators. `recheck.py precision` uses python-flint to verify the larger trials of Section 35.27. `recheck.py all` runs all five groups. See `data/recheck.txt` for a run from the working tree.

## Reading and checking

- `output/pdf/A322859-core.pdf` is the short proof and numerical certificate. `output/pdf/A322859-study.pdf` adds the prefactor, counts, slopes, higher-order results, rational series and failed approaches. Use the contents links in the PDFs.
- The corresponding single-file Markdown versions are in `output/markdown`. Chapter sources are in `research`, and `paper` holds the reading guide and typesetting files. The Markdown text contains the mathematics independently of the PDF figures.
- `data/counts.txt` is the two-column integer table for $0\le n\le36$, with no header and one LF-terminated line per integer. `data/check-counts.txt` reports the exact comparisons. `data/defects30.txt` gives all score-multiplicity distributions through 30, with each pattern listing just the multiplicities of at least 2. `data/table-sha256.txt` lists shapes and SHA-256 hashes of the very large intermediate tables, computed over their little-endian row-major unsigned 64-bit payloads, excluding NumPy headers.
- `code` contains the sources. The small directory `code/given` contains the unmodified checker and two original count lists from the supplied `A322859-code.zip`. Their hashes are checked explicitly by `code/check_counts.py`. The supplied PDF and its discussion are context. They are unnecessary for the proof and for running this distribution.
- `data` contains raw numerical output, exact input trials, integer sums and comparison logs. Timing fields and floating-point diagnostics depend on the machine. For an audit use the archived trials as the inputs to the listed verifiers. Recreating a trial with a different floating-point library can change a rounded coefficient.
- `COMMANDS.md` gives the larger reproductions and a map from the archived logs to their programs. It separates the CPU, GPU and typesetting steps. Run optional experiments in a separate working copy, keeping the archive for comparison.
- `SHA256SUMS` in the archive covers the other shipped files. Output generated under `tmp` is excluded. The distribution contains no executable binaries, CUDA driver, third-party Python packages or multi-gigabyte intermediate arrays.

## Interpretation of the evidence

**PROVED** labels mathematical deductions. Where finite arithmetic is part of a proof the text gives the operations, inequalities and error propagation. **NUMERICAL** labels results of runs, including exact integer computations. **CITED** labels comparisons and method credits with numbered sources checked in this investigation. **HEURISTIC** labels motivations and extrapolations. Tags extend to the next tag in the same argument. Arithmetic checks do not verify a manuscript in a proof assistant.

**HEURISTIC.** The small-size fits describe how quickly the data reflect the asymptotics. Their window sensitivity is important. The estimate of the power from an uncorrected fit can be positive even though the theorem gives zero. Section 12 and Appendix D separate these uses of the data.
