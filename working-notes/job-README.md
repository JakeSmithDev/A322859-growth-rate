# A322859 research files

**PROVED.** For a uniform permutation let $P_n$ be the probability that all scores $2p(i)-i$ are distinct. Sections 1–5 of the core proof establish
$$
 \lim_{n\to\infty} P_n^{1/n}=\rho
 =\exp\!\left(\sup_g\big[-\iint g\log g-1-\int(1-Tg)\log(1-Tg)\big]\right),
$$
where $g$ is a probability density on the unit square with uniform coordinate marginals, extended by zero, $Tg(s)=\frac12\int_0^1g(x,(s+x)/2)\,dx$, and $Tg\le1$. The score interval is $[-1,2]$. The full study also proves $P_n\sim C\rho^n$, with **one positive $C$ and $\beta=0$**, and gives the parity correction, a rational series and results on other slopes. Section 36 proves $P_n\le\rho^{n-2\log_2 n}$ for every $n\ge2$, with equality only at 2. Sections 37 and 38 analyze the two factors in the parity decomposition. For all sufficiently large $n$, the maximum product equals $a(\lceil n/2\rceil)a(\lfloor n/2\rfloor)$ and occurs only at alternating values. Sections 39 and 40 treat score repetitions, from rare events to the mean. Section 41 gives the smallest product and the asymptotic spacing near it. Section 42 proves that $(2,1)$ has the smallest prefactor among all positive primitive pairs up to interchange, and that their supremum is $\sqrt e$. The manuscripts are research drafts for independent review.

**NUMERICAL.** To 40 decimal places, the certified rate is `0.7846900545610674576413043297901882369031` and its log is `-0.2424664741216269144409429092432040892521`. The two main certificates use exact arithmetic and have different error estimates. The fastest check gives 120 rounded places. See `data/edge-check.txt`, `data/certify-deep.txt` and Section 6 for the interpretation of the intervals. The unrounded series sum and its independent error bound can be computed from scratch.

## Start here

Run commands **from the directory containing this README** after extracting the archive. Use an ordinary Python 3.12 interpreter with assertions enabled. Each command below runs offline with the standard library.

~~~text
python code/edge.py
python code/recheck.py
python code/recheck.py series
python code/recheck.py arithmetic
~~~

- `edge.py` checks the degree-160 trial on entire intervals. It also prints the 120-place answers.
- `recheck.py` checks the archive hashes if present, repeats the supplied verification and runs the Bernstein, corner and both dual calculations. It tests that the tighter intervals are contained in the other two.
- `recheck.py series` uses no trial data in the calculation. It reconstructs the uniform-density expansion in Section 33 through order 64, tests the rational inequalities on the complex disk and compares the results with the archived logs.
- `recheck.py arithmetic` compares the archived counts and checks the other stored arithmetic certificates, including the final integrations **from the stored integer sums**. It does not repeat the searches or reconstruct those large sums.
- `recheck.py kernels` also needs NumPy and python-flint. It recomputes the determinant bounds, integral inverse checks, degree bounds, marked grids and the comparison between the two series generators. `recheck.py all` runs all four groups. See `data/recheck.txt` for a run from the working tree.

## Reading and checking

- `output/pdf/A322859-core.pdf` is the short proof and numerical certificate. `output/pdf/A322859-study.pdf` adds the prefactor, counts, slopes, higher-order results, rational series and failed approaches. Use the contents links in the PDFs.
- The corresponding single-file Markdown versions are in `output/markdown`. Chapter sources are in `research`, and `paper` holds the reading guide and typesetting files. The Markdown text contains the mathematics independently of the PDF figures.
- `data/counts.txt` is the two-column integer table for $0\le n\le36$, with no header and one LF-terminated line per integer. `data/check-counts.txt` reports the exact comparisons. `data/defects26.txt` gives all score-multiplicity distributions through 26, with each pattern listing just the multiplicities of at least 2. `data/table-sha256.txt` lists shapes and SHA-256 hashes of the very large intermediate tables, computed over their little-endian row-major unsigned 64-bit payloads, excluding NumPy headers.
- `code` contains the sources. The small directory `code/given` contains the unmodified checker and two original count lists from the supplied `A322859-code.zip`. Their hashes are checked explicitly by `code/check_counts.py`. The supplied PDF and its discussion are context. They are unnecessary for the proof and for running this distribution.
- `data` contains raw numerical output, exact input trials, integer sums and comparison logs. Timing fields and floating-point diagnostics depend on the machine. For an audit use the archived trials as the inputs to the listed verifiers. Recreating a trial with a different floating-point library can change a rounded coefficient.
- `COMMANDS.md` gives the larger reproductions and a map from the archived logs to their programs. It separates the CPU, GPU and typesetting steps. Run optional experiments in a separate working copy, keeping the archive for comparison.
- `SHA256SUMS` in the archive covers the other shipped files. Output generated under `tmp` is excluded. The distribution contains no executable binaries, CUDA driver, third-party Python packages or multi-gigabyte intermediate arrays.

## Interpretation of the evidence

**PROVED** labels mathematical deductions. Where finite arithmetic is part of a proof the text gives the operations, inequalities and error propagation. **NUMERICAL** labels results of runs, including exact integer computations. **CITED** labels comparisons and method credits with numbered sources checked in this investigation. **HEURISTIC** labels motivations and extrapolations. Tags extend to the next tag in the same argument. Arithmetic checks do not verify a manuscript in a proof assistant.

**HEURISTIC.** The small-size fits describe how quickly the data reflect the asymptotics. Their window sensitivity is important. The estimate of the power from an uncorrected fit can be positive even though the theorem gives zero. Section 12 and Appendix D separate these uses of the data.
