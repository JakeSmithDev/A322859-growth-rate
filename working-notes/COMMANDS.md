# Reproduction guide

The commands use the root containing `code` and `data` as the working directory. The defaults in `README.md` are the short route. The rest of this guide covers regenerating inputs and recomputing the large runs. Commands that generate experiments use `tmp` so they leave the archived reference files alone. The programs read their default inputs from `data` unless the command supplies another path. For a completely new run, put the regenerated inputs with the matching names in `data` in a working copy. The original hash manifest continues to describe only the distributed files.

## Environment

**NUMERICAL.** The calculation ran on 64-bit Windows with CPython 3.12.14. The Python versions used in the relevant groups were NumPy 2.3.5, mpmath 1.4.1, python-flint 0.9.0, ReportLab 4.4.9, pypdf 6.21.4, pypandoc-binary 1.17 and ziglang 0.15.2. The optional CUDA calculations used NVIDIA RTX 5090 devices with 32 GB each, driver 610.88, nvidia-cuda-nvrtc-cu12 12.9.86 and nvidia-cublas-cu12 12.9.2.10. One device suffices when running the jobs sequentially. On this machine the native helpers were built with `zig cc`. Binaries are regenerated locally. The report was built with Pandoc 3.9 and Tectonic 0.17.0+20260731.

To set up an isolated environment for optional experiments, examples of PowerShell commands are below. Omit groups you do not need. Package installation and the first typesetting run may access the network. The programs that check the mathematics have no download step. A C compiler that supports 128-bit integers is needed for the optional native helpers. The Python functions accept a full compiler path via `--cc`.

~~~powershell
python -m venv tmp\venv
& .\tmp\venv\Scripts\Activate.ps1
python -m pip install numpy==2.3.5 mpmath==1.4.1 python-flint==0.9.0
python -m pip install ziglang==0.15.2
$zig = python -c "from pathlib import Path; import ziglang; print(Path(ziglang.__file__).parent / 'zig.exe')"
python code/build_native.py --cc $zig
~~~

For GPU runs install CUDA 12 NVRTC and cuBLAS with a compatible NVIDIA driver. The adapter `cuda_driver.py` locates the libraries in the Python environment, the directories named in `NVRTC_DIR` and `CUBLAS_DIR` on Windows or a CUDA installation. For the two CUDA packages in the tested setup one can use

~~~text
python -m pip install nvidia-cuda-nvrtc-cu12==12.9.86 nvidia-cublas-cu12==12.9.2.10
~~~

The CUDA kernels are compiled at run time with NVRTC. The examples below use Windows `.dll` names and the build script's default output directory `tmp/native`. Use the actual local shared-library suffix on another system. The native API and the integer buffers were exercised on little-endian 64-bit Windows. Other platforms have not been tested here. Exact numerical checks use explicit error tests. Keep Python assertions enabled as some of the generator and indexing checks use them as well.

## Rate and optimizer

**NUMERICAL.** The commands below verify fixed inputs. Use `python code/recheck.py` to compare this group to the reference output, also checking the supplied count tables and comparing the two best enclosures. The standard-library scripts do not depend on the floating-point generators.

~~~text
python code/given/verify.py
python code/seed.py
python code/certify.py
python code/certify.py --deep
python code/edge.py
python code/edge.py data/edge144.json --places 110
python code/pilot_checks.py
~~~

The corresponding logs in `data` are `given-verification.txt`, `seed.txt`, `certify.txt`, `certify-deep.txt`, `edge-check.txt`, `edge144.txt` and `pilot-exact.txt`. The four columns of `bernstein.txt` are specified as integers in Appendix A. This short witness is part of the proof's input. `seed.py` computes the complete residual check in the Bernstein basis.

To repeat the numerical search or generate further witnesses, create `tmp` first if needed using `python -c "from pathlib import Path; Path('tmp').mkdir(exist_ok=True)"`. The first command below uses only NumPy. The refined generator uses mpmath and python-flint. The high-degree generators use python-flint and read `data/refined.json`.

~~~text
python code/spectral.py --export tmp/witness.json
python code/certify.py tmp/witness.json
python code/refine.py --export tmp/refined.json
python code/certify.py tmp/refined.json --deep
python code/precision.py --degree 144 --digits 135 --export tmp/edge144.json
python code/edge.py tmp/edge144.json --places 110
python code/precision.py --export tmp/edge.json
python code/edge.py tmp/edge.json
python code/range_check.py
python code/shape_check.py
python code/parity_trial.py --export tmp/parity.json
python code/parity_check.py
python code/pilot_checks.py --all
~~~

The convergence table is in `spectral.txt`. `refine.txt`, `precision144.txt`, `precision.txt` and `parity-trial.txt` show how the inputs were obtained. The four subsequent types of check are recorded in `range-check.txt`, `shape-check.txt`, `parity-check.txt` and `pilot-checks.txt`. The last program deliberately evaluates rejected options. Its optional `--all` tests use the generated rational and numerical data sets, NumPy and python-flint.

## A rational series without an initial trial

**NUMERICAL.** The two key commands require only standard-library Python.

~~~text
python code/rational_series.py --order 64 --save tmp/series-coeff64.txt
python code/series_disk.py
~~~

These give `rational-series.txt` and `series-disk.txt`. The raw coefficient file `series-coeff64.txt` has one line per index, followed by the signed numerator and positive denominator. Use `--compare data/series-coeff64.txt` in place of `--save` to compare the coefficients directly. Section 33 explains the tail test. The independent polynomial-jump recursion, generation for other slopes and search for an interval of a prescribed width use python-flint. The final checks on exported trials again need only the standard library.

~~~text
python code/series_disk.py --engine both
python code/series.py --order 56 --each 8 --terms 16 --save tmp/series56.json
python code/series_check.py tmp/series56.json --digits 32
python code/series.py --order 24 --maps 1 2 4 --save tmp/series-maps.json
python code/series_check.py tmp/series-maps.json --digits 21
python code/series_eval.py --digits 10 --save tmp/series-examples.json 1,1 2,1 3,2 39,17 1234567891234567,891234567891011
python code/series_check.py tmp/series-examples.json --digits 20
~~~

The archived logs in order are `series-both.txt`, `series56.txt`, `series56-check.txt`, `series-maps.txt`, `series-maps-check.txt`, `series-examples.txt` and `series-check.txt`. In `series_eval.py` the `--digits` argument controls the maximum width $10^{-p}$ before display rounding. In `series_check.py` it controls display precision only. The change of variable in Section 34 is part of the convergence guarantee.

## Other slopes, the prefactor and the correction terms

**NUMERICAL.** These calculations are independent of the high-order GPU tables. The slope search starts with constant factors. The ordinary degree-18 generator uses the Python standard library. The accelerated routes use python-flint.

~~~text
python code/diagonal.py --export tmp/diagonal.txt
python code/check_diagonal.py
python code/contour.py
python code/rate_project.py --degree 18 --digits 25 --save tmp/plain.json 1,1 2,1 3,2
python code/rate_check.py tmp/plain.json
python code/rate_project.py --degree 18 --digits 25 --fast --save tmp/accelerated.json 1,1 2,1 3,2
python -c "from pathlib import Path; print(Path('tmp/plain.json').read_bytes()==Path('tmp/accelerated.json').read_bytes())"
python code/rate_project.py --degree 52 --digits 65 --fast --save tmp/rates.json 1,1 2,1 3,1 3,2 4,1 4,3 5,1 5,2 5,3 5,4 6,1 6,5 7,1 7,2 7,3 7,4 7,5 7,6 8,1 8,3 8,5 8,7 9,1 9,2 9,4 9,5 9,7 9,8 10,1 10,3 10,7 10,9
python code/rate_check.py tmp/rates.json
python code/prefactor.py --workers 6
python code/prefactor.py --pilot
python code/prefactor_check.py
python code/slopes.py --max-grid 720
python code/slope_count.py --lib tmp/native/slope_count.dll --threads 8 --last 27
python code/slope_check.py
python code/moving.py --save tmp/moving-counts.txt
~~~

Compare `diagonal-run.txt`, `check-diagonal.txt` and `contour.txt` for Section 14. The two short generators, verification and byte comparison share the log `rate-plain.txt`. The degree-52 files are `rate-project.txt`, `rates.json` and `rate-check.txt`. Sections 22, 24 and 25 use `slopes.txt`, `slope-counts.txt`, `slope-check.txt`, `moving.txt` and `moving-counts.txt`. The Python search for moving slopes uses integers. `slope_count.py` uses the separately built C helper. When a pair such as `2,1` is passed, keep the comma inside the same command argument.

For Section 42, `prefactor.py` checks the 32 slope inputs from `data/rates.json`, then computes the determinant bounds for each. Its raw log is `data/prefactor.txt`. To use just one trial add `--only 3,2`, for example. The number of workers changes the time and peak memory. The default is one. The `--pilot` run reproduces the failed residual condition for the ordinary diagonal in `data/prefactor-pilot.txt`. The separate standard-library check on the log and remaining rational inequalities gives `data/prefactor-check.txt`.

The determinant, finite corrections, crossing tests and local statistics use these commands. In the current directory `data/counts.txt` supplies the observed values for comparisons. Many of the finite estimates use binary64 arithmetic. The single `--deep` determinant command and the exact checks below supply distinct rigorous tests.

~~~text
python code/fredholm.py
python code/fredholm.py --deep
python code/loops.py --max-n 2048 --counts data/counts.txt
python code/correction.py --lib tmp/native/correction.dll --threads 12 --sizes 8 15 16 23 24 31 32 47 48 63 64 95 96 127 128 159 160 191 192 255 256 319 320 383 384 447 448 511 512
python code/correction_check.py
python code/correction_check.py --counts data/counts.txt
python code/correction.py --lib tmp/native/correction.dll --threads 3 --sizes 20 21 22 23 40 41 42 43 60 61 62 63 80 81 82 83 120 121 122 123 160 161 162 163 200 201 202 203 240 241 242 243
python code/four_check.py --counts data/counts.txt
python code/four_slopes.py --lib tmp/native/correction.dll --threads 12 --axis-test
python code/moments.py --lib tmp/native/moments.dll --threads 12 --last 22
python code/moment_check.py --max-grid 1024
~~~

Logs in order are `fredholm.txt`, `fredholm-deep.txt`, `loops.txt`, `correction.txt`, `correction-predictions.txt`, `correction-check.txt`, `correction-four.txt`, `four-check.txt`, `four-slopes.txt`, `moments.txt` and `moment-check.txt`. The `--axis-test` also prints the source of the rejected result in `four-axis-attempt.txt`. The original extrapolations in `correction-predictions.txt` are preserved as produced. Appendix C gives the tighter certificate.

The inverse kernels, polynomial degree bounds and integration in Appendix C can be regenerated with the next commands. `quadrature_grid.py` compares the two ways of contracting small boards. `quadrature_run.py` prints both timing lines and long signed integers. Keep the integer lines intact. A large grid is a substantial CPU and memory job. The documents only need the runs at the displayed sizes, each of which is available under `data`.

~~~text
python code/green.py --degree 104 --prec 68 --target 26 --digits 40 --export tmp/green.json
python code/green_check.py tmp/green.json
python code/degree_bound.py --trial tmp/green.json --save tmp/degree.json
python code/quadrature_grid.py
python code/quadrature_run.py --lib tmp/native/quadrature_int.dll --threads 12 --sizes 4 8 12 16 24 48 72 120
python code/quadrature_run.py --lib tmp/native/quadrature_int.dll --threads 12 --mode LP --sizes 12 24 36 48 60 72 84 96 108 120 132 144 168 204 252 324 420 552 720
python code/quadrature_run.py --lib tmp/native/quadrature_int.dll --threads 1 --mode T --sizes 8 16 24 32 40 48 56 64 72 80 88 96 112 136 168 216 280 368 480
python code/quadrature_check.py
~~~

Use `green.txt`, `green-check.txt`, `degree.txt`, `quadrature-grid.txt`, `quadrature-sample.txt`, `quadrature-lp.txt`, `quadrature-t.txt` and `quadrature-check.txt`. The program `quadrature_check.py` takes the stored integer sums and applies rational weights and error bounds. The directories of the stored polynomial data and grids are fixed in these programs to avoid ambiguous inputs.

The second difference uses the following independent checks in Sections 29–31.

~~~text
python code/second_gap.py --top 2048
python code/gap_exact.py --pilot
python code/gap_exact.py --centers 8 16 32 64 128 256
python code/marked.py --sizes 8 16 32 64 128 256 512
python code/mixed_response.py --export tmp/mixed.json
python code/mixed_response.py --file tmp/mixed.json
python code/marked_grid.py
python code/marked_scalar.py
python code/marked_check.py
~~~

Use `second-gap.txt`, `gap-pilot.txt`, `gap-exact.txt`, `marked.txt`, `mixed-response.txt`, `marked-grid.txt`, `marked-scalar.txt` and `marked-check.txt`. Both mixed-response commands verify the trial. The second omits generator diagnostics. The scalar and matrix endpoint computations agree on all six expressions, both signs and the first three sizes.

**NUMERICAL.** Two additional standard-library calculations check the order-five oscillation of Section 35. The first integrates the trial of Section 6.5 using the density error bound of Section C.2. The second counts the six-cell patterns with uniform weight through size 84, fits on each residue class and compares the coefficients with their predicted values.

~~~text
python code/thirds.py
python code/thirds_test.py
python code/period_test.py
~~~

See `thirds.txt`, `thirds-test.txt` and `period-test.txt`. The last file includes the integer sums, linear coefficients, projections and recurrence bounds for twelve primitive pairs.

## Exact counts for A322859

**NUMERICAL.** The large searches stop at $n=36$. The check on the stored text results needs no GPU. For a quick independent CPU check of the input counts and of the moment enumeration through $n=22$, use

~~~text
python code/given/verify.py
python code/moments.py --lib tmp/native/moments.dll --threads 12 --last 22
python code/check_counts.py --save tmp/counts.txt
~~~

To generate the raw selection tables supply an empty work directory with local disk space. Use `--last 10` for a small test through $n=20$, `--last 12` for $n=24$, or `--last 18` for the full set. The last case takes many GPU hours and tens of gigabytes of disk, with the largest planned device allocation near 23 GiB before driver and library overhead. Use a 32 GB device for the published large settings. Considerable system memory is also needed to join and check the results. The following commands use one device and the compiled libraries. These large commands are optional.

~~~text
python code/recount.py --out tmp/small --last 10 --generate --device 0 --join
python code/recount.py --out tmp/tables --last 18 --generate --device 0 --join
python code/recount.py --out tmp/tables --last 18 --join
~~~

The `--generate` option skips existing tables and the manifest comparison detects corrupted or inconsistent files. Without `--generate`, the command checks an existing directory. `--join` adds both CPU recombinations and, from $k=12$ onward, the CPU reference comparison. `recount.py` invokes `meet.py` for $4\le k\le16$, then uses `meet.py`, `bundle.py`, `middle.py` and `fold.py` for the larger cases. The run-specific timing and progress fields are incidental. `data/table-digests.txt` describes generation of the reference hashes. `data/recount.txt` records the repeat from the saved arrays with separately rebuilt native libraries. `data/recount-small.txt` records the run through $k=10$ from an empty table directory. The array digest convention is in `README.md`. The raw counts themselves are in the distribution.

For the original smaller direct runs and the exact split into the individual generation jobs use these commands. If you already ran `recount.py --generate`, you need not repeat them. The `--out` argument of the table programs names the intermediate table directory. Count results and timing logs go to standard output and standard error respectively in the direct and recombination programs.

~~~text
python code/direct.py 22
python code/direct.py 24
python code/meet.py --out tmp/tables --first 4 --last 12
python code/meet.py --out tmp/tables --first 13 --last 14
python code/meet.py --out tmp/tables --first 15 --last 15
python code/meet.py --out tmp/tables --first 16 --last 16
python code/meet.py --out tmp/tables --first 17 --last 17 --only 8 --cut 17 --large
python code/meet.py --out tmp/tables --first 17 --last 17 --only 7 --cut 17 --large
python code/bundle.py --out tmp/tables --k 17 --lo 18 --hi 25
python code/middle.py --out tmp/tables --k 18 --T 8 --workspace 900 --tile 6144 --capacity 57344
python code/fold.py --out tmp/tables --k 18 --T 8 --end-even --lo 18 --hi 18
python code/fold.py --out tmp/tables --k 18 --T 8 --end-even --lo 19 --hi 19
python code/fold.py --out tmp/tables --k 18 --T 8 --end-even --lo 20 --hi 20
python code/fold.py --out tmp/tables --k 18 --T 8 --end-even --lo 21 --hi 26
~~~

The direct logs are `direct22.txt`, `direct24.txt` and `direct24-run.txt`. Look for `meet-test.txt`, `meet14.txt`, `meet15.txt` and `meet16.txt`, then `meet17-mid.txt`, `meet17-main.txt` and `meet17-rest.txt`. The five $k=18$ outputs, in the command order above, have `meet18-` followed by `mid`, `left`, `c19`, `c20` or `rest`. Appending `--device 1` to a CUDA generation command selects the second device. The independent $k=18$ outputs were generated on two devices with no shared mutation of a table. The cut at 18 has two different table names for the two left-side sizes.

The separate recombinations, symmetry checks and reference searches are reproduced as follows.

~~~text
python code/combine.py --out tmp/tables --first 4 --last 14
python code/combine.py --out tmp/tables --first 14 --last 15
python code/combine_fast.py --lib tmp/native/combine_fast.dll --out tmp/tables --first 4 --last 15
python code/combine_fast.py --lib tmp/native/combine_fast.dll --out tmp/tables --first 4 --last 16
python code/combine_fast.py --lib tmp/native/combine_fast.dll --out tmp/tables --first 16 --last 17 --start-n 33
python code/combine_fast.py --lib tmp/native/combine_fast.dll --out tmp/tables --first 17 --last 18 --start-n 35 --end-even --T-last 8
python code/orbits.py --lib tmp/native/orbits.dll --out tmp/tables --first 4 --last 16
python code/orbits.py --lib tmp/native/orbits.dll --out tmp/tables --first 17 --last 17
python code/orbits.py --lib tmp/native/orbits.dll --out tmp/tables --first 18 --last 18
python code/spot.py --lib tmp/native/spot.dll --threads 8 --first 12 --last 18
python code/spot.py --verify data/spot-values.txt --out tmp/tables --last 18
~~~

The results are `meet-counts28.txt`, `meet-counts30.txt`, `fast-counts30.txt` through `fast-counts36.txt` by twos, `orbits32.txt` through `orbits36.txt` by twos, `spot-values.txt` and `spot-through18.txt`. The two smaller spot logs stop at `--last 16` and `--last 17`. The different joins share the generated tables. The separate positive CPU procedure in `spot.c` checks individual entries against a different calculation of their counts.

Additional checks below use the same table directory. They reproduce the mathematical comparisons without relying on device timings or the original batching choices. The alternate cut adds new files with distinct names.

~~~text
python code/meet.py --out tmp/tables --first 12 --last 14 --T 6 --end-even
python code/combine.py --out tmp/tables --first 12 --last 14 --T 6 --end-even
python code/bundle.py --out tmp/tables --k 12 --lo 12 --hi 17 --rows 512 --workspace 128 --compare --profile
python code/bundle.py --out tmp/tables --k 14 --lo 15 --hi 20 --rows 2048 --workspace 240 --compare --profile
python code/middle.py --out tmp/tables --k 14 --T 6 --workspace 128 --tile 1024 --capacity 24576 --compare
python code/middle.py --out tmp/tables --k 14 --T 6 --workspace 128 --tile 1024 --capacity 24576 --compare --test-compact
python code/fold.py --out tmp/tables --k 12 --lo 12 --hi 17 --workspace 128 --rows 960 --scratch 128 --compact 1 --compare --profile
python code/fold.py --out tmp/tables --k 14 --lo 14 --hi 20 --workspace 240 --rows 12480 --scratch 2400 --compare --profile
python code/fold_reference.py --out tmp/tables
python code/fold.py --out tmp/tables --k 16 --T 8 --lo 16 --hi 16 --workspace 640 --rows 12928 --scratch 6400 --compact .65 --compare --profile
~~~

See `alternate-run.txt`, `alternate-counts28.txt`, `bundle-check12.txt`, `bundle-check14.txt`, `middle-check14.txt`, `middle-compact14.txt`, `fold12.txt`, `fold14.txt`, `fold-reference.txt` and `fold16.txt`. The $k=16$ reference uses the columns of the earlier $T=6$ array for which the extra required bit is present. The comparison with the regenerated $T=8$ entries uses every one of those columns.

## Fits, forecasts and ratios

**NUMERICAL.** For the final table use

~~~text
python code/check_counts.py --save tmp/counts.txt
python code/fit.py tmp/counts.txt
python code/powerfit.py --counts tmp/counts.txt
python code/prediction.py --counts tmp/counts.txt --end 34
python code/four_check.py --counts tmp/counts.txt
python code/ratio_bounds.py --counts tmp/counts.txt
python code/thirds_counts.py --counts tmp/counts.txt
python code/entropy_bound.py --counts tmp/counts.txt
python code/rank_test.py
~~~

See `check-counts.txt`, `fit.txt`, `powerfit.txt`, `prediction.txt`, `four-check.txt`, `ratio-bounds.txt`, `thirds-counts.txt`, `entropy-bound.txt` and `rank-test.txt`. To recreate the shorter calculations limit the table to the desired integer $n$ and rerun the same commands.

~~~text
python -c "from pathlib import Path; t=Path('data/counts.txt').read_bytes().splitlines(keepends=True); [Path('tmp/counts%d.txt'%n).write_bytes(b''.join(t[:n+1])) for n in [30,32,34]]"
python code/fit.py tmp/counts30.txt
python code/fit.py tmp/counts32.txt
python code/fit.py tmp/counts34.txt
python code/prediction.py --counts tmp/counts34.txt --end 34
python code/four_check.py --counts tmp/counts34.txt
python code/ratio_bounds.py --counts tmp/counts34.txt
python code/thirds_counts.py --counts tmp/counts34.txt
python code/entropy_bound.py --counts tmp/counts34.txt
~~~

These correspond to `fit-through30.txt`, `fit-through32.txt`, `fit-through34.txt`, `prediction-34.txt`, `four-through34.txt`, `ratio-through34.txt`, `thirds-counts34.txt` and `entropy-bound34.txt`. The `--end 34` fit and the second forecast from `thirds_counts.py` (default `--cut 34`) use no counts past 34 even if the input includes observed terms at 35 and 36.

## Conditioning on one parity

**NUMERICAL.** The first five commands use the standard library and check the interval calculations and the recorded totals. The last two repeat the subset calculations using the intermediate arrays from the search. Use the folder passed to `recount.py` and set `--last` to its largest completed block size.

~~~text
python code/block_variance.py
python code/block_check.py
python code/extreme_check.py
python code/outer_check.py
python code/odd_check.py
python code/block_stats.py --lib tmp/native/block_stats.dll --out tmp/tables --last 18
python code/extrema.py --lib tmp/native/extrema.dll --out tmp/tables --last 18
~~~

The logs are `data/block-variance.txt`, `data/block-check.txt`, `data/extreme-check.txt`, `data/outer-check.txt`, `data/odd-check.txt`, `data/block-stats.txt` and `data/extrema.txt`. The sixth includes the exact sums and extrema as well as floating-point moments. The last gives the top two distinct products and the minimum with their multiplicities. Masks use bit zero for the smallest value. For even sizes the witness has bit zero set and multiplicities count both orientations. The headers give the column order.

**NUMERICAL.** For the limiting gap in Section 38.12 the first command uses python-flint, NumPy and the checked inverse trial from Appendix C. The second requires only NumPy. It solves a separate family of finite grids.

~~~text
python code/runner_up.py
python code/gap_grid.py
~~~

The output is in `data/runner-up.txt` and `data/gap-grid.txt`.

**NUMERICAL.** For the lower gap in Section 41, the first two checks use the standard library. The next two commands regenerate the rational trial with python-flint and verify the new file. The last command reruns the scan for the smallest two factors and products with the existing subset arrays.

~~~text
python code/minima_check.py
python code/diagonal_edge.py
python code/diagonal_refine.py --export tmp/diagonal-edge.json
python code/diagonal_edge.py tmp/diagonal-edge.json
python code/minima.py --lib tmp/native/minima.dll --out tmp/tables --last 18
~~~

The logs in `data` are `minima-check.txt`, `diagonal-edge.txt`, `diagonal-refine.txt` and `minima.txt`. The stored trial is `data/diagonal-edge.json`.

## Repeated scores

**NUMERICAL.** Section 39 uses the optimizer and the continuum inverse. The first command uses python-flint and NumPy. The second uses only NumPy and solves independent finite systems. The third uses only the standard library and the final integer histograms.

~~~text
python code/collision_constants.py
python code/collision_grid.py
python code/defects_check.py data/defects26.txt
~~~

The logs are `data/collision-constants.txt`, `data/collision-grid.txt` and `data/defects-check26.txt`. In `data/defects26.txt` each line gives $n$, the comma-separated sorted list of multiplicities at least two (a hyphen for the empty list), and the exact count. Absent patterns have count zero.

**NUMERICAL.** To recreate the distributions use the CUDA environment of the count calculations. The following commands show a PowerShell loop. On two devices run even offsets on device 0 and odd offsets on device 1 by adding `--device` with that number. A single device can do all parts. The pairing requires `defects_pair` from the native build, and reads every completed block size.

~~~powershell
python code/defects.py --out tmp/defects --last 11
python code/defects.py --out tmp/defects --first 12 --last 12
foreach ($part in 0..15) {
    python code/defects.py --out tmp/defects --first 13 --mod 16 --offset $part
}
python code/defects_pair.py --lib tmp/native/defects_pair.dll --out tmp/defects --last 26 --save tmp/defects26.txt
python code/defects_check.py tmp/defects26.txt
~~~

See `data/def-pre.txt`, `data/def-12.txt`, `data/def-13-partD-J.txt` (device D and offset J), `data/defects-pair26.txt` and `data/defects-check26.txt`. The first two pairing runs stopped at 22 and 24 respectively. To reproduce them replace 26 in the last two commands above by 22 or 24. Keep `--end` at its default of 26. For the timing tests of `data/def-bench.txt` the first line of each pair gives the three settings for `--tail`, `--dup` and `--groups`, in order. For example the first is

~~~text
python code/defects.py --out tmp/defects --first 13 --test 85 --tail 5 --dup 8 --groups 128
~~~

The hashes cover just the histogram matrices before the NumPy headers are added. The columns use the order of `parts(k)` in `code/defects.py`. The rows use increasing canonical masks with the designated offsets. The unsplit digests printed by the pairing program are taken after reassembling the rows.

**NUMERICAL.** Section 40 uses NumPy for the angular test and for integrating the two families of weights. The latter produces the data for the figure in that section.

~~~text
python code/score_mixture.py
python code/weight_path.py --profile
~~~

The logs are `data/score-mixture.txt` and `data/weight-path.txt`. In the latter file the first block samples 17 weights at spatial degree 14. The second block uses Gauss integration over the weight variable at three different spatial degrees.

## Rebuild the documents

For the optional publication step make Tectonic available on the search path. The figures use ReportLab and Pillow. The publisher uses Pandoc or the version distributed with pypandoc-binary and checks the resulting PDFs with pypdf.

~~~text
python -m pip install reportlab==4.4.9 pillow==13.0.0 pypdf==6.21.4 pypandoc-binary==1.17
python code/figures.py
python code/publish.py --core --stage
python code/publish.py --stage
~~~

The builds in `tmp/pdfs/core` and `tmp/pdfs/full` include the combined Markdown, the intermediate TeX, build logs and final PDF for each edition. Omitting `--stage` also writes the PDF and Markdown to `output`. See `data/figures.txt` for the figure program's output. The mathematics and exact arithmetic checks can be used without installing any typesetting tools.

## Repack a finished copy

Use `python code/package_study.py --out tmp/repacked.zip` from the extracted root. This uses only the standard library. The program writes one top-level directory, hashes each file into the internal manifest, reads the new ZIP back and compares its payload to the input bytes. The printed digest covers the whole ZIP, including the manifest. Use `python code/recheck.py` in a freshly extracted copy to test the manifest and run the main checks.
