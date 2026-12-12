### 12.5. Exact integers and the scope of the checks

**NUMERICAL.** The two original tables agree through 20. The supplied verifier was run from the original archive and from the reproduction directory. The direct calculation in Section 12.1 reproduced all those values and continued through $24$. The calculation of Sections 12.2–12.4 agrees on the overlap and extends the sequence through $36$. These are the additional terms. The last two columns use the value of $\rho$ from Section 6.

| $n$ | $a(n)$ | $P_n/P_{n-1}$ | $P_n/\rho^n$ |
|--:|--:|--:|--:|
| 21 | $488577692909491312$ | $0.7782172902$ | $1.5557098796$ |
| 22 | $8510681144596334784$ | $0.7917863393$ | $1.5697788234$ |
| 23 | $152443001203738043488$ | $0.7787809767$ | $1.5579576651$ |
| 24 | $2894595489830880869744$ | $0.7911687940$ | $1.5708208353$ |
| 25 | $56387584139914247682896$ | $0.7792119395$ | $1.5598545470$ |
| 26 | $1159100788535564317287968$ | $0.7906137537$ | $1.5716300360$ |
| 27 | $24398718559721013119890408$ | $0.7796183489$ | $1.5614720826$ |
| 28 | $539818909187949131670618672$ | $0.7901745622$ | $1.5723858256$ |
| 29 | $12209819803811610612665987136$ | $0.7799435365$ | $1.5628746082$ |
| 30 | $289289942770709979137294091680$ | $0.7897739891$ | $1.5730003287$ |
| 31 | $6997267293776466728621520019744$ | $0.7802493845$ | $1.5640985013$ |
| 32 | $176766670624226983138720506805024$ | $0.7894451112$ | $1.5735766092$ |
| 33 | $4552901170930901838638054222554320$ | $0.7805017861$ | $1.5651776736$ |
| 34 | $122158037487764662366395056052541920$ | $0.7891415431$ | $1.5740568105$ |
| 35 | $3338082561599404554889629812812366832$ | $0.7807409929$ | $1.5661351510$ |
| 36 | $94801281628813806590082697102714850240$ | $0.7888866993$ | $1.5745110860$ |

**NUMERICAL · Cross-checks.** The table is assembled by `code/check_counts.py`. Its output `data/check-counts.txt` includes the hash check against the three supplied inputs, the size ranges compared, the product inequalities and the digest of the exact table `data/counts.txt`. The two native recombinations agreed on all sizes 8 to 36. At $k=18$ the last step tested **1,772,928,300** entries against their reflections, including the fixed cases. All 78 separately searched CPU examples at $12\le k\le18$ agree, covering every cut table as well as the two structured sets at each size. In the earlier comparisons of the folded computation to the other table calculations, the $k=16,t=8,c=16$ case alone tested all 64,414,350 entries of that table. The input cells for each recombination, the two integer outputs and the CPU examples are separately recorded, as detailed in `COMMANDS.md`.

**PROVED · Limits of the tests.** Reflections and recombinations check repeated entries, the two indexing rules and the final sums. Both recombinations would inherit an error common to their input values. A complete repetition of the larger search requires more than checking the table digests. In particular a digest identifies which data were used but cannot prove a search recurrence. The direct searches check the whole answer through 24 and selected inputs beyond that.

### 12.6. Sensitivity of the power fit

**PROVED · Variables.** Put $e=(-1)^n$, $z_n=\cos(\pi n/2)$ and work with the unscaled log probability. In the proposed model $P_n\sim C_e n^\beta\rho^n$ the log is
$$
                  n V+b+b'e+\beta\log n+o(1),
$$
with $C_+=\exp(b+b')$, $C_-=\exp(b-b')$. In particular the constant fit on each parity need not give the prefactor of the limiting exponential unless the power and the error have been accounted for. The theorem of Section 11 gives $b'=0,\beta=0$. For comparison, the two-step slope
$$
       \frac{\log(P_n/\rho^n)-\log(P_{n-2}/\rho^{n-2})}
                           {\log(n/(n-2))}
$$
equals $\beta$ for an exact power on each parity. An error term that only tends to zero need not preserve this conclusion because the denominator tends to zero. For the actual counts (138)–(139) give $-c_e/n+O(n^{-2})$ for this slope. Indeed the numerator is $-2c_e/n^2+O(n^{-3})$ and the denominator $2/n+O(n^{-2})$ by the log series.

**HEURISTIC · Comparison of fits.** Here are four regressions, all allowing a power and giving equal weights to log probabilities. We consider both fixing $V$ and estimating it as another coefficient. The last regression uses information from the later sections.

* The raw regression uses the four displayed terms.
* The smooth regression sets $b'=0$ and includes terms of orders $1/n$ and $1/n^2$, each with two coefficients by parity.
* The phase regression also fits two coefficients of $1/n^3$ by parity and a coefficient of $z_n/n^3$.
* The calibrated regression uses a common constant and subtracts $c_e/n+eG_2/(2n^2)+\Delta_4 z_n/(2n^3)$ with the numerical estimates of (C.11), (175) and (154). It fits the remaining common coefficient of $1/n^2$ and separate coefficients of $1/n^3$.

Here $G_2$ is the difference between the two second log coefficients. The residual variations are deterministic, so we report window and model sensitivity without sampling confidence intervals.

**NUMERICAL.** The program `code/powerfit.py` gave the following estimates with $V$ fixed at the computed value. Each displayed entry of `data/powerfit.txt` agreed in runs with 78 and 108 decimal digits of working precision. For each window it forms the normal equations of the stated regression and eliminates one column at a time with a largest-entry pivot. The other regression file, `data/fit.txt`, uses a binary64 least-squares calculation, with additional models allowing separate intercepts beyond the first correction and terms of period four already at order two.

| Range | Fit | $\beta$ | $C_+$ | $C_-$ | RMS log error |
|:--|:--|--:|--:|--:|--:|
| 12–36 | raw | $0.0116415$ | $1.5135212$ | $1.5010216$ | $1.46\cdot10^{-3}$ |
| 12–36 | smooth | $-0.0022939$ | $1.5991585$ | $1.5991585$ | $2.48\cdot10^{-5}$ |
| 12–36 | phase | $0.0056650$ | $1.5382279$ | $1.5382279$ | $7.12\cdot10^{-6}$ |
| 12–36 | calibrated | $-0.0004992$ | $1.5854260$ | $1.5854260$ | $1.22\cdot10^{-5}$ |
| 16–36 | raw | $0.0101739$ | $1.5202605$ | $1.5091322$ | $9.27\cdot10^{-4}$ |
| 16–36 | smooth | $0.0001060$ | $1.5814229$ | $1.5814229$ | $7.43\cdot10^{-6}$ |
| 16–36 | phase | $-0.0035285$ | $1.6108762$ | $1.6108762$ | $3.13\cdot10^{-6}$ |
| 16–36 | calibrated | $0.0003213$ | $1.5801920$ | $1.5801920$ | $5.54\cdot10^{-6}$ |
| 20–36 | raw | $0.0090546$ | $1.5255639$ | $1.5154305$ | $6.02\cdot10^{-4}$ |
| 20–36 | smooth | $-0.0010056$ | $1.5899565$ | $1.5899565$ | $7.20\cdot10^{-6}$ |
| 20–36 | phase | $-0.0010030$ | $1.5906201$ | $1.5906201$ | $4.16\cdot10^{-7}$ |
| 20–36 | calibrated | $0.0000782$ | $1.5817476$ | $1.5817476$ | $8.72\cdot10^{-7}$ |

**NUMERICAL · Free rate.** For example, fitting $V$ as well as the power in the phase regression from 16 to 36 gives $\rho=0.78556531,\ \beta=-0.1134317,\ C=2.50813$ with root mean square log error $2.20\cdot10^{-6}$. Starting at 20 with the same end gives $\rho=0.78447032,\ \beta=0.0295714,\ C=1.40172$ with error $3.96\cdot10^{-7}$. For the calibrated fit from 20 to 36, freeing $V$ gives $\rho=0.78470187$ and $\beta=-0.0007377$. The last observed two-step slopes from `data/fit.txt` are $0.010393354$ at 35 and $0.005048427$ at 36.

**HEURISTIC · Interpretation.** The uncorrected powers are positive and fall as the window moves to larger sizes. The two-step slopes are roughly the sizes predicted by $-c_e/n$. Accounting for the leading corrections gives estimates of the power on both sides of zero. Even a small log residual can coexist with a large error in a fitted prefactor when both the rate and the power are free. The evidence supports a test of the predicted corrections, with limited ability to resolve the power from the counts alone.

### 12.7. Forecasts and two further exact counts

**HEURISTIC · Fit on the residual.** Fix $V,C,c_e,\Delta_4$ at their computed values, independently of the counts. For a chosen training range and each parity separately, take
$$
 X_n=\frac1n,\qquad
 Y_n=n^2\left(\log\frac{P_n}{C\rho^n}
                   -\frac{c_e}n-\frac{\Delta_4 z_n}{2n^3}\right).
$$
Fit $Y_n\approx a_e+b_eX_n$ with equal weights. The slope is
$\sum(X_n-\bar X)(Y_n-\bar Y)/\sum(X_n-\bar X)^2$ and the intercept is $\bar Y-b_e\bar X$. This follows by minimizing first over the intercept and then completing the square in the slope. Forecast by replacing $Y_n$ by the fitted value and solving back for $P_n$. The parity-only comparison omits the cosine in both steps. In either case the error metric is $|\widehat P_n/P_n-1|$.

**NUMERICAL · Retrospective comparisons.** The largest of the next four errors for each window was as follows. `code/prediction.py` gives these comparisons and the tests for other starting sizes in `data/prediction.txt`.

| Training | Parity only | Including the cosine |
|:--|--:|--:|
| 20–26 | $1.32\cdot10^{-5}$ | $2.46\cdot10^{-6}$ |
| 20–28 | $7.18\cdot10^{-6}$ | $1.48\cdot10^{-6}$ |
| 20–30 | $7.34\cdot10^{-6}$ | $1.40\cdot10^{-6}$ |
| 20–32 | $4.99\cdot10^{-6}$ | $1.23\cdot10^{-6}$ |

**NUMERICAL · Held-out sizes.** The run through 34 was saved in `data/prediction-34.txt` before the results for 35 and 36 were available. Using 20 through 34 gave $(a_+,b_+)=(0.2027151920,-0.3812710195)$ and $(a_-,b_-)=(0.2001928188,-0.3725029493)$, with the cosine included. The ratio at 35 used the exact $P_{34}$. The ratio at 36 used the forecast for $P_{35}$.

| $n$ | Predicted ratio | Observed ratio | $\widehat P_n/P_n-1$ |
|--:|--:|--:|--:|
| 35 | $0.780741461870$ | $0.780740992862$ | $+6.0072\cdot10^{-7}$ |
| 36 | $0.788886471035$ | $0.788886699337$ | $+3.1132\cdot10^{-7}$ |

**HEURISTIC · Precision.** These observations test one extrapolation at two consecutive new sizes. Changing the starting point does change the error, as shown by the other forecasts saved at the same time. The analysis gives no uniform numerical error bar at these sizes. Section 35.10 gives a second forecast using a higher-order difference and no fitted coefficients.
