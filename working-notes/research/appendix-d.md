## Appendix D. Failed approaches and limits of the evidence

### D.1. Getting the right exponential rate

**HEURISTIC · Independent collisions.** The band model in Section 1 gets the functional right. It supplies no error estimate for replacing a permutation by independent band draws.

**PROVED · A test of independence.** For $n=5$ let $E$ say the scores in rows 0 and 2 agree, and let $F$ say those in rows 2 and 4 agree. Each has probability $4/(5\cdot4)=1/5$ under a uniform permutation, since the two values in order must be consecutive increasing integers. Both hold with probability $3/(5\cdot4\cdot3)=1/20$, since three prescribed values must then be consecutive in order. This differs from $1/25$. An even larger discrepancy occurs on the even torus in Section 1, where feasibility of the continuous target coexists with zero exact count.

**PROVED · Why the supplied product inequality alone is insufficient.** Dividing $a(m+n)\ge a(m)a(n)$ by $(m+n)!$ introduces a factor $1/\binom{m+n}m$. For $m=n$ this costs $2n\log 2+O(\log n)$ in the log by Section 1. The loss per point does not vanish, so this comparison does not give superadditivity of $\log P_n$ or identify its limiting slope. The upper and lower bounds above avoid that loss by counting on the whole board.

**PROVED · Vacant labels.** On the real rows alone an alternative cell with a vacant score has just one competing owner. Its clock probability of remaining available is $1-t$. Replacing this by $(1-t)^2$ would reduce the putative upper bound without justification. The auxiliary bijection in Section 2 gives the second owner, and the log factorial of the bijection is subtracted. Also, averaging even and odd labels in advance would require control of the loss of information. The actual cell interpolation in Section 2.3 works for arbitrary differences between their occupancies.

**PROVED · Completion.** Stopping a fixed fraction $\delta$ short would allow the inverse-switch estimate of Section 5 to lose $2\delta n\log n$ in the log. Dividing by $n$ does not remove this error for any fixed $\delta>0$. Furthermore, after an early supply of candidates has been produced, the bound of two lost per step alone can still allow all candidates to disappear. The stopping scale $r=\lceil n/\log^2 n\rceil$ makes reversals inexpensive. The loss estimate (15) and the concentration of its geometrically weighted increments protect the supply until that scale.

### D.2. The shape of the optimizer

**HEURISTIC · A possible shortcut.** Log-convexity of $H$ on its entire interval might have helped compare cross sections by translations. The following test rules this out even on the outer panel alone.

**NUMERICAL · Rational counterexample.** The integer and fraction test in `code/pilot_checks.py` uses `data/refined.json`. The first four lines in `data/pilot-checks.txt` bound the three relevant left-panel values and one middle-panel value. They give
$$
 H(-0.9)^2-H(-1)H(-0.8)>0.00123,\qquad
 0.52031173<H(0.4)<0.52031174 .
$$

**PROVED · Why the test applies to $H$.** By the coefficient comparison of Section C.2 the two polynomial witnesses differ on each panel by less than $1.2\cdot10^{-22}$. For the degree-160 input, Section 21.1 bounds the vacancy error by $6001\cdot 2\cdot10^{-134}$. The script uses the larger allowance $2\cdot10^{-21}$ at each point, decreases the squared factor and increases the other factors in the difference. Positivity makes this a lower bound. Convexity of $\log H$ would give the reverse weak inequality by the midpoint test. The second calculation rules out an earlier proposed lower cutoff $0.5209$ on $[0,0.4]$. Section 21.3 uses the verified $0.5203$ and checks the derivative transfer separately. The shape theorem of Section 13.4 uses monotonicity under convolution.

**NUMERICAL · Scale drift.** At degree 52 with 72 decimal places, omitting the reciprocal rescaling of $A$ and $B$ in the polynomial generator left coefficient changes above $10^{24}$ in input units after 240 cycles. Fixing the constant cosine coefficient of $A$ at 1 took 122 cycles to reach a change at most 10. The trial with degree 144 in `data/edge144.json` did certify 110 rounded places. Its interval endpoints round differently at 120 places for both numbers. See `data/precision144.txt`, `data/edge144.txt` and `data/pilot-checks.txt`. Section 6.6 uses degree 160.

**PROVED · Scope of the test.** Multiplying the two marginal factors by reciprocal constants leaves all products and the objective unchanged. A test on individual coefficients can therefore detect changes that do not move this objective. Even an exactly stationary projected iteration could leave a high-degree residual. Both rate verifiers test the unprojected equations.

**PROVED · Which argument to reflect.** In the jump calculation of Section 34.1, the erroneous choice of reflecting the column factor in the row integral puts $H(Y+X)$ in place of $H(Y-X)$. This immediately breaks the row normalization. For $(2,1)$ at order one, the mean of $B_1$ is $5/6$ by Section 33.1, while integrating $k(Y+X)$ in $Y$ with weight $1/2$ gives $(1-X)/2+1/4$ from the plateau and ramp. The erroneous $A_1$ would be $-1/12-X/2$, of mean $-1/3$. The zero-mean check in (202) detected this at the first order.

### D.3. Cancellations in the prefactor

**PROVED · A bad absolute estimate.** With the first score variable of Section 9, taking absolute values before summing the permutation terms replaces each $p_{ij}$ by $2p_{ij}$. Even before the exponential tilt, the permanent of that matrix is $2^n$ times the permanent of $P$ by multilinearity. An exponential probability bound with an arbitrarily small exponent cannot offset that loss. Sections 8 and 9 use two different estimates. The formal Gaussian calculation uses ordinary transposes to preserve cancellation. The exceptional set is bounded by a moment of the norm optimization in (38), with a net whose log size is $o(n)$.

**PROVED · An obstruction for the ordinary diagonal.** For the same variable $\eta=2e^{\mathrm i\theta}$ with density $(1+\cos\theta)/(2\pi)$ the variance of $\operatorname{Im}\eta$ is 2, by integrating $4\sin^2\theta$. Thus a local centered exponential estimate of the form (58) needs $\kappa\ge2$ by the second derivative in an imaginary direction. On the ordinary diagonal the maximum score density exceeds $1/2$ by Section 14.1. There is no room for $\kappa\alpha<1$ in that estimate. The polynomial in Section 14.2 changes the imaginary variance while preserving the required analytic moments.

**PROVED · Repeated scores in local expansions.** The identity $\mathbb E\xi_s^2=-1$ cannot justify replacing $\xi_s^2$ by $-1$ inside a product that depends on $\xi_s$. For example $\mathbb E\xi_s^3=2$ by expansion, while $-\mathbb E\xi_s=0$. The full moment identity $\xi_s^2\equiv-1-2\xi_s$ in Section 23 and the rank tests for rectangles handle this dependence. Similarly, replacing each grid by a continuum integral before resolving congruences would erase the endpoint term in (74) and the crossing term in (153).

### D.4. Finite calculations that detected errors

**NUMERICAL · Vacancy on small boards.** The continuum lower bound $H>1/2$ failed as a cutoff in the finite trial. For $n=7$ the minimum trial value was $0.4686853460243978$, recorded in `data/gap-pilot.txt`. Section 29.6 uses a checked threshold of $0.45$ on the finite inputs to that test.

**NUMERICAL · Matrix normalization.** In Section C.1, replacing the full rank-one update by half of it in the separate inverse defining $S$ gave $-0.2482128927979$ on the $n=8$ board, against $0.0480834034984$ from Section 23. Restoring the full update gave $0.0480834034984$. In the integer implementation a proposed multiplier of $-4$ in place of $-2$ for the pair sums doubled the last three terms of the eight-term rule. At $m=4$ the total would be $-2.30559181570694$, against $0.02707441428331$ with the corrected multiplier. The diagnostic is in `data/pilot-checks.txt`. The comparisons on several boards and on the integration grids use `data/quadrature-grid.txt` and `data/quadrature-sample.txt`.

**NUMERICAL · Axes of arrays.** The first evaluation of a crossing integral used a transpose of all axes of a polynomial coefficient array. This also reversed the two sample axes. For the ordinary diagonal it gave $6.7690810136$ for the row integral. Moving just the coefficient axis to the front gave $0.2115337817$, consistent after division by two with the independent finite differences in `data/four-slopes.txt`. The rejected value is in `data/four-axis-attempt.txt` and can be regenerated with `code/four_slopes.py --axis-test` and the library argument in the command guide.

**NUMERICAL · Bias in extrapolation.** The average of two grid fits in `data/correction-predictions.txt` gave $\gamma\simeq0.042765199624$. The upper limit $0.04276519953773$ from the later calculation in Appendix C is smaller. Both fits missed that interval. A difference of about $10^{-10}$ matters here because the difference between the two fitted values was itself only about $10^{-10}$.

**HEURISTIC · What the fits can say.** Agreement of several fitting windows does not supply a certified number of digits. The forecasts of Section 12 use exact counts as inputs, and their residuals measure finite-size agreement. The sign predictions in Section 32 are eventual. Using the observed signs as a proof at all untested sizes would need an additional uniform bound.

**HEURISTIC · Reading note.** An [unnumbered discussion of computing the queens constant](https://pieceofdiy.com/blog/2026-10-06-computing-the-queens-constant/) was a source of numerical ideas. No theorem or bound is taken from that discussion. Numbered outside results used for comparisons and method credits are identified at their points of use.

### D.5. Scope of the recurrence test

**PROVED · A limitation of the finite list.** The polynomial test in Section 35.8 cannot rule out every finite-order recurrence from eight distinct frequencies alone. For example the product of the eight factors $x-\rho\lambda$ from the table there is a nonzero degree-eight polynomial satisfying exactly the eight required root conditions. Satisfying the root conditions alone gives no recurrence.

**HEURISTIC · Why a longer cycle is insufficient.** One possible route to excluding all finite orders would be to prove that infinitely many different frequencies have nonzero coefficients. An alternating cycle like (226) of length $2m$ suggests a denominator $m$. But a denominator allowed in a summation bound need not occur after the signed terms are added. At higher orders the remaining equations after removing private coordinates may contain overlapping cycles. An argument treating the cycles as disjoint misses the integer relations at vertices they share and gives no exhaustion like (225). I obtained no sign or noncancellation argument for that approach beyond the proved cases. Section 35.8 leaves existence of a polynomial recurrence open.

**PROVED · An obstruction to bounding all intersection denominators.** In (221) take $m$ four-cell systems. In system $i$, $1\le i\le m$, the cells in stretched row and column coordinates are
$$
             (c_i,Y_i),\quad(c_{i-1},Y_i),\quad
             (c_i,Y'_i),\quad(h_i,Y'_i).
$$
Pair the scores of the first and last cells, and pair the other two scores. Use different column and score variables in every system, sharing just the indicated row variables. All edges are random edges of Section 35.2. Every column and score block is repeated and $h=0$ in (220). After assigning its two scores, the remaining equations for system $i$ are equivalent to
$$
   Y'_i-Y_i=h_i-c_i=c_i-c_{i-1},
               \qquad c_i=(c_{i-1}+h_i)/2 .
$$
Indeed the two scores are $Y_i-c_i$ and $Y_i-c_{i-1}$. Thus $c_0,h_1,\ldots,h_m,Y_1,\ldots,Y_m$ are free real variables. In (222) at $\ell=0$ the outside order is $4m-(2m+1)=2m-1$. Pinning $c_0,h_1,\ldots,h_m$ imposes $m+1$ independent tests at total cost $3m$ in (223).

On the integer lattice with even columns, all the pins must be congruent modulo 2 by the difference equations. Write $c_0=r+2q_0$, $h_i=r+2q_i$. Then $c_i=r+2d_i$ with $d_0=q_0$, $2d_i=d_{i-1}+q_i$. Integral solutions exist exactly when
$$
                  q_0+\sum_{i=1}^m 2^{i-1}q_i
                           \equiv0\pmod{2^m}.
$$
Necessity follows by iterating the recurrence. Sufficiency follows by reducing the congruence modulo each $2^i$, giving an integral value at every stage, then choosing any even $Y_i$ and using the differences to obtain the other columns. Thus for the face velocities $c_0=n$, $h_i=0$ a simultaneous translation needs step divisible by $2^{m+1}$ even on this lattice. The corresponding closed limiting faces meet the real region, since $c_i=n/2^i$ and $Y_i=n$ give columns in $[0,2n]$. The unbounded denominators are therefore a feature of the tests. They are necessary divisors of steps for the **translation method** at these faces. The argument gives no lower bound on the period of a sum after cancellation.
