## Appendix D. Failed approaches and limits of the evidence

### D.1. Getting the right exponential rate

**HEURISTIC · Independent collisions.** The band model in Section 1 gets the functional right. It supplies no error estimate for replacing a permutation by independent band draws.

**PROVED · A test of independence.** For $n=5$ let $E$ say the scores in rows 0 and 2 agree, and let $F$ say those in rows 2 and 4 agree. Each has probability $4/(5\cdot4)=1/5$ under a uniform permutation, since the two values in order must be consecutive increasing integers. Both hold with probability $3/(5\cdot4\cdot3)=1/20$, since three prescribed values must then be consecutive in order. This differs from $1/25$. An even larger discrepancy occurs on the even torus in Section 1, where feasibility of the continuous target coexists with zero exact count.

**PROVED · Why the supplied product inequality alone is insufficient.** Dividing $a(m+n)\ge a(m)a(n)$ by $(m+n)!$ introduces a factor $1/\binom{m+n}m$. For $m=n$ this costs $2n\log 2+O(\log n)$ in the log by Section 1. The loss per point does not vanish, so this comparison does not give superadditivity of $\log P_n$ or identify its limiting slope. The upper and lower bounds above avoid that loss by counting on the whole board.

**PROVED · Vacant labels.** On the real rows alone an alternative cell with a vacant score has just one competing owner. Its clock probability of remaining available is $1-t$. Replacing this by $(1-t)^2$ would reduce the putative upper bound without justification. The auxiliary bijection in Section 2 gives the second owner, and the log factorial of the bijection is subtracted. Also, averaging even and odd labels in advance would require control of the loss of information. The actual cell interpolation in Section 2.3 works for arbitrary differences between their occupancies.

**PROVED · Completion.** Stopping a fixed fraction $\delta$ short would allow the inverse-switch estimate of Section 5 to lose $2\delta n\log n$ in the log. Dividing by $n$ does not remove this error for any fixed $\delta>0$. Furthermore, after an early supply of candidates has been produced, the bound of two lost per step alone can still allow all candidates to disappear. The stopping scale $r=\lceil n/\log^2 n\rceil$ makes reversals inexpensive. The loss estimate (15) and the concentration of its geometrically weighted increments protect the supply until that scale.

**PROVED · Enforcing columns last.** Another possible lower bound would first allow repeated columns with variables $y_j$ and enforce score avoidance, then compare the coefficient of $\prod y_j$ to sampling columns independently. Even the simplest version fails. At size 4 each parity has two slots, with the only forbidden pairs of values equal to $(j,j+1)$. The weighted count allowing column repetition is
$$
       K(y)=\left(\left(\sum_{j=0}^3 y_j\right)^2-
                    \sum_{j=0}^2 y_j y_{j+1}\right)^2 .
$$
At $y=(1+t,1-t,1+t,1-t)$ it equals $(13+3t^2)^2$. In particular $\log K$ has a strict minimum on that segment at the midpoint, so a proposed proof by concavity would fail. Also the probability of distinct columns under these equal-weight valid words is $14/169<4!/4^4$. For the numerator start with $4!$, subtract six permutations for each of the two forbidden pairs of slots and add back two where both pairs violate the rule. Thus even a one-sided comparison with independent uniform draws has the wrong direction in this example.


**PROVED · Sorting the two sets.** A possible finite lower bound would start from $P_{2k}\le P_k^2$ for *all* $k$. Iterating would give $P_k\ge\rho^k$ by taking $2^j k$-th roots and letting $j$ increase. The eventual result of Section 38 on the largest summand gives the comparison at all sufficiently large sizes. A stronger sorting rule that might have given it at every size is false. That rule would replace two disjoint $k$-sets by the alternating halves of their sorted union and could only increase the product of their $F$ values.

**NUMERICAL.** Take $(0,2,4,8)$ and $(1,3,5,7)$. The product is $16\cdot14=224$. Sorting gives $(0,2,4,7)$ and $(1,3,5,8)$, with product $14\cdot14=196$. The first two lines of `data/group-cross.txt` use direct enumeration of 24 orders per set. This counterexample uses a gap in the union and leaves the interval case undecided.

**PROVED · A loss in the second moment.** Cauchy–Schwarz gives $P_{2k}\le\mathbb E_{\mathbb U}L(S)^2$ by complementation. The bound divided by $P_k^2$ has $k$-th root tending to $\alpha_2/\rho^2>1$ by (274b) and (274i). Thus this upper bound cannot prove the proposed all-size inequality either.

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

**PROVED · A factor of two in the trial generator.** Applying the identity for $t_{k+j}$ in Section 35.26 at $j=0$ and omitting the reflected term changes $t_k$ to $2t_k$. An early version of the recursive converter made this error. On the list $(1,2,3)$ it would double the last term instead of giving $1+2(2x-1)+3(8x^2-8x+1)=2-20x+24x^2$. The corrected recursion treats $j=0$ separately.

**NUMERICAL · Endpoint perturbations.** The converter test `data/polish-test.txt` now includes that list. A first check on (21c) expected a correction exceeding $10^{-14}$ in magnitude for each of the four perturbations in Section 6.7. This failed for $L$. Both vacancy perturbations leave the corner unchanged. The corrected test checks for cancellation there, as required by (21d), and checks the larger changes only for marginal perturbations. See `data/correction-test.txt`.

**NUMERICAL · Vacancy on small boards.** The continuum lower bound $H>1/2$ failed as a cutoff in the finite trial. For $n=7$ the minimum trial value was $0.4686853460243978$, recorded in `data/gap-pilot.txt`. Section 29.6 uses a checked threshold of $0.45$ on the finite inputs to that test.

**NUMERICAL · The dummy block.** Using the total squared norm instead of the squared norm of the real rows in (274w) would give about $0.97268471$ in place of $1.24962187$. The former is marked as discarded in `data/group-constant.txt`. Only entries carrying random scores have the squared perturbation in Section 10.2. Section 37.9 tracks the corresponding change of the trace.

**NUMERICAL · Reflection of the query.** A check of the next-slot variance in `code/extension_grid.py` originally failed with an out-of-bounds index at the reflected offset $-1$. In the $3k$-element list the two labels $-k$ and $2k$ are both absent from all real cells but only the former is stored. Both have vacancy 1 and zero incidence, so the reflected query can use the first entry for the missing last one. Reflection then passed on every listed grid. The direct integer histograms use masks and need no wraparound.

**NUMERICAL · Matrix normalization.** In Section C.1, replacing the full rank-one update by half of it in the separate inverse defining $S$ gave $-0.2482128927979$ on the $n=8$ board, against $0.0480834034984$ from Section 23. Restoring the full update gave $0.0480834034984$. In the integer implementation a proposed multiplier of $-4$ in place of $-2$ for the pair sums doubled the last three terms of the eight-term rule. At $m=4$ the total would be $-2.30559181570694$, against $0.02707441428331$ with the corrected multiplier. The diagnostic is in `data/pilot-checks.txt`. The comparisons on several boards and on the integration grids use `data/quadrature-grid.txt` and `data/quadrature-sample.txt`.

**NUMERICAL · Axes of arrays.** The first evaluation of a crossing integral used a transpose of all axes of a polynomial coefficient array. This also reversed the two sample axes. For the ordinary diagonal it gave $6.7690810136$ for the row integral. Moving just the coefficient axis to the front gave $0.2115337817$, consistent after division by two with the independent finite differences in `data/four-slopes.txt`. The rejected value is in `data/four-axis-attempt.txt` and can be regenerated with `code/four_slopes.py --axis-test` and the library argument in the command guide.

**NUMERICAL · Bias in extrapolation.** The average of two grid fits in `data/correction-predictions.txt` gave $\gamma\simeq0.042765199624$. The upper limit $0.04276519953773$ from the later calculation in Appendix C is smaller. Both fits missed that interval. A difference of about $10^{-10}$ matters here because the difference between the two fitted values was itself only about $10^{-10}$.

**NUMERICAL · Inversion of group moments.** An early device implementation of the last triangular inversion in Section 39.11 failed with a memory access error at $k=12$. That attempt produced no result for use here. The version in `code/spectrum.py` moves this step to the host and checks divisibility before removing any powers of two. The separate test in `data/spectrum-test.txt` checks agreement at 12 with a full enumeration of the orders.


**NUMERICAL · Period eight at small sizes.** The filter (242n) removes every lower-order term from its asymptotic expansion. At 34 and 36 its values were respectively above 770 and below $-1561$, against limiting values in $(-54,-53)$ and $(-14,-13)$. The exact calculations in `data/eighth-counts36.txt` therefore fail as estimates of those limits. Taking five differences and multiplying the log residual by the sixth power of the size leaves a large finite-size error here.

**HEURISTIC · What the fits can say.** Agreement of several fitting windows does not supply a certified number of digits. The forecasts of Section 12 use exact counts as inputs, and their residuals measure finite-size agreement. The sign predictions in Section 32 are eventual. Using the observed signs as a proof at all untested sizes would need an additional uniform bound.

**HEURISTIC · Reading note.** An [unnumbered discussion of computing the queens constant](https://pieceofdiy.com/blog/2026-10-06-computing-the-queens-constant/) was a source of numerical ideas. No theorem or bound is taken from that discussion. Numbered outside results used for comparisons and method credits are identified at their points of use.

### D.5. Scope of the recurrence test

**PROVED · A limitation of the finite list.** The polynomial test in Sections 35.8 and 35.17 cannot rule out every finite-order recurrence from twelve distinct frequencies alone. For example the product of the twelve factors $x-\rho\lambda$ for the eight frequencies in Section 35.8 and the four new ones in (242k) is a nonzero degree-twelve polynomial satisfying exactly the twelve required root conditions. Satisfying the root conditions alone gives no recurrence.

**HEURISTIC · Why a longer cycle is insufficient.** One possible route to excluding all finite orders would be to prove that infinitely many different frequencies have nonzero coefficients. An alternating cycle like (226) of length $2m$ suggests a denominator $m$. But a denominator allowed in a summation bound need not occur after the signed terms are added. At higher orders the remaining equations after removing private coordinates may contain overlapping cycles. An argument treating the cycles as disjoint misses the integer relations at vertices they share and gives no exhaustion like (225). I obtained no sign or noncancellation argument for that approach beyond the proved cases. Even after order six in Section 35.17, the existence of a polynomial recurrence is open here.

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
Necessity follows by iterating the recurrence. Sufficiency follows by reducing the congruence modulo each $2^i$, giving an integral value at every stage, then choosing any even $Y_i$ and using the differences to obtain the other columns. Thus for the face velocities $c_0=n$, $h_i=0$ a simultaneous translation needs step divisible by $2^{m+1}$ even on this lattice. The corresponding closed limiting faces meet the real region, since $c_i=n/2^i$ and $Y_i=n$ give columns in $[0,2n]$. The unbounded denominators are therefore a feature of the tests. They are necessary divisors of steps for the **translation method** at these faces. A denominator by itself gives no lower bound on the period of the sum after cancellation. For $m=2$ the system is $\mathcal G$ of Section 35.14, and proving the period-eight contribution in (242a) required three more types, the multiplicity calculation, and a noncancellation test.

### D.6. Penalty comparisons and tail probabilities

**PROVED · Small counterexamples.** The block comparisons of Section 13.7 do not imply that every upper tail of the number of colliding pairs decreases. Take the four values $0,1,3,4$ and step $v=1$. In blocks of lengths 3 and 1, two hits would require three equal differences in the long block, hence three consecutive increasing values. There are none. In blocks of lengths 2 and 2, the two possible orders of the two blocks $(0,1)$ and $(3,4)$ give two hits. These are the only ways to get two, since a hit in a length-two block needs two consecutive values in increasing order.

Even for primitive directions on a complete board, take $n=9$, $(u,v)=(5,3)$ and $(5,4)$. There are four disjoint row pairs and a remaining row. For $v=3$ the value paths each have length three in vertices, so at most three vertex-disjoint edges can be used. For $v=4$ the four paths have sizes $3,2,2,2$. A matching of size four needs one edge in each. There are two choices on the three-vertex path, one on each of the others. Assign the four resulting directed edges bijectively to the four row pairs and place the last value in the remaining row. This gives $2\cdot4!=48$ permutations with four hits, against zero for $v=3$.

**NUMERICAL.** The rows in `data/direction-penalties.txt` for zero through four hits are $(258048,89856,13824,1152,0)$ and $(274080,77712,10224,816,48)$, with the first trailing zero supplied. Even though the second direction has more permutations with no hits and the polynomial comparison is strict throughout $[0,1)$, the cumulative comparison through three hits fails.

**NUMERICAL · Cost of large integer products.** The first degree-5,056 trial used the earlier implementation with four threads, without `--scaled`. It was stopped before reporting its first extrapolation. Its initial log is `data/edge5056-stopped.txt`. The shorter factorial representation of Section 35.26 reduced the cost of trial generation. It is confined to generating inputs, so the exact check is unchanged.


### D.7. Growth and reduction

**PROVED · Missing a witness.** For the exchange test in (416) it would be wrong to treat all failures by prescribing only that the marked cell is present. The two extra labels may be occupied by other marked cells or by additional cells. For instance at size three take $p=(2,1,0)$ with scores $4,1,-2$. Row 2 tests the high label $2\cdot3-2=4$ occupied by row 0. Row 0 is itself blocked by the low label $2\cdot2-3=1$ occupied by row 1, with high label 6 vacant. With rows 2 and 0 selected the first witness is already marked. With just row 2 selected it is an additional cell. Insisting that the witnesses be new in every term would omit the former possibility. Section 43.3 forms the union before extracting its components.

**PROVED · Alternating terms.** For the lower tail one could try to insert a negative parameter directly in the positive factorial expansion. Relative errors on the separate terms need not bound the error on their sum. For the deterministic variable $n$ with expansion $(1-x)^n$ at $0<x<1$, the sum of absolute terms is $(1+x)^n$, exponentially larger at fixed $x$. Even for $x=1/\sqrt n$ their ratio is at least $\exp(2\sqrt n)$, by integrating $2/(1-x^2)\ge2$. Sections 37 and 43 use a positive expansion for the complementary count.

**PROVED · Failure of a simple extremal construction.** For the upper endpoint in (446) with $m$ even, the construction for $2j<m$ would give $a=0$ at $2j=m$. Then $A_m=0$ is not a permissible distance. Replacing it by 1 without further changes gives a repeated entry when $m\ge2$. The exceptional assignments in Section 43.8 preserve both the positive distances and the required overlap, with a genuine loss at $m=2$.
