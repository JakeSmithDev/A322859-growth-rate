### Reading the proof

**PROVED · The rate.** Section 2 gives every vacant score an owner, so two clocks govern each alternative cell. Sections 3 to 5 build a weighted random placement and count its completions. Neither bound requires knowing the optimizer. Section 36 gives a sharp power for an inequality valid from size 2 on.

**NUMERICAL · The digits.** Section 6 starts with a Newton solve. Run `python code/edge.py` to check the digits from a stored trial using the Python standard library. Section 6.6 and Appendix A justify the checks.

**PROVED · A series from scratch.** Sections 33 and 34 start at the uniform density. Formula (200) gives rational coefficients with a geometric tail bound. For general primitive pairs the rate is computable in time polynomial in the precision and the bit lengths of the two coefficients.

**PROVED · The leading constant.** Sections 7 to 11 prove $P_n/\rho^n\to C>0$ by canceling repeats in (34). Section 12 gives independent integer counts and fits. Sections 37, 38 and 41 find the largest and smallest summands for all sufficiently large sizes.

**PROVED · Parity.** Section 15 evaluates $C$. Sections 16 to 21 prove a positive difference between the first log corrections. For $e=(-1)^n$, Sections 26 to 31 give
$$
 \log\frac{P_n}{C\rho^n}=
 \frac{c_e}n+\frac{a_e}{n^2}+
 \frac{b_e+\Delta_4\cos(\pi n/2)/2}{n^3}+O(n^{-4}).
$$
See (74) for $c_+-c_-$ and (153) for the period-four component. Section 32 gives eventual bounds using only counts. Section 35 finds the period-six term at order five. Appendix C certifies individual corrections.

**PROVED · Related questions.** Sections 13, 14, 22 and 42 treat $up(i)-vi$, with least first-order period $uv$ for positive coprime coefficients. Sections 24 and 25 give a Poisson threshold for changing slopes. Sections 39 and 40 count collisions from zero to the unrestricted mean. Appendix B covers local probabilities, a normal limit and deviations of the empirical measure.
