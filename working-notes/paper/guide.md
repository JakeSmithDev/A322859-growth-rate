### Reading the proof

**PROVED · The rate.** Section 2 gives every vacant score an owner, so two clocks govern each alternative cell. Sections 3 to 5 build a weighted random placement and count its completions. Neither bound requires knowing the optimizer. Section 36 gives a sharp power for an inequality valid from size 2 on.

**NUMERICAL · The digits.** Section 6 starts with a Newton solve. Run `python code/edge.py` to check the digits from a stored trial using the Python standard library. Sections 6.6–7 and Appendix A justify the checks. The integral correction in (21c) gives 256 places. Sections 35.24–27 use longer intervals to exclude recurrences with small coefficients.

**PROVED · A series from scratch.** Sections 33 and 34 start at the uniform density. Formula (200) gives rational coefficients with a geometric tail bound. For general primitive pairs the rate and, by Section 42.5, the leading constant are computable in time polynomial in the precision and the bit lengths of the two coefficients.

**PROVED · The leading constant.** Sections 7 to 11 prove $P_n/\rho^n\to C>0$ by canceling repeats in (34). Section 12 gives independent integer counts and fits. Sections 37.5–11 compute the probability for just one parity to succeed and the exponential loss from conditioning the other parity on that success. Sections 37, 38 and 41 find the largest and smallest summands for all sufficiently large sizes. Sections 38.14–21 give the limiting distribution of a summand under uniform and validity-weighted sampling, including the limiting total variation distance.

**PROVED · Available choices.** Sections 37.12–18 study extensions of one successful parity. At a board size of $2k$ the fraction of unused columns available at the next slot tends to $1/A(1)$ from (274z). The count has a normal limit and its zeros correspond to Skolem pairings.

**PROVED · Insertion and deletion.** Section 43 considers a complete valid permutation. Append the next largest value and optionally exchange it with a previous one. Equations (418)–(420) identify $\rho$ as the ratio of the limiting insertion and deletion probabilities. Section 43.7 gives a geometric law for the number of consecutive deletions, and (446) gives every possible number of legal insertions.

**PROVED · Patterns of scores.** Section 44 counts permutations under restrictions on the frequencies of neighboring occupied scores and on the columns assigned to each class. Equations (472)–(479) give the large deviation cost of leaving a specified fraction of columns available. Section 44.10 computes the cost as that fraction decreases to zero.


**PROVED · Parity.** Section 15 evaluates $C$. Sections 16 to 21 prove a positive difference between the first log corrections. For $e=(-1)^n$, Sections 26 to 31 give
$$
 \log\frac{P_n}{C\rho^n}=
 \frac{c_e}n+\frac{a_e}{n^2}+
 \frac{b_e+\Delta_4\cos(\pi n/2)/2}{n^3}+O(n^{-4}).
$$
See (74) and (153) for the amplitudes and Appendix C for their certificates. Section 32 bounds the rate using counts. Section 35 finds periods six and eight at orders five and six.

**PROVED · Testing independence.** Appendix B.6–13 shows exactly how many specified score indicators can be treated as independent. Total variation tends to zero exactly for samples of size $o(n)$. Relative probabilities of central vacancy patterns can differ by a fixed factor already at $\lfloor\sqrt n\rfloor$. Equation (B.33) gives the first covariance, whose sign can depend on the two parities.


**PROVED · Related questions.** Sections 13, 14, 22 and 42 treat $up(i)-vi$, with least first-order period $uv$ for positive coprime coefficients. Sections 24 and 25 give a Poisson threshold for changing slopes. Sections 39 and 40 count collisions from zero to the unrestricted mean. Appendix B covers local probabilities, a normal limit and deviations of the empirical measure.
