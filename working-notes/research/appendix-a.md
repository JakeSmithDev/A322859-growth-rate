## Appendix A. A second rational witness

**PROVED · Finite arithmetic lemma.** Write $b_i^d(t)=\binom di t^i(1-t)^{d-i}$. Take four degree-12 polynomials $A_0,B_0,L,M$ in this basis. Their coefficients, in increasing order of $i$, are the four columns below divided by $10^{10}$. Use the two panels $B_0(z),B_0(2-z)$ for the column factor at $z=2y$, and $L,M,L^*$ for the score function $H_0$, as in Section 6.4. Write $\widehat B_0(y)$ for this column factor.

```text
9388922478  13573320330  10000000000  5396671668
9673043553  14280504818   9469004784  5330595580
9925284960  14991565939   8951817356  5275691661
10135804707 15692357146   8455804114  5232447919
10294976609 16366141152   7987037193  5201260657
10394428623 16994389984   7549770506  5182425242
10428304074 17558369552   7146247442  5176125695
10394428623 18041246727   6776966938  5182425242
10294976609 18430793758   6441198550  5201260657
10135804707 18720486083   6137393043  5232447919
9925284960  18909206784   5863537685  5275691661
9673043553  19000287666   5617395147  5330595580
9388922478  19000287659   5396671668  5396671668
```

These coefficients give $0.938<A_0<1.043$, $1.357<\widehat B_0<1.901$, $0.517<H_0\le1$. For $G_0=A_0\widehat B_0 H_0(2y-x)$, both marginal errors and $H_0+TG_0-1$ have sup norm at most $10^{-9}$.

Here is exact arithmetic for the last assertion. Reversal reverses a coefficient list, and the coefficient in position $m$ of a product of degrees $r,s$ is
$$
 \sum_{i+j=m}p_i q_j\binom ri\binom sj\big/\binom{r+s}m
$$
by multiplying basis functions. To compute $[p,q]$ from Section 6.4 for degree $d=12$, initialize a zero list of length $2d+2$. For every $0\le r,s\le d$ put $m=r+s$ and add to position $2d-m$ the number
$$
 \frac{\binom dr\binom ds}{\binom{2d+1}{m+1}}
 \sum_{i=0}^r\sum_{j=0}^s
 \frac{p_i q_{d-s+j}\binom ri\binom sj}{(m+1)\binom m{i+j}}.
\tag{A.1}
$$
Indeed with $x=(1-t)u$, expanding $(t+(1-t)(1-u))^{d-i}$ gives
$p((1-t)u)=\sum_r b_r^d(1-t)\sum_{i\le r}p_i b_i^r(u)$. Reflecting this identity gives the analogous expansion of $q(t+(1-t)u)$ with $q_{d-s+j}$. Multiply, insert $dx=(1-t)du$ and integrate in $u$. The identity $\int_0^1u^a(1-u)^bdu=a!b!/(a+b+1)!$ follows by integrating $u^a$ by parts $b$ times, starting with the case $b=0$. This proves (A.1).

For complete reproducibility the following operations specify every remaining finite comparison. Addition of equal-degree lists is coordinatewise, adding 1 adds it in every position, and $S$ averages a list with its reversal. Compute the four degree-37 lists
$$
\begin{aligned}
 U_1&=A_0 S([B_0,L]^*+[M,B_0]),\\
 U_2&=B_0([A_0,M^*]^*+[L^*,A_0]),\\
 U_3&=L(1+[B_0,A_0]^*/2),\\
 U_4&=M(1+S([A_0,B_0])) .
\end{aligned}
$$
By Section 6.4 these give the two marginals and the two distinct score panels of $H_0+TG_0$. In each list take the maximum of $|U_j[i]-1|$ over $0\le i\le37$. Multiply by $10^{12}$ and round up by integer division. The resulting upper bounds are $67,414,136,38$, respectively. Since the basis is nonnegative and sums to one, each gives the corresponding uniform bound in units of $10^{-12}$.

**NUMERICAL · Rational cross-check.** The arithmetic (A.1) and the four maxima were evaluated with `code/seed.py` using only integers and fractions. The exact input is `data/bernstein.txt` and the complete output is `data/seed.txt`. This second check is independent of the degree-18 range calculation in Section 6.



