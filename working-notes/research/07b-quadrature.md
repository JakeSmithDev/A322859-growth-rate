### 7.4. No constant-order error from discretizing the exponent

**PROVED.** Define the finite exponent
$$
 V_n=-1-\frac1n\left(\sum_i\log A_i+\sum_j\log B_j+\sum_s\log h_s\right).
\tag{27}
$$
Then $n(V_n-V)\to0$.

First, a one-dimensional Lipschitz function $U$ on a fixed interval can be approximated by piecewise affine functions in both supremum norm and total variation of the difference. Here variation is the supremum over finite partitions of the sum of absolute consecutive increments. To prove the assertion use dyadic piecewise linear interpolants $U_j$ and their piecewise constant slopes $l_j$. These slopes are bounded by the Lipschitz constant. For $j\ge i$, the average of $l_j$ on each interval of level $i$ is $l_i$, giving $\|l_j-l_i\|_2^2=\|l_j\|_2^2-\|l_i\|_2^2$. Thus the norms squared increase to a finite limit and the slopes are Cauchy in $L^2$. The variation of $U_j-U_i$ is at most the integral of $|l_j-l_i|$, at most the square root of the interval length times $\|l_j-l_i\|_2$. On every fixed partition take $j\to\infty$ using uniform convergence of $U_j$. Taking the supremum then proves the assertion.

Midpoint integration with mesh $1/n$ has error at most the variation divided by $n$, by bounding each cell error by its length times its oscillation and summing. For a fixed piecewise affine function the error is $O(n^{-2})$, since only intervals containing a breakpoint can contribute and each costs at most its Lipschitz constant times $1/n^2$. The approximation just proved thus gives $o(1/n)$ for any Lipschitz function. The same bound holds for the midpoint product grid applied to $G=A(x)B(y)H(2y-x)$. Indeed replace each factor by a fixed piecewise affine approximant. In either coordinate, the errors of the products can be made arbitrarily small in variation, uniformly in the other coordinate. This follows by telescoping the product and using
$$
 \operatorname{Var}(UV)\le\|U\|_\infty\operatorname{Var}(V)
                          +\|V\|_\infty\operatorname{Var}(U),
$$
obtained by splitting each increment of $UV$, and the fact that monotone affine substitution does not increase total variation on a subinterval. Each approximating slice has boundedly many breakpoints and is piecewise polynomial with bounded first and second derivatives on its pieces, uniformly over the other coordinate. On cells without breaks the linear term about the midpoint integrates to zero and the bounded second derivative costs $O(n^{-3})$ per cell. Cells with breaks cost $O(n^{-2})$ each and are bounded in number. For the product rule first take the error in one coordinate at all fixed values of the other and then in the other coordinate, interchanging an integral and a finite sum. This proves the stated $o(1/n)$ error.

Now evaluate the grid version of (18) using the three *sampled* factors, before correction. The preceding midpoint estimates give $V+o(1/n)$, since the factors and their logarithms are Lipschitz. At the *corrected* factors the grid dual (18) equals (27) because the board mass is 1 and vacancy mass 2. The two evaluations differ by $O(n^{-2})$. To see this directly apply the identity (19) on the grid to the exactly feasible corrected density $np_{ij}$ with vacancies $h_s$, using the sampled weights on the right. All differences in its two $d$ terms are $O(1/n)$ by (26), all second arguments are bounded below, and the total measures of the domains are 1 and 3. Thus (19) bounds the gap by $O(n^{-2})$. This proves the claim.

**PROVED · Stress test.** A mere $O(1/n)$ comparison between the discrete and continuous exponents could change a proposed constant or even produce different constants along the two parities. The midpoint estimate and the quadratic gap in (19) are both necessary for the argument above. The mesh $s_k=(k+1/2)/n$ aligns all three coordinates exactly.
