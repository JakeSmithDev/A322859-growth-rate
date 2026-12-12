## 17. The determinant has no first-order parity term

**PROVED.** We prove the second line of (75) for all $n$. No finite polynomial verification is needed. In (52), the term $\|P\|_F^2$ equals $\int g^2+O(n^{-2})$. Indeed the leading term from (80) is the midpoint sum of $g^2$, with $O(n^{-2})$ error by the piecewise slice bounds of Section 16. The term linear in $\lambda$ contains a columnwise alternating sum of $g^2 J_e$, whose weighted size is $O(1/n)$ by bounded variation. All remaining terms are uniformly $O(n^{-2})$ after averaging.

### 17.1. The three blocks of score overlaps

**PROVED.** Use the smaller real matrix $M=H-EE^\top+zz^\top$ of (52). Label a row by $x=x_i$ and its sign $\chi_i$, a column by $y=y_j$ without a sign. We claim that entries of $n(M-I)$ have the form
$$
 F_0+\lambda F_{1,e}+O(n^{-2}),
\tag{81}
$$
uniformly. Here $F_0$ is independent of $e$ and invariant under simultaneous reversal of all row signs. The bounded function $F_{1,e}$ changes sign under this reversal. For fixed signs $F_0$ is Lipschitz and continuously differentiable on finitely many pieces cut out by linear inequalities, with derivatives extending from each piece to its closure. The function $F_{1,e}$ is bounded and piecewise Lipschitz. Values on a separating line may be specified separately. We give the kernels and check these statements.

For $n(H-I+zz^\top)$ the row-row and column-column kernels are both $1/2$. The row-column entry is $g(x,y)-1/2+\lambda\chi_i g(x,y)J_e(x,y)+O(n^{-2})$ by (80). For the subtracted part $nEE^\top$ use the following rules. The products of $g$ below are evaluated only on the common domain of the two cells. At a domain endpoint use their values from inside the board.

* For two rows $x,x'$ with opposite signs the entry vanishes. For equal signs put $y'=y+(x'-x)/2$. The leading term is $\int g(x,y)g(x',y')\,dy$ over $0\le y,y'\le1$. The coefficient of $\lambda$ is obtained by multiplying the integrand by $\chi_i(J_e(x,y)+J_e(x',y'))$. Indeed the equal-score equation requires the stated shift. It is an integer number of grid steps by equal parity, so both endpoints are grid boundaries. Use the piecewise midpoint estimate of Section 16 on the leading term and the bounded variation estimate on the coefficient of $\lambda$.

* For two columns $y,y'$ put $x'=x+2(y'-y)$. The leading term is $\int g(x,y)g(x',y')\,dx$ on $0\le x,x'\le1$. The shift is an even number of grid steps, so the endpoints are grid boundaries and the signs of the two row indices coincide. The coefficient from (80) in the sum is alternating over the successive row indices. Its average is $O(1/n)$ by the same pairing argument, so we take the coefficient of $\lambda$ in (81) to be zero here.

* For a row $x$ and column $y$ set $x'=x+2(y-z')$, with integration variable $z'$. Write
$$
 a'=y+(x-1)/2,\quad b'=y+x/2,\quad
 a=\max(0,a'),\quad b=\min(1,b'),\qquad
 U(z')=g(x,z')g(x',y).
$$
  The leading term is $\int_a^b U(z')\,dz'$. The coefficient of $\lambda$ is
$$
 \chi_i\left(
 \int_a^b U(z')\{J_e(x,z')+J_e(x',y)\}\,dz'
 +{\bf1}_{b'<1}U(b)-e\,{\bf1}_{a'>0}U(a)\right).
\tag{82}
$$
  In fact the summation is over $z'=y_l$ and the second row index is $i+2(j-l)$, which has sign $\chi_i$. This gives the integral part in (82) from (80). For the leading term the samples at a clipped end 0 or 1 have half-mesh offset. At an interior upper end $nb'=j+i/2+3/4$, the distance back to a sample in units of $1/n$ is $1/4$ for even $i$ and $3/4$ otherwise. At an interior lower end $na'=j+(i-n)/2+3/4$, the distance to the next sample is $3/4$ for $i-n$ even and $1/4$ otherwise. Formula (77) gives exactly the two endpoint terms.

In these calculations the sum for a leading product has $O(n^{-2})$ error after its endpoint terms are included. The correction integrands have uniformly bounded variation because a fixed finite number of integrand pieces have bounded derivatives or bounded Lipschitz constants. This proves the uniform error in (81). To check regularity of the kernels, the integration limits and all breakpoints of the integrands in the integration variable are affine functions of the external variables on finitely many pieces. Partition according to their order and include any breaks independent of the integration variable. Integrating on each resulting subinterval preserves piecewise Lipschitz continuity by comparing the common interval and endpoint changes. The leading integrands are continuous, so their integrated values are globally Lipschitz. On each order region differentiation of the integrals, as in Section 16.1, gives continuously extending one-sided partial derivatives. The same assertions hold after restricting the two arguments of a kernel to a single variable, using the restriction of the integrand on any identically coincident boundary.

### 17.2. Cancellation in the determinant expansion

**PROVED.** We need the following summation rule for one variable. For a bounded Lipschitz function with a bounded number of continuously differentiable pieces whose derivatives have a common modulus of continuity on each closed piece,
$$
 \begin{aligned}
 \frac1n\sum_i U(x_i)&=\int_0^1 U+o(1/n),\\
 \frac1n\sum_i\chi_i U(x_i)
   &=\frac{U(0)-e\,U(1)}{2n}+o(1/n).
 \end{aligned}
\tag{83}
$$
These errors are uniform for slices with common bounds and a common bound on the number of pieces. For the first formula integrate the linear approximation at each midpoint. The slope term integrates to zero, the remainder on smooth cells is the modulus of continuity of the derivative at $1/n$ times $O(n^{-2})$ per cell, and cells meeting a break cost $O(n^{-2})$ each. For the second formula pair indices $2j,2j+1$. Each difference is minus the integral of $U'$ over the middle half of the corresponding interval of length $2/n$. This differs from minus half the integral over the full pair by at most the oscillation of $U'$ on that interval times $2/n$. The bounded number of pairs with breaks cost $O(1/n)$ each before dividing the whole sum by $n$. Thus the sum of paired terms before division is $(U(0)-U(1))/2+o(1)$. If $n$ is odd the remaining term tends to $U(1)$. This proves (83).

For a row with specified sign $\tau$, use the half-sum of the first expression in (83) and $\tau$ times the second. Thus each row summation restricted to its sign has integral weight $1/2$ and an endpoint term proportional to $\tau/n$. A column uses just the first rule. For any fixed number of variables, applying these rules successively yields the product integral and the sum of its single endpoint corrections, up to $o(1/n)$. To justify this without extra differentiability of intermediate integrals, telescope the product of summation operators minus the product of integrals, keeping each other variable fixed when applying (83). The remaining operations on the error have norm at most one. In the terms already multiplied by $1/n$ the remaining sums can be replaced by integrals with error $o(1)$ by continuity and the mesh bound. This uses the uniform slice estimates verified above.

Write $F_n(i,j)=n(M-I)_{ij}$ with indices running through both types. The determinant is
$$
 \det M=\sum_{k\ge0}\frac1{k!n^k}
 \sum_{i_1,\ldots,i_k}\det(F_n(i_a,i_b))_{a,b\le k}.
\tag{84}
$$
The empty term is 1. Expanding in columns with the identity makes a sum of principal minors. Distinct ordered lists count each such minor $k!$ times, and repeated indices give zero, proving (84) even when the sum is continued past $2n$.

Fix $k$ and expand (81) in the rows of the small determinant. The leading term is the determinant of $F_0$. For fixed types and signs it has the slice properties of (83) by finite multiplication and addition. Endpoint corrections in the corresponding product rule vanish after summing over all row signs. Indeed their sign reverses under simultaneous sign reversal while the leading determinant stays unchanged. The term linear in $\lambda$ is a sum of determinants with one row from $F_{1,e}$, hence odd under the same reversal. For this term only convergence of the sums to their integrals is needed, which follows from the bounded piecewise description and the boundary-box estimate in Section 11. When the same variable occurs in both arguments of an entry use its stated diagonal restriction. The integrals of the linear terms thus cancel as well. Higher terms are $O_k(n^{-2})$. This proves that the $k$-th term differs from its limit by $o(1/n)$ along both parities and the limit is common.

Here are uniform bounds justifying the sum at that accuracy. The determinant of a matrix is at most the product of its row norms in absolute value. Indeed subtract orthogonal projections onto successive earlier rows, operations preserving the determinant and decreasing the norms. Dependent rows give zero. For orthogonal rows the claim follows by taking the determinant of the matrix times its transpose. If all entries have modulus at most $B$, this gives $k^{k/2}B^k$. A uniform entry change of at most $\epsilon'$ changes the determinant by at most $k\, k^{k/2} B^{k-1}\epsilon'$ by replacing one row at a time and using a common bound $B$ for the old and new entries.

In (81) replacing $F_n$ by $F_0$ costs $O(1/n)$ per entry. Comparing the leading sums with their integrals also costs $O(1/n)$ per coordinate for a bounded Lipschitz slice, with the bound multiplied by the sup norm plus Lipschitz constant of the slice. This follows by comparing intervals of mesh $1/n$ or $2/n$, including the endpoint discrepancies. In each coordinate a change by $h$ changes the entries of the leading determinant by at most a fixed constant times $|h|$. Applying the determinant bounds, telescoping over $k$ variables and counting at most $3^k$ choices of ordered types and signs gives a bound on $n$ times the term error of the form
$$
 (1+k)^2 B_1^k k^{k/2}/k!
$$
for a fixed $B_1$ and $k\ge1$. It is summable because $k!\ge (k/e_{\rm nat})^k$ from the log integral in Section 1, where $e_{\rm nat}=\exp(1)$. Splitting at any fixed large index and bounding the rest by this summable tail proves that the full determinant differs from its limit by $o(1/n)$. This limit is positive by (49), (52) and the squared norm limit. Taking the logarithm and using (52) proves the second line of (75).

**PROVED · Stress test.** The off-diagonal row-column overlap has genuine quarter-mesh corrections in (82). Ignoring them would leave an $O(1/n)$ ambiguity in the determinant. Their odd sign is the reason they disappear at first order, and the summable bound in (84) prevents a growing number of small minors from restoring that error.
