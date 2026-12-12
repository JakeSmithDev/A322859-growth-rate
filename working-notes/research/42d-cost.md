### 42.5. Computing the prefactor and oscillations in polynomial time

**PROVED · Theorem.** The precision bound (212) applies also to $C_{u,v}$, both $D_x,D_y$ in (103), and the integrals for the oscillations $T_2,T_3$ in (239). More explicitly, rational enclosures of width $10^{-p}$ for all these numbers can be computed with bit cost polynomial in
$$
                     p+\log(1+u)+\log(1+v).
\tag{411}
$$
For either $T_2$ or $T_3$ evaluated at a given $n$, include also $\log(1+n)$ in (411). No list of length $uv$ is needed. This is a complexity result for absolute error. The construction below uses a polynomial approximation to the log determinant. The smaller determinants of Sections 15 and 42.4 are useful for actual computations at small slopes.

**PROVED · Controlling endpoint evaluations.** Work in the coordinates $X=vx,Y=uy,s=Y-X$ of Section 33.1, with the unit board probability measure and score measure $ds$. For this proof write $A_*,B_*,H_*$ for the exact positive factors of $g$, with row factor of mean 1. By Sections 13 and 14, $1/4\le H_*\le1$. The column equation then gives $1\le B_*\le4$, and the row equation gives $1/4\le A_*\le4$. We will use the coarse bound $g\le16$.

Take the trials $A,B,H$ of Section 34, with $G=ABH$ in board coordinates. Require
$$
 \begin{gathered}
 1/8\le A,B,H\le8,\quad \epsilon\le\eta,\qquad
 \eta=\frac{10^{-p-20}}{u+v},\\
 1024\left(\frac9{m_G}+\frac{(u+v)(1+3/u)^2}{m_H}\right)\epsilon^2
                         \le\eta^2 ,
 \qquad m_G=1/512,\quad m_H=1/8,
 \end{gathered}
\tag{412}
$$
where $\epsilon$ bounds the three residuals of (56c). The row factor still has mean 1 by (202) and the substitution (215). Use the lower test grid of Section 34.3 for both bounds on each factor, adding the derivative allowance for the upper test. The good map there has sup errors tending geometrically to zero and the grid allowance tends uniformly to zero. The computed residual bounds are $O(N\theta^N)$ with $\theta<1$. Thus the same doubling search succeeds for $N$ bounded by a constant times (411), since all extra factors outside the geometric decay are bounded by fixed powers of $N+1$ and $u+v$. This uses the same absorption of a polynomial into a geometric bound as in Section 34.3. In particular the search needs no prior knowledge of $\theta$.

The repair inequalities in (56d) hold by (412). Its quadratic term bounds the dual gap by the repair and (19). Since the trial and exact density and vacancy are at most 512, the second derivative argument of (62) gives
$$
                    \|G-g\|_2,\ \|H-H_*\|_2\le\eta .
$$
For a function of the score the board $L^2$ norm is at most the score $L^2$ norm since $T_{u,v}1\le1$. With $F=AB$ and $F_*=A_*B_*$ use
$H(F-F_*)=G-g-F_*(H-H_*)$.
It follows that $\|F-F_*\|_2\le8(1+16)\eta=136\eta$. Taking the integral in the row coordinate gives $\|B-B_*\|_2\le136\eta$ by Cauchy–Schwarz. Taking the other marginal gives
$$
 \|A-A_*\|_2\le 8(136+4\cdot136)\eta=5440\eta ,
$$
since $\int B\ge1/8$ in its probability measure and $|\int(B-B_*)|\le136\eta$.

The score equation has residual $H(1+T_{u,v}F)-1$. Subtract the exact equation, use $H_*\le1$ and divide by $1+T_{u,v}F\ge1$. Splitting $F-F_*$ and integrating in the row coordinate for the change in $A$, the column coordinate for that in $B$, gives
$$
 \|H-H_*\|_\infty
     \le\epsilon+8\|A-A_*\|_1/u+4\|B-B_*\|_1/v
     \le44065\eta .
$$
In the row equation subtract the two products, leaving $A-A_*$ multiplied by the exact row integral of $B_*H_*$, hence by $1/A_*$. Since $A\le8$, this gives
$$
 \|A-A_*\|_\infty\le4\{\epsilon+8(8\cdot136+4\cdot44065)\eta\}
                  \le 6\cdot10^6\eta .
$$
The column equation gives the same bound with 5440 instead of 136 inside the braces, at most $8\cdot10^6\eta$. Thus, including all boundary values by continuity, telescoping the product with two factors bounded by 8 gives
$$
                 \|G-g\|_\infty\le \sigma=10^9\eta .
\tag{413}
$$

**PROVED · The traces to compute.** Use the three types of augmented perturbation kernels of Section 42.1, before eliminating scores, now with $G$ in place of $g$. Call each such kernel $K'$ and use multiplicities $1,u-1,v-1$ respectively. They are symmetric in the measures $dX/v,dY/u,ds$. The one common block has trace 1 from the two constant diagonal kernels, the others trace zero, in the quadrature matrices of that section. For $j\ge2$ let $\tau_j$ be the sum with those multiplicities of the integrals of the cyclic products of $j$ entries of $K'$. An integral includes summation over the vertex types. These are the limiting traces of powers since each is a fixed product on bounded rectangles with finitely many affine cuts. A pair of independent arguments is used even at $j=2$.

For every pair the bounds proved for the true density in Section 42.4 give lower eigenvalue bound $0.09$ in (63) and squared Frobenius norm below 6 for its perturbation from identity, for all large $n$. The replacement and grouping there work equally for (412), using $\|G-g\|_2\le\eta$. In particular the total change has Frobenius norm at most $\sqrt6\eta+o(1)$, the log determinant changes by at most $90\eta+o(1)$, and $\int G^2$ differs from $\int g^2$ by at most $3\eta$ by the same norm bound. For the modified perturbation, all eigenvalues $x$ therefore lie in $[-0.92,3]$ with $\sum x^2<9$ for large $n$.

For an integer $L\ge0$ use the rational polynomial
$$
 P_L(x)=x-\frac{x^2}{4}\int_0^1 t
             \sum_{i=0}^L\left(1-\frac{1+tx}{4}\right)^i\,dt
       =x+\sum_{j=2}^{L+2}p_j x^j .
$$
By integration $\log(1+x)=x-x^2\int_0^1t/(1+tx)\,dt$. On the indicated interval $0.08\le1+tx\le4$, so the geometric remainder gives
$$
 |\log(1+x)-P_L(x)|\le \frac{x^2}{2\cdot0.08}(49/50)^{L+1}.
$$
Apply this to every eigenvalue, take the trace limits, and use (52). We obtain
$$
 \left|\log C_{u,v}-
   \frac{\log2-\int G^2-1-\sum_{j=2}^{L+2}p_j\tau_j}{2}\right|
               \le47\eta+29(49/50)^{L+1}.
\tag{414}
$$
The factor $x^2$ in the remainder is essential. Bounding the error by the same constant at each eigenvalue would incur an unbounded dimension factor.

Take $L$ large enough that $60(49/50)^{L+1}<10^{-p-4}$. Increasing $L$ by one until this rational test succeeds costs $O(p+1)$ trials by geometric decay. Use the odd series of Section 6.4 at $1/3$ to enclose $\log 2$ within $10^{-p-4}$. Formula (414) gives a log interval of width below $10^{-p-3}$, which may be intersected with $[0,1/2]$ by (398). On this interval the exponential has derivative at most 2 by its series. Enclose each endpoint exponential using the series through degree $s$ with $2/(s+1)!<10^{-p-3}$, since the remaining terms are bounded by this number by their ratios. Such $s=O(p+1)$ suffice since $(s+1)!\ge2^s$. This gives the desired rational interval for $C_{u,v}$.

**PROVED · Controlling the number of pieces.** The possible grid sizes in (66) or Section 42.4 grow at least linearly with $u$. Here instead multiply the full-interval kernels. Put $D=2N+1$, with $N$ the series order in (412). For an integer $c$ say its height is at most $h$ if $c=a u+b v$ for some integers $|a|+|b|\le h$ as in Section 34.1. Adding or subtracting numbers adds their height bounds. For every block of the kernel of $(K')^j$, in stretched coordinates $x',y'$ for its two arguments, we claim the only cuts needed are of the forms
$$
 \begin{array}{ll}
        y'=\pm x'+c, & c\text{ of height at most }jD,\\
        2x'=c,\quad 2y'=c, & c\text{ of height at most }j(j+1)D .
 \end{array}
\tag{415}
$$
On each open piece the total degree is at most $6Nj+j-1$. We only need these kernels almost everywhere. At $j=1$ use the knots and degrees of Section 34.1. For each incidence pick any two of $X,Y,s$ as arguments. The third is a signed sum of the two. Testing it for membership in its interval or between two of its knots gives exactly a mixed cut with integer intercept, while testing either original argument gives an axis cut. Constants and scalar weights need no additional tests.

Multiply on the right by a single $K'$. To integrate in a common argument $z$, sort the endpoints and cuts in that variable. Apart from the tests independent of $z$ these cuts are of the forms
$$
  z=\pm x'+c_1,\qquad z=\pm y'+c_2,\qquad z=c_3/2
$$
with heights at most $jD,D,j(j+1)D$ respectively. Coincident lines as functions are kept only once. On every open region where their order is fixed, the integral is a sum of polynomial antiderivatives at these affine endpoints, using the weight $1/v,1/u$ or 1 for that variable. Its degree bound increases by at most $6N+1$. The ordering tests between the first two classes give mixed cuts with integer intercept of height at most $(j+1)D$. Opposite signs in a single class can give an axis cut with right side of height at most $2jD$. Comparing a line with a constant gives an axis cut of the allowed form as well. Its right side has height at most $j(j+1)D+2jD\le(j+1)(j+2)D$, even for a constant and a line both from the old kernel. Tests independent of $z$ already have the required bounds. This proves (415) by induction. In particular the mixed cuts keep **integer** intercepts. A cut on an axis can have a half-integer intercept, but no repeated division by two occurs.

There are at most $(2h+1)^2$ candidate integers of height at most $h$. Construct the complete list of candidate cuts in (415) at each step, and remove duplicates by rational comparisons. To enumerate its open regions in the rectangle, project all line intersections, vertical cuts and intersections with the box onto the first axis. Between successive projected values the lines are in fixed order. Use a midpoint on this axis and then midpoints between successive lines in the rectangle there. This enumerates a polynomial number of test points and meets each open region, since a region is described by strict linear inequalities and its projection has nonempty interior. Store a polynomial by the list of signs of the original cuts, ignoring any duplicates. The auxiliary vertical lines used only in enumerating the regions need not be stored as cuts. At a test point use the sorted intervals for $z$ above and their midpoints to read the input polynomials. Their identities stay fixed throughout that region since any change would require a change of order or of an independent test. The antiderivative calculation therefore gives the polynomial for the whole region. The number of powers, cuts, points, intervals and monomials is polynomial in $L+N$.

Compute $\tau_j$ by pairing the kernel at power $j-1$ with the transposed single kernel, integrating the product on the rectangle. For this last calculation use the vertical subdivision itself, first integrating between the lines and then between two projected values. This also computes $\int G^2$ in the row-column rectangle with the two probability weights. No diagonal of a discontinuous two-variable kernel needs a selected version in these integrations.

**PROVED · Oscillations.** Use (104), first replacing $g$ by $G$ throughout and then truncating the inverse series. In sup norm $S_z$ has norm one and $S_z^*$ norm at most $0.735$ by Sections 13–14. Each changes by at most $\sigma$ in operator norm by (413) and the integration masses. Thus $S_z^* S_z$ changes by at most $2\sigma$, by splitting the product, and both products have norm at most $3/4$. The inverses have norm at most 4 by the geometric series and their difference has norm at most $32\sigma$ by the inverse difference identity. Both endpoint functions have sup norms at most 17 and change by at most $\sigma$. Splitting the three factors in (104), and using integration length $u+v$, gives error at most
$$
         (u+v)(2\cdot17\cdot4+17^2\cdot32)\sigma
                                  <10^4(u+v)\sigma .
$$
Retaining powers 0 through $l$ adds at most $1200(u+v)(3/4)^{l+1}$ by the same geometric bound. Increase $l$ from zero until this is at most $10^{-p-3}$. The number of trials is $O(p+1+\log(u+v))$. The sum is evaluated by alternating applications of the single kernels and their transposes to a one-variable piecewise polynomial. Its initial knots have height at most $D+1$ by (104), since one coordinate is fixed at an endpoint. Each integration adds at most $D$ to this height. Indeed in the integration variable there are constant cuts and cuts at the other argument plus or minus an integer, possibly with the sign of that argument reversed. For any one incidence all of the latter cuts have the same sign by $s=Y-X$. Order changes therefore require just adding or subtracting one of the intercepts to or from a constant cut. The degree increases by at most $6N+1$. Integrate the final product against the left endpoint factor piece by piece.

For the integrals of four or six factors in (239) use (413) in the products, with values taken from inside the board at endpoints. Each interval has length at most one. A change in a single integral is at most $6\cdot17^5\sigma$ by telescoping. Each translated or fixed argument meets only polynomially many panel boundaries, determined by rational linear equations. When an argument is constant on a knot, the two values agree. Thus integrate the products by splitting this one interval and using monomial integrals. The coefficients $\cos(2\pi j/3)$ and $\sin(2\pi j/3)/\sqrt3$ are rational by their three values. Use (241) and the sign sum in Section 35.11 with integer division, so evaluation uses the two possible sizes $N_r$ and their multiplicities. Even summing both orientations, the error is below $10^8(u+v)\sigma$, using the multipliers of (239). These error allowances give widths below $10^{-p}$ by (412)–(413).

**PROVED · Bit costs and stress test.** Here are bounds for the extra rational operations. The polynomials of the trial have polynomial bit length by Section 34.3. Converting their local powers to global ones uses shifts of size at most $u+v$ and binomial coefficients of order $O(N)$. There are only polynomially many input coefficients, so the product of their denominators, including all single kernel and endpoint coefficients, still has polynomial bit length. Call this product $M$. Let $s_0$ be an integer polynomial upper bound for all degrees used, for example $100(N+1)(L+l+10)$. At one more kernel application the polynomials are multiplied by one input with denominator dividing $M$, and integrated with weights having denominator dividing $uv$. The integration of powers contributes divisors of $s_0!$. Substitution of affine boundaries in (415) has denominator dividing $2^{s_0}$, with denominators at most 4 for individual endpoints from line intersections in the final vertical subdivision. Indeed nonvertical lines have slopes $0,\pm1$ and half-integer intercepts. For the final oscillatory integrals at fixed or translated points the slopes and intercepts in stretched coordinates have denominators dividing $6uv$, and the breakpoints obtained by dividing by any nonzero slope have denominators dividing $(6uv)^2$, since the varying board coordinate has slope 1 before stretching. Hence one may use the common factor
$$
              M\,uv\,s_0!\,(12uv)^{2s_0}
$$
per input or integration, with a polynomial number of such factors. It suffices also for sums, since each denominator divides a common power. Intersections and samples used only for selecting an ordering are rational arithmetic of bounded depth on the integers in (415).

For magnitudes, multiplication bounds the sum of absolute polynomial coefficients by the product of the two such sums. A substitution by an affine expression whose coefficient sum is at most $b$ costs at most $(1+b)^{s_0}$ by the binomial theorem. All the affine expressions above have coefficient sums bounded by a fixed polynomial in $u+v+N+L+l+1$ by the height bounds. Summing over the intervals and types costs only a polynomial factor per step. Since each iteration multiplies by one original kernel, the logarithms of these bounds add over a polynomial number of steps. The scalar polynomial $P_L$ uses only binomial coefficients of order at most $L$, powers of 4 and integrals of monomials of degree at most $L+1$. The multiplicities enter the trace as integers with $O(\log(1+u+v))$ bits. The final sums, log and exponential bounds thus have polynomial bit length too, using the same integer arithmetic as in Section 34.3. This proves (411).

Two issues could cause exponential growth with the bit length of the pair. Retaining a separate determinant for every residue would use at least $u$ blocks on large slopes. The multiplicities of Section 42.1 allow just three calculations. Also, iterating integrations with arbitrary rational cuts might keep creating new denominators. The unit slopes of the mixed cuts and the quadratic height allowance on the axes in (415) prevent that increase. Controlling just the degree of the trial would miss both issues.
