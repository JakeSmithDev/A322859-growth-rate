## 34. Computing a rate in time polynomial in the input length

**PROVED · Theorem.** Given coprime positive integers $u,v$ and an integer precision $p\ge1$, one can compute rational endpoints enclosing $\exp V_{u,v}$ of distance at most $10^{-p}$ in a number of bit operations polynomial in
$$
 p+\log(1+u)+\log(1+v).
\tag{212}
$$
In particular one need not make a separate panel for each integer up to the larger coefficient. The operation count is a polynomial existence bound. The algorithm tests its own error and uses no unspecified constants as inputs. The proof uses the exponential formula, the positive optimizer and the analytic estimates of Sections 33.1 and 33.2. It does not use the finite inequalities (209) or any numerical claim about convergence.

### 34.1. How many pieces are needed?

**PROVED.** Exchange the coordinates if needed to arrange $u\ge v$. Say a knot has height at most $h$ if it has the form $a u+b v$ with integers $|a|+|b|\le h$. On their individual intervals in the coordinates of (201), the coefficients in (202) have the following bounds.

| Functions | Degree on each piece | Height of all knots |
|:--|:--|:--|
| $A_j,B_j$ | $2j$ | $2j+1$ |
| $H_j$, $j\ge1$ | $2j-1$ | $2j$ |

The functions are continuous, including at the internal joins. Products take the union of knots and add degrees. In a convolution the only new possible interior knots are sums of one knot from each argument including the endpoints, with the corresponding signs for reflected arguments. Indeed integration of $P(x)Q(t-x)$ splits at constants and at $t$ minus constants. Their relative order changes only at the asserted sums. Integration of a product of degrees $d,e$ gives degree at most $d+e+1$ in $t$ after substituting the affine endpoints. Continuity follows by bounding the part due to each moving endpoint by its displacement times the common bound on the product, and using uniform continuity on pieces for the rest.

Induct on $j$. For the integral in $D_{j-1-l}$ the two input heights add to at most $2(j-1-l)+2$, and the degree after integration is at most $2(j-1-l)+1$. Multiplication by $H_l$ and summation give the score bounds. In a marginal integral involving $H_l$ for $l\ge1$, the height is at most $2(j-l)+1+2l$ and the degree at most $2(j-l)+(2l-1)+1$. The integral of $B_j$ against $H_0$ is constant and brings no new knots. The products in the last columns of (202) preserve the claimed bounds. These arguments also cover the first step since $A_0,B_0$ are constant with endpoint heights at most 1. This proves the table. In particular the union of knots up to order $N$ has size $O((N+1)^2)$ by counting integer pairs.

Here is the jump calculation used to implement the convolutions. For a compactly supported piecewise polynomial $P$, at each knot $a$ write its right polynomial minus its left polynomial as $\sum_i p_{ai}(x-a)^i$, including the jumps against the exterior zero polynomial. Then, up to endpoint conventions,
$$
 P(x)=\sum_{a,i}p_{ai}\mathbf1_{x\ge a}(x-a)^i .
$$
Indeed the polynomials telescope on each piece. Reflection $P(-x)$ replaces $a$ by $-a$ and $p_{ai}$ by $(-1)^{i+1}p_{ai}$. Convolution of the indicated basis functions for $a,i$ and $b,j$ gives
$$
 \mathbf1_{t\ge a+b}\frac{i!j!}{(i+j+1)!}(t-a-b)^{i+j+1}
\tag{213}
$$
by the factorial integral in Appendix A. The integration is over $a\le x\le t-b$ even though the individual basis functions are unbounded on the line. In (202) reflect $A$ for $D$, neither argument for $C$, and $H$ for $R$. In the last case use $H(Y-X)=H(-(X-Y))$. This sign is essential.

### 34.2. Analytic continuation with a rational change of variable

**PROVED · Near zero, uniformly.** With $W=G-1$, use the iteration
$$
 W\longmapsto \Pi\{W-\log(1+W)+K^*\log(1-z K(1+W))\}
\tag{214}
$$
on the zero-marginal sup ball $\|W\|_\infty\le1/16$. For $|z|\le1/128$ it moves zero by at most $4/127$. Its Lipschitz constant is at most
$4(1/15+16/(2048-17))<0.31$
by the two log derivatives. The image lies inside the ball since $4/127+0.31/16<1/16$. Uniform contraction and (211) give an analytic solution. The logs of $G,H$ have sup bounds $1/15,17/(2048-17)$ by the series. The unnormalized row and column logs in the construction after (211) therefore have norms below $0.08,0.16$ respectively. The mean of the row exponential differs from 1 by less than $0.08/(1-0.08)$ by the geometric series, so normalization is valid throughout. The three factors are bounded and bounded away from zero in modulus by uniform constants. They are positive for real $z$ and have coefficients (202). For $u\ge256$ this disk reaches twice the required distance $1/u$. The same estimates hold at the edge by uniform convergence in (214).

**PROVED · Along the remaining real intervals.** There are only finitely many pairs with $u<256$. For each pair and real $0<z\le1/u$ the equations are precisely those for the continuum parameters $u'=1/z$, $v'=v/(uz)$, after rescaling all three stretched intervals by $1/(uz)$. Indeed the score integral for those parameters equals $z K G$ at the rescaled score. Both parameters are at least 1, so Section 13.4 supplies a unique positive solution after normalization. At zero use the constant solution.

At a real solution (205) satisfies (206) with $c=1/\max G$ and $M=1/\min G+z/\min H$. The second term in its quadratic form is nonnegative. By (207) this derivative has a bounded inverse on continuous functions in the sup norm. At a center $z_0$ hold that inverse fixed. In a small complex sup ball around the solution and for $z$ close to $z_0$, both log arguments stay close to their positive central functions. The derivative (205) after projection differs from its central value by at most a constant times the radius plus a constant times $|z-z_0|$, by subtracting the two reciprocals and using the positive lower bounds. Choose both small enough that the iteration subtracting the inverse applied to the residual has Lipschitz constant at most $1/2$. Its movement at the center is $O(|z-z_0|)$ by the log series, so after shrinking the parameter disk this is at most half the ball radius. As in (210)–(211) there is a local analytic solution. The product factors are analytic locally by the two marginal means of the log difference and nonvanishing of the row normalization near its positive central mean.

On the real part of the required segment the solutions are positive for sufficiently small disks and hence agree by uniqueness. The intersection of any two overlapping such disks contains a real interval of agreement, since the centers are on the segment. The local power series coincide on this overlap by agreement of derivatives and continuation as in (211). Use finitely many smaller disks covering the segment with their closures in these disks. The resulting neighborhood contains every point within some positive distance of the segment. Otherwise a sequence outside the neighborhood with distance tending to zero would have a limit point on the segment by compactness. We have proved bounded analyticity on such a neighborhood, separately for each of the finitely many pairs.

**PROVED · Polynomial reparametrization.** For $k\ge1$ use
$$
 h_k=\sum_{j=1}^k 1/j,\qquad
 z_k(w)=\frac{1}{u h_k}\sum_{j=1}^k \frac{w^j}{j}.
\tag{215}
$$
It has $z_k(0)=0,z_k(1)=1/u$. The entire disk $|w|\le1+1/k$ goes within distance $8/(u h_k)$ of $[0,1/u]$. To prove this first use $w=r e^{\mathrm i t}$ with $0\le r\le1$ and $0<t\le\pi$, the other cases following by conjugation or direct evaluation. For $m=\min(k,\lfloor1/t\rfloor)$ the real part of the sum through $m$ lies in $[0,h_k]$ since $jt\le1$. Its imaginary part has magnitude at most $mt\le1$. Any sum of successive phases has modulus at most $1/\sin(t/2)\le\pi/t$ by the geometric sum and concavity of sine on $[0,\pi/2]$. If $m<k$, write the remaining decreasing weights $r^j/j$ as sums of consecutive differences, using zero as the weight after the last index. The remainder is bounded by $\pi/((m+1)t)\le\pi$. For $1<r\le1+1/k$, comparing with $r=1$ adds at most $e$ because $(r^j-1)/j\le (r-1)r^{j-1}\le e/k$. Division by $u h_k$ proves the assertion.

Since $h_k\ge\log(k+1)$ by integration, some fixed power of two $k$ works for each small pair. For $u\ge256$ take $k=1$ by (214). Thus there are absolute $C<\infty$, $0<\theta<1$ and $k_0<\infty$ with the following property. For each primitive pair there is a power of two $k\le k_0$ such that truncating each factor in (201) after substitution of (215) through degree $N$ in $w$ and evaluating at 1 gives error at most $C\theta^N$ in sup norm. Indeed use (211) on a circle of radius $1+1/(2k)$ and sum the tails. Take the worst bounds for the finite exceptional set and the common bounds from (214). The exact positive factors at the target have uniform upper and positive lower bounds by the same division into cases. Only terms through order $N$ in (202) are needed because $z_k$ has no constant coefficient.

### 34.3. A stopping rule and its cost

**PROVED · Test the equations after substitution.** Starting at $N=4$, double $N$ until a trial succeeds. At each $N$ try $k=1$. If $N\ge4p$, also try powers of two up to $N$. For each pair $(N,k)$ form the three rational trials of Section 34.2 by truncating in $w$ and substituting 1. Verify continuity and the outer vacancy endpoints, then verify positivity, compute bounds for all three residuals, and apply (56d). If that test applies and the two rational rate endpoints differ by at most $10^{-p}$, return them. Failure to certify any required inequality just rejects the trial.

We explain how to implement this rule on arbitrary integer knot intervals. Multiplication of functions needs just the sorted union of the knots. For each of the three residuals compute the appropriate convolution by (213) on its full required interval. In order, these convolutions use $B$ with reflected $H$, $A$ with $H$, and reflected $A$ with $B$. Divide respectively by $u,v,uv$ and add one to the last. Multiply by $A,B,H$ respectively and subtract one. These are exactly the three errors in (56c). No uniform panel size enters (56d), since its proof uses the error bounds, piecewise derivatives and cancellation at continuous joins.

For a polynomial on $[a,b]$ substitute $a+(b-a)t$, $0\le t\le1$. Compute its shifted cosine coefficients $c_i$ as in Section 6.6. Use $\sum |c_i|$ as the bound for a residual. For a factor use $c_0-\sum_{i>0}|c_i|$ as the lower bound if this is at least $1/N$. Otherwise take the smallest of its values at $t=j/L$, $0\le j\le L$, minus $s/L$ with
$$
 s=2\sum_{i\ge1} i^2 |c_i|,\qquad L=(2N+1)^4 .
$$
Here the factor degrees are at most $2N$. This is a lower bound by the derivative estimate of Section 6.6. For a log derivative use $s$ divided by the interval length and a positive lower bound, with the additional multiplier $v$ or $u$ on the two coordinate families.

For a polynomial with sup norm $U$, the cosine coefficients have magnitude at most $2U$ by integrating against $1,\cos(i\theta)$ on $[0,\pi]$. Orthogonality follows by the cosine addition formula and integration of each nonzero frequency. Thus $s=O(N^3)$ for bounded trials. For the good choice $k\le k_0$ the trials are uniformly bounded and have positive minima bounded away from zero for all sufficiently large $N$ by Section 34.2. Then $s/L=O(1/N)$ and the computed factor bounds are at least $1/N$. The log derivative bounds cost at most $O((u+v)N^4)$ since all nonempty knot intervals have length at least 1. The residuals in sup norm are $O(\theta^N)$ by splitting the products, since all normalized integrals have operator norm at most 1 on a product in sup norm. Their degrees are at most $6N+1$, so their computed bounds are $O(N\theta^N)$. In particular the two repair inequalities hold eventually. Formula (56d) then gives rate interval width bounded by a constant times
$$
 (1+u+v)^3 (1+N)^7\theta^N .
$$
Indeed $1/m_G\le N^3$, $1/m_H\le N$, and the corner reciprocal stays bounded by the true uniform lower bounds and convergence. This upper estimate eventually guarantees the small log radius as well. Since $(1+N)^7(\sqrt\theta)^N$ is bounded (its successive ratios tend to $\sqrt\theta<1$), a constant times (212) suffices for the final $N$, including doubling, $N\ge4p$ and $N\ge k_0$. The algorithm has no need to know this constant.

**PROVED · Bit lengths.** We give details because using symbolic coefficients with large input integers could otherwise hide exponential cost. In (202) one may implement each convolution by ordinary integration after splitting at the knots. Endpoints are integers or affine functions of slope $1$ or $-1$ with integer intercepts. The operations on powers are integer additions and multiplications, with divisions by $u,v$ and by integers at most $2N+2$ in an integration. Substituting a shifted local coordinate changes no denominator.

To bound the number of integrations in any one expanded product term, count one for each of $K,R,C$ in (202), including the integration of $B_j$ against 1. For $j>0$ the numbers for $H_j,B_j,A_j$ are respectively at most $4j-3,4j-2,4j-1$ and at order zero they are zero. Indeed $H_j$ costs at most $4(j-1)+1$ by the sum of its input orders. Every positive-order term forming $B_j$ contains $H_l$ with $l\ge1$, saving at least three, and uses one more integration. The same bound holds for $A_j$ when $l\ge1$. Its other terms integrate a positive-order $B$ coefficient, saving at least two and costing one. This proves the count by induction. Thus every resulting denominator divides
$$
 \big(uv(2N+2)!\big)^{4N} .
$$
The bound concerns the expanded formula, while the implementation stores each lower-order array only once.

For sizes of numerators, use the sum of absolute ordinary coefficients on each local piece. Under multiplication it is at most the product of the two bounds by expansion. Shifting by a constant of magnitude at most $2(u+v)$ multiplies the bound by at most $(1+2(u+v))^{2N+2}$ by the binomial formula. Each integrated product uses a bounded number of such substitutions, divisions by positive integers and a polynomial number of sums over subintervals and order splits. In an expanded term every multiplication in (202) can be attached to the integral being used, with only a bounded number at that node. Thus the bound on a piece is at most
$$
 \big\{(N+1)^c(1+2(u+v))^{c(N+1)}\big\}^{4N+1}
$$
for an absolute constant $c$. To see the contribution of sums explicitly, view an expanded term as an ordered tree with at most $4N$ integration nodes and bounded arity. Each node has at most a fixed power of $N+1$ choices of input orders and subintervals. The tree shapes can be encoded by the arities in preorder, a bounded number of choices per node including the leaves. Products of the local factors just estimated and this count give the displayed bound after increasing $c$. Taking logs and including the denominator gives polynomial bit length. The implementation by jumps introduces only integer shifts, factorials of order $O(N)$ and their reciprocals in (213), giving the same polynomial bit conclusion. To see this also for intermediate sums, the normalized integration weights in (213) have denominators dividing $(2N+2)!$ for the coefficient construction, and its partial sums obey the same absolute bounds with factorial factors.

In (215) one can use a denominator dividing $u\,k!h_k$ for each coefficient, an integer since $k!h_k$ is integral. Its $N$th power suffices after composition through order $N$. The coefficients of $z_k$ are nonnegative with sum at most one, so coefficient sums are bounded by one for each power. The final residual products and integrations have only a fixed number of factors of degree $O(N)$ and the same types of operations. The cosine conversions require powers of 4 and binomial coefficients of order $O(N)$. The test grid adds denominators of at most $L^{2N}$. Thus these steps still have polynomial bit length. All arrays, cut lists, degree loops, order splits and trial lists have polynomial size. Long multiplication and long division take polynomially many bit operations by going through the digit pairs and possible quotient positions. Reduced fractions can use the Euclidean algorithm since every two remainder steps reduce the larger positive entry by at least half. These facts prove (212).

### 34.4. Tests on small and large coefficients

**NUMERICAL.** The trial generator is `code/series.py`, the search is `code/series_eval.py`, and the independent arithmetic check of the trial files is `code/series_check.py`. The first two use exact rational polynomials from `python-flint`. The verifier uses standard-library integers and fractions. The examples in `data/series-examples.json` were generated for a target width of $10^{-10}$, with output in `data/series-examples.txt`. The separate check in `data/series-check.txt` gave the following intervals, here enlarged outwards.

| $(u,v)$ | Order | Pieces for $A,B,H$ | Rate interval |
|:--|--:|:--|:--|
| $(1,1)$ | 64 | $1,1,2$ | $[0.65545318586834,0.65545318586836]$ |
| $(2,1)$ | 32 | $1,2,3$ | $[0.78469005456066,0.78469005456148]$ |
| $(3,2)$ | 32 | $2,3,5$ | $[0.86850075101116,0.86850075101117]$ |
| $(39,17)$ | 8 | $5,13,17$ | $[0.98902566346402,0.98902566346406]$ |

For $(1234567891234567,891234567891011)$ the order was 4, with $5,5,9$ pieces. The interval was $[0.99999999999999969245,0.99999999999999969246]$. Each of these examples passed with $k=1$. For the main pair at order 24 we also tested $k=2,4$. Both gave wider intervals containing the independently certified value, as recorded in `data/series-maps-check.txt`. At order 56 the main pair with $k=1$ passed the residual check with interval
$$
 [0.784690054561067457641289,\ 0.784690054561067457641320] .
$$
See `data/series56-check.txt`. This last test evaluates the corner of the series of factors. Formula (200) instead truncates the scalar series after taking its formal reciprocal.

**PROVED · Stress test.** Two potential problems with (212) are the number of knots and the cost of finding a good map. Treating a long interval as a collection of unit intervals would lose polynomial dependence on the bit lengths. The height bound and (213) avoid that enumeration. Small slope cases might have very small analytic neighborhoods. The finite search in Section 34.3 eventually includes a good map for every one of these cases and verifies its answer without assuming a radius. The division into $u<256$ and $u\ge256$ is what makes that eventual inclusion uniform in the input. No claim of a practical worst-case time constant follows.
