### 44.9. The whole interval and exponential tilting

**PROVED · The two endpoints.** Both rates in (472) are finite on all of $[0,1]$ at every $0\le x\le1$. To attain $T(p)=1$ in the variational problem, use distance $d=x-t$ and let $G$ have the following uniform conditional rows. For $d>0$ place $y$ in $[2-x,2]$, for $d<0$ in $[0,1-x]$. Ignore empty groups. The first marginal $r$ of the bits is the indicator of the union of these two intervals up to null sets. Targets $y+d$ in the column interval lie in the same union. The separate target densities are bounded by 1, since the two row lengths are respectively $x,1-x$ and the row heights $1/x,1/(1-x)$. Their target ranges are disjoint. Hence all unused columns have vacant targets in the product law, giving $T(p)=1$.

For zero begin with $x=1$. On $0\le d=1-t\le1$, $0\le y\le2-d$ put
$$
                G(1-d,y)=\max\{d,|y-1|,|y+d-1|\}
\tag{476}
$$
and use zero elsewhere. In $v=y-1$ the intervals $[-1,-d],[-d,0],[0,1-d]$ give row integral $2\int_d^1 u\,du+d^2=1$. The sum of the start and target densities is exactly 1 on $[0,2]$. To verify this take the planar hexagon
$$
         \mathcal P=\{(a,b): |a|,|b|,|a+b|\le1\}
$$
with density $R(a,b)=\max(|a|,|b|,|a+b|)$ relative to $da\,db$. By the row computation and simultaneous negation, the marginal of $a$ is 1 on $[-1,1]$. The marginal of $b$ is therefore 1 by interchange. On $a>0$ put $a=d,b=y-1$, and on $a<0$ put $a=-d,b=y+d-1$. Both have unit absolute Jacobian, both use (476), and together their $b$ marginals give the desired sum translated by 1. Thus we can take the target bit to be the complement of the start bit on $[0,2]$ and both zero outside. This gives $T(p)=0$.

For general $x$, use the positive distances on $[0,2x]$ and the negative distances on $[2x,2]$. For a group of distances of length $h>0$, scale the $d,y$ coordinates of (476) by $h$, divide its density by $h$, and translate the column interval to the specified one. For negative distances also reflect both endpoints in the midpoint of that interval and use $-d$ in place of $d$. The unit row integral and endpoint sum 1 are preserved, and the two intervals are disjoint up to endpoints. All trial densities have finite entropy for fixed $x$, and $J$ is finite by Section 37.5. Mixture gives the full interval, and no values outside it are possible since $\int_0^2(1-r)=1$. The rate is continuous there. Indeed convexity gives continuity in the interior by bounding secant slopes between outer secants on compact subintervals, and at each endpoint the chord joining the endpoints gives the upper limit while lower semicontinuity gives the lower one.

**PROVED · The tilted law.** For any real $\lambda$ let
$$
       K(\lambda)=\lim_{k\to\infty}
          k^{-1}\log\mathbb E_l e^{\lambda X_i}
           =\max_{0\le z\le1}\{\lambda z-I_{l,x}(z)\}.
\tag{477}
$$
The limit and equality follow from the closed-interval and open-neighborhood proof for the continuous weighting in Section 44.8. The maximizing pair $G,p$ for $\mathcal L_l+\lambda T$ is unique by strict concavity. Denote its value of $T$ by $z_\lambda$. Then at almost every $0<y<2$ all four bit probabilities are positive and
$$
             \frac{p_{00}(y)p_{11}(y)}{p_{01}(y)p_{10}(y)}
                     = e^\lambda .
\tag{478}
$$

Here are the details of positivity. In each argument mix the proposed maximizing pair with a fraction $\eta$ of the uniform-board product pair from Section 44.4. All concave terms of (475), including $J$ when present, contribute at least their linear interpolation. Any gain above that interpolation divided by $\eta$ tending to infinity contradicts maximality at finite $\lambda$.

In the conditional entropy term a contribution for a fixed value of $C$ is $-\sum_b\varphi(p_{Cb})+\varphi(p_{C0}+p_{C1})$. Its gain over interpolation is nonnegative pointwise. If the total for this class is positive and a conditional symbol of positive trial probability is missing, the missing symbol contributes $-\eta p^0_{Cb}\log\eta$ to the gain, while the term with the positive total contributes only $O_y(\eta)$ by differentiability there. The remaining individual symbol gains are nonnegative. Thus such missing symbols can occur only on a null set. Indeed a pointwise divergence to positive infinity of the nonnegative gain divided by $\eta$ on a set of positive measure would force unbounded integrals, by first truncating at each fixed height and using bounded convergence for the truncations on that set.

This establishes $b(z)>0$ almost everywhere on the interior of the attainable score interval $[x-1,x+2]$. At each argument some start class has positive probability and the trial assigns positive mass to a one of the target bit with that class. Outside the column interval the start is necessarily absent for both laws. In the column interval the trial gives both start states equal weight. The trial also has positive target vacancy throughout. The term $-\varphi(1-r)$ alone excludes $r=1$ on any positive-measure subset of $(0,2)$ by the same missing-mass inequality.

For positivity of $G$, use the pointwise concavity of $-G\log(G/b)$ on the board. At $G=0$ with $b>0$, mixing gives gain $-\eta G^0\log\eta+O_{t,y}(\eta)$, by expanding the logs at the positive denominator. The preimage on the rectangle of an exceptional null set for $b$ has area zero by the score substitution. Hence $G>0$ almost everywhere and $r>0$ almost everywhere inside the column interval by integration. Both start states there now have positive mass, so the conditional test above gives all four probabilities.

Keeping $G$ fixed leaves both bit marginals fixed. On any measurable subset where each entry of $p$ is at least $1/j$, add the same small number to $p_{00},p_{11}$ and subtract it from $p_{01},p_{10}$. The two signs are allowed, derivatives are bounded for changes below $1/(2j)$ in magnitude, and no marginal changes. The derivative of entropy plus the tilt must integrate to zero on every such subset. It is $\log(p_{01}p_{10}/(p_{00}p_{11}))+\lambda$. Taking the positive and negative sets and then all $j$ proves (478). In particular $0<z_\lambda<1$ because $p_{00}$ and $p_{01}$ are positive and sum to $1-r$.

**PROVED · All thresholds.** The map $\lambda\mapsto z_\lambda$ is continuous and strictly increasing from 0 to 1. For continuity any limit point of maximizers for parameters tending to $\lambda$ maximizes at $\lambda$ by compactness and continuity, hence equals $z_\lambda$. Comparing the two maximizing inequalities at ordered parameters and adding gives monotonicity. At equality the maximizing pair for one parameter is also maximizing for the other since the tilt contributions differ by a constant at the common $z$. This contradicts (478). Comparing with the finite-rate endpoints in (477) gives the two limits as $\lambda\to\pm\infty$.

The difference quotient of $K$ over two parameters lies between their $z_\lambda$ values by testing each maximizer at both parameters. Thus $K'=z_\lambda$. For $0<z<1$ the unique inverse parameter $\lambda(z)$ is continuous by strict increase and the endpoint limits. Equation (477) gives a supporting line of slope $\lambda(z)$ to $I_{l,x}$ at $z$. Bounding a secant slope by the two supporting slopes now gives
$$
             I_{l,x}'(z)=\lambda(z),\qquad
             I_{l,x}(z)=\lambda(z)z-K(\lambda(z)).
\tag{479}
$$
In particular the one-sided derivatives tend to the respective infinities at the endpoints. For $0<z<v_l(x)$ the exact exponential rate of $\Pr_l(X_i/k\le z)$ is $-I_{l,x}(z)$, by the closed upper bound and the open lower bound up to $z$, using continuity and decrease. For $v_l(x)<z<1$ the same holds with $\ge$ by increase. Conditioning on either such tail forces the board and two-bit law toward the unique maximizing pair at the threshold. In fact after excluding any open neighborhood of that pair the closed tail has strictly smaller maximum by compactness, uniqueness and strict monotonicity. The tilted law in (477) concentrates exponentially in the same sense at its own maximizing pair by the interval weighting argument.

**PROVED · Stress test.** Dropping the term $-\varphi(1-r)$ in (475) would add a spurious $\int\varphi(b)$ in the zero-choice calculation, where $b=1-r$ on the column interval and the conditional entropy is zero. The full expression cancels both terms. This check also isolates the strictly concave term needed when the start marginal changes.
