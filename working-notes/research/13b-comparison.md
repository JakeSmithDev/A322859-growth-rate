### 13.4. Comparing two slopes

**PROVED · Ordering theorem.** Among positive primitive pairs ordered as $u\ge v$, a coordinatewise increase, strict in at least one coordinate, strictly increases the exponential rate. Thus the three smallest rates in order occur at $(1,1)$, $(2,1)$ and $(3,1)$. Indeed deleting $(1,1)$ leaves only pairs at least $(2,1)$ coordinatewise. With $(2,1)$ deleted as well, coprimality excludes $(2,2)$ and every remaining pair is at least $(3,1)$.

For the comparison let $\mathcal V(u,v)$ denote the continuum supremum in (53) for real $u,v\ge1$. This interpolation must be distinguished from the discrete problem. For example, multiplying both integer coefficients by two preserves the discrete probability but strictly increases $\mathcal V$. At a primitive pair $\mathcal V=V_{u,v}$.

There are positive continuous optimizing factors $A,B,H$ on the corresponding intervals, with $g=A B H(uy-vx)$ and $H=1-T_{u,v}g$. Both $A(x)$ and $B(x)$ are symmetric about $1/2$ and strictly increasing from $0$ to $1/2$. The score density $f=1-H$ is symmetric about $(u-v)/2$ and strictly increasing from $-v$ to $(u-v)/2$. In particular the uniqueness of the maximum occupied fraction for A322859 at $1/2$ requires no polynomial check. For $a=\log A,b=\log B$ we have
$$
 v\,\partial_v\mathcal V=\int_0^1 a-a(1)>0,\qquad
 u\,\partial_u\mathcal V=\int_0^1 b-b(1)>0 .
\tag{56a}
$$
At a boundary use a one-sided derivative. The order assertion follows by increasing one coordinate at a time, using continuity and the mean value theorem on each segment.

**PROVED · Existence by an integral bound.** We give a proof valid even at $u=v=1$. Use a density $g_0$ bounded above and below by positive constants with uniform marginals and $h_0=1-T_{u,v}g_0$ bounded below by a positive constant. For $\max(u,v)>1$ the uniform choice works, and for $(1,1)$ use the polynomial in Section 13.1. Perform the updates of Section 7.2 with score $uy-vx$, with the gauge $\int\log A=0$ at the end of every round. The decrease proof holds since each scalar minimization is unchanged. All factors are continuous and positive, and $H\le1$.

At every stage (19), with total mass $u+v$, gives
$$
 \iint d(g_0,G)+\int d(h_0,H)
 \le D_{\rm initial}-\Phi_{u,v}(g_0),\qquad G=A B H(uy-vx).
$$
For $m_0\le p\le M_0$ with $m_0>0$, and $q>0$, one has
$m_0(-\log q)_+\le d(p,q)+C_0$ with $C_0$ independent of $q$. For $q\le1$ drop the positive term $q$ and bound $p\log p-p$ below on the compact interval. For $q>1$ use $d\ge0$. Thus both $\int|\log H|$ and $\iint(-\log G)_+$ are bounded by a constant $K$ throughout. At the start of a round $\int\log B=\iint\log G-\int(T_{u,v}1)\log H\ge-K$.

After any complete round $B$ equals the reciprocal of $\int A(x) H_{\rm old}(uy-vx)\,dx$, since the normalization rescales the two factors reciprocally. The geometric mean bound gives $B(y)\le e^{K/v}$ using $\int\log A=0$. This also bounds the initial $B=1$. Before normalization the next row update satisfies
$$
 e^{-K/v}\le A'(x)\le e^{K+K/u}.
$$
For the upper bound take the geometric mean of $B(y)H(uy-vx)$ and substitute $s=uy-vx$ in the log vacancy term. In both uses the geometric mean bound follows by integrating $\log t\le t-1$ at the ratio of a function to its positive mean. The unnormalized column update likewise has a positive lower bound from the upper bound on $A'$ and a finite upper bound from the lower bound on $A'$ and $\int|\log H|\le K$. Consequently the score update has a positive lower bound, since $T_{u,v}1\le1$. The normalizing factor lies between the bounds on $A'$.

Now the square decrease estimate, marginal error bounds and Cauchy estimates in Section 7.2 apply. A score integral in the row or column equation has multiplier $1/u$ or $1/v$, respectively. The Hessian estimate (23) uses only the positive lower bounds on $H,G$ along the log segments, which hold by the factor bounds and $T_{u,v}1\le1$. The two terms for the sup norm of a change in $T_{u,v}(AB)$ have multipliers $1/u,1/v$. These bounds prove uniform convergence of the three factors by that proof. They also give Lipschitz continuity by the interpolation argument of Section 13.2, which needs only finite constants and $u,v>0$. This proves existence and uniqueness of the optimizing density by (19). If two factorizations have the same $G$ they have the same $H$, so $A_1(x)/A_2(x)=B_2(y)/B_1(y)$ everywhere and both ratios are constant. Thus the normalized factors are unique too.

**PROVED · Why the profiles are strictly monotone.** Put $p=v/2,q=u/2$ and interchange coordinates if necessary so $p\le q$. Center the axes. Extend
$$
 U(t)=A(1/2+t/v),\qquad W(t)=B(1/2+t/u)
$$
by zero outside $[-p,p]$ and $[-q,q]$. Write $F(t)=1-H((u-v)/2+t)$, also zero off its interval. A convolution here is $(U*W)(t)=\int U(z)W(t-z)\,dz$. For even factors the three equations are
$$
 \begin{aligned}
 c&=(U*W)/(uv),\qquad F=c/(1+c),\\
 1/U(t)&=u^{-1}\left(\int W-(W*F)(t)\right)\quad (|t|\le p),\\
 1/W(t)&=v^{-1}\left(\int U-(U*F)(t)\right)\quad (|t|\le q).
 \end{aligned}
\tag{56b}
$$
Substitute $X=v(x-1/2)$ and $Y=u(y-1/2)$ to get these identities, using evenness to change the sign of a variable.

Convolution preserves the class of nonnegative even functions nonincreasing on the positive half-line, for the bounded compactly supported functions here. Indeed approximate each by rounding down its values in steps of $1/N$. The result is a sum of positive multiples of indicators of centered intervals up to sets of measure zero. The convolution of two such indicators at $t\ge0$ is the overlap length of intervals of radii $a_0,b_0$ and center separation $t$. It equals $\max(0,\min(2a_0,2b_0,a_0+b_0-t))$. The convolutions converge uniformly by the common bounds on heights and support lengths. Starting at constant factors and $F=0$, each separate update in (56b) therefore preserves the class, as does scalar normalization. Uniform convergence inside the respective supports proves the non-strict assertion for the optimizer.

Here is a strict version. Let $D$ be in that class, positive on $(-h,h)$, zero outside $[-h,h]$, continuous inside and strictly decreasing on $(r,h)$ for some $0\le r\le h$. The case $r=h$ imposes no strict condition. For $0<a_0\le h$, convolution with the indicator of $[-a_0,a_0]$ is strictly decreasing on
$$
 (\max(0,r-a_0),h+a_0).
$$
Its derivative there is $D(t+a_0)-D(|t-a_0|)$ except at the finitely many endpoint crossings, by integrating $D$ between $t-a_0$ and $t+a_0$. We have $|t-a_0|<h$ and $t+a_0>r$. If $t+a_0>h$ the first term vanishes. Otherwise away from an endpoint crossing, $|t-a_0|<t+a_0<h$ and the strict decrease on the last part of this interval gives the sign. The convolution is continuous, so these derivative signs prove strict decrease across the finitely many exceptional points too. The conclusion persists on replacing the indicator by an even nonincreasing factor supported on that interval and bounded below there by a positive constant. Subtract a positive multiple of the indicator and apply the non-strict result to the remainder.

Apply this to the fixed equations (56b). If $W$ decreases strictly on $(r,q)$, then $F$ decreases strictly on $(\max(0,r-p),p+q)$ using $U$, and then $W$ decreases strictly on $(\max(0,r-2p),q)$ using $U$ again. The denominators are positive. Start at $r=q$ and iterate finitely many times until reaching zero. Now $F$ decreases strictly on $(0,p+q)$, and $W*F$ does so on $(0,p)$ by the same rule with $a_0=q$. The assertion for $U$ follows. Continuity on the closed intervals extends strictness to their ends.

**PROVED · Proof of the derivative formula.** Fix $u,v$ and the corresponding optimizing factors. Keep the board $g$ fixed and extend $H$ by 1 outside its interval, preserving Lipschitz continuity since the score density vanishes at the ends. Vary $v$ to $v'=v+\delta$. Put $G'=A B H(uy-v'x)$. Then $\|G'-g\|_\infty=O(|\delta|)$. Moreover
$$
 \|T_{u,v'}g-T_{u,v}g\|_\infty=O(|\delta|).
$$
Indeed for $s$ in a fixed surrounding interval the clipping endpoints $-s/v,(u-s)/v$ move by $O(|\delta|)$. The arguments on the common section move by at most $|\delta|/u$, and the projected densities vanish outside the surrounding interval. Since $1-T_{u,v}g$ is strictly positive, the old $g$ is feasible also at $v'$ for sufficiently small $|\delta|$.

Use (18) on the fixed surrounding score interval, with the final constant minus its length. Padding is allowed because the error identity (19) still holds there with the extended vacancy. By (19) the resulting upper bound differs from the value at the feasible $g$ by $O(\delta^2)$, since $G',H$ are uniformly positive in their domains. Thus
$$
 \mathcal V(u,v')-\mathcal V(u,v)=\iint(G'-g)+O(\delta^2).
$$
Extend $A$ to a neighborhood of $[0,1]$ by the reciprocal row equation with the old parameters and the extended $H$. This is a positive Lipschitz extension. With $\lambda=v'/v$ the new row mass is exactly $A(x)/A(\lambda x)$. Uniformly this is $1+a(x)-a(\lambda x)+O(\delta^2)$ by the exponential expansion. Substitution gives
$$
 \int_0^1 a(\lambda x)\,dx
   =\lambda^{-1}\int_0^\lambda a
   =\int_0^1 a+(\lambda-1)\left(a(1)-\int_0^1 a\right)+O(\delta^2)
$$
by the Lipschitz bound at 1. This proves the first identity in (56a). For the other, exchange coordinates and negate the score, which interchanges the row and column factors. Both right sides are strictly positive by the proved shape. This completes the comparison.

**PROVED · Stress test.** A formal derivative of the optimized value could overlook a first-order change in the optimizing density, or an error from moving the end of the score interval. The two inequalities in (19) bound the full discrepancy by a quadratic term after padding to a fixed interval. The shape argument permits a flat portion at the start of the factor iteration. Strictness is forced by repeatedly using the equations at their limit.
