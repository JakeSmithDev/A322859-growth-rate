### 13.6. Ordering by the sum and the larger coefficient

**PROVED · A stronger comparison.** Let $(u,v)$ and $(u',v')$ be distinct positive primitive integer pairs, each written larger coordinate first. Then
$$
        u'\ge u,\quad u'+v'\ge u+v
        \quad\Longrightarrow\quad V_{u',v'}>V_{u,v}.
\tag{56e}
$$
In particular, among primitive pairs with a given sum, the rate increases strictly with the larger coordinate. The pair $(4,3)$ compared with $(5,1)$ in Section 13.5 shows why just the inequality on the larger coordinate would be insufficient. Just the inequality on the sum would also be insufficient, since $(6,1)$ has smaller sum and larger rate than $(5,3)$ by the same certified table.

It suffices to prove that transferring weight from the smaller coordinate to the larger one strictly increases the continuum value $\mathcal V$ along segments
$$
             u+v=r\ge5,\qquad u-v\ge1,\qquad v\ge1 .
\tag{56f}
$$
Indeed if $v'\ge v$, use Section 13.4 directly. Otherwise $v\ge2$ and $u\ge v+1$ by coprimality. Transfer to $(u+v-v',v')$ under (56f), then increase the larger coordinate if necessary, using Section 13.4. Intermediate pairs are arguments of the continuum function, with no primitive reduction.

**PROVED · A bound for the column factor.** Work in centered coordinates $x,y\in[-1/2,1/2]$, centering the score at zero too. Use $A,B,H$ from Section 13.4 with the origins shifted. They are even, $A,B$ decrease on the positive halves of their intervals and $H$ increases strictly on $[0,r/2]$. Extend $H$ by 1. Put $q=1-1/u$. Then
$$
 H\ge q,\qquad
 \frac{A_{\max}}{A_{\min}},\ \frac{B_{\max}}{B_{\min}}\le1/q,\qquad
                  A_{\max} B_{\max}\le 1/q^2 .
$$
Indeed the initialization $H=1$ and each full round in Section 13.4 preserve $H\ge q$. The column update gives $B_{\max}\int A\le1/q$, so the score update gives $H\ge1/(1+1/(uq))=q$ even for real coefficients. This persists at the limit. Both ratio bounds follow from the reciprocal marginal equations by using $q\le H\le1$, and $A_{\max}/\int A\le1/q$ proves the last bound.

For $a>0$, the integral of the positive part of $H(s+a)-H(s)$ equals $\int_{-a/2}^{a/2}(1-H(s))\,ds\le a/u$. In fact the difference is nonnegative on $s\ge-a/2$ and nonpositive on $s\le-a/2$ by symmetry and monotonicity. Integrate the two translates of $1-H$ on the first half-line. The negative part has the same integral by reflection. Consequently $1/B(y)=\int A(x)H(uy-vx)\,dx$ has Lipschitz constant at most $A_{\max}/v$. For an increment $a/u$, change variables to $s=uy-vx$ and bound either signed contribution by $A_{\max}a/(uv)$. Thus $B$ has Lipschitz constant $L_B=B_{\max}^2 A_{\max}/v$ and
$$
       \frac{L_B}{B_{\min}}\le\frac1{v q^3}<\frac4{1+v/u}.
\tag{56g}
$$
For the strict inequality we need $v(4q^3-1/u)>1$. At $u=7/2$ the increasing expression in parentheses is $402/343$. If $u<7/2$ then $u\ge3$ and $v>3/2$ by (56f), so use $(3/2)(23/27)>1$.

**PROVED · A signed mean on each section.** Write $\tau=v/u$, $z=s/u$. For $0<s<r/2$ put
$$
   D(s)=\frac1u\int_{I_s}
       (x+y) A(x)B(y)\,dx,\qquad
       y=\tau x+z,\qquad
       I_s=\{x\in[-1/2,1/2]: |y|\le1/2\}.
$$
We claim $D(s)>0$. For $s\le(u-v)/2$ the interval is the entire row axis. The signed first moment of $x$ under the weights $A(x)B(y)$ is
$$
       \int_0^{1/2} x A(x)
                \big(B(\tau x+z)-B(\tau x-z)\big)\,dx .
$$
It is bounded below by $-2z L_B\int_0^{1/2}x A(x)\,dx$ by evenness and (56g). We have $\int_0^{1/2} x A(x)\,dx\le\frac14\int_0^{1/2}A(x)\,dx$ by pairing $x<1/4$ with $1/2-x$ and using monotonicity. The total weight is at least $2B_{\min}\int_0^{1/2}A(x)\,dx$. Since $x+y=z+(1+\tau)x$, its weighted mean is at least
$$
                    z\left(1-(1+\tau)\frac{L_B}{4B_{\min}}\right)>0 .
$$

For $s>(u-v)/2$ the interval starts at $-1/2$ and ends where $y=1/2$. Write $l$ for its length and $p=x-(l-1)/2$, so $|p|\le l/2$ and
$$
                     x+y=(1-\tau)l/2+(1+\tau)p .
$$
Let $w_+(p),w_-(p)$ be the weights at the two displacements $p,-p$ for $0<p<l/2$. The midpoint in $x$ is nonpositive. Thus $A$ on the positive displacement is at least as large as on the negative one, and $w_-/w_+\le1/q$ by the bound for $B$. Rearranging gives
$$
     w_+-w_-\ge-\frac{1-q}{1+q}(w_++w_-)
                    =-\frac{w_++w_-}{2u-1}.
$$
Multiplying by $p$ and integrating shows that the weighted mean displacement is strictly greater than $-l/(2(2u-1))$, since $p<l/2$ in the interior and the weights are positive. Finally $(1-\tau)/(1+\tau)=(u-v)/(u+v)\ge1/(2u-1)$ by (56f). This proves the claim on the remaining sections as well.

**PROVED · From the means to a strict transfer.** Under $(u,v)\mapsto(u+\delta,v-\delta)$ the centered score $s=uy-vx$ changes to $s+\delta t$, where $t=x+y$. The surrounding score interval stays fixed. At the old optimizer $g=A B H(s)$ the new score density differs uniformly by $O(|\delta|)$ from the old one. Indeed the section formula has an increment $O(|\delta|)$ in the reciprocal prefactor, the two endpoints clipped to the board and the second coordinate on the common interval, with fixed positive $u,v$ and bounded $s$. The density $g$ is Lipschitz. Therefore $g$ remains feasible for small $\delta$. The old factors give a dual trial at the new parameters with product differing uniformly by $O(|\delta|)$ from $g$, by the Lipschitz bound on $H$. Identity (19) now puts the new optimum within $O(\delta^2)$ of that trial. In (18) the only change in its value is
$$
    \iint A(x)B(y)\{H(s+\delta t)-H(s)\}\,dx\,dy .
\tag{56h}
$$
This proves continuity and reduces the strict comparison to a positive lower bound on (56h) divided by $\delta>0$ as $\delta\downarrow0$.

Here are details avoiding differentiation at the corners of the vacancy. Put
$$
 W(s,t)=\frac1r A((ut-s)/r)B((vt+s)/r)
$$
inside the transformed board and zero outside. The arguments are $x,y$ and $1/r$ is the absolute Jacobian of the inverse map, so $D(s)=\int_{-1}^1 t W(s,t)\,dt$ by the substitution $t=(1+\tau)x+z$. This function is odd by reflection and continuous, by the Lipschitz bounds and the continuous clipped endpoints. Interpolate $H$ linearly on symmetric meshes containing zero and both endpoints with maximum gap tending to zero, keeping the extension 1. Call the interpolants $H_j$. They converge uniformly and satisfy $\int |H_j'|\le2$ by monotonicity on each half.

For $H_j$ in (56h), divide by $\delta$, integrate the derivative along the segment and substitute $s'=s+\alpha\delta t$. This gives
$$
 \int H_j'(s')\int_0^1\!\int_{-1}^1
          t W(s'-\alpha\delta t,t)\,dt\,d\alpha\,ds'
                   =\int H_j'(s')D(s')\,ds'+O(\delta)
$$
uniformly in $j$. To check the error, each argument of $A,B$ moves by at most $\delta/r$. On the common board use Lipschitz continuity. A change in membership can occur only within $\delta/r$ of a boundary value in at least one of the two arguments. At fixed $s'$ their slopes as functions of $t$ are $u/r,v/r>0$, so the total exceptional length is at most $4\delta/u+4\delta/v$. Boundedness of $W$ and the derivative integral bound give the asserted uniform error.

The last integrand $H_j'D$ is nonnegative on both halves. Choose $0<a<b<r/2$. The integral is at least $2\min_{[a,b]}D\,(H_j(b)-H_j(a))$, with a strictly positive limit for this lower bound by the sign just proved and strict increase of $H$. At each fixed $\delta$ the quotient for (56h) with $H_j$ converges to the original quotient by uniform convergence. Thus the lower limit of that quotient as $\delta\downarrow0$ is positive. The $O(\delta^2)$ error in the optimum does not affect it. On any nontrivial closed transfer segment a continuous function with this property has its maximum only at the right endpoint, since at any earlier point a sufficiently small move to the right increases it. This proves strict increase and (56e).

**PROVED · Stress test.** On a clipped section the unweighted mean of $x+y$ shrinks to zero with the section length. An absolute error uniform in $s$ would fail near the end. Pairing around the moving midpoint bounds the loss by a multiple of that length. At the smallest integer gap $u-v=1$ the comparison of the two multiples is an equality. The strict mean bound uses the positive weights in the interior, where $p<l/2$. The argument makes no assertion of strictness from this estimate when $0<u-v<1$.
