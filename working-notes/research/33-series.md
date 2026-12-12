## 33. A convergent series of rational numbers for the rate

**PROVED · The series, with finite rational checks.** There is an identification of $\rho$ that requires neither optimization nor extrapolation. The rational coefficients $r_j$ defined below start with
$$
 r_0=1,\quad r_1=-\frac5{12},\quad r_2=-\frac1{45},\quad
 r_3=-\frac{19}{2160},\quad r_4=-\frac{13973}{3628800}.
$$
They satisfy
$$
 \rho=\sum_{j=0}^\infty r_j 2^{-j},\qquad
 \left|\rho-\sum_{j=0}^N r_j 2^{-j}\right|
       \le 10(2/3)^{N+1}.
\tag{200}
$$
Only three finite rational inequalities in Section 33.3 are needed for this convergence bound. The argument below explains their role. Section 34 gives a separate convergence procedure for every positive primitive pair. Neither section is needed for the proof of (1).

### 33.1. A recursion starting at the uniform density

**PROVED.** We describe the coefficients for a positive primitive pair $u\ge v$, always using $(2,1)$ for (200). Write $X=vx$, $Y=uy$, $s=Y-X$. Use probability measures $dX/v$ and $dY/u$ on the two coordinate intervals. Write
$$
 \begin{aligned}
 K G(s)&=\frac1v\int_0^v G(X,s+X)\,dX,\\
 K^*h(X,Y)&=h(Y-X),\\
 R(B,H)(X)&=\frac1u\int_0^u B(Y)H(Y-X)\,dY,\\
 C(A,H)(Y)&=\frac1v\int_0^v A(X)H(Y-X)\,dX .
 \end{aligned}
$$
Extend board functions by zero outside their rectangle. With measure $ds/u$ on $[-v,u]$ the first two operations are adjoints by substitution. Put $k=K1$. Since $0\le k\le1$, we have $|KW|^2\le k K|W|^2$ and both $K,K^*$ have operator norm at most 1 for either the sup or the $L^2$ norm.

Use a variable $z$ in the equations
$$
 A R(B,H)=1,\quad B C(A,H)=1,\quad
 H+zK G=1,\qquad G=A B K^*H,\qquad \frac1v\int A=1 .
\tag{201}
$$
Here $A B$ denotes a product in the two separate coordinates. At $z=1/u$ we have the original equations and a choice of scale. Start the power series at $A_0=B_0=H_0=1$, with subscripts denoting **coefficients**. At each $j\ge1$ compute, in the order written,
$$
 \begin{aligned}
 D_{j-1}&=\sum_{a+b=j-1}K(A_a B_b),&
 H_j&=-\sum_{l=0}^{j-1}H_l D_{j-1-l},\\
 C_j&=\sum_{l=1}^j C(A_{j-l},H_l),&
 B_j&=-\sum_{i=0}^{j-1} B_i C_{j-i},\\
 R_j&=\frac1u\int_0^u B_j+\sum_{l=1}^j R(B_{j-l},H_l),&
 A_j&=-\sum_{i=0}^{j-1} A_i R_{j-i}.
 \end{aligned}
\tag{202}
$$
In the score equation use $K G=H K(A B)$. The only omitted term of the column equation is the mean of $A_j$. To verify that omission, the full column residual at order $j$ after (202) is the constant $v^{-1}\int A_j$ while the row residual is zero. The two residuals have the same integral in their probability measures, by integrating the same board term. Thus the mean vanishes. This proves (201) coefficient by coefficient and proves uniqueness of the series. Reflection gives $A_j(v-X)=A_j(X)$, $B_j(u-Y)=B_j(Y)$ and $H_j(u-v-s)=H_j(s)$ since it preserves every equation and the normalization. The score coefficients of positive order vanish at $-v,u$ since those sections have length zero.

Form the scalar coefficients
$$
 d_j=\sum_{i=0}^j A_i(v) B_{j-i}(0),\qquad
 r_0=1,\qquad r_j=-\sum_{i=1}^j d_i r_{j-i}\quad(j\ge1).
\tag{203}
$$
This formally inverts $G(v,0)$. All operations in (202) use rational piecewise polynomials, since for a convolution of two such functions one splits at the fixed and moving knots, integrates powers, and substitutes the affine limits. The knots here are integers, by addition and subtraction starting from $0,u,v$. For the first coefficient, $H_1=-k$, $B_1(0)=v^{-1}\int_0^v k(-X)dX=1/2$. The mean of $B_1$ is $\int k^2 ds/u=1-v/(3u)$ by the two ramps. Also $R(1,k)(v)=1-v/(2u)$ by one ramp and the plateau. Hence $A_1(v)=-v/(6u)$ and $r_1=-(1-v/(3u))/2$.

**PROVED · Unit panels for (200).** Specialize to $u=2,v=1$. On the first unit intervals keep $A_j,B_j$ and set $L_j(t)=H_j(t-1)$, $M_j(t)=H_j(t)$. The other intervals follow by reflection. Use the correlation of Section 6.4, $p^*(t)=p(1-t)$ and $S p=(p+p^*)/2$. For the two panels of $K(A_aB_b)$, then for $C(A_a,H_l)$ and $R(B_b,H_l)$, the polynomials are
$$
 [B_b,A_a]^*,\quad 2S[A_a,B_b],\quad
 [A_a,M_l^*]^*+[L_l^*,A_a],\quad
 S\big([B_b,L_l]^*+[M_l,B_b]\big).
\tag{204}
$$
These follow from (56c) by joining mirrored terms, with the score integral multiplied by 2 for $K$. Explicitly the left score section uses $X=1-t+w$, $0\le w\le t$, and the middle section splits at $X=1-t$. The first column panel splits at $X=Y$ and the first row integral in $0\le Y\le1$ splits at $Y=X$. The other half of that row integral is its reflection. These formulas and the factorial identity in Section 6.6 give every rational operation needed for (200).

### 33.2. A bounded inverse with complex coefficients

**PROVED.** On the board let $\Pi$ subtract both marginal means and add the full mean. This is the orthogonal projection in complex $L^2$ onto the subspace of zero marginal means by the same integration as in Section 13.3. On continuous functions in sup norm its norm is at most 4. For a continuous complex board $G$ of both marginal means 1, set $H=1-z K G$. Suppose $G,H$ are bounded away from zero in modulus. For variations $W$ of both means zero the derivative of
$$
 \mathcal F_z(G)=\Pi\big(\log G-K^*\log H\big)
$$
is $J W=\Pi\mathcal D W$ with
$$
 \mathcal D W=W/G+K^*((z/H)K W).
\tag{205}
$$
All logs below are either local series at positive real values, or the series at 1 with argument strictly within its disk. The derivative follows by differentiating those series. In particular there is no need to choose logarithms on a curve around zero.

First suppose
$$
 \operatorname{Re}\langle W,\mathcal D W\rangle\ge c\|W\|_2^2,\qquad
 \|\mathcal D\|_{2\to2}\le M,\qquad c>0
\tag{206}
$$
for zero-mean variations, where the inner product conjugates its first argument. For continuous $q$ of zero marginal means, solve $J W=q$ first in $L^2$. Iterating $W\mapsto W+(c/M^2)(q-J W)$ on that subspace contracts squared distance by at most $1-c^2/M^2$ by expanding the square. The projected subspace is closed since $\Pi$ is continuous. The successive differences have summable norms, so the iterates have an $L^2$ limit. Explicitly, the increasing partial sums of absolute differences have uniformly bounded squared integrals by the triangle inequality. Their pointwise sum therefore has finite squared integral by monotone convergence, and the same tail bound proves convergence in norm. The limit solves the equation by continuity. Inequality (206) gives uniqueness and $\|W\|_2\le\|q\|_2/c$.

Write $\mathcal D W=q+a(X)+b(Y)$, choosing $\int a=0$ by the formula for $I-\Pi$. Then
$$
 \big(\|a\|_2^2+\|b\|_2^2\big)^{1/2}
  =\|(I-\Pi)\mathcal D W\|_2\le (M/c)\|q\|_2 .
$$
Put $D=K(G(q+a+b))$. Multiplying (205) by $G$ and applying $K$ gives $K W=D-(z/H)(K G)(K W)$. Since $H+z K G=1$, we obtain
$$
 K W=H D,\qquad W=G(q+a+b-z K^*D).
\tag{207}
$$
Here $D$ is continuous and
$$
 \|D\|_\infty\le \|G\|_\infty
 \big(\|q\|_\infty+\|a\|_2+\sqrt{u/v}\,\|b\|_2\big).
$$
Indeed the term with $a$ integrates over a subinterval of length at most $v$, and in the term with $b$ substitute $Y=s+X$ and apply Cauchy–Schwarz on that length. For continuity use the same variables in each term, uniform continuity of $G,q$ on the overlap, and the square root of the length of the interval difference for the $L^2$ factors. The two zero marginal equations for $W$ in (207) solve separately for $a$ and $b$ since the marginal means of $G$ are 1. For instance
$$
 a(X)=-\frac1u\int_0^u G(X,Y)
       \big(q(X,Y)+b(Y)-zD(Y-X)\big)\,dY .
$$
The right sides provide continuous representatives by uniform continuity of $G,q,D$ and integrability of the other factor. Thus $W$ has a continuous representative by (207), and all continuous identities hold everywhere. The displayed bounds and equations give a bounded inverse in sup norm.

**PROVED · Explicit constants.** Now take $u=2,v=1$, $|z|\le3/4$, $\|G-1\|_\infty\le0.70$ and $\|K G-k\|_\infty\le0.20$. Then $|G|\ge0.30$, $|H|\ge0.10$. Also $\operatorname{Re}(1/G)\ge1/1.70$. In fact $|G-1|\le d<1$ implies
$|G|^2\le2\operatorname{Re}G-1+d^2\le(1+d)\operatorname{Re}G$
using $\operatorname{Re}G\le1+d$.

The score part of (205) needs a lower bound on the real part even when $z$ is negative. At a fixed score let $r=k(s)$ and $h=(4/3+r-0.20)/2\ge r$. For $z\ne0$ put $w=1/z-K G(s)$. Then
$$
 |w+h|\ge4/3-(h-r)-0.20=h .
$$
Squaring gives $\operatorname{Re}(1/w)\ge-1/(2h)$. Thus
$$
 r\operatorname{Re}(z/H)\ge-\frac r{4/3+r-0.20}\ge-15/32
$$
also at $z=0$. Use $|KW|^2\le kK|W|^2$ on the region of negative real part, and integrate. We get (206) with $c=1/9$, since $1/1.70-15/32>1/9$, and with $M=11$ since $1/0.30+0.75/0.10<11$. If $\|q\|_\infty\le1$, the preceding estimates give $\|a\|_2,\|b\|_2\le99$, $\|D\|_\infty\le430$, and
$\|a\|_\infty,\|b\|_\infty\le1.7(1+99+0.75\cdot430)<720$.
Consequently (207) gives
$$
 \|J^{-1}\|_{\infty\to\infty}\le3200 .
\tag{208}
$$
Over the same bounds the difference of two derivatives $J$ has sup operator norm at most
$4(0.30^{-2}+0.75^2\cdot0.10^{-2})\|G_1-G_2\|_\infty< 271\|G_1-G_2\|_\infty$
when the difference is nonzero, by subtracting the reciprocal factors. At equal inputs it is zero.

### 33.3. Three finite tests on the Taylor disk

**PROVED · Choice of trial.** Use $m=56$ and $r=3/4$. Let $P,Q,T$ denote the sums of $A_j z^j,B_j z^j,H_j z^j$ through orders $m-1,m-1,m$, respectively. Put
$$
 G^0=\sum_{j=0}^{m-1} z^j \sum_{a+b+l=j} A_a B_b K^*H_l .
$$
Its marginal means are **exactly** one and $1-zK G^0=T$ by (201) through the included orders. We use
$$
 \|G^0-1\|_\infty<0.69,\qquad
 \|K G^0-k\|_\infty<0.19,\qquad
 \|P Q K^*T-G^0\|_\infty<10^{-12}
 \quad (|z|\le r).
\tag{209}
$$
Here $T$ is a polynomial trial for the vacancy, and $K$ is the unscaled section operator of Section 33.1.

The following instructions specify finite integer or fraction operations for checking (209). All polynomials on a panel use ordinary powers in its unit interval. Compute (202) by (204). In order $j$ the degrees for $A,B$ are at most $2j$ and for $H$ at most $2j-1$ when $j\ge1$. Indeed the convolution adds at most one to the sum of the two degrees. In the score equation it uses orders summing to $j-1-l$ with the extra factor of order $l$. In the two marginal integrals with $H_l$ for $l\ge1$ the saved degree in $H_l$ pays for the one from integration. The constant from $B_j$ does not affect the degree bound.

For each coefficient polynomial use the maximum absolute degree-$3j$ Bernstein coefficient from Section 6.4 as a norm bound. Write $p_j,q_j,t_j$ for these bounds for $A,B,H$, taking the larger of the two score panel bounds for $H$. Put
$$
 U_l=\sum_{\substack{a+b+i=l\\ a,b<m,\ i\le m}}p_a q_b t_i .
$$
The second and third tests in (209) follow by checking
$$
 \sum_{j=2}^m t_j r^{j-1}<0.19,\qquad
 \sum_{l=m}^{3m-2} U_l r^l<10^{-12}.
$$
The first sum uses $H_1=-k$. The second starts at degree $m$ since the lower coefficients were kept in $G^0$.

For $1\le j\le10$ use both triangles from Section 21.3. On each, sum all products at order $j$ **before** bounding. For each triple $a+b+l=j$ use the polynomial triples $(A_a,B_b,L_l^*)$ and $(B_b,A_a,M_l)$ on the respective triangles. For a triple $(p,q,h)$ add
$p_i q_k h_f(-1)^d\binom fd$
to position $(i+k+f,k+d)$ for each monomial and $0\le d\le f$. This expands $p(x)q(xy)h(x(1-y))$ on the square in local coordinates. Bound the two arrays by the maximum absolute Bernstein coefficient with degree $3j$ in **each** variable. Let $g_j$ be the larger of these two bounds. The triangles cover the board up to reflection. The first test is
$$
 \sum_{j=1}^{10} g_j r^j+\sum_{j=11}^{m-1}U_j r^j<0.69 .
$$

**NUMERICAL · Rational tests.** The respective upper bounds for the three norms of (209), in their displayed order, are
$$
 0.682780727063,\qquad 0.179751118061,\qquad
 2.29738\cdot10^{-13}.
$$
The first bound uses $0.622392096558$ and $0.060388630505$ for the two sums. With only standard-library Python one can run `python code/series_disk.py`. The arithmetic is in `code/rational_series.py`, `code/series_disk.py` and the Bernstein conversion routines already used in Section 21.3. The log `data/series-disk.txt` includes the coefficients' norm bounds through order 10. A second implementation using the polynomial jumps of Section 34 gave identical coefficients for all four panels and the rate, checked before bounding them by `code/series_disk.py --engine both`. Its output is `data/series-both.txt`.

### 33.4. From the finite tests to the infinite series

**PROVED · The residual in the right space.** On the whole disk let $E=P Q K^*T/G^0-1$. By (209), $\|E\|_\infty\le10^{-12}/0.30$. The continuous function
$$
 \log G^0-K^*\log T+\log(1+E)
$$
is a sum of a row and a column function. To see this, exponentiate, obtaining $P Q$. Therefore its alternating difference around any rectangle has exponential 1. The difference is continuous in $z$, belongs to $2\pi\mathrm i\mathbb Z$ and starts at zero, hence is zero. Taking one corner fixed expresses the function as the sum asserted. This argument avoids an assumption about separate branches for $P,Q$. Applying $\Pi$, using its norm 4 and $|\log(1+E)|\le2|E|$, gives
$$
 \|\mathcal F_z(G^0)\|_\infty\le 8\cdot10^{-12}/0.30 .
$$

Let $J_0$ be (205) after projection at $G^0$. Use the iteration
$$
 G\longmapsto G-J_0^{-1}\mathcal F_z(G)
\tag{210}
$$
on continuous boards of marginal means 1 within $5\cdot10^{-7}$ of $G^0$ in sup norm. They satisfy the two bounds on $G,K G$ in Section 33.2 by (209). The arguments of both logs stay within distance $0.90$ of 1. The derivative of (210) has norm at most
$3200\cdot271\cdot 5\cdot10^{-7}<1/2$
on the ball, so the map contracts by integration on each segment. It moves the center by at most $3200\cdot8\cdot10^{-12}/0.30<10^{-7}$. Thus its image is contained in the ball. Iterating from the center converges uniformly on the parameter disk by summing the geometric differences. The limit $G(z)$ is continuous, has marginal means 1 and satisfies $\mathcal F_z(G)=0$.

**PROVED · Analytic dependence.** Here and below a power series of functions is taken in the sup norm. The trial and its derivative matrix of operators depend locally by convergent power series on $z$ by (205), since the denominators stay away from zero. At any center $z_0$, write $J_0(z)=J_0(z_0)(I+U(z))$. On a smaller disk the sup operator norm of $U$ is less than $1/2$, so $\sum_{k\ge0}(-U)^k$ gives the local inverse by multiplication. The same series argument applies to log and reciprocal in each iterate. More explicitly, the sum of the norms of the positive-order terms can be made smaller than half any fixed positive threshold by shrinking the radius. Products and these geometric or log series then converge absolutely in norm and can be regrouped by degree.

We give details on passing from local series to full disks so that a loss of radius in iterating is immaterial. For a locally power-series function $f$ bounded by $L$ on a disk, its coefficient of degree $j\ge0$ at the center $b$ is
$$
 \frac1{2\pi t^j}\int_0^{2\pi}f(b+t e^{\mathrm i y})e^{-\mathrm i j y}\,dy
\tag{211}
$$
for every smaller radius $t$. It holds for small $t$ by termwise integration. The derivative of the expression in $t$ is zero. Indeed the derivative of $f$ in $t$ is $1/(\mathrm i t)$ times its derivative in $y$, and integration by parts cancels the derivative of $t^{-j}$. Differentiation is valid uniformly on a circle by finitely many smaller local disks. Thus the coefficient norm is at most $L/t^j$. These coefficient bounds give a convergent series on the full open disk. It agrees with $f$ there by continuation along any radial segment. At a first possible endpoint of agreement all derivatives agree by continuity, and the local expansions extend the agreement past it. This reasoning works for sup norms by the uniform bounds and termwise integration. A uniformly converging sequence of such functions has convergent coefficients by (211) and its limit has the corresponding expansion on each smaller disk by the geometric tail. Applied to (210), this proves analyticity on $|z|<3/4$.

**PROVED · Identification.** For real $0\le z\le1/2$ the iteration stays real. The solution has $G,H>0$. Since $\mathcal F_z(G)=0$, the difference of logs in (205) before differentiation is a sum of a row and a column function. Exponentiating and normalizing gives the product in (201). At $1/2$ this is exactly the optimizer by (19). In particular $1/G(1,0)=\rho$ by Section 6.6 and reflection. Near zero the same factorization gives analytic factors. Indeed take the two marginal means of the log difference, subtracting the full mean from the second, exponentiate, and divide the first factor by its mean while multiplying the second by that mean. The mean starts at one and remains nonzero locally. Uniqueness of (202) now identifies the Taylor coefficients of $1/G(z)(1,0)$ with (203).

On $|z|<3/4$ this scalar function has modulus at most $1/0.30$. Taking $t\uparrow3/4$ in (211) gives $|r_j|\le(10/3)(4/3)^j$. Evaluating at $z=1/2$ and summing the geometric tail gives (200).

**NUMERICAL · Comparison with the dual result.** The exact numerators and denominators through order 64 are in `data/series-coeff64.txt`. The run of `code/rational_series.py` gave the following partial sums rounded down and upper bounds rounded up. See `data/rational-series.txt` for the full output.

| $N$ | Partial sum | Bound from (200) |
|--:|--:|--:|
| 8 | $0.78469058758262995834485506$ | $0.261$ |
| 16 | $0.78469005460918576359931461$ | $0.0102$ |
| 24 | $0.78469005456107329143269944$ | $0.000397$ |
| 32 | $0.78469005456106745841086229$ | $1.55\cdot10^{-5}$ |
| 48 | $0.78469005456106745764130434$ | $2.36\cdot10^{-8}$ |
| 56 | $0.78469005456106745764130432$ | $9.18\cdot10^{-10}$ |
| 64 | $0.78469005456106745764130432$ | $3.59\cdot10^{-11}$ |

**PROVED · Stress test.** The vulnerable step is uniform invertibility on a complex disk. A real positivity argument alone gives no Taylor radius. Here the factor $k(s)$ from the section Cauchy–Schwarz inequality and the real-part estimate for $z/H$ give coercivity even near negative $z$. The lift (207) is needed because that coercivity gives only an $L^2$ inverse at first, whereas higher products inside a logarithm are controlled on a sup ball. The three tests apply on the entire disk by summing absolute polynomial bounds with radial weights. Agreement of a few partial sums would not imply any of these facts.
