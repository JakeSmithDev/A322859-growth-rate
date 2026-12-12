### 21.3. The location and height of the extrema

**PROVED · Profile theorem with rational checks.** For the continuous optimizer, the score density $Tg_*$ is maximized only at $s=1/2$. The board density $g_*$ is minimized exactly at $(0,0),(1,1)$ and maximized exactly at $(1,0),(0,1)$. We give the arithmetic checks and their error analysis. The leading counting asymptotic needs only the strict gap in (25), proved analytically. Sections 36 and 38 also use the profile estimates here.

**NUMERICAL · Enclosures.** The scripts `code/range_check.py` and `code/shape_check.py` use the same degree-26 rational trial as above. The full logs are `data/range-check.txt` and `data/shape-check.txt`. Rounded outwards,
$$
\begin{aligned}
 0.480509135823372437 &\le \max Tg_*\le 0.480509135823372442,\\
 0.687745643846185379 &\le \min g_*\le 0.687745643846186180,\\
 1.274388523452575527 &\le \max g_*\le 1.274388523452576328 .
\end{aligned}
$$

**PROVED · Checking heights without assuming locations.** Set $z=2y$, $\beta(z)=B(z/2)$ on $[0,2]$. Reflect through the center to restrict to $z\le1$. Write $A_0,B_0,L_0,M_0$ for the trial before the geometric-mean normalization of Section 21.1. On $0\le z\le x$ put $x=t,z=tw$, giving $G=A_0(t)B_0(tw)L_0^*(t(1-w))$. On $x\le z\le1$ put $z=t,x=tw$, giving $G=B_0(t)A_0(tw)M_0(t(1-w))$. Both maps use the full square $0\le t,w\le1$. In either product $p(t)q(tw)r(t(1-w))$ add
$$
 p_i q_j r_k (-1)^a\binom ka
$$
to power $(i+j+k,j+a)$ for every $0\le a\le k$ in every term. This is just the binomial expansion of $(1-w)^k$. The degrees are at most 78 and 52. Applying the Bernstein rule of Section 6.4 to each coordinate gives bounds by the smallest and largest array entries, since the product basis is again nonnegative and sums to 1. For $H$ use the one-dimensional rule on $L_0(t)$ and $M_0(t/2)$, reflecting the latter. These bounds and evaluation at the three proposed types of extrema give two-sided bounds for the trial extrema. Use $10^6\epsilon$ for the board and $6001\epsilon$ for the vacancy as in Section 21.1. One-sided trial limits are valid for these evaluations since the exact functions are continuous. This justifies the intervals independently of the location argument.

**NUMERICAL · Input inequalities for the locations.** Here are the comparisons used below. A prime denotes the ordinary derivative on an individual unit panel. For each enclosure restrict the polynomial to $a+(b-a)t$ on the indicated interval and use the degree-256 Bernstein rule. In ordinary powers the new coefficient of $t^j$ is $(b-a)^j\sum_{i\ge j}p_i\binom ij a^{i-j}$. The tests give
$$
\begin{aligned}
 &|A_0'|<0.36,\quad |B_0'|<0.9,\quad |L_0'|<1,\quad |M_0'|<0.081,\\
 & L_0'+0.48L_0<-0.004,\qquad (B_0L_0)'<-0.01,\\
 & A_0'>0.28,\quad B_0'>0.8 &&(0\le t\le0.1),\\
 & A_0>0.98 &&(0.1\le t\le0.9),\\
 & B_0>1.42 &&(0.1\le t\le1),\\
 & B_0'>0.43 &&(0.4\le t\le0.6),\\
 & M_0>0.5203 &&(0\le t\le0.4).
\end{aligned}
$$
Also $A_0(0)<0.96$, $B_0(0)<1.34$ and $M_0(1/2)<0.5195$.

**PROVED · Transfer to derivatives.** Adjust the constant gauge of the exact factors so they correspond to the pre-normalization trial above. The bounds in Section 21.1 change by factors of at most $1/0.95$ or $1.05$ for the first two functions. Thus the true $A,\beta,H$ differ from the three trial functions in sup norm by at most $\delta=10^{-15}$. The trial functions on longer intervals are formed by the reflections and panels already specified. All true and trial factors lie between $1/2$ and 2. Reflection of $g_*$ implies $H(1-s)=H(s)$, and hence $A(1-x)\beta(2-z)=A(x)\beta(z)$. The ratio $A(1-x)/A(x)$ must be constant and its square is 1 by reflecting twice. Thus $A$ and $\beta$ are individually symmetric.

Small uniform errors by themselves give no derivative information. Let $K$ be 1 plus the largest absolute first derivative of the three true factors on their pieces, finite by Section 16.1. Extend the factors by zero. Each true factor has total variation at most $4+3K$ including both endpoint jumps and each trial factor has variation at most 15 by the bounds and the number of panels. For a piecewise continuously differentiable function $Q$ of this kind,
$$
 \int_{\mathbb R}|Q(t+a)-Q(t)|\,dt\le |a|\operatorname{Var}(Q).
$$
Indeed bound the difference by the integral of the absolute derivative and the jumps between the two points. Each intermediate point is covered for a set of $t$ of length $|a|$, and integrating the derivative on the pieces and summing the jumps gives the variation, as follows by partitioning the pieces into intervals of arbitrarily small derivative oscillation.

The reciprocal equations for $A,\beta,H$ have right sides
$$
 \tfrac12\int \beta(z)H(z-x)\,dz,\qquad
 \int A(x)H(z-x)\,dx,\qquad
 1+\tfrac12\int A(x)\beta(s+x)\,dx .
$$
Replace the inputs by their trials. The difference of true and trial right sides has Lipschitz constant at most $(19+3K)\delta$. Split each product difference into one factor error times the other true factor and one factor error times the other trial factor. In each integral shift the variable so the unchanged factor receives the translation, then use the variation inequality. In contrast to the zero extensions, the reciprocals on the left are taken just on their own intervals.

For any of the trial factors $P_0$ the trial right side is $(1+r)/P_0$, where $r$ is a residual from Section 6.4. Its degree-256 Bernstein coefficients are bounded in absolute value by $\epsilon=4\cdot10^{-22}$. Differentiating the basis gives degree-255 coefficients $256(r_{i+1}-r_i)$, so $|r'|\le512\epsilon$ on each unit panel. Thus $|(r/P_0)'|\le1028\epsilon$. For the true factor $P$, use $P'=-P^2(1/P)'$, $|P^2-P_0^2|\le4\delta$ and $|(1/P_0)'|\le4$. This gives
$$
 |P'-P_0'|\le 4((19+3K)\delta+1028\epsilon)+16\delta.
$$
Since each trial derivative has modulus below 1, taking the supremum yields $K\le 2+(92+12K)\delta+4112\epsilon$, hence $K<3$. Every derivative error is below $10^{-12}$, with one-sided derivatives at the breaks.

**PROVED · The extrema.** Put $L(t)=H(t-1)$, $M(t)=H(t)$ on $[0,1]$, with $L$ in this paragraph denoting the vacancy panel. From the preceding comparisons $A(x)\ge A(0)>0.95$ with equality only at the endpoints, by the two increasing and reflected end intervals and the central bound. Likewise $\beta(z)>\beta(0)$ for $0<z\le1$. For $z\le x$ we have
$$
 \partial_x\log g_*(x,z/2)=A'(x)/A(x)-L'(1+z-x)/L(1+z-x)>0 .
$$
Indeed $|A'|<0.361$ while $L'/L<-0.48$. Thus the minimum here must be on $x=z$, where $A(z)\beta(z)H(0)$ is smallest only at zero. The maximum must be at $x=1$, where $\beta(z)L(z)$ is strictly decreasing by the product derivative bound.

For $x\le z\le1$ the maximum is at most $1.051\cdot1.881\cdot0.541<1.07$, below the value at $(1,0)$. Here we used the factor bounds in the certificate and the range check. If $z\ge0.1$ the density is at least $0.95\cdot1.419\cdot0.519>0.69$, above the value at $(0,0)$. If $z\le0.1$, its log derivative in $z$ is at least $0.79/1.881-0.082/0.519>0$. The minimum therefore again reduces to the common edge $z=x$. Reflection proves both board claims.

Section 13.4 already locates the minimum of $H$ without computation. Here is a second check. The function $H$ can be minimal only for $0.4<s<0.6$, by the outer range, central comparison and reflection. On this interval put $c(s)=\tfrac12\int_0^1 A(x)\beta(x+s)\,dx$. Differentiating once with moving endpoints in the variable $x+s$ and then at fixed $x$ in the remaining integral gives
$$
 2c''(s)=A(1)\beta'(1+s)-A(0)\beta'(s)
                           -\int_0^1 A'(x)\beta'(x+s)\,dx .
$$
Since $\beta'(s)>0.42$ and $\beta'(1+s)=-\beta'(1-s)<-0.42$, this is at most $-2\cdot0.95\cdot0.42+0.361\cdot0.91<0$. Reflection and strict concavity give a unique maximum of $c$ in this interval at $1/2$. As $H=1/(1+c)$, this proves the score claim.

**PROVED · Stress test.** The smallest margin in the board monotonicity test is near the maximum at $(1,0)$, where the derivatives of two factors nearly cancel. Checking the derivative of their product directly keeps a margin above $0.01$ for the trial. The bound using variation controls derivatives even across the change of panel in the convolution, and is much smaller than this margin.
