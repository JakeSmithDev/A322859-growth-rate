## 6. Independent optimization and a rational certificate

### 6.1. A primal and dual pair

**PROVED.** Let $A(x),B(y),H(s)$ be positive bounded functions bounded away from zero. Put
$$
 G(x,y)=A(x)B(y)H(2y-x),\quad
 D=-1-\int\log A-\int\log B-\int\log H+\int G+\int H-3.
\tag{18}
$$
All one-dimensional row and column integrals are over $[0,1]$, score integrals over $[-1,2]$. For $u\ge0,v>0$ put $d(u,v)=u\log(u/v)-u+v$. Then
$$
 0\le d(u,v)\le (u-v)^2/v,\qquad
 D-\Phi(g)=\int d(g,G)+\int d(1-Tg,H).
\tag{19}
$$
The first inequality uses $w\log w\ge w-1$, the second uses $\log w\le w-1$ for $w>0$ and continuity at zero. For the identity expand the two $d$ terms. The marginal integrals of $g$ are 1, the coefficient of $\log H$ combines to $Tg+1-Tg=1$, and the two masses total 3. Hence $D$ is always an upper bound. A feasible $G$ with $H=1-TG$ attains it and must be the unique maximizer up to null sets.

For fixed $A,B$, write $c=T(AB)$. The part of (18) involving $H$ has integrand $H(1+c)-\log H$, minimized at $H=1/(1+c)$ by differentiation. Set $A=e^a,B=e^b$. The reduced dual is
$$
 D(a,b)=-1-\int a-\int b+\int\log(1+T(e^{a+b})).
\tag{20}
$$

### 6.2. Galerkin calculation

**PROVED · Discretization.** Fix the gauge $\int a=0$ by shifting a constant between $a,b$. Use shifted Legendre polynomials up to degree $d$ in $x$ for $a$, taking only even degrees above zero. For $b$ use all degrees up to $d$ in $\min(2y,2-2y)$. Reflection $(x,y)\mapsto(1-x,1-y)$ preserves (20) by reflecting the score. For this computation it suffices to search the symmetric family since the certificate below tests all feasible $g$ without a symmetry assumption.

Split the score into three unit intervals. At $s=r+t$, $r=-1,0,1$, split the section at $x=1-t$ when it lies in the board, so $2y=s+x$ does not cross a panel boundary inside a quadrature segment. Use $q$-point Gauss–Legendre quadrature on each outer and inner interval, including the factor $1/2$ in the inner weights. At each outer node let $X_j$ be the vector of basis values for $a+b$ at inner node $j$ and $w_j$ its weight. For the coefficient vector $z$ set
$$
 p_j=\frac{w_j e^{X_j\cdot z}}{1+\sum_l w_l e^{X_l\cdot z}},
 \qquad \mu=\sum_jp_j X_j .
$$
Differentiating the log at this node gives gradient $\mu$ and Hessian $\sum_jp_jX_jX_j^\mathsf{T}-\mu\mu^\mathsf{T}$. The linear term of (20) is minus the constant coefficient of $b$. The code starts each solve at zero and subtracts the linear solve of the Hessian against the gradient at every iteration. This is a polynomial Newton calculation without extrapolation.

**NUMERICAL · Selected rows of the raw output.** The full run, including gradient norms, is in `data/spectral.txt`. The calculation in `code/spectral.py` used NumPy. The last one or two binary64 digits can vary.

| Degree $d$ | Nodes $q$ | Dual value | Exponential |
|---:|---:|---:|---:|
| 0 | 16 | $-0.237692311106659$ | $0.788445249621890$ |
| 1 | 16 | $-0.241773271730903$ | $0.785234192159819$ |
| 2 | 16 | $-0.242465940693922$ | $0.784690473136594$ |
| 3 | 16 | $-0.242466345805163$ | $0.784690155249727$ |
| 4 | 20 | $-0.242466474096912$ | $0.784690054580461$ |
| 6 | 24 | $-0.242466474121622$ | $0.784690054561071$ |
| 8 | 32 | $-0.242466474121627$ | $0.784690054561067$ |
| 12 | 48 | $-0.242466474121628$ | $0.784690054561067$ |
| 20 | 80 | $-0.242466474121627$ | $0.784690054561067$ |

**NUMERICAL.** The reported $-0.24246647$ agrees on rounding. Sampling the last solution gives maximum score density $0.480509135823$ at $s=0.5$ and density range $[0.687745643846,1.274388523453]$. Sampling does not enclose a continuum extremum.

### 6.3. Turning small residuals into a rigorous error bound

**PROVED.** Suppose row and column integrals of $G$ and the function $H+TG$ differ from 1 in sup norm by at most $\epsilon$. Write $R(x),C(y)$ for the row and column integrals of $G$ and $m=\int G$. Repair it by
$$
 g=G+(1-R)+(1-C)-(1-m).
$$
Integration shows that both marginals now equal 1. Since $|1-m|\le\epsilon$, $|g-G|\le3\epsilon$. Thus
$$
 |1-Tg-H|\le \epsilon+\tfrac12(3\epsilon)=5\epsilon/2.
$$
If $G\ge g_0>3\epsilon$ and $H\ge h_0>5\epsilon/2$, this $g$ is feasible. The score interval has length 3, so (19) proves
$$
 D-\left(9/g_0+75/(4h_0)\right)\epsilon^2\le V\le D.
\tag{21}
$$
The **square** of the residual is why a modest-degree polynomial suffices. The lower estimate uses an exactly feasible density despite having found the proposed weights with floating point.

### 6.4. Reproducing the certificate using integers

**PROVED · Polynomial identities.** In this paragraph write $z=2y$ and use $B_0(z)$ on $0\le z\le1$ and $B_0(2-z)$ on $1\le z\le2$ for $B(y)$. The three score panels of $H$ are $L,M,L^*$, where $p^*(t)=p(1-t)$. The witness has $A=A^*$ and $M=M^*$. Endpoint values may be chosen from either panel without changing integrals. Define
$$
 [p,q](t)=\int_0^{1-t}p(x)q(t+x)\,dx,\qquad
 S(p)=(p+p^*)/2.
$$
For the first half of the row integral after removing $A/2$, split $z$ at $x$. The part $z<x$ gives $\int_0^x B_0(z)L(1-x+z)\,dz=[B_0,L]^*(x)$. The part $z>x$ gives $[M,B_0](x)$ after substituting $z=x+u$. The second half is the first reflected in $x$, by $z\mapsto 2-z$. Thus
$$
 R=A\, S([B_0,L]^*+[M,B_0]).
$$
For $0\le z\le1$, the column integral over $x<z$ is $B_0(z)\int_0^z A(x)M(z-x)\,dx$. For $x>z$ use $x=z+u$. This gives
$$
 C(z/2)=B_0(z)\big([A,M^*]^*(z)+[L^*,A](z)\big).
$$
For $s=t-1$ substitute $x=1-t+z$, obtaining $c(t-1)=[B_0,A]^*(t)/2$. For $s=t$, the part $0\le x\le1-t$ gives $[A,B_0](t)/2$ and $x\mapsto1-x$ gives $[A,B_0](1-t)/2$ for the rest. Hence $c(t)=S([A,B_0])(t)$. The last panel reflects the first. The score checks therefore use $L(1+c(t-1))$ and $M(1+c(t))$. As a cross-check the integral of $R$ must equal each of $\int C$ and $\int Hc$.

**PROVED · Range and series bounds.** The file `data/witness.json` specifies rational coefficients of $T_j(2t-1)$ for each of four polynomials, with $T_0=1,T_1(x)=x,T_{j+1}=2xT_j-T_{j-1}$. The verifier converts to ordinary powers and expands each integral by the binomial theorem. For $p(x)=\sum_j a_j x^j$ and $D_0\ge\deg p$ the range on $[0,1]$ is enclosed by the extreme numbers
$$
 b_i=\sum_{j\le i} a_j\binom ij/\binom{D_0}j,\qquad 0\le i\le D_0.
$$
Indeed the weights $\binom{D_0}i x^i(1-x)^{D_0-i}$ are nonnegative and sum to one. Their weighted mean of $\binom ij/\binom{D_0}j$ is $x^j$, by canceling factorials and expanding $(x+1-x)^{D_0-j}$. The verifier uses $D_0=256$.

For a positive rational center $b$, put $q=(p-b)/b$, $\|q\|_\infty\le r<1$, and $t=(b-1)/(b+1)$. Integrating the geometric series for $1/(1+q)$ gives the log series. Subtracting the log series for $1-t$ from that for $1+t$ gives the odd series for $\log b$. Truncating both at degree $K$ gives
$$
 \int_0^1\log p =
 2\!\!\sum_{\substack{j\le K\\j\ \mathrm{odd}}}\frac{t^j}{j}
 +\sum_{j=1}^K\frac{(-1)^{j+1}}j\int_0^1 q^j
 +E,\qquad
 |E|\le\frac{r^{K+1}/(1-r)+2|t|^{K+1}/(1-|t|)}{K+1}.
$$
This bounds both tails termwise by geometric sums. The code uses $K=72$, exact moments $\int_0^1 x^j=1/(j+1)$, and rational centers $1,3/2,3/4,1/2$ for $A,B_0,L,M$. The multiplicities in (18) are $1,1,2,1$. Finally, for $|v|<1$ the exponential series beyond degree 36 is bounded in absolute value by $2|v|^{37}/37!$ since consecutive term ratios are below $1/2$. All decimal endpoints are rounded outward by integer division.

**NUMERICAL · Exact-arithmetic output.** The standard-library script `code/certify.py` with the supplied rational witness produced `data/certify.txt`. Its largest absolute residual is below $4.90\cdot10^{-14}$. The upper bound on the repair gap is $1.19154982\cdot10^{-25}$. The enclosed intervals are
$$
\begin{aligned}
 -0.242466474121626914440943029 &\le V\\
 &\le -0.242466474121626914440942909,\\
 0.784690054561067457641304236 &\le \rho\\
 &\le 0.784690054561067457641304330.
\end{aligned}
$$

**PROVED · Stress test.** A small gradient in a finite polynomial basis alone could miss a narrow feature between quadrature nodes. Inequality (21) instead requires uniform residuals for entire panels, checked by the polynomial range calculation. Neither convergence of Newton's method nor an assumed analytic shape of the optimizer is needed for the implication from the rational checks to the interval.
