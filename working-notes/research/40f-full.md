### 40.6. An integral for the rate and a local limit throughout the lower tail

**PROVED · Mean and variance parameters.** Write
$$
 t_N(x)=x V_N'(x),\qquad s_N^2(x)=x t_N'(x),\qquad 0<x\le1 .
$$
Both are positive. In particular $t_N$ increases from 0 to $\mu_N$ and the rate in (1) is also given by
$$
 \begin{aligned}
 \mu_X&=\frac5{24},\qquad \mu_Y=2-3e^{-1/2},\\
 -\log\rho&=\int_0^1 \frac{t_N(x)}{x}\,dx,\qquad
 t_N(x)=\int_{-1}^2\frac{\sum_{j\ge0} d_j x^{d_j}c(s)^j/j!}
                                 {U(c(s),x)}\,ds .
 \end{aligned}
\tag{367}
$$
The $c$ in the integral is the solution at the current weight $x$. Stationarity gives the last identity by direct differentiation in $\tau=\log x$. It implies positivity since the term at $j=2$ is positive for interior scores. The value $V_N(1)=0$ and the derivative at zero from (343) justify integration to obtain the rate identity. At $x=1$, $c=K=T1$ and the counts in the integrand have Poisson law of mean $K$. The expected $d_j$ for $X$ is $K^2/2$ and for $Y$ it is $K-1+e^{-K}$. The ramps and plateau give $\int K^2/2=5/24$ and $\int e^{-K}=4(1-e^{-1/2})+e^{-1/2}$. This proves the endpoint values.

To verify positivity of $s_N^2$, take the second derivative of the stationary value in $\tau$. It is the joint Hessian in the direction of unit $\tau$ increment and the corresponding log derivatives. Terms involving second log derivatives vanish by stationarity. For general log increments let $z$ be their sum at a cell. On each nonempty section take the probability distribution with density proportional to $\nu$ along the section, and let $\bar z_s$ and $\operatorname{Var}_s(z)$ be its mean and variance for $z$. In direction $z$, the first two derivatives of $\log c(s)$ are $\bar z_s$ and $\operatorname{Var}_s(z)$ by the quotient rule. The joint second derivative of $\log U$ is therefore
$$
 \operatorname{Var}_{J}\!\big(d_J+J\bar z_s\big)+
       \mathbb E[J]\operatorname{Var}_s(z),
 \qquad
 \Pr(J=j)=\frac{x^{d_j}c(s)^j}{j!\,U(c(s),x)}.
\tag{368}
$$
Indeed the first logarithmic derivative of each summand is $d_j+j\bar z_s$ and its second logarithmic derivative is $j\operatorname{Var}_s(z)$. Differentiating the log of the sum gives the variance plus the mean shown. All differentiations are justified by the factorial bounds in Section 40.3. The first variance is positive in the interior since $d_0=d_1=0$ and $d_2=1$ preclude a constant value even after adding a linear function of $J$. The other terms of (328) are linear in the directions. Thus after inserting the log response and integrating we have $s_N^2(x)>0$.

**PROVED · Local limit.** Set $h_n=\sqrt{n s_N^2(x)}$ and $\ell=n t_N(x)$, allowing this center to be nonintegral. Uniformly for $0<x\le1$ as $n t_N(x)\to\infty$,
$$
 \sup_{k\in\mathbb Z}
 \left| h_n\,\mathbb P_x(N=k)
  -\frac1{\sqrt{2\pi}}\exp\left(-\frac{(k-\ell)^2}{2h_n^2}\right)\right|
       \longrightarrow0.
\tag{369}
$$
In fact $s_N^2/t_N$ has limit 1 at zero by (343) and is positive and continuous up to 1. Hence $h_n\to\infty$ and $h_n=O(\sqrt n)$. On a compact subinterval of $(0,1]$ the variance parameter has a common positive lower bound. By Section 40.3, uniformly on a sufficiently small central arc,
$$
 V_N(xe^{\mathrm i\theta})-V_N(x)
  =\mathrm i t_N(x)\theta-\tfrac12 s_N^2(x)\theta^2
                                      +O(|\theta|^3).
$$
Shrink the arc so its real part is at most $-s_N^2(x)\theta^2/4$. The characteristic function is the ratio in (366). On the central arc apply (327) extended by Section 40.3, multiply by $e^{-\mathrm i\ell\theta}$ and use $u=h_n\theta$. The result converges uniformly on bounded $u$-intervals to $e^{-u^2/2}$ and is bounded by $K'e^{-u^2/4}$ throughout the rescaled arc. Outside the arc (366) gives integral $o(1)$ in the variable $u$, since the length is $O(\sqrt n)$. For all sufficiently small $x$ instead use (350) and the derivative bounds following it, giving the same conclusion in integral absolute error with a possibly different Gaussian majorant. To see the uniformity, take a fixed small upper cutoff for (350) and use the compact-interval argument from that cutoff through 1.

Inverting the characteristic function by circle integration now costs $o(1)$ after multiplication by $h_n$, uniformly in $k$, since the extra factor $e^{-\mathrm i(k-\ell)u/h_n}$ has modulus 1. The limiting integral of $e^{-u^2/2} e^{-\mathrm i y u}$ divided by $2\pi$ is $e^{-y^2/2}/\sqrt{2\pi}$. This follows from the Gaussian identity of Section 10.3. This proves (369). Summing over any fixed bounded interval of $(k-\ell)/h_n$ gives its normal mass by Riemann integration. As the interval increases to the whole line, the remaining probability tends uniformly to zero since the total mass is 1.

**PROVED · Point and cumulative probabilities.** For integer $\ell\to\infty$ with $0<\ell/n\le\mu_N$, let $x\in(0,1]$ be the unique solution of $t_N(x)=\ell/n$. Then
$$
 \Pr(N=\ell)=(1+o(1))
     \frac{C_N(x)e^{nV_N(x)}x^{-\ell}}{\sqrt{2\pi}\,h_n},
 \qquad
 \frac{\Pr(N\le\ell)}{\Pr(N=\ell)}
    =(1+o(1))\sum_{j\ge0}x^j e^{-j^2/(2h_n^2)} .
\tag{370}
$$
Here $\Pr$ is unrestricted. The first assertion follows by (355), (369) at the center and $\Pr(N=k)=Z_n(x)x^{-k}\mathbb P_x(N=k)$. In particular it extends (348) exactly as asserted. For the second formula use the same identity to sum $x^j\mathbb P_x(N=\ell-j)$ over $j\ge0$, with probabilities zero outside the possible range. When $(1-x)h_n\to\infty$, the Gaussian-weighted sum in (370) is asymptotic to $1/(1-x)$. Indeed the relative error is at most
$(1-x)\sum j^2 x^j/(2h_n^2)=x(1+x)/(2h_n^2(1-x)^2)$
by twice differentiating the geometric series. The uniform absolute error from (369) in the probability sum times $h_n$ is $o(1)/(1-x)$, giving the desired relative bound. When $(1-x)h_n$ is bounded, the displayed sum in (370) is bounded below by a constant times $h_n$ by summing through $\lfloor h_n\rfloor$ and using $\log x\ge-2(1-x)$ near 1. Sum (369) just through $j\le A h_n$ for fixed $A$, with error $o(h_n)$ in the rescaled sum. The tails after division by $h_n$ are uniformly small for large $A$ by the normal mass conclusion and the Gaussian integral. This proves the other case. Any contrary sequence admits a subsequence with the product bounded or tending to infinity, which proves uniformity.

**PROVED · Unrestricted variance check.** For the pair statistic the normal limit in (369) at $x=1$ has
$$
 s_X^2(1)=623/2880 .
\tag{371}
$$
At $x=1$ the log Hessian in (357) is $\int z^2$. At fixed logs and $\tau=0$ the second derivative in $\tau$ is $\int(K^3+K^2/2)=19/48$. Indeed if $J$ is Poisson with mean $K$, expand $(J(J-1))^2=(J)_4+4(J)_3+2(J)_2$, where $(J)_j$ denotes a falling factorial of mean $K^j$ by the defining series. Subtract the squared mean and divide by four. Integrate using $\int K^3=3/16$. The mixed derivative is the functional $\int K Tz$. The row and column integrals of $K(2y-x)$, using $x$ now for a board coordinate, are
$$
 r(x)=\tfrac38+x(1-x)/4,\qquad
 d(y)=\tfrac14+y(1-y).
$$
For the first, integrate $K$ between $-x$ and $2-x$ with weight $1/2$, removing from the full integral the two triangles of widths $1-x,x$. For the second, integrate from $2y-1$ to $2y$. At $y\le1/2$ the result is $1/2-(1-2y)^2/4$ and reflection covers the other half. Their common mean is $m=5/12$. Thus $r+d-m$ has these same two marginals. Its inner product with any log sum $z$ equals the mixed derivative, so the responding log sum is its negative as in (346). Subtract its squared norm from $19/48$. That norm squared is $m^2+(1+1/16)/180$ since $\int_0^1 x(1-x)\,dx=1/6$ and $\int_0^1 x^2(1-x)^2\,dx=1/30$. This gives (371).

**PROVED · Stress test.** A bound on the moment generating function for $X$ beyond weight 1 would be false on the scale used here. On both row parities take the values in consecutive increasing order within their respective disjoint consecutive blocks. Each block then uses one score. For $n$ even this gives $X=2\binom{n/2}{2}$, so even this permutation alone contributes $x^{n(n-2)/4}/n!$ at fixed $x>1$, with log divided by $n$ unbounded. The one-sided expansion at 1 and the use of (366) on the unit circle avoid that problem. The claimed coefficient asymptotic in (370) covers the lower tail through its central scale.

### 40.7. Checking the interpolation

**PROVED · A direct variance calculation.** Under the unrestricted uniform law,
$$
 \mathbb E X=\frac5{24}n+O(1),\qquad
 \operatorname{Var}(X)=\frac{623}{2880}n+O(1) .
\tag{372}
$$
The local limit alone need not give convergence of second moments. For a direct check, call an unordered pair of cells on one score a pattern. With $l_s$ the section lengths, put
$$
 B=\sum_s\binom{l_s}{2},\qquad A=\sum_s\binom{l_s}{3}.
$$
We have $\mathbb E X=B/(n)_2$ as in Section 39.5. The section mesh gives
$B=n^3\int K^2/2+O(n^2)$ and $6A=n^4\int K^3+O(n^3)$. Indeed $l_s/n$ has uniform error $O(1/n)$ from $K$ at the label midpoint and the latter function is Lipschitz. For $n\ge4$ let $D$ count ordered pairs of patterns using four different rows and columns. Then
$$
 \mathbb E X^2=B/(n)_2+6A/(n)_3+D/(n)_4 .
$$
The first term uses identical patterns. Distinct patterns sharing a cell must use three cells of one score, with six ordered choices per triple. Other compatible pairs are counted by $D$, and any specified $j$ nonconflicting cells occur with probability $1/(n)_j$.

Let $r_i,d_j$ be the numbers of patterns incident to row $i$ and column $j$. Then
$$
 D=B^2-\sum_i r_i^2-\sum_j d_j^2+O(n^4).
$$
Only pairs sharing at least two row or column vertices can cause overcounting in the subtraction. For each first pattern there are $O(n)$ such second patterns. For two prescribed rows choose the column in one of them and the equality fixes the other column. Two prescribed columns work the same way. For one prescribed row and column either the cell is shared and we choose its partner on that score, or we choose the other row and the equality determines the remaining column. There are boundedly many choices of which vertices to share, and $B=O(n^3)$, proving the error bound.

Now $r_i=\sum_j(l_{2j-i}-1)=n^2 r(x_i)+O(n)$ and $d_j=n^2 d(y_j)+O(n)$ by the mesh estimate and the integrals in (371). In computing the variance,
$(n)_4^{-1}-(n)_2^{-2}=4n^{-5}+O(n^{-6})$
by multiplying the first-order expansions of the four scalar factors. The coefficient of $n$ is thus
$$
 5/24+3/16+4(5/24)^2-\int r^2-\int d^2 .
$$
This equals (371), since $2(5/24)=m$ and $\iint(r+d-m)^2=\int r^2+\int d^2-m^2$. All errors after these divisions are $O(1)$.

**NUMERICAL · Integrating the collision penalty.** We used (367) to estimate $\rho$ along both paths, using the same spatial quadrature design as Section 6 but optimizing separately at each positive weight. The last quadrature, in the weight $x$, never uses the endpoint $x=0$. With degree 14 and spatial Gauss order 42, `code/weight_path.py` gives the following estimates. Results at degrees 4 and 8 and all sampled profiles are in `data/weight-path.txt`.

| Weight quadrature order | From pairs $X$ | From excess $Y$ |
|--:|--:|--:|
| 4 | 0.7847040458031185 | 0.7846932218195933 |
| 8 | 0.7846900583454274 | 0.7846900547843931 |
| 12 | 0.7846900545624700 | 0.7846900545610891 |
| 16 | 0.7846900545610679 | 0.7846900545610673 |
| 24 | 0.7846900545610673 | 0.7846900545610672 |
| 32 | 0.7846900545610673 | 0.7846900545610672 |

The computation uses the series through degree 32 in $c$ for $U$ and its derivatives, including shifted factorial coefficients where differentiated. It obtains $t_N/x$ directly from the weight derivative in (367). At $x=1$ it gives $t_X=0.208333333333333$ and $s_X^2=0.216319444444445$. These are floating-point checks. The certified intervals of Section 6 use a separate calculation.

**PROVED · What is being integrated.** In a finite weighted model the derivative of the log generating function is exactly $\mathbb E_x N/x$, by differentiating its polynomial. The parameter $t_N$ in (367) is the limiting center per point by (369). For each fixed $0<x<1$ it is also the limit of $\mathbb E_x N/n$ by differentiating the analytic estimate on a circle as in (344). At $x=1$ the pair case is (372), and $Y\le n$ gives the expectation limit from concentration in (369) by splitting at any fixed deviation. Formula (367) was obtained by differentiating the stationary value, so it does not require interchanging a limit with an integral at $x=0$.
