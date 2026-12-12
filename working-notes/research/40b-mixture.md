### 40.2. A mixture with a strict moment bound

**PROVED.** For each $k\ge1$, including $k=\infty$, construct $\eta$ with
$$
 \mathbb E \eta^j=\mathbf1_{j\le k}\quad(j\ge0),\qquad
 \mathbb E e^{\operatorname{Re}(d(\eta-1))}
 \le
 \begin{cases}
 e^{|d|^2},&k=1,\\
 e^{\kappa |d|^2},&k\ge2,
 \end{cases}
 \qquad \kappa=\frac{48}{25\log7}<1 .
\tag{359}
$$
For $k=1$ use Section 9.1. For $k\ge2$ take $R=9/5$, $\eta=R e^{\mathrm i\theta}$, and on the circle use density
$$
 \frac1{2\pi}\left(1+2\sum_{j=1}^k R^{-j}\cos(j\theta)\right).
$$
With $r=1/R$, the infinite expression in parentheses is $(1-r^2)/|1-r e^{\mathrm i\theta}|^2$ by the geometric series. Removing the tail costs at most $2r^{k+1}/|1-r e^{\mathrm i\theta}|$. This costs at most the fraction $2r^3/(1-r)<1$ of the infinite expression, using $|1-r e^{\mathrm i\theta}|\le1+r$. Thus the density has a common strictly positive lower bound. Normalization and the moments follow by Fourier orthogonality.

For a complex unit number $u$ the real variable $W=\operatorname{Re}(u(\eta-1))$ is centered, bounded above by $b=14/5$ and has variance $\sigma^2=(R^2-1)/2=28/25$. Indeed $\mathbb E(\eta-1)^2=0$, $\mathbb E|\eta-1|^2=R^2-1$, so its real projection in every direction has half that second moment. For $t\ge0$ the exponential moment of $W$ is bounded by that of the two-point variable with values $a=-\sigma^2/b=-2/5$ and $b$, with mass $p=1/8$ at $b$. The latter variable has the same mean and variance. To see the upper bound, use the quadratic polynomial matching $e^{tx}$ at $a,b$ and matching its derivative at $a$. The three linear conditions determine it since a quadratic with a double zero at $a$ and zero at $b$ vanishes. At any other $x<b$, subtract this interpolant and a multiple $D(y-a)^2(y-b)$ from $e^{ty}$ so that the difference also vanishes at $x$. Applying Rolle's theorem three times to the three zeros and the additional derivative zero gives $6D=t^3e^{t\xi}\ge0$ at some intermediate point. Thus the interpolant majorizes $e^{tx}$ on the required half-line. Its expectation depends only on the first two moments and equals the two-point exponential moment.

For the two-point variable set $v=t(b-a)$ and $l=\log((1-p)/p)$. Its log exponential moment equals
$$
 (1/2-p)v+\log\cosh((v-l)/2)-\log\cosh(l/2).
$$
The function $s\mapsto\log\cosh\sqrt s$ on $s\ge0$ is concave. Its derivative is $\tanh\sqrt s/(2\sqrt s)$ with limit $1/2$ at zero. This decreases since $\tanh x$ is the integral from zero of the decreasing function $1/\cosh^2 x$ on $x\ge0$. Using the tangent at $s=l^2/4$ and $\tanh(l/2)=1-2p$, the linear terms cancel and the result is at most
$(1-2p)v^2/(4l)=\kappa t^2$.
Finally $\log7>2\sum_{j=0}^4 (3/4)^{2j+1}/(2j+1)>48/25$ by integrating the geometric series for $2/(1-x^2)$ and comparing fractions. This proves (359) taking $t=|d|$.

Given (356), mix these laws with masses $m_k-m_{k+1}$ at finite $k\ge1$ and $\lim_j m_j$ at infinity. The masses are nonnegative, sum to 1 and telescope to $\mathbb E\eta^j=m_j$. In particular the strict estimate applies to the part of mass $m_2$. If $m_2\ge m>0$, the entire mixture satisfies
$$
 \mathbb E e^{\operatorname{Re}(d(\eta-1))}\le e^{\kappa_m |d|^2}
 \quad\text{for a fixed }\kappa_m<1 .
\tag{360}
$$
Indeed for $0<s=|d|^2\le16$ the log of $(1-m)e^s+m e^{\kappa s}$ divided by $s$ is strictly below 1 with limiting value $1-m(1-\kappa)<1$ at zero. Take its maximum and $3/4$, which suffices for larger $|d|$ since $|\eta-1|\le3$.

**PROVED · Why the two radii matter.** With radius 2 also for $k=2$ the same density formula fails (359), even with exponent coefficient 1. Test $d=-1$. Dividing the left side by $e$ gives by Fourier expansion
$$
 \sum_{j\ge0}\left(\frac1{(j!)^2}-\frac1{j!(j+1)!}
                            +\frac1{2j!(j+2)!}\right)>1 .
$$
All terms are positive and the first three alone total $1/4+7/12+17/96>1$. The bound in Section 9.1 for the first component would lose its strict margin at a half-full score. Both issues are relevant to the interpolation.

**NUMERICAL · Radius test.** The preliminary scan in `code/score_mixture.py`, `data/score-mixture.txt` gave maxima of the sampled log moment divided by squared radius of the test argument of 1.033001316855 and 0.851774147694 for $k=2$ at angular radii 2 and 1.8 respectively. The scan uses 20 terms per Fourier coefficient of the exponential. The proof of (359) does not depend on it.
