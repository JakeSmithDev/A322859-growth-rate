# A variational formula for A322859

**PROVED · Main theorem.** Let $a(n)$ count permutations of $0,\ldots,n-1$ with all $2p(i)-i$ distinct. Changing to $1,\ldots,n$ translates every score by one. Write $P_n=a(n)/n!$. Then
$$
\lim_{n\to\infty}\frac{\log P_n}{n}
 = V := \sup_g \left\{-\int_{[0,1]^2}g\log g-1
                       -\int_{-1}^2 (1-Tg)\log(1-Tg)\right\}.
\tag{1}
$$
Here and below logs are natural, $0\log 0=0$, and the supremum is over nonnegative densities with both coordinate marginals equal to 1 and $Tg\leq 1$ almost everywhere. Extend a density by zero outside the unit square and set
$$
(Tg)(s)=\frac12\int_0^1 g(x,(s+x)/2)\,dx.
$$
We call $f=Tg$ the score density and $h=1-f$ the vacancy density on $[-1,2]$. Write $\Phi(g)$ for the expression in braces. If $\int g\log g=+\infty$, set $\Phi(g)=-\infty$. The proof of (1) uses no external enumeration theorem.

**PROVED · Conventions.** A tag at the start of an argument covers the argument until the next tag. *PROVED* is a mathematical deduction. *CITED* identifies a result checked in the source. *NUMERICAL* records a computation, including computations with exact integers. *HEURISTIC* is motivation or extrapolation only. The numerical appendix includes a rational certificate and the separate proof of what it certifies.

## 1. Audit of the candidate

**PROVED · Geometry.** For a bounded test function $b$, changing variables $s=2y-x$ gives $\int b(s)Tg(s)\,ds=\int b(2y-x)g(x,y)\,dx\,dy$. In particular $\int f=1$, $\int h=2$. Also $\|Tu\|_1\leq\|u\|_1$ by applying the identity to $|u|$, and $\|Tu\|_\infty\leq\|u\|_\infty/2$. Write $\varphi(w)=w\log w$. Its second derivative is $1/w$ on $(0,\infty)$, and continuity at zero together with $\varphi(tw)=t\varphi(w)+tw\log t<t\varphi(w)$ for $w>0$ and $0<t<1$ gives strict convexity on $[0,\infty)$. The feasible set is convex. Thus $\Phi$ is strictly concave on finite-entropy densities that differ on a set of positive area. The inequality $\varphi(w)\ge w-1$ follows from the tangent at 1.

**PROVED · Elementary estimates used below.** For $m\geq 1$, monotonicity puts $\int_1^m\log x\,dx$ between $\log((m-1)!)$ and $\log(m!)$. Thus $\log(m!)=m\log m-m+O(\log(m+1))$. Changing the constant makes the estimate valid at $m=0$ as well. In a fixed rectangular partition with row counts $r_i$, column counts $c_j$ and cell counts $b_{ij}$, the number of unrestricted permutations is
$$
\frac{\prod_i r_i!\prod_j c_j!}{\prod_{ij} b_{ij}!}.
$$
Distribute the distinct rows of each group among the column groups, then biject the rows destined for each column group with its columns. If $b_{ij}/n\to m_{ij}$ and $r_i/n,c_j/n$ tend to positive widths $u_i,v_j$, the factorial estimate after division by $n!$ gives normalized log count $-\sum m_{ij}\log(m_{ij}/(u_i v_j))+o(1)$. This is the negative integral of $\varphi$ of the box density.

**HEURISTIC · Where the score term comes from.** In a short band with $m$ possible scores and $k$ points, model their scores as independent uniform draws in the band. The probability of no repeat in this model is $m!/((m-k)!m^k)$. Its log is
$$
-m\{z+(1-z)\log(1-z)\}+O(\log(m+1)),\qquad z=k/m.
$$
At the continuum scale $m/n$ is the band width and $z$ approximates $f$. Adding the bands and using $\int f=1$ gives the two remaining terms of (1). This reasoning ignores dependence through the permutation and residue classes. Sections 2 to 5 prove the formula without this assumption.

**PROVED · Uniform test.** For $g=1$, the density $K=T1$ is $(1+s)/2$ on $[-1,0]$, $1/2$ on $[0,1]$, $(2-s)/2$ on $[1,2]$, and zero elsewhere. This follows by measuring $[0,1]\cap[-s,2-s]$. Thus
$$
\int_{-1}^2\varphi(1-K)=4\int_{1/2}^1w\log w\,dw+\tfrac12\log(\tfrac12)=-\tfrac34,
$$
using the antiderivative $w^2(\log w/2-1/4)$. Consequently $\Phi(1)=-1/4$.

**PROVED · Toroidal test.** For toroidal semiqueens the score is $y-x$ modulo 1. A density of mass one bounded by one on a circle of length one is identically one almost everywhere. The candidate therefore has maximum $-1$ relative to $n!$, since $\int\varphi(g)\geq0$ and $g=1$ attains zero. For even $n$ a permutation of differences is impossible. Their sum would be both $0$ and $n(n-1)/2\equiv n/2$ modulo $n$.

**CITED · Odd sizes.** [Eberhard, Manners and Mrazović, Theorem 1.2](https://arxiv.org/pdf/1510.05987#page=2) gives $(e^{-1/2}+o(1))(n!)^3/n^{n-1}$ ordered pairs of bijections whose sum is a bijection for odd $n$.

**PROVED · Normalization.** Reindex any first bijection to be $x\mapsto -x$. Each fixed first bijection gives the same number of admissible second bijections, so divide by $n!$. Dividing once more by $n!$ for the probability and using the factorial estimate gives log rate $-1$ on odd sizes. The continuum check does not detect the even obstruction.

**CITED · Two diagonal families.** In [Simkin, Definition 2.9, Theorem 2.24 and Claim 2.23](https://arxiv.org/pdf/2107.13460), the board entropy is negative relative entropy, and each diagonal vacancy measure contributes negative relative entropy from the uniform probability on an interval of length two. The constant in that formula is $2\log 2-3$. The maximum lies in $[-1.9449,-1.94]$. [Theorem 1.1](https://arxiv.org/pdf/2107.13460#page=1) gives the associated counting rate.

**PROVED · Queens test.** Each vacancy density $h_\pm$ has mass one, so its relative entropy is $\int h_\pm\log h_\pm+\log 2$. The two log terms cancel $2\log 2$. The result is
$$
-\int g\log g -3-\int h_+\log h_+ - \int h_-\log h_-,
$$
precisely two score penalties and the $-1$ for using $n^n$ in place of $n!$. On the centered square the cross sections at sum or difference $s$ have length $1-|s|$ in the first coordinate. At uniform density each vacancy term integrates to $2\int_0^1 w\log w\,dw=-1/2$. The uniform value is $-2$ relative to $n^n$, or $-1$ relative to $n!$. This resolves the normalization in the comparison.
