## 3. Approximating a target from the interior

**PROVED · Lemma.** In (1) the same supremum is obtained using Lipschitz densities $g$ such that for some constants $b,B,\eta>0$,
$$
 b\le g\le B,\qquad Tg\le 1-\eta.
\tag{5}
$$
No prior regularity, existence or numerical location of a maximizer is needed.

Take a feasible density of finite entropy. First mix it with weight $\delta\in(0,1)$ of the uniform density. By concavity the new value is at least $(1-\delta)\Phi(g)+\delta\Phi(1)$, and $\delta$ can be arbitrarily small. Rename this mixture $g$. It satisfies $g\ge\delta$ and $Tg\le1-\delta/2$.

**PROVED · Truncation with exactly uniform marginals.** For $M>1$ put $p=\min(g,M)$. Let $R(x)$ and $C(y)$ be the row and column integrals of $g-p$, and let $d=\int(g-p)$. Then $0\le R,C\le1$ almost everywhere and $\int R=\int C=d$. Define
$$
 u(x,y)=p(x,y)+R(x)+C(y)-d.
$$
Integration along either coordinate gives 1. As $M\to\infty$, $d\to0$ by integrability. For large $M$, $\delta/2\le u\le M+2$. In the formula for $T$, the $R$ term contributes at most $d/2$ and the $C$ term at most $d$ by the substitution $y=(s+x)/2$. Thus $Tu\le1-\delta/2+3d/2\le1-\delta/4$ for large $M$. Further, $\|g-u\|_1\le4d$ and $\varphi$ has bounded derivative on $[\delta/4,1]$, so the vacancy integrals converge. For the board integral the truncation error is at most $\int_{\{g>M\}}g\log g$, which tends to zero since the positive part is integrable. The subsequent correction has $L^1$ norm at most $3d$. On $[\delta/2,M+2]$ the derivative of $\varphi$ is bounded by $1+|\log(\delta/2)|+\log(M+2)$. Since $d\log M\le\int_{\{g>M\}}g\log g$, the change from the correction tends to zero too.

**PROVED · Smoothing at the boundary.** Fix this $u$, with upper bound $B$. Let $v$ be the mean of $u((x-a)\bmod 1,(y-c)\bmod 1)$ over $0\le a,c\le\epsilon$, for $\epsilon<1/2$. All translates have uniform marginals, so the same is true of $v$. The moving averaging square has symmetric difference in area at most $2\epsilon(|\Delta x|+|\Delta y|)$ under a shift, by comparing the two coordinate intervals separately. This gives a Lipschitz representative of $v$. It has the same pointwise bounds, and convexity yields $\int\varphi(v)\le\int\varphi(u)$.

Use zero extensions to the plane to compare a wrapped translate on the board with the ordinary translate of $u$. They agree except in the two vertical boundary strips of total width $2a$ and the two horizontal strips of total width $2c$. Their values differ by at most $B$. On a section $y=(s+x)/2$ these strips cover at most $2a+4c$ in the $x$ coordinate. The ordinary translate projects to $Tu(s+a-2c)$ by substitution, with the projection integral here taken over the entire line. Thus, writing $\bar f(s)$ for the mean of $Tu(s+a-2c)$, we have
$$
 |Tv(s)-\bar f(s)|\le3B\epsilon.
$$
In particular $Tv\le1-\delta/8$ for small enough $\epsilon$. The two vacancy integrals for $Tv$ and $\bar f$ differ by $O_{\delta,B}(\epsilon)$, because the vacancies lie in $[\delta/8,1]$ and outside $[-3,4]$ both are 1. By convexity and translation invariance,
$$
\int_{\mathbb R}\varphi(1-\bar f)\le
 \int_{\mathbb R}\varphi(1-Tu).
$$
Hence $\Phi(v)\ge\Phi(u)-O_{\delta,B}(\epsilon)$. Choosing $\delta$, then $M$, then $\epsilon$ proves the lemma. The control of the wrapped strips is essential because a wrapped translation need not preserve score capacities.

### 3.1. Fractional weights on the finite board

**PROVED.** Fix $g$ satisfying (5). For each cell $e=(i,j)$ let
$$
 w_e=n\int_{\text{cell }e}g,\qquad
 \lambda_s=\sum_{\sigma(e)=s}w_e,\qquad h_s=1-\lambda_s.
$$
The weights sum to 1 at each row and each column, and $b/n\le w_e\le B/n$. We claim, uniformly in $s\in S_n$,
$$
 \lambda_s=(Tg)(s/n)+O_g(1/n).
\tag{6}
$$
The Lipschitz property gives $w_{ij}=g(i/n,j/n)/n+O_g(n^{-2})$. On $2j-i=s$, the allowed $i$ lie in one parity class, and $i/n$ is in $[0,1)\cap[-s/n,2-s/n)$. Conversely every such $i$ supplies one legal $j$. These sample points are spaced $2/n$ apart. Multiply their function values by $2/n$ and compare to the integral of $g(x,(s/n+x)/2)$ over that interval. Each full mesh interval has error bounded by a Lipschitz constant times $(2/n)^2$, and at most two endpoint pieces have length at most $2/n$ each. Halving gives (6), including intervals with no sample. The function $Tg$ is Lipschitz because both clipping endpoints move by at most the score increment and the second argument moves by half that increment on the common interval. Thus for all sufficiently large $n$, $\lambda_s\le1-\eta/2$. Finally,
$$
 \frac1n\sum_e w_e\log(nw_e)\longrightarrow\int\varphi(g),
 \qquad
 \frac1n\sum_{s\in S_n}\varphi(h_s)\longrightarrow
                  \int_{-1}^2\varphi(1-Tg).
\tag{7}
$$
For the first limit $nw_e$ is the cell average and differs from every cell value by $O_g(1/n)$. For the second use (6) and intervals of length $1/n$. In both cases $\varphi$ has bounded derivative on the compact positive range being used.
