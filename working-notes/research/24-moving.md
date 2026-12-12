## 24. When the slope varies with the board size

**PROVED · Uniform theorem.** Reduce signs and common factors as in Section 13, and suppose $u\ge v\ge1$ are coprime. In this section the integers may depend on $n$. Put
$$
 A_{u,v}=\frac1{2u}\left(1-\frac{v}{3u}\right),
 \qquad N_{n,u,v}=\sum_{d\ge1}(n-ud)_+(n-vd)_+.
$$
Here $z_+=\max(z,0)$. The constants $C_{u,v}$ and $V_{u,v}$ refer to the fixed-coefficient problems of Sections 13–14, even when indexed by a moving pair. Uniformly over **all** these pairs,
$$
 \log P_n(u,v)
 = n V_{u,v}+\log C_{u,v}
       +n A_{u,v}-\frac12-\frac{N_{n,u,v}}{n^2}+o(1).
\tag{114}
$$
In particular $\log C_{u,v}=1/2+O(1/u)$ as $u\to\infty$. For $u\to\infty$ with $u=o(n)$ one has $P_n(u,v)\sim\sqrt e\,e^{n V_{u,v}}$. Whenever $u/\sqrt n\to\infty$,
$$
 P_n(u,v)\sim \exp\!\left(-\frac{N_{n,u,v}}{n(n-1)}\right).
\tag{115}
$$
The latter exponent is minus the exact expected number of unordered pairs of points having equal scores in an unrestricted permutation. Thus the formula also describes the transition from a growing number of possible collisions to a bounded one.

### 24.1. Counting potential collisions

**PROVED.** An unordered pair of cells with equal score must have displacement $(ud,vd)$ for $d\ge1$ when ordered by increasing row. Indeed $u(j'-j)=v(i'-i)$ and coprimality imply these integer multiples. There are $N=N_{n,u,v}$ such pairs, each present in a uniform permutation with probability $1/(n(n-1))$. If $b_s$ is the number of cells at a label $s$, then $\sum_s b_s^2=n^2+2N$ by counting ordered pairs including equal cells. Also $b_s\le1+(n-1)/u$ by row spacing.

We will need
$$
 \frac N{n^2}=n A_{u,v}-\frac12+O(u/n)\qquad(u\le n).
\tag{116}
$$
Indeed let $h=u/n$, $\tau=v/u$ and $f(t)=(1-t)_+(1-\tau t)_+$ for $t\ge0$. The integral on $[0,1]$ is $(1-\tau/3)/2$. On the mesh of length $h$, the trapezoid rule has error $O(h^2)$ uniformly. On each interval entirely inside $[0,1]$ the function is quadratic with second derivative at most two in modulus, so integrating the difference from the linear interpolant costs at most $h^3$ by expansion. The single possible interval crossing 1 costs at most $2h^2$ by the Lipschitz bound. All later terms are zero. Thus $h(1/2+\sum_{d\ge1} f(dh))$ equals this integral up to $O(h^2)$, proving (116). We also have $N/n^2\le n/u$ directly by the number of displacements.

### 24.2. Uniform control of the fractional optimum

**PROVED.** It suffices first to consider $u\to\infty$, $u<n$. All constants below can be taken independent of $u,v$. Put $\kappa=1/u+1/n$. By Section 13.2 and its normalization the true factors satisfy
$$
 A=1+O(1/u),\quad B=1+O(1/u),\quad H=1+O(1/u).
$$
Indeed $H\in[1-1/u,1]$, the normalized $A$ has maximum to minimum ratio at most $(1-1/u)^{-1}$, and the column denominator is then $1+O(1/u)$. The factors are Lipschitz for each fixed pair. We require uniform bounds on their total variations, in the sense of Section 7.4.

Extend $H$ constantly by 1, and extend $B$ by zero for use in $T_{u,v}$. Integrate consecutive differences of each formula, bounding the variation by integrating the sum of absolute differences. In $T_{u,v}(AB)$ the argument of $B$ moves monotonically along a partition in $s$, and the extension adds only its two endpoint jumps. In each reciprocal marginal the argument of $H$ moves monotonically. Taking the reciprocal multiplies variation by at most the inverse square of the lower bound on the denominator. Consequently, with variations below measured on the original intervals,
$$
 \operatorname{Var}H
 \le \frac{\int A}{u}(\operatorname{Var} B+2\|B\|_\infty),
 \qquad
 \operatorname{Var} A+\operatorname{Var}B\le C\operatorname{Var}H .
$$
For large $u$ absorb the multiple of $\operatorname{Var}H/u$ on the left. Thus all three variations are $O(1/u)$. The same is true for their logs and for the board product in each coordinate separately by the product bound of Section 7.4. These assertions do not require a uniform bound on the second derivatives.

Use the aligned samples of Section 13.2. In each section the product $AB$ has variation $O(1/u)$ along the clipped interval by monotonicity of both arguments. The mesh is $u/n$ with section factor $1/u$. Comparing cells with their samples, the integral error is bounded by the mesh times the variation plus two endpoint intervals of that mesh times a sup bound, all divided by $u$. Hence $H(s_k)(1+T_n(AB)(k))-1=O(1/n)$ uniformly, also when the interval is empty. The marginal errors of the fully sampled product are $O(1/(nu))$ by the variation bounds. Optimizing its sampled vacancy first thus leaves both grid marginal errors $O(1/n)$.

The ball proof of Section 7.3 now applies with common constants because $T_n1\le1$, the factor bounds and gradient bounds are uniform, and a section still visits each row and column at most once. Its norm estimates and the reciprocal equations change both coordinate factors by $O(1/n)$ in sup norm. The optimal grid vacancies also differ uniformly by $O(1/n)$ from the samples by the section estimate. In particular
$$
 p_{ij}=(1+O(\kappa))/n,\qquad
      \alpha=\max_s f_s=O(\kappa),\qquad
       \|P-J_n\|\le\|P-J_n\|_F=O(\kappa).
\tag{117}
$$
For the middle bound use $b_s\le1+(n-1)/u$.

There are two useful comparisons of the finite exponent. First,
$$
 n|V_n-V_{u,v}|=O(1/u+u/n).
\tag{118}
$$
For the fully sampled dual the row and column log terms and the two-dimensional term have midpoint errors $O(1/(nu))$ by variation, telescoping the latter in the two coordinates. Combine the score terms as $H-1-\log H$, since the remaining constant integrals are exact. This function is zero outside the score interval, has variation $O(1/u)$ and sup norm $O(1/u^2)$ by the uniform factor bounds and Taylor expansion at one. The shifted midpoint rule has error $O(1/(nu))$ on its shifted interval, and the endpoint discrepancies have additional cost $O((u/n)u^{-2})$ by Section 13.2. This proves the $O(1/u)$ part of (118) after multiplication by $n$. Passing to the optimal grid factors costs $O(u/n)$ after that multiplication by (19). Indeed the squared differences of the densities and vacancies are uniformly $O(n^{-2})$ and the domains have total normalized measure $1+u+v$. This proves (118).

Second, directly on the grid we have
$$
 nV_n=-\frac12-\frac{N}{n^2}+O(n\kappa^2).
\tag{119}
$$
At the exact solution the dual equals the primal by (19). The board contribution to $nV_n$ is $-\sum p_{ij}\log(np_{ij})$, of size $O(n\kappa^2)$ by (117) because the linear terms cancel by the total mass. The remaining part is $-\sum_s\psi(f_s)$ with $\psi$ from Section 13.3. Since $\sum f_s=n$ and $\alpha=O(\kappa)$, it differs from $-\sum f_s^2/2$ by $O(n\kappa^2)$ by the series for $\psi$. Replacing $f_s$ by $b_s/n$ in the squared sum has the same error, by (117) and $\sum(b_s/n)^2\le n\kappa$. Apply the ordered-pair count of Section 24.1 to obtain (119).

### 24.3. The constant when lines get short

**PROVED.** We show, still for $u\to\infty$ and $u<n$, that
$$
 P_n(u,v)=(\sqrt e+o(1))e^{nV_n}.
\tag{120}
$$
The number of score labels is no longer $O(n)$, so we give separate probability bounds for this case.

Retain the independent complex multipliers and the notation of Section 9 for the new score map. Formula (34) is exact for any finite number of labels, with $\sum_s f_s=n$. The row and column concentration and the second-moment bound for $\ell$ in Section 9.2 still hold because the labels in each row and column are distinct and the weights are bounded by $2/n$ for large $n$. For any deterministic pair of unit vectors $x,y\in\mathbb C^n$, the coefficient vector in $x^*\Delta y$ satisfies
$$
 \sum_s\left|\sum_{\sigma(i,j)=s}\bar x_i p_{ij} y_j\right|^2
 \le (\max_s b_s)\sum_{ij}|x_i|^2p_{ij}^2|y_j|^2
 \le 4\kappa/n
$$
by Cauchy–Schwarz within each score. Cover the complex unit sphere by a Euclidean $1/4$-net of at most $9^{2n}$ unit vectors. Indeed, successively add points at distance greater than $1/4$ from the previous ones until none remain. The disjoint real $2n$-dimensional balls of radius $1/8$ around the chosen points lie in the ball of radius $9/8$ about zero. Comparing volumes by dilation proves the bound and termination. Approximating a maximizing pair of unit vectors by two net points loses at most $\|\Delta\|/2$ by telescoping the two arguments. Formula (36) and a union bound therefore give
$$
 \Pr\{\|\Delta\|>\delta\}\le
          4\cdot 9^{4n}\exp(-\delta^2 n/(128\kappa)).
\tag{121}
$$
This decays faster than $e^{-c n}$ for every fixed $c>0$ at each fixed $\delta>0$. Including the row and column bounds proves (37).

For the exceptional contribution, $\Theta(Z)\le n\|Z\|$. Sum the bilinear forms over the vector coordinates in the definition of $\Theta$, use the operator norm on each, and then Cauchy–Schwarz on the list of coordinate norms. The two squared norm totals are both $n$. Since $\|P\|=1$ and $|\mu|\le n\|\Delta\|$, (38) bounds the $p$-th absolute moment in (39) by
$$
 \exp(o(n))\,\mathbb E\exp(2pn\|\Delta\|)
$$
for each fixed $p>1$. We have $\|\Delta\|\le3$ since $|\Delta_{ij}|\le3p_{ij}$ and $\|P\|=1$. On the event of (121) the cost $e^{6pn}$ is dominated by the tail, and elsewhere the exponential is at most $e^{2pn\delta}$. Taking an upper limit of the log divided by $n$, then $\delta\downarrow0$, proves (39) and hence (40).

The scaling calculation (41)–(43) is unchanged by (117). In (44), the two random score sums have coefficients bounded by $O(1/n)$ with **total absolute sum** $O(1)$, since $\sum p_{ij}^2=O(1)$ and $\sum |(P-J_n)_{ij}|p_{ij}=O(1)$. Thus their squared coefficient sums are $O(1/n)$ regardless of the number of scores. This proves the same variance estimate. In (45)–(47), $\|D\|\le\alpha$, $\operatorname{tr}D=O(1)$ and $\max D_{ss}=O(1/n)$ still hold by the entry bound and the line lengths. Use $\sum_s D_{ss}^{3/2}\le\sqrt{\max D_{ss}}\operatorname{tr}D$ in (47). The Gaussian integrals and their uniform moment bounds then give (48) exactly as there.

It remains to evaluate $C_n$ of (48) in the new regime. With $w,z$ of Section 11, (50) gives
$$
 \operatorname{tr}D
    =2\|P\|_F^2-\tfrac12\|E^\top w\|_2^2
             +O\!\left(\frac{\|P-J_n\|}{1-\|P-J_n\|}\|E\|_F^2\right)
    =2+O(\kappa).
$$
Here $\|E^\top w\|_2^2\le 2\alpha$ by Section 10.3, and $\|P\|_F^2=1+\|P-J_n\|_F^2$ by summing the entries. The terms past the first in $-\log\det(I-D)$ sum to at most $\alpha\operatorname{tr}D/(1-\alpha)$, while the other negative log determinant in (48) is at most $\|P-J_n\|_F^2/(1-\|P-J_n\|^2)$. These bounds follow by summing the eigenvalue series as in Section 11. Thus $\log C_n=1/2+O(\kappa)$, proving (120). For each sufficiently large fixed $u$ the estimates in (117) and this last calculation work with the same absolute constants as $n\to\infty$. Taking $n\to\infty$ in $C_n$ by Section 13.2 therefore proves $\log C_{u,v}=1/2+O(1/u)$ uniformly in $v$.

### 24.4. Matching the regimes

**PROVED.** If $u\to\infty$ and $u\le n^{2/3}$, (118) and (120) give $\log P_n(u,v)=nV_{u,v}+1/2+o(1)$. Equations (116) and the fixed-constant estimate then give (114). If $n^{2/3}<u<n$, (119) and (120) give $\log P_n(u,v)=-N/n^2+o(1)$ since $n\kappa^2=o(1)$. Formula (55) gives $n(V_{u,v}+A_{u,v})=O(n/u^2)=o(1)$, proving (114) here too. For $u\ge n$, the count is unrestricted by row spacing, $N=0$, and the same large-$u$ bounds on $V_{u,v}$ and $C_{u,v}$ give (114). This covers every sequence with $u\to\infty$. For bounded $u$ there are finitely many fixed pairs, to which (54) and (116) apply. If a uniform $o(1)$ were false, one could choose an infinite sequence with an error bounded away from zero. Its coefficients have a bounded subsequence or tend to infinity after passage to a subsequence, contradicting the two conclusions.

For $u=o(n)$ growing to infinity, (116) and (114) give the stated equivalent. When $u/\sqrt n\to\infty$, (55) makes $n(V_{u,v}+A_{u,v})=o(1)$, and $N/(n(n-1))-N/n^2=O(1/u)$ by Section 24.1. This proves (115). For example, if $u/n\to a>0$ and $v/n\to b\ge0$, then $P_n(u,v)$ tends to
$$
 \exp\left(-\sum_{d\ge1}(1-ad)_+(1-bd)_+\right).
$$
Indeed the sum defining the finite mean has a bounded number of potentially nonzero terms and each term converges.

**PROVED · Stress test.** In a growing-coefficient problem, a Riemann sum with a fixed implicit error constant is insufficient. The variation estimates in (118) are uniform, and the $u/n$ error explains why that comparison is used only for shorter meshes. When $u\ge n$, keeping just the fixed-slope limiting factor $\sqrt e$ would predict a probability exceeding one for $u/n$ sufficiently large. The term $-1/2$ in (114) cancels it there. It comes from including each cell paired with itself in $\sum b_s^2$ and is absent from the count of collisions.
