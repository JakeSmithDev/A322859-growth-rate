### 44.4. Preparing many strings for the lower bound

**PROVED · A strictly feasible mixture.** Fix any finite-cost $(g,\pi)$ in the open set and finitely many test tolerances defining a neighborhood inside it. First mix in a fraction $\theta>0$ of the following system. Use $g^0_{ab}=1/(uv)$ for every $a,b$ unless $u=v=1$. This has row mass 1, $A^0_{ab}=1/u$ on the column interval, and $D^0_{ab}\le 1/\max(u,v)\le1/2$. For $u=v=1$ take the density $g_0$ of Section 13.1 with the score translated by $c_{00}$. In this case $A^0_{00}=1$ and $D^0_{00}\le5/6$. For $\pi^0$ take letters with independent coordinates using these $C_b$ and $B_{ab}$ distributions, independently at each word position for the given macroscopic argument. In particular $C_b$ is a single categorical coordinate, using the remaining probability for the empty value.

Mix both the densities and all word laws linearly. Equations (451) are preserved. As $\theta\downarrow0$ the mixed objective has lower limit at least the old one. Indeed $h$ is concave, the board costs are convex and the bounded marginal terms in (454) converge by continuity and bounded convergence. All test integrals converge as well. Fix a small $\theta$ and write $g,\pi,A,D$ for the mixed system. It has $g_{ab}\ge\theta/(2uv)$ everywhere on each rectangle up to null sets. We retain the full product component of weight $\theta$ at **each word length**.

**PROVED · Kernels to be used for matching.** Put
$$
    \omega_{ab}(t,y)=A_{ab}(y)D_{ab}(y-t+c_{ab}),
         \qquad p_{ab}=g_{ab}/\omega_{ab}
$$
where defined. Then $p_{ab}\ge\kappa=\theta/(2uv)$ on $\{\omega_{ab}>0\}$. For any small $\epsilon>0$ choose continuous functions $\kappa\le F_{ab}\le M$ on the rectangles, with $M$ allowed to depend on $\epsilon$, such that
$$
 \sum_{ab}\iint\left(
          |F_{ab}-p_{ab}|+
          |\varphi(F_{ab})-\varphi(p_{ab})|\right)\omega_{ab}
            \le\epsilon .
\tag{460}
$$
Take $p_{ab}=\kappa$ at zero reference. Truncating above a large $M\ge1$ works by integrability of the two functions against the reference. For bounded functions use the dyadic approximation in Section 44.2 and change interval jumps to linear transitions in strips of arbitrarily small total area, interpolating in the two coordinates successively. Values stay in the interval, the reference has density at most 1 and $\varphi$ is Lipschitz on this fixed positive compact interval. This proves (460).

**PROVED · Generating strings.** Choose a fixed length $L$ and divide each unit interval of $\mathcal I$ into blocks of $L$ consecutive sites, with a remainder of fewer than $L$. Independently in each complete block sample the word from the mean of $\pi_L$ over its continuous interval. Set remainder sites empty. Write $\overline A,\overline D$ for the resulting one-site probabilities, as functions constant on the mesh cells. On complete blocks they are just block averages of the respective profiles, by stationarity. They converge in integral of absolute difference to $A,D$ for each fixed $L$ as $k\to\infty$, by interval step approximation as in Section 37.5. Column ownership outside the regular range $0\le l<uk$ is always empty.

For a bounded continuous test of words of length $m\le L$, the expected integral differs from the desired one by $O(m/L)+o(1)$ with constants depending on the test and the intervals. Inside each block at each wholly included start the word law is the block average of $\pi_m$ by stationarity. Replacing the continuous test there by a constant on the block costs its vanishing oscillation, and at most $m-1$ starts per block plus the remainder strips are exceptional. Choose $L$ large enough to make the errors in the finite collection of tests less than a prescribed tolerance. The actual integrals differ from their means by $o(1)$ with probability tending to 1. To see this, revealing successive independent blocks gives conditional expectations of the final statistic. A change of one block can change it by at most $O((L+m)/k)$. This also bounds each increment of the conditional expectations because for any two choices one can use identical remaining blocks and average over them. Apply (13), for example at threshold $k^{-1/4}$.

Write $p(W)$ for the probability of the full sampled string. Its mean information $\mathbb E[-\log p(W)]$ is the sum of the block entropies, at least
$$
                     \frac{k}{L}\int H(\pi_L)-O_L(1)
                          \ \ge\ k h(\pi)-O_L(1)
\tag{461}
$$
by concavity and the bounded number of remainder strips. Each block information has bounded second moment for fixed $L$, because $x(\log x)^2$ is bounded on $[0,1]$ with value zero at zero, and there are only $|\mathcal A|^L$ words. The information is a sum of independent variables. Bounding the probability of a deviation above $k^{3/4}$ in magnitude by the variance divided by $k^{3/2}$ proves $p(W)\le\exp(-k h(\pi)+o(k))$ with probability tending to 1. Consequently any simultaneous properties holding with probability tending to 1 leave at least $\exp(k h(\pi)-o(k))$ different strings.

**PROVED · The allowed graph.** Use regular rows $0\le r<vk$ and columns $0\le l<uk$. Regard each edge as a triple of row, column and label, and keep just the edges satisfying
$$
             C_b(l)=a,\qquad B_{ab}(q)=1,\qquad
 \text{sites } l,q\text{ lie in different complete blocks}.
$$
Give each kept edge weight $w_e=F_{ab}(r/k,l/k)/k$. The active vertices are all regular rows, all nonempty columns in the string and all labels marked occupied, including any with no kept edges. Each regular row class has $vk$ rows, and there are $sk+o(k)$ active columns and $sk+o(k)$ active labels with probability tending to 1. The last two assertions follow from the one-site tests and (451), using the $O_L(1)$ exceptional sites at block ends of unit intervals. Each active vertex has target degree 1. Write $\lambda_w=\sum_{e\ni w}w_e$ for the actual weighted degree of vertex $w$.

With probability tending to 1, the following estimates hold for any fixed finite list of continuous edge tests $\psi$, which we take to include the constant 1. Scale each so that $|\psi|\le1$.
$$
 \begin{aligned}
 \sum_{w\ {\rm active}}|\lambda_w-1|
      &\le 3\epsilon k+o(k),\\
 \left|\frac1k\sum_e w_e\psi(e)
       -\sum_{ab}\iint g_{ab}\psi_{ab}\right|&\le\epsilon+o(1),\\
 \left|\frac1k\sum_e w_e\log(k w_e)-\mathcal D(g,\pi)\right|
      &\le\epsilon+o(1).
 \end{aligned}
\tag{462}
$$

**PROVED · Means in (462).** For a kept pair of sites the probability factor for the edge, before sampling the string, is $\overline A_{ab}(l/k)\overline D_{ab}(q/k)$ by independence of distinct blocks. In summing over all regular cells, at most $O_L(k)$ cells must be excluded due to remainders or the same block. Indeed each remainder site meets $O(k)$ cells and $|l-q|<L$ requires $|r-c_{ab,k}|<L$. Each cell contributes $O_M(1/k)$ to a degree, so omitting all these incidences costs $O_{L,M}(1)$ in the totals.

For row degrees use the above product. For a column vertex conditioned to have class $a$ omit the factor $\overline A_{ab}$, since it is then certain. For an occupied label vertex omit the factor $\overline D_{ab}$. Either conditional formula holds whenever the conditioning has positive probability. For zero probability use the same formula when multiplying the error by zero. The limiting mean functions for these three calculations are
$$
 \begin{aligned}
 R_a(t)&=\sum_b\int F_{ab}(t,y)A_{ab}(y)D_{ab}(y-t+c_{ab})\,dy,\\
 U_{ab}(y)&=\int F_{ab}(t,y)D_{ab}(y-t+c_{ab})\,dt,\\
 V_{ab}(z)&=\int F_{ab}(t,z+t-c_{ab})A_{ab}(z+t-c_{ab})\,dt ,
 \end{aligned}
$$
with $F$ zero outside the rectangle. In the label formula only $t\in[0,v]$ is used.

Here convergence of the step functions of conditional means is in integral of absolute error. For precision, first approximate each of $A,D$ by fixed interval step functions with values in $[0,1]$ and total integral error below $\eta$, for arbitrary $\eta>0$. Their sampled values differ in discrete absolute sum from the block probabilities by at most $k(\eta+o(1))$ for each function, by the preceding convergence of block averages and the finitely many jump cells of the approximations. Each site participates in $O(k)$ cells of a given type. Thus replacing all probabilities in the normalized sums costs $O_M(\eta+o(1))$ also for the sum of the absolute errors of the means divided by $k$. The same bound for the integrals follows by integration in $y,t$ or $z,t$ with Jacobian 1. For fixed interval steps the two-dimensional grid functions converge in integral of absolute error. Outside strips along the finitely many jumps, of widths $O(1/k+\max_{ab}|c_{ab,k}/k-c_{ab}|)$, only the oscillations of the continuous factors on shrinking cells contribute. The argument works in both coordinate pairs, so integrating out the other variable gives the claimed convergence. Now send $\eta$ to zero.

Consequently the normalized sum of absolute deviations of the conditional means from 1, weighted by activation probabilities, tends to
$$
  \sum_a\int|R_a-1|+
  \sum_{ab}\left(\int A_{ab}|U_{ab}-1|
                        +\int D_{ab}|V_{ab}-1|\right).
$$
Replacing $F$ by $p$ gives zero by (451) on the active parts. Each of the three groups changes by at most $\epsilon$ by (460). For the other two lines of (462) the unconditional means converge by the same argument with the continuous factors $F\psi$ and $\varphi(F)$. Equation (460) gives their stated errors.

**PROVED · Concentration in (462).** Each row degree changes by $O_{L,M}(1/k)$ on changing one block because a row meets each site in boundedly many cells. For a column conditioned on its class or a label conditioned on occupation, incident retained edges use the other endpoint outside the conditioning block. Each other block changes that degree by $O_{L,M}(1/k)$ since the other site determines at most one edge per type. The other blocks remain independent. Hence conditional deviations from these means are at most $k^{-1/4}$ except with probability $O(\exp(-c_{L,M}\sqrt k))$ by (13). Summing over all vertices and classes still gives probability tending to zero. For either normalized total a block changes $O_L(k)$ cells with individual contributions $O_{M,\kappa}(k^{-2})$, giving the same conclusion. This proves (462).
