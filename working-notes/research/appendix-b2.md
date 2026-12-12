### B.4. Exponential costs of atypical profiles, including the two parities

**PROVED · The profile theorem.** The same entropy in (1) describes deviations from the maximizing density. One can also keep track separately of the points in odd and even positions. We give the statement for scores $uj-vi$ with positive coprime $u,v$ and use zero-based coordinates. Put $d=uv$ and let $a,b$ index the residue classes of $i\bmod u$ and $j\bmod v$. Give each of the $d$ copies of the unit square reference measure $dx\,dy/d$. The empirical probability $\Pi_n$ puts mass $1/n$ at
$$
          (a,b,i/n,\pi(i)/n)
$$
for each $i$, with $j=\pi(i)$. Thus when $u=2,v=1$ this records separately the empirical measures of the two blocks in Section 12.

For a density $g=(g_{ab})$ relative to this reference measure impose
$$
 \begin{aligned}
 \frac1v\sum_b\int_0^1 g_{ab}(x,y)\,dy &=1\quad\text{for each }a,\\
 \frac1u\sum_a\int_0^1 g_{ab}(x,y)\,dx &=1\quad\text{for each }b,\\
        f_{ab}=T_{u,v}g_{ab}&\le1 .
 \end{aligned}
\tag{B.5}
$$
All conditions are almost everywhere, and $g\ge0$. For the corresponding measure $G$ define
$$
 \mathcal H(G)=-1-\frac1d\sum_{a,b}
    \left(\iint\varphi(g_{ab})+\int_{-v}^{u}\varphi(1-f_{ab})\right).
\tag{B.6}
$$
Set $\mathcal H=-\infty$ on all other probabilities, including singular ones and those of infinite board entropy cost. By Section 13 the unconstrained log rate is $V_{u,v}$. Put $I(G)=V_{u,v}-\mathcal H(G)$. For a uniform valid permutation, each closed set $D$ and open set $O$ of probability measures satisfy
$$
 \begin{aligned}
 \limsup_{n\to\infty}\frac1n\log\Pr(\Pi_n\in D)&\le-\inf_{G\in D} I(G),\\
 \liminf_{n\to\infty}\frac1n\log\Pr(\Pi_n\in O)&\ge-\inf_{G\in O} I(G).
 \end{aligned}
\tag{B.7}
$$
Here $\log0=-\infty$ and $\inf\varnothing=+\infty$. Sets use weak convergence, meaning convergence of integrals of continuous real functions on the separate copies. The sublevel sets of $I$ are compact.

The unique zero of $I$ has the optimizing density $g_*$ of Section 13 on **each** copy. In particular for A322859, if one looks just at the subset of values in the even positions, its empirical distribution after dividing the values by $n$ and normalizing to mass one concentrates at the uniform distribution, even though the positions within that subset are biased. We quantify the convergence after proving (B.7).


**PROVED · Metric and cell costs.** Use the distance
$$
 \mathfrak d(G,G')=\sup_{\psi}\left|\int\psi\,d(G-G')\right|,
$$
where $|\psi|\le1$ and $\psi$ has Lipschitz constant at most one in Euclidean distance within each square. The same convention applies to finitely many score intervals. On bounded masses this metric describes weak convergence. Indeed divide into boxes of side tending to zero. Every continuous test can be uniformly approximated by linear interpolation on a triangulation of the grid, with error at most the oscillation over a box. Each interpolant is Lipschitz, by bounding the slopes on the finitely many pieces and splitting any segment at their boundaries. Rescaling makes it an allowed test. In the other direction the allowed tests have a uniform finite approximation for any fixed error by rounding their grid values on a fine enough grid and then interpolating. The uniform error is at most the rounding error plus the box diameter. This proves equivalence, including the neighborhood descriptions.

For separation, matching all continuous integrals gives matching masses on each closed set by the tests $\max(0,1-j\,\operatorname{dist}(\cdot,D))$ for positive integers $j$, using zero on copies where $D$ is empty. These tests are between the indicators of the set and its closed $1/j$-neighborhood, whose masses decrease to that of the set by countable additivity. Here are details of extension to Borel sets. The class of sets on which two finite measures agree contains the whole space, is closed under proper differences of nested sets, and under countable disjoint unions. In the smallest class with these three properties containing the closed sets, intersection with a fixed closed set preserves membership. Indeed the sets whose intersections with it belong to the class have the same three properties and include the closed sets. Now repeat with any fixed member in place of the closed set, using the conclusion just obtained. Thus arbitrary pairwise intersections are allowed. Complements and disjoint decomposition of unions then give a sigma algebra, proving the extension. Symmetry and the triangle inequality follow directly from the supremum.

For a vector of nonnegative cell masses $m_B$ and positive reference masses $q_B$, its cost is $\sum_B m_B\log(m_B/q_B)$. A cell with both masses zero can be dropped. Combining cells only decreases the cost, by convexity of $\varphi$ with weights proportional to $q_B$. The same comparison holds for a density and its mean on each cell by the tangent inequality at the mean, with a zero mean giving a zero function there almost everywhere.

We use the following quantitative version. For two densities $p,q$ of the same positive mass $M$ on one measure space,
$$
                 \int p\log(p/q)\ \ge\ \frac{\|p-q\|_1^2}{2M}.
\tag{B.8}
$$
An uncovered positive mass of $p$ has infinite cost. Otherwise divide by $M$ and combine into the two cells $p>q$ and $p\le q$ using $q/M$ as reference density. Write $a,b$ for the two normalized probabilities of the first cell under $p,q$. The cost divided by $M$ is at least $a\log(a/b)+(1-a)\log((1-a)/(1-b))$. For fixed $0<b<1$ this function and its first derivative vanish at $a=b$ and its second derivative $1/a+1/(1-a)$ is at least four. Thus it is at least $2(a-b)^2$ by integration, extending to $a=0,1$ by continuity. If $b$ is 0 or 1, finite cost forces $a=b$. Now $2M(a-b)=\|p-q\|_1$ by equal masses. This proves (B.8).


**PROVED · A compactness argument with variable reference grids.** On the board copies take the nested dyadic partitions into squares of side $2^{-j}$, keeping the labels of the copies separate. Use half-open pieces with the last one closed on the outside. For score copies divide each unit interval into $2^j$ parts in the same way. Allow a sequence of reference measures whose masses on each fixed piece tend to the indicated positive reference masses. The score reference is $ds/d$ on each copy of $[-v,u]$.

Suppose measures of fixed mass $M>0$ have costs relative to their corresponding references bounded above by a common constant, where a cost can be an integral cost or a finite sum on atoms. There is a subsequence converging weakly to a density relative to the limiting reference, of cost at most the lower limit of the costs. In fact first choose a subsequence tending to that lower limit. The costs are bounded below by the one-cell bound $M\log(M/Q)$ with $Q$ the total reference mass, which tends to a positive number. Pass to further subsequences successively to get convergence of every piece mass at every fixed level, taking the diagonal subsequence. This uses boundedness of the finitely many masses at each level. The limit masses are consistent under subdivision. For level $j$ let $g_j$ be the constant densities on the pieces giving those masses for the limiting reference. Their costs increase with $j$ and are bounded by the lower limit just taken, by the combination inequality and continuity of each finite cost in the masses when the reference is positive.

At levels $l\ge j$ the difference of costs is $\int g_l\log(g_l/g_j)$, since $g_j$ is constant on its pieces and has the same piece masses as $g_l$. Zero pieces contribute zero. Thus (B.8) implies that the $g_j$ are Cauchy in $L^1$. Choose a subsequence with the sum of its successive distances finite. The sum of the absolute differences is integrable by summing nonnegative integrals, hence finite almost everywhere, and its tails bound the $L^1$ errors to a limit $g$. This also gives convergence of the full sequence in $L^1$. The cost of $g$ is at most the limit of the costs by applying the lower limit inequality to $\varphi(g_j)+1\ge0$ along the almost everywhere convergent subsequence. Explicitly the infima over successive tails increase to the limiting integrand, and each infimum has integral at most each of the integrals in that tail. Conversely $g$ has all the required piece masses by $L^1$ convergence, so it dominates each piece cost. For any continuous test, replacing it by a constant on each fine piece costs at most $M$ times the maximum oscillation there. First fixing the level and then refining shows that the original measures on the subsequence converge weakly to this density. The same construction works simultaneously for several measure sequences with a common bound on the sum of the costs, by taking the subsequence for this sum. Each one-cell lower bound controls the other costs.


**PROVED · Upper bound.** For any nonempty family of valid permutations use its uniform measure and let $p_{ij},h_s,D_n$ be the probabilities and cost defined in Section 2 with the present score function. Write $w_n$ for the family size divided by $n!$. Equation (4) of Section 2 with the label change of Section 13 holds as long as $D_n$ stays bounded. Indeed the preceding entropy calculation used only conditional support and uniformity on the given family, and the numerator in (3) changes to $D_n+\log2$. Also $n^{-1}\log w_n\le1-D_n+o(1)$ by the first estimate in Section 2.1. Thus any subsequence on which the normalized log fractions are bounded below automatically has a bounded cost.

Take the mean empirical measure, which has masses $p_{ij}/n$ on the specified labeled grid points. Its reference measure puts $1/n^2$ at each such point, so its cost is $D_n$. For the score grid use $h_s/n$ at $s/n$, in the copy $(a,b)$ determined by $s\equiv ub-va\bmod d$. This assignment is unique since reduction modulo $u$ determines $a$ and reduction modulo $v$ determines $b$, and there are $d$ pairs. The score reference is $1/n$ at each label of $[-vn,un)$. Thus the other cost in (4) is exactly its vacancy cost. These reference grids give the desired limiting masses on each fixed dyadic piece, by counting equally spaced indices in each residue class. They also converge against continuous tests by the piece approximation above.

By the compactness argument, limits on a subsequence of bounded cost have board and vacancy densities. The two marginal conditions in (B.5) follow by testing individual row or column classes, since each grid point of the corresponding coordinate is used once. The occupied score measure is the pushforward of the mean empirical measure, and together with the vacancy measure it gives the score reference exactly. This identity passes to the limit by continuous tests composed with $uy-vx$, retaining the class label. The change of variables in Section 1 with factor $1/u$ identifies the occupied density on each copy as $T_{u,v}g_{ab}$. Nonnegative vacancy then gives the last condition in (B.5). Hence the upper bound from (4) on any subsequential limit of $n^{-1}\log w_n$ is (B.6) at the resulting measure.


For a closed set $D$ the mean of arbitrary profiles from $D$ need not belong to $D$. To handle this take square partitions of dyadic mesh $2^{-j(n)}$ with $j(n)\to\infty$ and $4^{j(n)}\le\sqrt n$. Divide the valid permutations from $D$ into families by all their piece counts. There are at most $(n+1)^{d4^{j(n)}}=\exp(o(n))$ lists. Pass to a subsequence attaining the limsup of the normalized log fraction among all permutations. If that limsup is $-\infty$ there is nothing to prove. Otherwise choose the largest family on the subsequence. Removing the other lists does not change that limit, so the cost bound applies. Its mean empirical profile differs in $\mathfrak d$ from any one of its members by at most twice the box diameter, since their piece masses agree. The weak limit just obtained is therefore in $D$ by closedness. We get the upper bound $\sup_D\mathcal H$ for the normalized log fraction among all permutations. Subtracting $V_{u,v}$ using (53) proves the first line of (B.7).

The same compactness argument with fixed references, applying (B.5) in the limit of continuous integrals, proves that every sequence in any finite sublevel of $I$ has a subsequence converging within it. Here only the continuous marginal and score maps and the sum of the two costs enter, so no family selection is needed. For clarity this implies compactness. For each $\epsilon>0$ finitely many balls of radius $\epsilon$ suffice to cover the sublevel, since otherwise one could keep choosing points at least $\epsilon$ from all earlier ones. Also in any open cover some $\epsilon>0$ works so that the $\epsilon$-ball about each point within the sublevel lies inside a cover member. Otherwise choose counterexamples for $\epsilon=1/j$ and use a convergent subsequence and an open set containing its limit. Combining these facts gives a finite subcover.

**PROVED · Lower bound.** Fix a density satisfying (B.5) with finite cost and with $G\in O$. As in Section 13.1 mix in a small positive proportion of the same interior target on all copies. This preserves (B.5), gives a common positive lower bound and score slack, and loses an arbitrarily small amount in $\mathcal H$ by concavity. Its distance to $G$ tends to zero with this proportion by testing functions bounded by one. For the truncation let $p_{ab}=\min(g_{ab},M)$ on the mixed profile. Take $R_a,C_b$ to be the losses in the two marginal expressions in (B.5), and let $m$ be the total lost mass. As before the repair
$$
                   p_{ab}+R_a+C_b-m
$$
has the correct marginal conditions. Indeed the mean over the column classes of the integrals of $C_b$ is $m$ and likewise on the other side. Also $0\le R_a,C_b\le1$, $\int R_a\le u m$, $\int C_b\le v m$. Thus the added score weight is at most $2m$ by the two substitutions in Section 13.1. The $L^1$ error is at most $4m$ and the estimates of Section 3 for the board and vacancy integrals hold on averaging over the copies. In particular $m\log M\to0$ by integrability of the positive part of the board entropy cost.

For smoothing, use the **same** wrapped translation and average on all copies. The marginal equations are preserved because each translated coordinate sum is just a translate of the old sum. The wrapped strip and entropy estimates of Section 13.1 apply separately on each copy. As the averaging width $\epsilon$ tends to zero, the distance to the unsmoothed profile tends to zero. Away from the wrap, the change of any allowed test under a translate is at most $\sqrt2\epsilon$. The wrapped mass is at most $2\epsilon$ by uniform combined marginals, and each of its test differences is at most two. Thus we can use positive Lipschitz targets in $O$ with positive slack and arbitrarily small loss.


Fix one such target, again denoted by $g$. On cell $(i,j)$ of class $(a,b)$ start with $w^0_{ij}=g_{ab}(i/n,j/n)/n$. All row and column sums equal $1+O(1/n)$ by the one-dimensional mesh rule of Section 13.1 in each class, with spacings $v/n$ and $u/n$ respectively. Denote the deficits from 1 by $r_i,t_j$ and their common average by $\bar r$. Use
$$
             w_{ij}=w^0_{ij}+(r_i+t_j-\bar r)/n .
$$
Summation gives weights one at every row and column and the entry change is $O(1/n^2)$. The weights still satisfy the upper and positive lower bounds of Section 4 for large $n$. Along each score only one class occurs, and its sum is $f_{ab}(s/n)+O(1/n)$ by the section mesh calculation of Section 13.1. Thus slack persists. The normalized two costs in (8) converge to the two costs in (B.6), by the same Riemann estimates on the separate classes, since each score copy has mesh $d/n$ and weight $1/n$ per point.

We verify that the counted permutations can be taken in $O$. Choose a ball about this new $G$ inside $O$ and take a finite uniform approximation of the metric tests with precision less than one eighth the radius. We may take the finite tests Lipschitz by the interpolation construction above. For each test $\psi$ take the fixed array $c_{ij}=\psi(a,b,i/n,j/n)$. In (14) include these arrays together with the path arrays (17). There is room since the latter use $m=n-r$ arrays and $r\to\infty$. For the selected cells at the successive steps, the argument for (17), now with one fixed bounded array over all times, gives
$$
     \frac1n\sum_{k<m} c_{e_k}
        =\frac mn\left(\frac1n\sum_{ij}w_{ij}c_{ij}\right)+o(1)
        =\int\psi\,dG+o(1).
$$
Indeed the conditional means before stopping are $nW_c(k)/Z(k)$ and the same centered tail bound applies. The finite intersection still has probability tending to one. Each subsequent switch changes the normalized sum by at most $3\sup|\psi|/n$ and $r=o(n)$. Hence all the final profiles are in the chosen ball for sufficiently large $n$, by the uniform test approximation. The number of paths and the inverse multiplicities of Section 5 are unchanged. Subtracting the factorial estimate gives at least $\mathcal H(G)$ in the normalized log lower limit of the fraction among all permutations. Taking the supremum using the approximation just proved, and subtracting the limit (53), proves (B.7), also when the lower bound is vacuous.


### B.5. Consequences of the profile theorem

**PROVED · Exponential concentration.** Let $G_*$ use $g_*$ on all copies, and write $H_*=1-T_{u,v}g_*$. At any finite-cost $G$ we have
$$
 \begin{aligned}
 I(G)&=\frac1d\sum_{a,b}\left\{
      \iint d(g_{ab},g_*)+\int_{-v}^{u}d(1-f_{ab},H_*)\right\}\\
     &\ge \tfrac12\|g-g_*\|_1^2\ge\tfrac12\mathfrak d(G,G_*)^2 .
 \end{aligned}
\tag{B.9}
$$
Here $d(\cdot,\cdot)$ with two arguments is the function of (19), and $\|\cdot\|_1$ on the copies uses their reference weights. Expand the divergences as in (19). The row and column logs cancel using the combined marginals in (B.5), and each vacancy cancels the same score log as its occupancy. The optimum and test board masses both total one, so (B.8) on the full space gives the first inequality. The second uses tests bounded by one. This proves uniqueness of the zero of $I$ and gives, for $t>0$,
$$
 \limsup n^{-1}\log\Pr\{\mathfrak d(\Pi_n,G_*)\ge t\}\le-t^2/2
$$
by the closed-set part of (B.7).

For $u=2,v=1$, let $N_a$ be the number of positions in class $a$, and $\Lambda_a$ their empirical values $\pi(i)/n$ normalized by $N_a$. For any test $\psi$ on the interval with Lipschitz constant and absolute value at most one, apply the board test equal to $\psi(y)$ on copy $a$ and zero on the other. The marginal of the optimum on that copy is half the uniform measure. Since $|N_a/n-1/2|\le1/(2n)$, it follows that
$$
     \tfrac12\mathfrak d(\Lambda_a,\mathrm{uniform})
           \le \mathfrak d(\Pi_n,G_*)+1/(2n).
$$
Consequently for either or both classes a deviation by at least $t$ has normalized log probability at most $-t^2/8$ in the upper limit, by first using any fixed threshold less than $t/2$ on the right and then increasing it to $t/2$. The within-copy law is nonuniform, since the profile in Section 21.3 is nonconstant.


**PROVED · Weighted sums.** For any bounded continuous real function $\Psi$ of the profile,
$$
 \lim_{n\to\infty}\frac1n\log\!
 \left(\frac1{n!}\sum_{\pi\ {\rm valid}}\exp(n\Psi(\Pi_n))\right)
                 =\sup_G\{\mathcal H(G)+\Psi(G)\}.
\tag{B.10}
$$
For the upper bound cover the range of $\Psi$ by finitely many closed intervals of length at most $\epsilon$. In each inverse image use the upper end of the interval for the weight and the closed-set bound for the number of permutations. The log sum differs from the maximum of the log terms by at most the log of the number of intervals, and each resulting upper bound exceeds the desired supremum by at most $\epsilon$. For the lower bound take the open inverse image of the interval of radius $\epsilon$ about $\Psi(G)$ for any fixed $G$ with finite cost. Use the lower end for the weight and apply the open-set count. This gives at least $\mathcal H(G)+\Psi(G)-\epsilon$ in the lower limit. Take the supremum and let $\epsilon$ tend to zero. In particular one can take $\Psi(G)$ to be the integral of any continuous test, allowing the test to depend on the residue pair.

**PROVED · Stress test.** If one kept only the ordinary unmarked density in (B.6), two profiles with the same average could receive identical costs even when one specifies a bias of the score residue classes. In the upper bound the score grid is assigned to the same $d$ copies as the board by the exact congruence. In the lower bound the marginal repair must average over the other coordinate's classes. Requiring both marginals separately on every copy would exclude some allowable profiles. For example, at $(2,1)$ one can take $g_{00}=1+\epsilon(2y-1)$ and $g_{10}=1-\epsilon(2y-1)$ for $0<\epsilon<1$. The row equations hold, the two column profiles average to one, and each score density is at most $(1+\epsilon)/2$. The averaged profile is uniform, but strict convexity of $\varphi$ in the board cost and convexity in the vacancy cost give strictly smaller entropy for the biased choice than for two uniform copies.
