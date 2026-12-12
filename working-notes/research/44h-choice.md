### 44.8. Large deviations of the remaining choices

**PROVED · Two sampling rules.** Use $n=2k$, $0\le i\le k$ and $i/k\to x\in[0,1]$. Consider the even slots $0,2,\ldots,2k-2$ with their values $q_r$. Count the columns $j$ absent from this group for which $j-i$ is also absent from its list of $q_r-r$. This is $X_i$ of Section 37.13. We study it both for the uniform successful even group ($l=1$) and for the even group of a uniform valid full permutation ($l=2$). Under the second rule absent columns are those used by the odd group. We test availability for the even group alone.

For both rules it suffices to optimize with just the following data. On $0\le t\le1,0\le y\le2$, use a nonnegative finite-cost density $G$ with unit row integral. Write
$$
        r(y)=\int G(t,y)\,dt,\qquad
        b(z)=\int G(t,z+t-x)\,dt
$$
with zero extension, and impose $r,b\le1$. At each point use a joint law $p$ of two bits, with probabilities of a one equal to $r,b$ respectively. The first bit marks a start of the even group, the second its target $q_r+i-r$. Let $p^\circ$ denote the product with these marginals. Write
$$
 \begin{aligned}
     \mathcal L(G,p)&=-2-\iint\varphi(G)-\int\varphi(1-r)
                     -\int\varphi(1-b)-\int\sum p\log(p/p^\circ),\\
     T(p)&=\int_0^2 p_{00}(y)\,dy,\qquad
     \mathcal L_l(G,p)=\mathcal L(G,p)+(l-1)(J(1-r)-1),\\
     M_1&=2\log2-1+\log\alpha,\qquad
     M_2=2\log2-2+2\log\rho,\\
     I_{l,x}(z)&=M_l-\max_{G,p:\,T(p)=z}\mathcal L_l(G,p).
 \end{aligned}
\tag{472}
$$
In $J$ the complement is taken on $[0,2]$. All mark integrals can use $\mathcal I$ from Section 44.1. A maximum over an empty set is $-\infty$.

Under sampling rule $l$ the variable $X_i/k$ has the large deviation bounds of (B.7) with speed $k$ and rate $I_{l,x}$. Equivalently, for neighborhoods shrinking after taking limits in $k$,
$$
 \begin{aligned}
 \lim_{\eta\downarrow0}\liminf_{k\to\infty}
       \frac1k\log\Pr_l\{|X_i/k-z|<\eta\}
 &=\lim_{\eta\downarrow0}\limsup_{k\to\infty}
       \frac1k\log\Pr_l\{|X_i/k-z|<\eta\}\\
 &=-I_{l,x}(z).
 \end{aligned}
\tag{473}
$$
The rate is strictly convex on its finite domain. Its unique zero is
$$
        v_1(x)=1/A(x)\quad\text{from (274s)},\qquad
        v_2(x)=\frac12\int_0^2 H_*(y-x)\,dy ,
\tag{474}
$$
where $H_*=1-Tg_*$ is the vacancy function of A322859 and the $T$ in that expression is the score transform.

**PROVED · Reduction to the two bits.** Apply (453) with $R=\{0\}$ and shift $i$. Then $X_i/k=T(\pi_1)$ exactly. All word measures in question have densities bounded by 1, so integration over $[0,2]$ is continuous on this space by the strip estimate of Section 44.2. For restrictions on the first letter alone, (471) gives entropy $\int H(p)$, by independent sampling from $p$ within words. Equation (467) then gives $\mathcal L$ since the lost entropy is precisely the divergence from the independent **bits**. This proves the count bounds for $l=1$ with normalization $M_1$ from Section 44.7.

For $l=2$ an injection with even set $S$ has exactly $k!L(S^c)$ possible odd orders by the disjoint parities. Uniformly for these sets,
$$
          k^{-1}\log(k!L(S^c))-\log k
                     =J(1-r_S)-1+o(1)
$$
by (274d). The density $r_S$ is exactly the first marginal of the empirical one-letter law on the column interval. The additional term is a bounded continuous function of this marginal, using the cumulative metric by Section 37.5 and the interval convergence of Section 44.2. To see directly that we may add it inside the supremum, divide its bounded range into finitely many closed intervals of width at most $\epsilon$. For the upper bound use the upper endpoint on the intersection with each closed constraint, and take the largest normalized log count up to $o(1)$ for summing over the intervals. For the lower bound restrict to an open neighborhood where the term is within $\epsilon$ of its value at the chosen profile. Send $\epsilon$ to zero. The total count in this case is $a(2k)$, giving $M_2$ by (1). This proves the stated bounds by taking inverse images of closed and open sets under $T$. Compactness of superlevel sets is preserved by adding the bounded continuous term. Consequently the maxima exist when finite and the rate is lower semicontinuous. Shrinking closed neighborhoods have infima tending to the value at the point, since any violating sequence converges to that point. Applying both bounds proves (473).

**PROVED · Convexity.** It is important here to allow both marginals of the joint law to change. In place of treating the mutual information in (472) as convex, use the following expression for the whole objective:
$$
 \mathcal L(G,p)=-2-\iint G(t,y)\log\frac{G(t,y)}{b(y-t+x)}\,dt\,dy
                  +\int\big(H_p(B\mid C)-\varphi(1-r)\big)\,dy .
\tag{475}
$$
Here $C$ is the start bit and $B$ the target bit. To verify it, use (454) with one row type and one column type and $H(p)+\varphi(r)=H_p(B\mid C)-\varphi(1-r)$. The first integral with its negative sign is concave in the pair $(G,b)$, by mixing the ratios with weights proportional to the denominators and using convexity of $\varphi$. The conditional entropy is concave in $p$ since for each fixed $C$ value, its conditional distribution in a mixture is a mixture with weights proportional to the probabilities of that value. Its contribution is multiplied by the total probability of that value. Zero denominators give zero contributions throughout. Concavity of $J$ was proved in Section 37.6. The term $-\int\varphi(1-r)$ gives strict concavity if $r$ changes. For fixed $r$ the conditional entropy gives strict concavity if $p$ changes, since the mixing weights are fixed within each positive class. For fixed $p$ the denominators in the first integral are fixed, giving strict concavity if $G$ changes. This proves strict concavity between distinct pairs. Apply it to maximizing pairs for two different values of the linear statistic $T(p)$ to get strict convexity of $I_{l,x}$.

**PROVED · The two zeroes.** Under rule 1 the unique maximizing system has $G=A(t)B(y)H(y-t)$ from (274s), with first-bit vacancy $B(y)$ and second-bit vacancy $H(y-x)$. By independence at the maximizer the desired integral is the reciprocal row factor. For rule 2 one may instead apply (453) with both classes and then project to the first two bits of interest, $C_0=0$ and $B_{00}=1$ as the events for their ones. By (469) and (468) the column probability of the other class is $1/2$ independent of the target bit, whose vacancy is $H_*(y-x)$. This proves (474). For either rule uniqueness of the zero follows from the unique joint maximizer and attainment for each closed constraint. These arguments also give uniform concentration. For fixed $\eta>0$ the probability that **any** $0\le i\le k$ violates $|X_i/k-v_l(i/k)|<\eta$ is exponentially small in $k$. Otherwise there would be a subsequence and offsets with individual probabilities of violations having $k$-th roots tending to 1, by summing over $k+1$ tests. Pass to $i/k\to x$. Continuity of (474) places the violations in the fixed closed set outside the $\eta/2$ neighborhood of $v_l(x)$, where the attained rate infimum is positive, a contradiction.

The second function is symmetric about $1/2$ by reflection of $H_*$. It has its unique minimum there and maxima only at the two endpoints. Indeed $2v_2'(x)=H_*(-x)-H_*(2-x)$. For $0\le x<1/2$ the first argument is closer to the center $1/2$ than the second one, giving a strict negative sign by Section 13.4. The derivative has the opposite sign in the reflected interval.

**PROVED · Stress test.** Using the same profile for both laws would overlook the exponential weighting by the number of possible odd orders. Formula (472) includes it even on the rare sets. At an individual lattice value (473) alone gives no lower bound, as the forbidden residues for $X_k=0$ in Section 37.17 demonstrate.
