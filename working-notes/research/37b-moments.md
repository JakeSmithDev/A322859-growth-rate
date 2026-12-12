### 37.5. Dependence between the two validity events

**PROVED · Statement.** On a uniform permutation of size $2k$, let $E$ be the event that scores within the even positions are distinct, and $O$ the corresponding event for odd positions. We continue with zero-based indices. Their score alphabets are disjoint. Conditional on $S$, the values in the even positions, the two orders are independent uniform orders. Thus
$$
 \Pr(E)=\Pr(O)=\mathbb E_{\mathbb U}L(S),\qquad
 \Pr(E\cap O)=\mathbb E_{\mathbb U}L(S)L(S^c)=P_{2k}.
$$
The two unconditional probabilities cannot be multiplied even to find the correct exponential rate. Put
$$
 \Lambda(p,q)=\lim_{k\to\infty}\frac1k
       \log\mathbb E_{\mathbb U} L(S)^p L(S^c)^q,\qquad
 \alpha=\exp\Lambda(1,0),\qquad \alpha_2=\exp\Lambda(2,0).
\tag{274a}
$$
The limit exists for all real $p,q$. The negative powers make sense since decreasing order is valid. For $p,q\ge0$,
$$
 (p+q)V\le\Lambda(p,q)
 \le(p+q)V+\tfrac12\sigma_b^2(p-q)^2.
\tag{274b}
$$
Both inequalities are strict when $p\ne q$. In particular $\alpha>\rho$ and
$$
 \begin{aligned}
 \lim_{k\to\infty}\Pr(O\mid E)^{1/k}&=\rho^2/\alpha<\rho,\\
 \lim_{k\to\infty}
    \left(\frac{\Pr(E\cap O)}{\Pr(E)\Pr(O)}\right)^{1/k}
        &=\rho^2/\alpha^2<1 .
 \end{aligned}
\tag{274c}
$$
We prove the strictness without numerical estimates. Section 37.8 gives numerical intervals, including for $\alpha_2/\alpha^2>1$.

**PROVED · The profile space.** Use a coordinate $y$ of length two for values. A profile is a density $0\le r(y)\le1$ on $[0,2]$ with integral 1. Identify profiles equal almost everywhere. Write $R_r(y)=\int_0^y r$ and use distance $\|R_r-R_h\|_\infty$. These cumulative functions are precisely the nondecreasing 1-Lipschitz functions with values 0 and 1 at the two ends. In one direction this follows by integration. In the other, put the increment of the given function on every interval of each successive dyadic division. The piecewise constant densities obtained by dividing increments by lengths lie in $[0,1]$ and have consistent masses under refinement. For two such densities on nested grids the integral of their product equals the integral of the square of the coarser density by consistency. The squared distance in $L^2$ is therefore the difference of their squared norms. The squared norms increase and are bounded by 2. Choose a subsequence for which successive $L^2$ distances are at most $2^{-j}$. Its successive absolute differences have integrable sum by Cauchy–Schwarz, so it converges almost everywhere and in integral of absolute difference to a density in $[0,1]$. The cumulative function agrees at the dense set of grid endpoints, hence everywhere. Also equality of integrals on all intervals implies equality of two bounded densities almost everywhere, by approximating the sets on which their difference has either sign by finite unions of intervals as below. The space is compact in the sequence sense. Extract a convergent subsequence at every rational point by successive subsequences and a diagonal choice. The Lipschitz bound gives uniform convergence by using a finite rational mesh and passing the inequalities to the limit.

For a set $S$ write $r_S$ for the indicator of the union of $[j/k,(j+1)/k)$ over $j\in S$. Then $r_{S^c}=1-r_S$. Every profile can be approximated at each $k$ within $2/k$. Include $j$ exactly when $\lfloor k R_r((j+1)/k)\rfloor$ exceeds $\lfloor k R_r(j/k)\rfloor$. Changes of the floor are zero or one, and there are $k$ increases. At mesh points the error is at most $1/k$, and the increments of either cumulative function in a cell belong to $[0,1/k]$.

Define $Q_r(t)=\inf\{y:R_r(y)\ge t\}$ for $0<t<1$. Continuity gives $R_r(Q_r(t))=t$, and the length of $\{t:Q_r(t)\le y\}$ is $R_r(y)$. Thus $Q_r$ sends ordinary length to $r(y)\,dy$. By the same identity the integral of $|Q_r-Q_h|$ equals the integral of $|R_r-R_h|$. Indeed integrate the absolute difference of the two indicators of $Q(t)\le y$ in the two possible orders, using that each vertical and each horizontal slice is an interval with a common endpoint. For $r_S$ the quantile differs from the step function $Q_k$ of Section 37.1 by at most $1/k$ almost everywhere. Thus (261) implies that whenever $r_S\to r$,
$$
                   k^{-1}\log L(S)\longrightarrow J(r)=V(Q_r).
$$
The function $J$ is continuous. If $r_i\to r$, choose for each $i$ an increasingly large $k_i$ and a set approximating $r_i$ to within $1/i$ in distance and $J(r_i)$ to within $1/i$ in the last display, using the preceding approximation and (261) with $r_i$ fixed. The resulting sets approach $r$, so $J(r_i)\to J(r)$. Compactness now gives boundedness and uniform continuity by applying subsequences to any proposed violation. It also gives
$$
      \max_{|S|=k}\left|k^{-1}\log L(S)-J(r_S)\right|\longrightarrow0 .
\tag{274d}
$$
Otherwise choose a violating sequence and take a convergent subsequence of profiles, contradicting (261) and continuity.

**PROVED · Counting profiles.** Define the binary entropy $h(t)=-\varphi(t)-\varphi(1-t)$, and
$$
                I(r)=2\log2-\int_0^2 h(r(y))\,dy .
$$
For any continuous real function $F$ of the profile,
$$
 \lim_{k\to\infty}\frac1k\log
          \mathbb E_{\mathbb U} e^{kF(r_S)}
      =\max_r \big(F(r)-I(r)\big).
\tag{274e}
$$
To prove this divide $[0,2]$ into $m$ equal intervals, with $m$ a power of two. Let $I_m$ use their averages of $r$ instead of $r$. These costs are continuous in the cumulative distance, and increase with refinement by concavity of $h$. They converge to $I$. Indeed the averages of a bounded density converge in integral of absolute difference to that density. Approximate it first in that norm by a function constant on finitely many intervals, by rounding its values and approximating the level sets in measure by finite unions of intervals. The latter approximation follows by an interval cover within a given excess in total length followed by removing a tail of small total length. Averaging does not increase the norm of a difference by the triangle inequality, and for an interval step function only cells crossing its finitely many endpoints matter. Uniform continuity of $h$ gives convergence of the integrals by splitting according to whether the pointwise difference exceeds a fixed small threshold and using the integral bound on the length of that exceptional set. In particular $I$ is lower semicontinuous, since each fixed $I_m$ passes to the limit and the supremum over $m$ recovers $I$.

Group the $2k$ cells using the same endpoints rounded down to multiples of $1/k$, with group sizes $n_j$. If the numbers of selected cells are $l_j$, their probability is
$$
            \binom{2k}k^{-1}\prod_{j=1}^m\binom{n_j}{l_j}.
$$
Its log divided by $k$ equals $-I_m(r_S)+o(1)$ for fixed $m$, uniformly in the choices. The factorial estimate of Section 1 gives log errors $O(m\log(2k+1))$ before division, also for empty or full groups. Changes at the endpoints alter the lengths and masses by $O(1/k)$, which gives the stated uniform error by continuity of $h$. There are at most $(2k+1)^m$ lists. Taking the maximum of $F$ over each list therefore bounds the upper limit in (274e) by $\max(F-I_m)$. For the upper bound restricted to any closed set of profiles use the maximum over this closed set only. To pass from $I_m$ to $I$, take maximizers along a convergent subsequence as $m$ increases. For each fixed coarser $m_0$, $F-I_m\le F-I_{m_0}$ eventually. Pass to the limit and then take the infimum over $m_0$. This also proves attainment of the maximum with $I$.

For the lower bound fix $r$ and use the list of numbers of selected cells from its floor approximation above. Every set with that list has cumulative distance at most $2/m+4/k$ from $r$, by the endpoint control and the 1-Lipschitz inequalities within each group. The probability of the list has normalized log tending to $-I_m(r)$. Uniform continuity of $F$, followed by $m\to\infty$, proves the lower bound $F(r)-I(r)$, also if we restrict to an open neighborhood of $r$. This proves (274e).

**PROVED · The moment formula.** Apply (274d) and (274e) to obtain
$$
 \Lambda(p,q)=\max_r \left\{pJ(r)+qJ(1-r)-I(r)\right\}.
\tag{274f}
$$
For arbitrary fixed real powers, the replacement in (274d) changes the normalized logarithm by at most $|p|+|q|$ times the error there. For the strict comparisons define
$$
 B_1(y)=\log B(y/2),\quad b_1=B_1-\tfrac12\int_0^2 B_1,\quad
 u=r-\tfrac12,\qquad W_r=4\int_0^2\left(\int_0^y u\right)^2dy .
$$
The $B$ here is the column factor of Section 7. From (262) we get
$$
 -K W_r\le J(r)-V+\int_0^2 b_1 u\le -c W_r .
\tag{274g}
$$
Indeed take sets approximating $r$ as above. Then $v_l=2R_{r_S}(l/k)-l/k$, so $W/k\to W_r$ by uniform convergence and ordinary integration. Also $U/k\to\int b_1 u$, replacing the midpoint values by cell averages with a vanishing error by continuity. To pass to the limit against $r_S$, approximate $b_1$ uniformly by interval step functions and use convergence of the interval masses. Divide the log of (262) by $k$.

The constant profile $1/2$ has $I=0$ and $J=V$. The inequality $\log2-h(1/2+z)\ge2z^2$ for $|z|\le1/2$ follows by twice integrating $1/(t(1-t))\ge4$ from $1/2$ and taking endpoint limits. Dropping the negative discrepancy terms in (274g) and completing a square gives
$$
 \Lambda(p,q)-(p+q)V\le
 \sup_u\int_0^2\big(-(p-q)b_1u-2u^2\big)
 \le (p-q)^2\int_0^2 b_1^2/8=\tfrac12\sigma_b^2(p-q)^2.
$$
If $r\ne1/2$ then $W_r>0$ by continuity of the cumulative difference. Thus for $p\ne q$ a maximizing profile other than the constant one gives strict inequality. To prove there is such a maximizer choose $u=-a(p-q)b_1$ with $a>0$ small. It has integral zero and $\|u\|_\infty\le1/4$ for small enough $a$. The gain in the linear term is $a(p-q)^2\int b_1^2>0$ by Section 37.3. Both $W_r$ and $I(r)$ are $O(a^2)$ at these fixed powers, by direct integration and bounded second derivative on $[1/4,3/4]$. The lower estimate in (274g) now proves a strict gain, finishing (274b) and (274c).

### 37.6. Which sets matter for one parity?

**PROVED · A rectangle with a free column profile.** The following form of $J$ eliminates the quantile from (274f). On $[0,1]\times[0,2]$ take densities $G$ with row integral one and column integral $r(y)$. Write
$$
    f_G(s)=\int_0^1 G(x,s+x)\,dx,\qquad -1\le s\le2
$$
with zero extension. Then
$$
 J(r)=\sup_{G:\ f_G\le1}
       \left\{-\iint G\log(G/r)-1-\int_{-1}^2\varphi(1-f_G)\right\}
\tag{274h}
$$
with the specified marginal conditions. The board integrand is zero where $r=0$, since there $G=0$ for almost every $x$. Given a density $g$ of (261) take $G(x,y)=r(y)g(x,R_r(y))$. Conversely take $g(x,t)=G(x,Q_r(t))/r(Q_r(t))$ where the denominator is positive, as it is for almost every $t$ by the substitution rule for $Q_r$. These assignments are inverse up to null sets. Indeed $R_r(Q_r(t))=t$ and substituting $y=Q_r(t)$ gives $Q_r(R_r(y))=y$ for $r(y)\,dy$ almost every $y$. Thus the two marginal conditions transform exactly and $\iint g\log g=\iint G\log(G/r)$. The score distributions coincide by the same substitution against any bounded test of $y-x$. This proves (274h).

The function $J$ is concave in $r$. Mix two permissible pairs $(G_i,r_i)$ with weights $\theta_i$ summing to one. The new score and both marginals are the same mixtures. At a point where the new $r$ is positive, $G/r$ is the mixture of $G_i/r_i$ with weights $\theta_i r_i/r$, omitting zero weights. Convexity of $\varphi$ gives the desired direction for the first integral of (274h). The second uses ordinary convexity of $\varphi$ on vacancies. Taking densities arbitrarily close to the two suprema proves concavity. Reflection $x\mapsto1-x$, $y\mapsto2-y$ changes $y-x$ to $1-(y-x)$, so reflecting $r$ leaves $J$ unchanged.

**PROVED · Strict selection.** For $p,q\ge0$, (274f) has a unique maximizer $r_{p,q}$ by strict concavity of $-I$ between any two different profiles and concavity of the other terms. Reflection preserves the objective, so the maximizer is symmetric about 1. It is $1/2$ exactly when $p=q$, by (274b) and its proof. If $p\ne q$,
$$
          (p-q)\int_0^2 b_1(r_{p,q}-1/2)<0
$$
by the strict gain and (274g). Further $0<r_{p,q}<1$ almost everywhere. Otherwise mixing in a fraction $a$ of the constant profile has a gain in $-I$ at least the measure of the set of values 0 and 1 times $h(a/2)$, with no loss elsewhere because $h$ increases toward its midpoint. The other terms lose at most $O(a)$ by concavity and finiteness, while $h(a/2)/a\to\infty$. This contradicts maximality.

Under the set law proportional to $L(S)^pL(S^c)^q$ the probability of staying any fixed positive cumulative distance from $r_{p,q}$ decays exponentially. The closed-set upper bound in (274e) and (274d) give this since the maximum on that closed set is strictly smaller, by attainment and uniqueness. Thus conditioning on $E$ changes the macroscopic profile, whereas conditioning on both events leaves the macroscopic profile uniform.

**PROVED · Strict growth and a sharp local bound.** Set $\lambda(t)=\Lambda(t,0)$. The profile $r_{1,0}$ is nonconstant so $I(r_{1,0})>0$. Testing the same profile at power 2 yields
$$
        \lambda(2)\ge 2\lambda(1)+I(r_{1,0})>2\lambda(1).
\tag{274i}
$$
In particular the ratio of the second moment of $L(S)$ to the square of its first moment grows exponentially. The coefficient $1/2$ of the variance in (274b) is best possible near the origin. For $p,q\ge0$ both small, try $u=-(p-q)b_1/4$. This has mean zero and magnitude at most $1/4$ for small $p+q$. Taylor expansion with bounded fourth derivative on $[1/4,3/4]$ and symmetry give $I(r)=2\int u^2+O((p-q)^4)$. Also $W_r=O((p-q)^2)$. The lower estimate in (274g) and the upper bound in (274b) now give
$$
 \Lambda(p,q)=(p+q)V+\tfrac12\sigma_b^2(p-q)^2+
                              O\big((p+q)(p-q)^2\big).
$$

**PROVED · Recognizing which parity was conditioned.** Let $D_k$ denote the total variation distance between the two laws of the same set $S$ conditional on $E$ and conditional on $O$. Then
$$
          \lim_{k\to\infty}(1-D_k)^{1/k}=\rho/\alpha<1 .
\tag{274j}
$$
Indeed the two likelihoods relative to the uniform set law are $L(S)/\Pr(E)$ and $L(S^c)/\Pr(E)$. The overlap $1-D_k$ is the mean of the lesser likelihood, by $\min(a,b)=(a+b-|a-b|)/2$. For the numerator before division by $\Pr(E)$ apply (274d) and (274e) with $F(r)=\min(J(r),J(1-r))$. This is at most the mean of the two terms, hence at most $V$ by (274g), and equals $V$ at the constant profile where $I=0$. The denominator has rate $\alpha$, proving (274j). This separates two questions about independence. At fixed $S$ the two orders are independent. Without observing $S$, even the exponent for simultaneous success is affected by its fluctuation.
