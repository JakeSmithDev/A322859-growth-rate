## Appendix B. What independence at the optimum means

### B.1. Finitely many cells and scores

**PROVED · Local probabilities for A322859.** Let $\pi$ be uniform among the valid permutations. Fix integers $r,l\ge0$. Specify $r$ cells with pairwise distinct rows, columns and scores, and $l$ distinct labels in $S_n$ different from those of these cells. Write $\mathcal T$ for the cells and $J$ for the labels. With (26), uniformly over these choices,
$$
 \Pr\{\pi\supseteq\mathcal T,\ J\text{ vacant}\}
   =(1+o(1))\prod_{(i,j)\in\mathcal T}p_{ij}\prod_{s\in J}h_s .
\tag{B.1}
$$
In particular the occupation indicators of any fixed number of distinct labels are asymptotically independent in absolute probability, with respective probabilities $1-H(s_k)$ up to $o(1)$. This gives a precise scope for the independence idea in Section 1.

Write $m=n-r$ and $Z^\circ$ for the minor remaining after deleting the prescribed rows and columns. Put
$$
 B_J=\prod_{s\in J}\eta_s\prod_{(i,j)\in\mathcal T}\eta_{\sigma(i,j)} .
$$
Use $\mathcal P_m$ for the normalization of Section 8 in dimension $m$. The restricted version of the expectation (34) for these events is
$$
 \prod_{\mathcal T}p_{ij}\prod_J h_s
 \cdot\frac{n^n m!}{n!m^m}
 \mathbb E\left[e^{-\mu} B_J \mathcal P_m(Z^\circ)\right].
\tag{B.2}
$$
For each prescribed vacant label the added factor $h_s\eta_s$ gives the same expectation $e^{f_s}h_s$ if unused and gives zero if used. Fixed cells contribute their indicated entries, so multiplication as for (34) proves (B.2). Dividing by (34) gives the probability on the left of (B.1).

On $d>\delta$ the expectation in (B.2) contributes $o(1)$. Indeed $\Theta(Z^\circ)\le\Theta(Z)$ since the missing vectors can be chosen orthogonal to each other and to all retained vectors in $2n$ dimensions. Thus (38) for the minor gives the same bound as before times $\exp(r+o(n))$, and $|B_J|=2^{l+r}$. The net argument bounding the expectation of $\exp(p(\Theta(Z)-n-\operatorname{Re}\mu))$ in (39) and the probability bound (37) still give exponential decay. The scalar multiplier in (B.2) is bounded for fixed $r$, being $[n^r/(n)_r](1+r/m)^m\le [n^r/(n)_r]e^r$.

On $d\le\delta$ first scale the full matrix as in Section 10.1. Consider $Y=(n/m)W^\circ$. Its row and column errors are $O(1/n)$ uniformly since each deleted entry is $O(1/n)$ and $r$ is fixed. The sum of the entries of $W^\circ$ is $n-2r+O(1/n)$ by inclusion-exclusion of the deleted rows and columns. Hence the sum of the entries of $Y$ is $m+O(1/n)$. The norm of $Y-J_m=(n/m)(W-J_n)^\circ$ is bounded strictly below 1 for small fixed $\delta$ and large $n$ by (43).

For the map in Section 10.1 with $Y$ in dimension $m$, its derivative at zero on the equal-sum subspace differs in norm by $O(1/n)$ from
$$
 \begin{pmatrix}I&J_m\\J_m&I\end{pmatrix}
           +\mathcal B(Y-J_m),
$$
by the diagonal errors. On this subspace the first matrix has least singular value 1 and the second has norm bounded strictly below 1. The derivative maps this subspace into itself, so its inverse is uniformly bounded in Euclidean norm. The diagonal entries have modulus at least $1-O(1/n)$ and the remaining entries in each row have Euclidean norm $O(1/\sqrt n)$, giving a uniform sup inverse by the row bound before (41). The contraction proof there gives a scaling vector $w'$ with $\|w'\|_\infty=O(1/n)$. The scaled $Y'$ has unit sums and still has the fixed norm gap after subtracting $J_m$. Moreover $\sum w'_i=O(1/n)$. Indeed expanding the total entry sum to first order, its change is $\sum w'_i+O(1/n)$ since all original row and column sums are $1+O(1/n)$ and the quadratic remainder costs $O(n\|w'\|_\infty^2)=O(1/n)$. The actual change is $O(1/n)$.

Pad $Y'-J_m$ with zero rows and columns in the omitted locations. It differs from $W-J_n$ by $O(n^{-1/2})$ in Frobenius norm. The deleted strips have $O(n)$ entries of order $1/n$, while each retained entry changes by $O(1/n^2)$. Thus (28) gives
$$
 \mathcal P_m(Y)=\mathcal P_n(W)+o(1)
$$
uniformly. For each trace telescope the difference with one changed and one bounded Frobenius factor, use the geometric tail, and undo the second scaling by multiplying by $e^{-\sum w'_i}=1+O(1/n)$. Zero padding adds zero to every positive trace power.

Undoing the first scaling in the minor contributes $e^{-\sum w_a+\sum_{\rm deleted} w_a}$, and the scalar rescaling contributes $(m/n)^m$. The latter cancels all but $n^r/(n)_r=1+O(1/n)$ of the scalar multiplier in (B.2). The deleted sum is bounded and tends to zero in probability by (41) and (37). The uniform moment bound after (45) for the first scaling exponential with $e^{-\mu}$ therefore permits the replacement by the full expression in (43) using the argument after (46). After division by the two prescribed products, (B.2) is now
$$
 C_0(n)\,\mathbb E[e^{-\xi^\top D\xi/2}B_J]+o(1).
$$
All estimates are uniform since the number of prescribed coordinates is fixed. In (94) the factor for each inserted $\eta=1+\xi$ is $1/(1+\mathrm i v_s)$, bounded in modulus by 1 and differing from 1 by at most $|v_s|$. The mean absolute difference of the entire product from 1 is $O((l+r)/\sqrt n)$ by telescoping, since the diagonal variances from Section 18.2 are $O(1/n)$. The other factor in (94) has modulus at most 1. Equations (96), (48) and the positive limit of $C_n$ prove (B.1).

Taking $r=0$ gives joint vacancy probabilities. To prescribe occupation at some labels, expand the product of one minus each vacancy indicator and apply (B.1) to the finitely many terms. This proves the absolute error statement by (26). The expected board density obtained by spreading each point uniformly over its cell with mass $1/n$ is uniformly $g_*+o(1)$ by taking $r=1,l=0$ and using Lipschitz continuity.

**PROVED · Independent corner check.** The event $\pi(0)=n-1$ has exactly $a(n-1)$ valid permutations. Its score $2n-2$ is unique. Deleting the first row and last column translates every remaining score by one on reindexing, and this is a bijection. Hence
$$
 n\Pr\{\pi(0)=n-1\}=\frac{P_{n-1}}{P_n}\ \longrightarrow\ \frac1\rho
$$
by (49). By (B.1) and (26) the same limit is $g_*(0,1)$. This recovers (21a) at the optimizer by exact deletion and the local law. Together with the extremum proof of Section 21 this identifies the maximum of $g_*$ as $1/\rho$. By (73) the scaled boundary probability itself is $\rho^{-1}(1-(-1)^n\Delta_*/n+o(1/n))$, using the reciprocal expansion at 1.

**PROVED · Stress test.** An omitted row or column changes the normalization of the permanent. Keeping the minor at scale $1/n$ while using dimension $n-r$ without its scalar adjustment would leave a spurious factor asymptotic to $e^r$. The factor $(m/n)^m$ and the estimate on $\sum w'_i$ remove precisely this issue. The result concerns a bounded number of tests and gives no product formula for all $3n$ score events simultaneously.

### B.2. Fluctuations of a board statistic

**PROVED.** Let $\psi$ be any fixed real Lipschitz function on the square and write $g=g_*$. For a uniform valid permutation define
$$
 X_n=\frac{\sum_i\psi(x_i,y_{\pi(i)})-n\int g\psi}{\sqrt n}.
$$
Then the exponential moments at every fixed real argument converge to those of a centered normal variable of variance
$$
 \sigma_\psi^2=\min_{u,v}
  \left\{\int g(\psi+u+v)^2-\int [T(g(\psi+u+v))]^2\right\}.
\tag{B.3}
$$
Here $u=u(x),v=v(y)$ are continuous. In particular $X_n$ converges in distribution to that normal variable, interpreted as zero for zero variance. The variance vanishes exactly for a sum of a row function and a column function. This last term in (B.3) measures a dependence that a calculation treating the valid points as independent samples would omit.

**PROVED · Minimizing the quadratic form.** Write $z_w=u+v$ for $w=(u,v)$ with $\int u=\int v$, and let $\mathcal R$ be the map taking both marginals of a board function. Define the linear map
$$
 \mathcal D q=\mathcal R\big(g\{q-(T(gq))(2y-x)\}\big),\qquad
 \mathcal A w=\mathcal D z_w .
$$
These values have equal marginal integrals. The quadratic form in (B.3) is nonnegative by Cauchy–Schwarz on each section, which bounds it below by $(1-\alpha)\int g(\psi+z_w)^2$ with $\alpha<1$ bounding $Tg$. Its normal equation is $\mathcal A w=-\mathcal D\psi$ by expanding the square. The equal-integral requirement fixes the freedom to add and subtract a constant, so it does not change the minimum.

We show this equation has a continuous solution. The form of $\mathcal A$ is symmetric by expanding the two integrals and satisfies
$$
 c\|w\|_2^2\le\langle w,\mathcal A w\rangle\le2\|w\|_2^2
$$
for $c=(1-\alpha)\min g>0$. For the lower bound $\int z_w^2=\|w\|_2^2+2(\int u)^2$ and for the upper bound $(u+v)^2\le2u^2+2v^2$ with uniform marginals. Nonnegativity applied to $w+t w'$ gives the form Cauchy–Schwarz inequality by its discriminant, so $\|\mathcal A w\|_2\le2\|w\|_2$ by choosing $w'=\mathcal A w$. Thus the iteration
$$
 w_{j+1}=w_j-a(\mathcal A w_j+\mathcal D\psi),\qquad w_0=0,\quad a=c/4
$$
contracts squared $L^2$ differences by a factor at most $1-2ac+4a^2<1$. Successive differences sum geometrically, so the iterates are Cauchy in this norm. Moreover $\|(\mathcal A-I)w\|_\infty\le C\|w\|_2$. Indeed the row and column terms other than the identity integrate the opposite function against $g$, and each section in $T(g z_w)$ is bounded by $\max g$ times $\|u\|_1/2+\|v\|_1$ by substitution. Therefore successive uniform differences are bounded by $1-a$ times the previous uniform difference plus a geometrically decreasing summable sequence. Iterating this scalar inequality and summing the geometric series proves uniform convergence. The terms are continuous by integration on clipped sections. Their uniform limit solves the equation. Positivity of the quadratic form on increments proves uniqueness and minimality. The stated test for zero variance now follows by positivity of $g$ and continuity.

**PROVED · Finite perturbation.** For real $t$ multiply every entry $A_iB_j$ inside the finite reduced dual (20) by $e^{t\psi_{ij}}$ with $\psi_{ij}=\psi(x_i,y_j)$. Keep the two linear log terms unchanged. Denote the optimum value by $V_n(t)$, with $V_n(0)=V_n$. We establish the expansion
$$
 V_n(t)=V_n+t m_n+\tfrac12 t^2 \sigma_n^2+O(|t|^3),
\tag{B.4}
$$
uniformly for large $n$ and small $|t|$. Here $m_n=n^{-1}\sum p_{ij}\psi_{ij}$ and $\sigma_n^2$ is the minimum in (B.3) on the grid using $np_{ij}$, $T_n$ and the normalized sums of Section 7.3.

In detail let $w$ now be the finite increments of the row and column logs, with equal sums. Put $q_{ij}=t\psi_{ij}+u_i+v_j$. The stationary equations are the vanishing of the two marginal errors $\mathcal F_n(w,t)$ for the new density
$$
 \widetilde G_{ij}=
 \frac{A_iB_j e^{q_{ij}}}{1+T_n(ABe^q)(2j-i)} .
$$
Define $\mathcal D_n,\mathcal A_n$ on the grid as for (B.3). The first derivative of $\mathcal F_n$ at zero is $\mathcal A_n w+t\mathcal D_n\psi$ by (22). The quadratic estimates and sup bound for $\mathcal A_n-I$ above hold uniformly with a possibly smaller $c>0$, since a finite section visits any one row and column at most once. Thus $\mathcal A_n$ is invertible on the equal-sum subspace and its inverse is uniformly bounded in sup norm. In fact for $y=\mathcal A_n w$ we have $\|w\|_2\le\|y\|_2/c$ and $\|w\|_\infty\le\|y\|_\infty+C\|w\|_2$, where these Euclidean norms have the grid weights.

On $\|w\|_\infty+|t|\le1$ all derivatives of the marginal map up to order two are uniformly bounded in sup norm as multilinear maps. Each differentiation of $e^q$ contributes one bounded direction factor, all section averages have sup norm at most one as operators, and all denominators are at least one. The same reasoning bounds third derivatives of the scalar dual. Thus with a fixed sufficiently large $K$, the map $w\mapsto w-\mathcal A_n^{-1}\mathcal F_n(w,t)$ moves zero by at most $K|t|/2$ and has derivative of norm $O((K+1)|t|)$ in the ball of radius $K|t|$. For small $|t|$ this norm is at most $1/2$. Iterating as in Section 10.1 gives a solution in the ball. Its vanishing gradient and the section Cauchy–Schwarz bound along every finite segment prove it is a minimum. Taylor expansion of $\mathcal F_n$ and the sup inverse bound give
$$
 w=-t\mathcal A_n^{-1}\mathcal D_n\psi+O_\infty(t^2).
$$
At zero the scalar dual has derivative $tm_n$ on the displacement $(w,t)$, because the marginal errors vanish. The second differential is exactly the grid form of (B.3) at $q$, by differentiating the log in (20) twice. Substitution of $w$ uses the minimizing solution of the grid normal equation in that quadratic term, with error $O(|t|^3)$ by boundedness. This proves (B.4).

By (26) and Lipschitz continuity, $m_n=\int g\psi+O(1/n)$. Also $\sigma_n^2\to\sigma_\psi^2$. Sample the continuous solution of the normal equation and shift its two components by opposite constants to obtain equal sums without changing $z_w$. Its finite normal-equation residual tends to zero uniformly. In the section argument of (6), uniform continuity of the integrand suffices for an $o(1)$ error by bounding the oscillation on each interval by the modulus of continuity at the mesh length times a fixed factor in the argument. This applies first to $T_n$, then to the two marginal averages since the limiting section function is continuous. The $O(1/n)$ density error in (26) changes these bounded averages by $O(1/n)$. The uniform inverse bound now implies convergence of the minimizing sums $z_w$ in sup norm on the grid. The same quadrature applied to the values of the forms proves the claim.

**PROVED · Taking exponential moments.** Let
$$
 W_n(t)=\frac1{n!}\sum_{\pi\ {\rm valid}}
        \exp\left(t\sum_i\psi_{i,\pi(i)}\right).
$$
At $t=\lambda/\sqrt n$ for fixed real $\lambda$, the tilted weights $\widetilde p_{ij}=\widetilde G_{ij}/n$ still have unit row and column sums and satisfy $n\widetilde p_{ij}=g(x_i,y_j)+o(1)$ uniformly by the perturbation estimate. Their score sums differ from the previous ones by $O(|t|)$, so (33) holds after slightly enlarging $\alpha$ and $b$. In (34), the additional entry factors on valid permutations multiply to precisely the weight in $W_n(t)$. The expectation there is therefore $W_n(t)e^{-nV_n(t)}$. From (35) through (48) only (33), injectivity, and the rectangular approximation following from the uniform convergence were used. In Section 11 the weaker entry errors $o(1/n)$ still give $o(1)$ after any fixed cyclic product is summed and the same geometric bounds hold. Thus $W_n(t)e^{-nV_n(t)}\to C$ for these tilts. Dividing by the corresponding statement at zero and applying (B.4) yields
$$
 \mathbb E e^{\lambda X_n}
  =\exp\left(n(V_n(t)-V_n)-\lambda\sqrt n\int g\psi\right)(1+o(1))
  \ \longrightarrow\ \exp(\lambda^2\sigma_\psi^2/2).
$$

For completeness, this implies the distributional statement directly. Let $Y$ be the proposed normal variable, which has the displayed limiting exponential moments by completing the square. For any $b>0$ the expectations of $e^{b|X_n|}$ are uniformly bounded by adding the two exponential moments at $\pm b$. Every fixed moment therefore converges to that of $Y$. Indeed approximate $x^k$ by $((e^{hx}-1)/h)^k$ for $0<h<1$ and $k\ge1$. The mean of the approximation converges by expanding the power. The error is bounded by $kh|x|^{k+1}e^{k|x|}$ by writing $(e^{hx}-1)/h=x\int_0^1 e^{thx}\,dt$ and telescoping the powers. This has mean $O_k(h)$ for both $X_n$ and $Y$ using the exponential bound at $k+1$, so let $h$ decrease to zero. The expectations of $e^{\mathrm i sX_n}$ now converge to those of $e^{\mathrm i sY}$ uniformly on each bounded real $s$ interval. After degree $d$ the Taylor tail is at most $2^{-d} e^{2|s x|}$ in modulus.

For any fixed $\epsilon>0$ add independent noise $\epsilon G$ with $G$ a standard real normal. Its density at $x$ is
$$
 (2\pi)^{-1}\int_{\mathbb R}e^{-\mathrm i sx-\epsilon^2s^2/2}\,ds
$$
by the Gaussian formula in (47) and a change of scale. Translating the density by $X_n$ and averaging multiplies the integrand by $\mathbb E e^{\mathrm i s X_n}$, with interchange justified by the integrable Gaussian bound. The resulting densities converge uniformly to that for $Y+\epsilon G$ by cutting the integral at a large fixed $|s|$ and using the uniform convergence on the remaining interval. Hence probabilities of bounded intervals converge. The second moments are uniformly bounded, so probabilities outside $[-R,R]$ are at most a constant times $1/R^2$ by integrating the square. Thus the distribution functions converge for the smoothed variables. For any $a>0$ the distribution function of $X_n$ at $x$ lies between those of $X_n+\epsilon G$ at $x-a,x+a$ with errors at most $\Pr(|\epsilon G|>a)\le\epsilon^2/a^2$. The same comparison holds for $Y$. First take the limit bounds in $n$, then $\epsilon\downarrow0$ and $a\downarrow0$ at a continuity point of the law of $Y$. This proves the asserted convergence.

**PROVED · Stress test.** The linear term in a central limit calculation is multiplied by $\sqrt n$, so knowing just $m_n\to\int g\psi$ would be insufficient. The uniform rate in (26) and the Lipschitz assumption give the required $O(1/n)$ here. The variance also allows the row and column factors to move. Holding them fixed would give a positive variance even for some statistics whose value is forced by the permutation property.

### B.3. Exact tests of the local and fluctuation laws

**PROVED · Test quantities.** Use $\psi(x,y)=(x-1/2)(y-1/2)$ and zero-based indices. If $Z=\sum_i i\pi(i)$, then
$$
 \frac1n\sum_i\psi(x_i,y_{\pi(i)})
       =\frac{Z-n(n-1)^2/4}{n^3},\qquad
 \operatorname{Var}X_n=\frac{\operatorname{Var}Z}{n^5}.
$$
These follow by expansion and $\sum i=\sum\pi(i)=n(n-1)/2$. The skewness and kurtosis are the third and fourth central moments divided by the standard deviation to the third and fourth powers. By the moment convergence of Appendix B.2 they tend to 0 and 3, respectively. Indeed the variance limit is positive because this $\psi$ is not a sum of two one-variable functions, as its alternating sum on the four corners is 1. The third and fourth moments of a standard normal are 0 and 3 by the Gaussian pairing formula.

For the exact calculation use the split of Section 12.1. On either set of size $k$ store, for all its valid orders, the sums of the powers of
$$
 D=\sum_{j=0}^{k-1}(2j-k+1)x_j
$$
through order four, including the zeroth. Also store counts for $x_0=0$, $x_{k-1}=n-1$, both together, and for the presence of difference $q=\lceil\lfloor(n-1)/2\rfloor/2\rceil$. The last test corresponds to occupation of score $\lfloor(n-1)/2\rfloor$ in the block of its parity, since the score is $2(x_j-j)-r$ with block parity $r$.

To compute these quantities, extend the nonnegative CPU search of Section 12.4. The lower half contains 0 whenever present. In each histogram entry store its first-corner mark, the difference mark, and its five power sums. Under the subset transform these quantities add. An upper leaf determines whether the last corner occurs, hence whether to add the lower first-corner count also as a joint count. If it already uses the marked difference, count every compatible lower assignment for this mark. Otherwise use the lower mark total. Combine the lower powers with the upper contribution by the binomial theorem. For the two original blocks of sizes $k=\lceil n/2\rceil$ and $n-k$, with sets $S,S^c$, respectively, the full variable is
$$
 Z=D_{\rm even}+D_{\rm odd}+
         (k-1)\sum_{x\in S} x+(n-k)\sum_{x\in S^c}x,
$$
by substituting the two slot formulas. Use the binomial theorem again and sum over $S$. Both extreme positions are in the even block when $n$ is odd. When $n$ is even their joint count for fixed $S$ is the product of two single counts in opposite blocks.

All powers in the C calculation fit signed 64-bit integers. The positive coefficients of $D$ sum to $\lfloor k^2/4\rfloor$, by summing either the first $k/2$ odd numbers or the first $(k-1)/2$ positive even numbers. The negative coefficients sum to its negative. Each partial $D$ is bounded in modulus by $b=(n-1)\lfloor k^2/4\rfloor\le630$ for $k\le11$, $n\le22$. The sums over full orders are bounded absolutely by $11!\,630^4<2^{63}$. At one upper leaf the intermediate binomial arithmetic uses at most $5!$ lower assignments and is bounded by $5!(2\cdot630)^4<2^{63}$ by the binomial expansion with positive absolute values. The final combination uses Python integers.

**NUMERICAL.** The code `code/moments.c` and `code/moments.py` produced `data/moments.txt`. All totals for $4\le n\le22$ agree with `data/direct24.txt`. For $4\le n\le9$ all eight integer outputs agree with unrestricted enumeration followed by filtering. At $n=22$ the first-corner count is $273809024754561936$, the joint count is $8869632930503808$, and $4084779572981666816$ valid permutations use the central score. The normalized results in `data/moment-check.txt` include the following rows. The mean column is the expectation per point, and the variance column is for $X_n$.

| $n$ | Mean | Variance | Skewness | Kurtosis | $n\Pr(\pi(0)=0)$ | Central occupancy |
|---:|---:|---:|---:|---:|---:|---:|
| 14 | $-0.00947710$ | $0.00638550$ | 0.07325 | 2.71907 | 0.71958 | 0.47968 |
| 16 | $-0.00943435$ | $0.00629819$ | 0.06797 | 2.75642 | 0.71553 | 0.48016 |
| 18 | $-0.00939991$ | $0.00623056$ | 0.06375 | 2.78500 | 0.71235 | 0.47985 |
| 20 | $-0.00937112$ | $0.00617635$ | 0.06017 | 2.80759 | 0.70984 | 0.48011 |
| 22 | $-0.00934714$ | $0.00613208$ | 0.05714 | 2.82589 | 0.70779 | 0.47996 |

**NUMERICAL.** The finite solve of (B.3) in `code/moment_check.py` gives mean per point $-0.009067320674$ and variance $0.005690657526$ on the grid of size 1024. The corner and score values from Section 21 are about $0.687746$ and $0.480509$. These are comparisons across different sizes, with visible finite-size discrepancies.

**PROVED · Variance calculation.** Let $t_s=\sum_{\sigma(i,j)=s}p_{ij}\psi_{ij}$, and let $b$ be the two vectors of row and column sums of $p_{ij}\psi_{ij}$ stacked together, minus $Et$. Expanding the finite quadratic form in (B.3) at the origin in the two coordinate functions gives
$$
 n^{-1}\left\{\sum p_{ij}\psi_{ij}^2-\|t\|^2
              +2b^\top w+w^\top(H-EE^\top)w\right\}.
$$
Each constant, linear and quadratic contribution follows by collecting the occurrences of $u_i+v_j$. Since $b$ has equal block sums, solving $(H-EE^\top+zz^\top)w=-b$ gives the minimizing pair in the fixed gauge. The code evaluates its value both by direct substitution and by replacing the last two terms by $b^\top w$.
