## 40. From no repeats to unrestricted permutations

**PROVED · Interpolation theorem.** We now treat a full interval of collision weights. In particular (348) for $X$ holds through $\ell/n=5/24$, the unrestricted mean density. The more general real weights below make the source of the moment inequality transparent.

Take $b_0=b_1=1$, $b_j\ge0$, with successive ratios $b_{j+1}/b_j$ nonincreasing on the positive support and all terms zero after a zero. Call this set of sequences $\mathcal B$. Then $0\le b_j\le1$. Put
$$
 Z_n[b]=\mathbb E\prod_s b_{N_s},\qquad
 U(c)=\sum_{j\ge0}b_j\frac{c^j}{j!}.
$$
In (328) use this $U$ and $h=U'/U$, with prime here denoting differentiation in $c$. The positive real solution defines $V[b]$ and the limiting scalar in (337), (341) defines $C[b]$. Uniformly for $b\in\mathcal B$,
$$
 Z_n[b]=e^{nV[b]}(C[b]+o(1)),\qquad
 0<\inf_{\mathcal B} C[b]\le\sup_{\mathcal B} C[b]<\infty .
\tag{355}
$$
Both functions are continuous under coordinatewise convergence. This includes the probability that every score occurs at most $k$ times, with $k\ge1$ arbitrary, possibly varying with $n$, by taking $b_j=\mathbf1_{j\le k}$. It includes $x^{\binom j2}$ and $x^{(j-1)_+}$ for $0\le x\le1$ by the ratios $x^j$ and $x$ respectively from $j=1$ on. Thus $x=0$ gives $P_n$ and $x=1$ the unrestricted model, for which $U=e^c$, $G=1$, $V=0$ and $C=1$.

### 40.1. The positive real optimizer

**PROVED · Shape of the exponential series.** For $c\ge0$ write $u_j=U^{(j)}(c)$. Then $u_{j+1}^2\ge u_j u_{j+2}$. To prove this, extend $b_i$ by zero for negative integers and put $p_i=c^i/i!$ for $i\ge0$ and zero otherwise. In each of the arrays with entries $b_{j-i}$ and $p_{i-j}$, every two-row two-column determinant in increasing order is nonnegative. Indeed the diagonal product uses the inner two indices of a fixed sum, whereas the other product uses the extreme two. Moving inward one step at a time increases the product weakly by the ratio hypothesis, including the trivial case of a zero extreme product. This also applies at $c=0$. The product of the arrays has entries $\sum_k b_{k-i}p_{k-j}=u_{j-i}$ for $j\ge i$. Its two-row two-column determinants are nonnegative. For a finite inner sum, expand the determinant, discard equal inner indices and group the two orders of each pair of indices. The result is a sum of products of the corresponding nonnegative minors. Pass to the limit by convergence of each entry. Using rows $0,1$ and columns $j+1,j+2$ gives the assertion.

It follows that
$$
 \begin{gathered}
 \frac1{1+c}\le h(c)\le1,\qquad
 m_j=\frac{u_j}{u_0 h^j},\qquad
 1=m_0=m_1\ge m_2\ge m_3\ge\cdots\ge0,\\
 h'=-(1-m_2)h^2,\qquad 0\le\gamma:=1-m_2\le1 .
 \end{gathered}
\tag{356}
$$
For the upper bound on $h$ use $b_{j+1}\le b_j$. For the lower bound, $(1+c)U'-U$ has constant term zero and coefficients $(b_{j+1}+(j-1)b_j)/j!\ge0$ for $j\ge1$. Monotonicity of $m_j$ follows by comparing each nonzero ratio $u_{j+1}/u_j$ with $h$. The derivative formula is direct.

For $c>0$ give the nonnegative integer $J$ law $\Pr(J=j)=b_j c^j/(j!U(c))$. Its mean is $f=c h$ and its variance is $c\,df/dc=f-\gamma f^2$ by differentiation. The variance is positive because 0 and 1 both have positive mass. Thus $c h$ increases strictly and $1-\gamma f>0$ for every $c\ge0$, using value 1 at zero in the latter expression.

**PROVED · Construction and uniqueness.** To avoid confusing the weight sequence with a log factor, write the factors as $A,B$ and the logs as $\log A,\log B$. Minimize (328) over the logs, before imposing its stationarity equations. Its gradient is the pair of marginal errors. Its second derivative in a real direction $z=u(x)+v(y)$ is
$$
 \int G z^2-\int \gamma\,(T(Gz))^2
 \ \ge\ \int G z^2(1-\gamma f)(2y-x).
\tag{357}
$$
Here the last factor is evaluated at the score. Differentiate using (356) and apply section Cauchy–Schwarz. On a bounded range of logs, $c$ lies in a compact interval and $1-\gamma f$ has a positive minimum there for the fixed weights. Since $G$ is bounded below as well, (357) gives the same strict lower bound method as (23). In particular two stationary points agree up to the additive gauge by integrating on their joining segment.

Start with $A=B=1$. Compute $h$ at $c=T(AB)$ and use the first two updates of Section 7.2 keeping this score factor fixed, normalize as there and recompute $h$. Initially $1/2\le h\le1$. The bound $T(A'B')\le1$ of that section proves $1/2\le h\le1$ inductively by (356). All the compact bounds there on the old and new factors hold. Since $\log U$ is concave by (356), its tangent at the old $c$ is an upper bound by integrating its nonincreasing derivative. The tangent objective is exact at the old point. Its varying part is $\iint A B h-\int\log A-\int\log B$ with $h$ fixed, and the two updates minimize it successively. Thus the decrease of the actual objective is at least the sum of both decreases in the tangent objective. These dominate the squared $L^2$ changes in $A,B$ before normalization as in Section 7.2. The objective is bounded below since $U\ge1+c$ and (20) bounds $\Phi(1)$ from above.

The changes of the two factors before normalization therefore tend to zero in $L^1$, and the change of $h$ tends to zero uniformly by the section estimate in Section 7.2 and $|h'|\le1$. The row and column residuals tend to zero uniformly by the same update estimates. Integrating (357) between the normalized end-of-round log pairs shows that the logs are Cauchy in $L^2$, hence the factors in $L^1$. Their sections and $h$ are uniformly Cauchy, and the two marginal equations with vanishing errors give uniform convergence of $A,B$ as in Section 7.2. This constructs the continuous stationary point. The regularity argument there uses only $|h'|\le1$ and the compact factor bounds. In detail its estimate for $\omega_H$ now reads $\omega_h(d)\le C_\epsilon d+\epsilon\omega_B(d/2)/2$, and the column reciprocal equation still gives $\omega_B(d/2)\le C_0\omega_h(d)$. Absorption and the row reciprocal equation finish the Lipschitz proof.

Let $c_*$ denote the maximum of $c$. Since $h$ decreases weakly and $c h$ increases, the column equation gives
$$
 \max f=c_* h(c_*)
 \le \tfrac12(\max B)(\int A) h(c_*)\le\tfrac12 .
\tag{358}
$$
We only require strict inequality for the hard constraint $b_2=0$, already proved in (25).

**PROVED · Stability.** Consider any sequence of weights converging coordinatewise in $\mathcal B$. All $U$ and their fixed derivatives converge uniformly on bounded complex $c$-sets by truncating the factorial tails. Near the stationary log pair for the limit this gives convergence of the marginal maps and their log derivatives in the Lipschitz norms used in Section 39.1. Indeed the exponential series tails converge in that norm by submultiplicativity and the denominators stay invertible by the geometric series. The new marginal derivative is invertible there. In (329) insert $\gamma$ on the second term as in (357). In the bound on $M-I$ in Section 39.1 insert the bounded Lipschitz multiplier $\gamma(c)$ on the section integral. This gives the same $L^2$ to sup and sup to Lipschitz bounds. The contraction proof in Section 39.1 applies, giving convergence of the normalized solutions in the Lipschitz norm by uniqueness. In particular $V[b]$ is continuous.

The set $\mathcal B$ is sequentially compact. Successively take subsequences converging in each coordinate of $[0,1]$ and use the diagonal. Monotonicity of the entries and the adjacent product inequalities pass to the limit, which therefore belongs to $\mathcal B$. Hence the family of solutions has finite nets in Lipschitz norm. Otherwise one could choose successive solutions a fixed distance from all previous ones, contradicting the convergence just obtained.

For large $n$ the finite exact logs exist and have errors $O(1/n)$ from sampling, uniformly in $\mathcal B$. At the sampled logs the residual is $O(1/n)$ uniformly as in Section 7.3. Formula (357) on the grid gives a common positive lower bound for the derivative there by (358) and the section approximation, since $f_s\le1/2+O(1/n)$ and $\gamma_s\le1$. The finite derivative has bounded inverse in sup norm. Its diagonal part from the marginals differs from identity by $O(1/n)$, and the rest maps the weighted $L^2$ norm to sup norm uniformly by the section bound of Section 39.1. For data $y=M q$ use first $\|q\|_2\le C\|y\|_2$ by the form bound and then the diagonal equation to bound $\|q\|_\infty$. Apply the contraction of Section 39.1 with this derivative and the initial residual to obtain the exact logs. The argument of (330) gives $n(V_n[b]-V[b])=o(1)$ uniformly by the finite nets. All bounded derivatives needed there follow from the common factorial tail bounds, (356) and the compact ranges of the factors.
