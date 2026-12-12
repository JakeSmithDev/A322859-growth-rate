### 44.7. The price of dependence

**PROVED · Dropping all word constraints.** Let $\pi^g$ be the system obtained by taking, at each $y$, independent $C_b$ coordinates and independent $B_{ab}$ coordinates with the probabilities specified by (451), all independent from site to site in a word. This uses the same macroscopic argument $y$ throughout that word. The necessary conditions on $g$ alone are the row constraints, $\sum_a A_{ab}\le1$ and $D_{ab}\le1$. They suffice to define $\pi^g$. From (454),
$$
 \begin{aligned}
 \mathcal F(g,\pi)&=\mathcal G(g)-\left(h(\pi^g)-h(\pi)\right),\\
 \mathcal G(g)&=-2s-\sum_{ab}\iint\varphi(g_{ab})
       -\sum_b\int\varphi(A_{\emptyset b})
       -\sum_{ab}\int\varphi(1-D_{ab}).
 \end{aligned}
\tag{467}
$$
Indeed the entropy of the product law is the sum of all its individual entropies. All $A_{ab}$ and $D_{ab}$ terms cancel in that sum against their terms in (454), leaving just the vacancy terms above. For every $m$ we have
$$
 \begin{aligned}
 h(\pi^g)-h(\pi)
   &\ge\frac1m\int\sum_w\pi_m(y,w)
                 \log\frac{\pi_m(y,w)}{\pi^g_m(y,w)}\,dy\\
   &\ge\frac1{2m}\int\|\pi_m(y)-\pi^g_m(y)\|_1^2\,dy .
 \end{aligned}
\tag{468}
$$
The integral in the first line is $m h(\pi^g)-\int H(\pi_m)$ by the fixed coordinate marginals. A zero product probability forces zero word mass there. Apply (B.8) for the second inequality. Thus maximizing at fixed $g$ requires exactly the indicated independent word laws up to null sets, even though the empirical string is obtained from one injection subject to global constraints.

The function $\mathcal G$ is strictly concave on its finite domain by its board term and the linear marginal maps. Maximization in (453) therefore gives unique $g^\star,\pi^\star=\pi^{g^\star}$. This maximizer is independent of the chosen offsets in its board component, since they only translate the integrals of the label terms in (467). Exchanging row classes or column residues also preserves this functional and its constraints. Hence the maximizing densities are identical on all copies.

**PROVED · Recovering both rates.** When all row classes are used, $s=uv$ and $A_{\emptyset b}=0$ on $[0,u]$ by equality of the number of rows and columns in the limit. Indeed the sum of their integrals is $uv-s=0$. With identical copies write
$$
           g_{ab}(t,y)=\frac{1}{uv}\,g(t/v,y/u).
$$
The row and column constraints become the two unit marginals for $g$. In particular $A_{ab}=1/u$ on the column interval. Substitution in (451) gives $D_{ab}(z)=T_{u,v}g(z-c_{ab})$. The total board cost is $uv(\iint\varphi(g)-\log(uv))$. Thus
$$
           \max\mathcal F=s\log s-s+s V_{u,v}.
\tag{469}
$$
The unrestricted permutation count has normalized logarithm $\log(n!)/k-s\log k\to s\log s-s$. Subtracting and dividing by $s$ gives (53) again, including (1). For general $R$ the unrestricted injection count is $n!/(n-N)!$. Its analogous limit is $uv\log(uv)-(uv-s)\log(uv-s)-s$, by the factorial estimate with the zero convention.

At $(u,v)=(2,1)$ and $R=\{0\}$, the objective (467) uses one rectangle. Substituting $A_{00}=r$, $D_{00}(z)=f_G(z-c_{00})$ in it gives $2\log 2-1+\log\alpha$ at the maximum by (274f) and (274h). In detail $J(r)-I(r)$ has constant $-1-2\log 2$ and the same three variable terms as (467), since the binary entropy cancels the $r\log r$ from the board integral. The constant in (467) is $-2$. Thus the probability rate at speed $k$ for this injection is $\log\alpha$. This also follows directly by restricting to $n=2k$ in (453), and using (274a).

**PROVED · A quantitative gap.** Use $\|g-g^\star\|_1$ for the sum of the board integrals of the absolute differences. With $\Delta=\max\mathcal F-\mathcal F(g,\pi)$,
$$
 \begin{aligned}
  \Delta&\ge \frac{\|g-g^\star\|_1^2}{2s}+h(\pi^g)-h(\pi),\\
  \int\|\pi_m-\pi^\star_m\|_1
       &\le\left(\sqrt{2m|\mathcal I|}+4m\sqrt{2s}\right)\sqrt\Delta .
 \end{aligned}
\tag{470}
$$
Indeed for $g_\eta=(1-\eta)g^\star+\eta g$ with $0<\eta<1$, the increase of $\mathcal G(g_\eta)$ above linear interpolation is at least the increase from the board part. That increase is the weighted sum of the two divergences of the original boards from $g_\eta$. Both boards have mass $s$. By (B.8) the increase is at least $\eta(1-\eta)\|g-g^\star\|_1^2/(2s)$. Bound $\mathcal G(g_\eta)$ by $\mathcal G(g^\star)$, divide by $\eta$ and send it to zero to obtain the first line. For the second, (468) and Cauchy–Schwarz give the first square root. Replacing the factors of the product distribution one by one bounds its absolute sum change by the sum for the individual factors, since unchanged factors sum to 1. After integration the categorical marginals change in total by at most $2\|g-g^\star\|_1$, including the unused category. For the binary marginals the same bound follows by the change of variables for $D_{ab}$ and counting each change twice. There are $m$ sites. This proves (470).

**PROVED · Restrictions of bounded length.** If only words through length $m$ occur in a restriction, the maximum possible $h$ with the prescribed word laws is
$$
                     \int_{\mathcal I}\big(H(\pi_m)-H(\pi_{m-1})\big)
\tag{471}
$$
where the empty word has entropy zero. In fact conditioning on a longer past cannot increase the entropy of the next symbol. Given the shorter past its law is a mixture over the longer past, so this follows from concavity. For a finite word the chain rule follows by writing its probability as the product of successive conditional probabilities, taking logs and averaging on positive words. Stationarity then makes the entropy increments nonincreasing, which proves the upper bound by averaging the increments.

For $m=1$ use independent letters. For $m>1$, at each $y$ start with $\pi_{m-1}$ on words $v$ of length $m-1$ and append a letter $a$ with probability $\pi_m(va)/\pi_{m-1}(v)$ on positive denominators, using any one fixed letter otherwise. Update the state to the last $m-1$ letters. The next state has law $\pi_{m-1}$ because summing $\pi_m$ over the first symbol gives that law. This defines consistent distributions at all lengths by finite products. Deleting the first letter preserves the shorter law by the just proved invariance of the state, and deleting the last does so by summing the transition probabilities. All functions are measurable since the formulas use just finite sums, products and the indicated quotients. Every subsequent entropy increment is the difference in (471), proving attainment. Thus (453) for finitely many word lengths reduces to an optimization using exactly the longest such length and the board densities.
