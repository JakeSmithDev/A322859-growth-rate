### 43.7. Sampling by insertion and repeated reduction

**PROVED · One step.** Consider choosing a uniform valid parent of size $n$ and then a uniform legal move from that parent. Denote the resulting law on valid children by $Q$. Write $U$ for the uniform law on all valid children and $U_R$ for its conditioning on reducibility. Use total variation distance $\|\mu-\nu\|_{\rm TV}=\tfrac12\sum|\mu-\nu|$. Then
$$
 \begin{aligned}
  \|Q-U_R\|_{\rm TV}
     &=\frac{\mathbb E_n|T-\mathbb E_n T|}{2\mathbb E_n T}
           \ \sim\ \frac{\sigma}{w\sqrt{2\pi n}},\\
  \|Q-U\|_{\rm TV}&=1-d_{n+1}\ \longrightarrow\ 1-d
                       \qquad\text{for all sufficiently large }n
                       \text{ in the equality}.
 \end{aligned}
\tag{440}
$$
Indeed each of a parent's $T$ legal children has probability $1/(a(n)T)$ under $Q$ and $1/(a(n)\mathbb E_n T)$ under $U_R$. Summing their absolute differences proves the identity in the first line. By (422) and its moment assertion $\mathbb E_n T=nw+o(\sqrt n)$. The mean absolute deviation divided by $\sqrt n$ tends to $\sigma\sqrt{2/\pi}$, by convergence of the absolute first moment and the bound on the centering difference. The normal integral follows by substituting $s=x^2/(2\sigma^2)$ on the positive half-line. This proves the asymptotic.

For the second line use $T/(n+1)\le3/4+O(1/n)$ from (417) and $P_{n+1}/P_n\to\rho>3/4$ by (420) and Section 6. Thus eventually $T\le a(n+1)/a(n)$ for every parent. On every reachable child $Q$ then gives at least as much mass as $U$. Summing the deficits off the reachable set gives total variation exactly $1-d_{n+1}$. Alternatively, from a fresh uniform parent draw a uniform move among **all** $n+1$ possibilities, repeating both draws if invalid. Conditional on acceptance every legal pair has equal probability, so the output is exactly $U_R$ by uniqueness of the inverse. The acceptance probability tends to $w$.

**PROVED · Depth law.** Draw a uniform valid permutation of size $N$. Let $D_N$ be the number of consecutive successful reductions before the first failure or reaching the empty permutation. For some fixed $\delta>0$, uniformly for integers $1\le l\le\delta N$,
$$
    \Pr\{D_N\ge l\}
       = d^l \exp\!\left(O\!\left(\frac l{\sqrt N}
                                       +\frac{l^2}N\right)\right).
\tag{441}
$$
In particular this is a relative estimate $d^l(1+o(1))$ for $l=o(\sqrt N)$ and gives the exponential rate $\log d$ per reduction for $l\to\infty$, $l=o(N)$. On the nonnegative integers the law of $D_N$ converges in total variation at rate $O(N^{-1/2})$ to the geometric law with point probabilities $(1-d)d^l$. Every fixed positive integer moment has error $O(N^{-1/2})$. In particular $\mathbb E D_N=d/(1-d)+O(N^{-1/2})$.

There is a corresponding sampling statement. Start with a uniform valid permutation of size $m=N-l$ and grow it by uniform legal moves for $l$ steps. If $l=o(\sqrt N)$, the entire path law is within $O(l/\sqrt N)$ in total variation of the reversed reduction path from a uniform valid permutation of size $N$ conditioned on $D_N\ge l$. For sufficiently large $m$, even when $l$ is larger, the distance from the *unconditioned* uniform law at size $N$ for the forward output is exactly $1-\Pr\{D_N\ge l\}$.

**PROVED · Concentration for shifted tests.** On the initial board of size $m$ keep the cells fixed. For $h\ge0$ replace the lists in (416) by
$$
          \alpha_i^{(h)}=2(m+h)-i,\qquad
          \beta_j^{(h)}=2j-(m+h),
$$
using just $i,j<m$. Define $X^{(h)}$ by the exchange sum on this initial board with the new lists. Use $w_m^{(h)}$ from (421) with the same change, extending the fitted vacancy by 1 on labels off the board.

For a small fixed $\delta'>0$, uniformly for $0\le h\le\delta'm$, we have
$$
 \begin{aligned}
   |w_m^{(h)}-w|&\le C(h+1)/m,\\
   \Pr_m\{|X^{(h)}-m w_m^{(h)}|\ge x\}&\le C e^{-c x^2/m}.
 \end{aligned}
\tag{442}
$$
For the first line use the argument of (421), extending $H$ by 1 beyond its two ends. This is still Lipschitz by the endpoint values, and the argument shifts are at most $(2h+1)/m$. Take $\delta'$ so that both $w_m^{(h)}$ and its complement stay bounded away from zero for large $m$.

For the second line, the new lists are injective and disjoint, and neither tested label in a cell equals that cell's score. Tests of impossible vacancies are automatic and a demanded occupation there has no possible witness. Hence (426) applies after ignoring the extra empty labels, or appending zero columns to $E$, with all bounds unchanged. The link bounds (428) use only the injectivity and the unit sums. The proof of (429) still has at most two forbidden witness entries in a row or column. All estimates from (430) to (434) are therefore uniform, using only these facts and the lower bounds on both singleton weights divided by $m$. In particular the coefficients in (434) stay bounded and the log moments centered at $m w_m^{(h)}$ are bounded above by a constant times $b_m^2/m$ for $t=b_m/m$ on either side, for all sequences $\sqrt m\le b_m=o(m)$ and the stated shifts. The contradiction argument and exponential bound after (437) give (442) without needing the limits of these coefficients. Increase $C$ at finitely many small $m$.

**PROVED · Comparing paths.** Write $p_h$ for the permutation after $h$ forward moves starting at $p_0$ of size $m$. Deterministically,
$$
            |T(p_h)-X^{(h)}(p_0)|\le5h+1 .
\tag{443}
$$
At most $h$ original rows have changed their values. They cost at most $h$ in comparing their indicators. The $h$ new rows and the direct move cost at most $h+1$. Each step deletes at most one old score and adds at most two. On all unchanged rows the two vacancy tests use the same labels as in $X^{(h)}$, and those labels are all distinct. Thus at most $3h$ of these indicators can change. This proves (443), simultaneously for every choice of the legal moves.

Under the forward path law let
$$
            R=\prod_{h=0}^{l-1}\frac{T(p_h)}{w(m+h+1)},
       \qquad
            Z_h=\frac{|X^{(h)}(p_0)-m w_m^{(h)}|}{\sqrt m}.
$$
Take $l\le\delta' m$. The ratio $T(p_h)/(m+h+1)$ stays in a fixed positive interval by (417), so $\log$ is Lipschitz there and on the interval enlarged to include $w$. By (442)–(443),
$$
        |\log R|\le C\frac{l^2}m+
                         \frac C{\sqrt m}\sum_{h<l} Z_h .
$$
No independence between the $Z_h$ is required. In fact by (442),
$$
       \mathbb E e^{u Z_h}
          =1+\int_0^\infty u e^{ut}\Pr(Z_h>t)\,dt
          \le1+C' u e^{u^2/(2c)}
          \le\exp(C''(u+u^2)) \qquad (u\ge0).
$$
The identity follows by integrating up to $Z_h$ and then averaging. The first inequality uses $ut-ct^2\le u^2/(2c)-ct^2/2$ and the finite Gaussian integral. By convexity of the exponential applied to the average of $l$ terms, with $u=Cl/\sqrt m$, this gives
$$
            \mathbb E e^{|\log R|}
                       \le\exp(C_2(l/\sqrt m+l^2/m)).
\tag{444}
$$
Thus $|\log\mathbb ER|$ has the same bound $C_2(l/\sqrt m+l^2/m)$, since $\mathbb ER\le\mathbb E e^{|\log R|}$ and $\mathbb ER\,\mathbb E R^{-1}\ge1$ by Cauchy–Schwarz.

Each reachable endpoint determines its whole path by repeated inverse moves. Its forward probability is $1/(a(m)\prod_{h<l}T(p_h))$. Summing after multiplication by $R$ proves
$$
       \Pr\{D_N\ge l\}=\frac{P_m}{P_N}\,w^l\,\mathbb E R .
\tag{445}
$$
By (72), $P_m/P_N=\rho^{-l}\exp(O(1/m))$. Take $\delta$ with $l\le\delta N$ implying $l\le\delta' m$ and $m\ge N/2$. Equations (420), (444) and (445) prove (441).

Under the conditional reverse law each path is equally likely. Its probability divided by its forward probability is exactly $R/\mathbb ER$. For $l=o(\sqrt N)$ we have
$\mathbb E|R-1|\le\mathbb E(e^{|\log R|}-1)=O(l/\sqrt N)$ by (444). Subtracting the mean and dividing by $2\mathbb ER$ proves the claimed total variation estimate. If $m$ is sufficiently large, for every step $T(p_h)\le a(m+h+1)/a(m+h)$ by (440)'s proof. Multiplication therefore bounds the endpoint probability below by $1/a(N)$ on every reachable endpoint. Summing the deficits elsewhere proves the assertion without conditioning.

**PROVED · Controlling all depths.** Take $3/(4\rho)<\gamma<1$. By (417) and (420), $\max_p T(p)\,a(j)/a(j+1)\le\gamma$ at size $j$ for sufficiently large $j$. At the finitely many smaller sizes bound this ratio by a fixed finite multiple of $\gamma$. The number of paths starting from all size $N-l$ permutations is at most $a(N-l)$ times the product of these maxima of $T$, so after division by $a(N)$ we have $\Pr(D_N\ge l)\le C_3\gamma^l$ for every $N,l$. The finitely many smaller sizes appear at most once each in a path. For $l>N$ the claim holds by zero probability.

For $1\le l\le\sqrt N$, (441) bounds the difference from $d^l$ by $C_4 l d^l/\sqrt N$ since the exponent is bounded and $l^2/N\le l/\sqrt N$. Above $\sqrt N$ use $C_3\gamma^l+d^l$. For each fixed integer $j\ge0$ the sum of these absolute differences multiplied by $(l+1)^j$ is $O(N^{-1/2})$. In fact a fixed polynomial times a geometric factor is bounded by a constant times a slower geometric factor, by the ratio of successive terms. The tail of that series past $\sqrt N$ decays faster than $N^{-1/2}$. Subtract consecutive tail probabilities to obtain the same bound for differences of point probabilities. This proves the total variation and moment assertions. The mean of the limiting law is $\sum_{l\ge1}d^l=d/(1-d)$ by summing the tails.

**PROVED · Stress test.** Reducing once conditions the next permutation on having been reached by a legal insertion. Replacing the successive reduction chances by $d$ without controlling this conditioning would give no relative estimate. Bound (443) compares all paths from each fixed start to tests made at that start with the correct shifted labels. The common random start and the exponential bound on the average in (444) account for this dependence.
