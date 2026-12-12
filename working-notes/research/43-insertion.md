## 43. Growing a valid permutation by one

### 43.1. A finite bound and an exact identity

**PROVED · The moves.** Start with a valid permutation $p$ on $0,\ldots,n-1$. Append $n$ in row $n$, then either leave it there or exchange it with the value in one existing row. Write $V_s$ for the indicator that score $s$ is vacant in $p$, including $V_s=1$ outside the board's score range. Define
$$
 \begin{gathered}
     \alpha_i=2n-i,\qquad \beta_j=2j-n,\\
     X(p)=\sum_{i=0}^{n-1} V_{\alpha_i}V_{\beta_{p(i)}},
          \qquad T(p)=X(p)+V_n .
 \end{gathered}
\tag{416}
$$
For an exchange with row $i$ and value $j=p(i)$ the two replacement scores are $\alpha_i>n$ and $\beta_j<n$. Neither equals the old score $2j-i$ since $j<n$ and $i<n$. Thus the exchange is valid precisely when both vacancies hold. Direct appending requires exactly $V_n=1$. It follows that $T$ counts the legal moves, all with distinct results.

**PROVED · A guarantee for every valid start.** For $n\ge1$ put $m=\lfloor n/2\rfloor$ and let $\epsilon$ be 0 for odd $n$, 1 for even $n$. Then
$$
       n+1-m-\left\lfloor\frac{n-\epsilon}3\right\rfloor
              \ \le\ T(p)\ \le\ n+1-\lceil m/2\rceil .
\tag{417}
$$
In particular there is always a move and even the lower bound grows linearly.

Each occupied score has the parity of its row. There are $m$ rows with the parity of $n$. Each such score rules out exactly one move. Above $n$ it equals one $\alpha_i$, below $n$ it equals one $\beta_j$, and at $n$ it rules out direct appending. In the second case the move is determined by the unique row having that value $j$. This classification exhausts the possibilities since the actual scores lie between $1-n$ and $2n-2$. A move uses at most two tested labels, so at least $\lceil m/2\rceil$ moves are ruled out.

Among scores of the other parity only scores greater than $n$ can forbid a move. Say there are $h$ of them. In increasing order their sum is at least $\sum_{l=1}^h(n+2l-1)=nh+h^2$. Their values come from $h$ distinct columns with sum at most $hn-h(h+1)/2$, and their row sum is at least $h\epsilon+h(h-1)$. The sum of their scores is therefore at most $2nh-2h^2-h\epsilon$. Comparing the two bounds gives $3h\le n-\epsilon$ for $h>0$ and the same inequality holds at zero. At most $m+h$ moves are ruled out. This proves (417).

**PROVED · Inverse move.** To reduce a permutation of size $n+1$, if row $n$ has value $n$, delete it. Otherwise let $i$ be the row with value $n$ and let $j$ be the value in row $n$. Remove the last row and replace the value in row $i$ by $j$. Call a valid permutation *reducible* if this gives a valid permutation. The only possible parent is the one just constructed. It recovers the child by precisely the chosen move, which is either appending or exchanging with row $i$. Writing $\mathbb E_n$ for expectation under the uniform law on valid permutations of size $n$, and $d_n$ for the reducible fraction under that law, we have
$$
     a(n)\mathbb E_n T=a(n+1)d_{n+1},\qquad
          \frac{P_{n+1}}{P_n}=\frac{\mathbb E_n T}{(n+1)d_{n+1}} .
\tag{418}
$$
For $n=0$ use $T=1$ and $d_1=1$. In particular (417) divided by $n+1$ gives a lower bound on the probability ratio by its left side since $d_{n+1}\le1$.

**PROVED · Stress test.** A permutation reached by a move has a unique parent, but a valid permutation need not have one. For example on $0,1,2,3$ take $(1,0,3,2)$, with distinct scores $2,-1,4,1$. Reduction gives $(1,0,2)$, with scores $2,-1,2$. Thus replacing $d_{n+1}$ by 1 in (418) would lose some children.

### 43.2. The fraction that can be reduced

**PROVED · Limits.** Use the stationary solution of Section 7, writing $g=g_*$ and $H=1-Tg$ with $T$ in this expression the score transform in (1). Define
$$
 \begin{aligned}
     w&=\int_0^1\int_0^1 g(x,y)H(2-x)H(2y-1)\,dy\,dx,\\
     d&=\int_0^1\int_0^1 g(x,1)g(1,y)H(2y-x)\,dy\,dx .
 \end{aligned}
\tag{419}
$$
Then
$$
          \mathbb E_n T/(n+1)\to w,\qquad
          d_{n+1}\to d,\qquad w/d=\rho .
\tag{420}
$$
Here $0<w<d<1$. The first limit is the success probability of a uniformly chosen move on a uniform valid parent. The second concerns deletion from a uniform valid child, a different sampling rule.

For the first limit take the matrix $p_{ij}$ and vacancies $h_s$ in (26), using $h_{2n}=1$. To avoid confusion we use $p_{ij}$ for the fitted weights and $p(i)$ for permutation values. Put
$$
       a_{ij}=p_{ij}h_{\alpha_i}h_{\beta_j},\qquad
                   w_n=n^{-1}\sum_{ij}a_{ij}.
\tag{421}
$$
By (B.1), the probability of the cell $ij$ together with its two required vacancies is $(1+o(1))a_{ij}$ uniformly. The impossible label $2n$ needs no test, and the other labels are distinct from each other and from the score of the tested cell. By (26) and the sup error of the fitted log factors, $w_n=w+O(1/n)$. Indeed $(\alpha_i+1/2)/n$ differs from $2-x_i$ by $1/n$ and $(\beta_j+1/2)/n$ from $2y_j-1$ by $1/(2n)$. At $\alpha_0=2n$ use the endpoint $H(2)=1$. The integrand is Lipschitz, so bounding its oscillation on each mesh square proves this error. Summation and the at most one additional direct move prove the first limit.

For the second limit use the board of size $n+1$. The cell $(n,n)$ has probability $O(1/n)$ by (B.1). Otherwise specify its last-column cell $(i,n)$ and last-row cell $(n,j)$, $0\le i,j<n$. Reduction works exactly if $2j-i$ is vacant, since this label differs from both removed scores. By (B.1) the joint probability, uniformly in $i,j$, equals
$$
 \frac{g(i/n,1)g(1,j/n)H((2j-i)/n)+o(1)}{(n+1)^2}.
$$
The shift from the actual midpoints to the indicated arguments costs $O(1/n)$ in the numerator by the bounds of Section 7. Summation gives $d$. Both integrals are positive. Dropping $H$ from the integral for $d$ gives 1 by the two unit marginals and continuity at the endpoints. The drop strictly increases the integral because $H(s)<1$ throughout the interior of the score interval.

Pointwise, $g(x,1)g(1,y)H(2y-x)$ equals $A(1)B(1)$ times the integrand of $w$. Thus $w/d=1/(A(1)B(1))$. To identify this ratio also by counting, substitute the first two limits into (418). The log ratios tend to $\log(w/d)$, so their averages have this limit by bounding a fixed initial sum divided by $n$ and then the errors on the tail. These averages are $(\log P_n)/n$. Thus (1) gives $w/d=\rho$, consistent with the corner formula and the endpoint reflections. Since $\rho<1$, this also gives $w<d$.

**PROVED · The distribution of the number of moves.** Sections 43.3–5 prove
$$
 \frac{T-nw}{\sqrt n}\Longrightarrow N(0,\sigma^2),
    \qquad
 \frac{\operatorname{Var}_n(T)}{n}\longrightarrow\sigma^2>0 ,
\tag{422}
$$
with convergence of moments of the centered variables of every fixed positive integer order. For $\sqrt n/b_n\to0$, $b_n/n\to0$ and $b_n>0$, both signs satisfy
$$
 \lim_{n\to\infty}\frac n{b_n^2}
       \log\Pr_n\{\pm(T-nw)\ge t b_n\}
            =-\frac{t^2}{2\sigma^2}\qquad(t>0).
\tag{423}
$$
There are also constants $C_0,c_0>0$ such that
$$
          \Pr_n\{|T-nw|\ge x\}\le C_0e^{-c_0 x^2/n}
                        \qquad(x\ge0,\ n\ge1).
\tag{424}
$$
All of these use the law of the original valid permutation. In particular, we will not sample the score indicators independently.
