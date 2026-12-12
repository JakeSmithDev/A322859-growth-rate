## 41. The smallest summand in the parity split

**PROVED · Extremal principle.** Write $b(k)$ here for the number of permutations of $k$ elements with all ordinary differences $p(i)-i$ distinct. Thus $b(k)=F(\{0,\ldots,k-1\})$. The symbol $b$ in this section is independent of the weights of Section 40. Take a $k$-set with sorted values $j_0<\cdots<j_{k-1}$ in $\{0,\ldots,2k\}$ and put
$$
 D(S)=\min_{a\in\mathbb Z}\sum_{i=0}^{k-1}|j_i-i-a| .
\tag{373}
$$
There are constants $0<c<C<\infty$ such that, for all sufficiently large $k$ and every such set,
$$
 c\,D(S)/k\ \le\ \log\{F(S)/b(k)\}\ \le\ C\,D(S)/k .
\tag{374}
$$
In particular only consecutive values give the minimum. For each fixed positive $D(S)$ the middle expression is $\sigma D(S)/k+o(1/k)$, where $\sigma>0$ is the endpoint slope in (381) below. We will also determine the two least products in the sum for $a(n)$ for all sufficiently large $n$. The proof uses the ordinary diagonal estimates of Section 14, including its rational checks. The proofs of the rate and prefactor for A322859 itself are independent of those checks.

### 41.1. An exact dual for rank profiles

**PROVED.** Use $Q$ as in Section 37.1 and write $D(t)=Q(t)-t$ for the nondecreasing displacement, with values in $[0,1]$ by the gap inequality and the endpoint bounds. Put
$$
 d(Q)=\min_{0\le a\le1}\int_0^1 |D(t)-a|\,dt .
$$
For finite $k$, a median of the ordered integers $j_i-i$ minimizes (373). Indeed the change of the sum from a candidate $a$ to $a+1$ is the number of integers at most $a$ minus the number above $a$. A median minimizes also over the reals by piecewise linearity. Thus along any sequence with $Q_k\to Q$ in $L^1$, including the case of width $2k+1$,
$$
                      D(S)/k^2\longrightarrow d(Q).
\tag{375}
$$
The step function of $(j_i-i)/k$ differs from $Q_k(t)-t$ by at most $1/k$. The minimum of the $L^1$ distance to constants changes by at most the $L^1$ distance of the two functions by the triangle inequality. The extra value $2k$ is allowed in (261). To check this extension, use one more available label and one more auxiliary owner for the upper bound. The one extra cell of label measure $1/k$ can be included in a fixed larger interval, extending vacancies by 1 on unused cells. The compactness argument now has $j_i\le k+1+i$, with unchanged limit. In the lower proof the section comparison and quantile convergence use $j_i/k\in[0,2]$ and the same rank intervals and distinctness assumptions. The discrete interval of labels has size $3k+1$, so the same fixed linear bound on its length and every estimate there still hold.

For positive bounded measurable $A(x),B(t)$ bounded away from zero, define
$$
 \mathcal D_Q(A,B)=-1-\int\log A-\int\log B+
                       \int_{\mathbb R}\log(1+T_Q(AB)).
\tag{376}
$$
The score density vanishes off $[-1,2]$. Then $V(Q)=\min_{A,B}\mathcal D_Q(A,B)$. The minimizing factors with $\int\log A=0$ and their reciprocals are bounded by common constants for all $Q$.

First construct a common amount of slack. As in Section 37.1, the pushforward of uniform $t$ by $Q$ is dominated by Lebesgue measure. Write $\eta$ for that pushforward. If $\sup_s\eta([s,s+1])\le1-\epsilon$, use density 1. Otherwise choose $z$ with at least $1-\epsilon$ mass in $[z,z+1]$. One may take $0\le z\le1$ by sliding the interval back toward $[0,2]$ if necessary. The probability $\eta$ and uniform measure on $[z,z+1]$ have a common part of mass at least $1-\epsilon$, since the restriction of $\eta$ to this interval is dominated by the uniform measure. Thus their distribution functions differ by at most $\epsilon$. By monotonicity this gives $|Q(t)-z-t|\le\epsilon$ for almost every $\epsilon<t<1-\epsilon$. Indeed the two inequalities follow by testing levels arbitrarily close from outside to $z+t\pm\epsilon$ and comparing the lengths of their initial preimage intervals.

In the second case take the polynomial density $g_0$ of Section 13.1 for the ordinary diagonal. Comparing $T_Q g_0$ to the translated ordinary diagonal, the two outer $t$ intervals have total length $2\epsilon$. Away from them a change in board membership can occur only when $z+t-s$ is within $\epsilon$ of an endpoint of $[0,1]$, a set of length at most $4\epsilon$. On the common support the change is at most $\epsilon$ by the bound 1 on the first derivative in the first variable. The sup error is at most $10\epsilon$ since $0\le g_0\le3/2$. Choose $\epsilon=1/240$. The original slack $1/6$ on the ordinary diagonal thus leaves at least $1/8$. In both cases there is a density $g_0$ with uniform marginals such that $1/2\le g_0\le3/2$ and its vacancy is at least $\epsilon$.

Use (19) with $T_Q$ in place of $T$, valid by the pushforward identity of Section 37.1. This proves the upper estimate for $V(Q)$ by (376) upon minimizing the score factor at $H=(1+T_Q(AB))^{-1}$. For attainment repeat the cyclic updates of Section 13.4 with $H(Q(t)-x)$ in the two marginal equations. We record why their bounds hold uniformly, including for discontinuous $Q$. Keep $\int\log A=0$ after each round. The initial objective, the bound from below $\Phi_Q(g_0)$, and the upper bounds on $\int|\log H|$ and $\iint(-\log G)_+$ in that argument have common constants by the preceding ranges for $g_0,1-T_Qg_0$, where $G=ABH(Q(t)-x)$. Indeed the two nonnegative gaps in (19) bound these integrals using $p(-\log q)_+\le d(p,q)+C'$ for $p$ in a compact positive interval as in Section 13.4. All factors are positive, bounded and measurable at each finite step by the integral update formulas. At normalized endpoints $\int\log B\ge-K$ by integrating $\log G$ and using $H\le1$.

Geometric-mean bounds in the two marginal updates use
$$
 \int|\log H(Q(t)-x)|\,dt\le\int|\log H|,\qquad
 \int|\log H(Q(t)-x)|\,dx\le\int|\log H|.
$$
For the first use domination of $\eta$, for the second use translation and reversal. Consequently $B\le e^K$ just after normalization by the last column update and the zero mean of $\log A$. The next unnormalized first update lies between $e^{-K}$ and $e^{2K}$ by these same estimates. The column update then has positive lower and finite upper bounds, the score update has a positive lower bound by $T_Q1\le1$ and the normalizing factor is bounded both ways. This proves the needed uniform ranges.

The square decrease estimate of Section 7.2 shows the changes before normalization tend to zero in $L^1$. The two integral bounds above with $|\Delta H|$ in place of $|\log H|$ give vanishing marginal residuals in essential sup norm. The lower Hessian bound (23) applies along the log segments by section Cauchy–Schwarz, so the normalized pairs are Cauchy in $L^2$ and the factors in $L^1$. For the section estimate use
$$
 \|T_Q(A_1B_1-A_2B_2)\|_\infty
        \le C'(\|A_1-A_2\|_1+\|B_1-B_2\|_1)
$$
by splitting the product and using domination of $\eta$. Hence $H$ is uniformly Cauchy. The marginal denominators are uniformly Cauchy and bounded below, so the vanishing residuals give convergence of $A,B$ in essential sup norm. Their limits solve the equations and (19) has zero gap there. This proves the claimed duality and the uniform bounds.
