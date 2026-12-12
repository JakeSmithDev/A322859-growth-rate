### 41.2. Concentration of sums and the global comparison

**PROVED · A one-dimensional inequality.** Let $E,F\subset[0,1]$ have measures $e,f$ and put
$$
 W(s)=T_Q(\mathbf1_E\mathbf1_F)(s)
     =\int_F\mathbf1_E(Q(t)-s)\,dt .
$$
Write $W_0$ for the corresponding function with $Q(t)=t$ and the two sets centered intervals of the indicated lengths about $1/2$. For any measurable set $J$ of finite measure $l$,
$$
 \int_J W\le\int_{-l/2}^{l/2}W_0
             =\int_0^{\min(e,f)}\min(l,e+f-2z)\,dz.
\tag{377}
$$
In fact $W_0(s)$ is the overlap of centered intervals of lengths $e,f$ displaced by $s$. Its positive superlevel sets at height $0<z<\min(e,f)$ are centered intervals of length $e+f-2z$, proving the equality by integration in height.

First take finite unions of intervals for all three sets and a mesh of $N$ midpoints $x_i,t_j$ on $[0,1]$. The left integral is the limit of the fraction, relative to $N^2$, of pairs with $x_i\in E$, $t_j\in F$ and
$(\lfloor NQ(t_j)\rfloor-i)/N\in J$.
Indeed the step samples of the monotone $Q$ converge at its continuity points, the offsets in the first coordinate tend to zero, and the points with $Q(t)-x$ at an endpoint of $J$ form a null set by integration in $x$. The indicators converge almost everywhere and are bounded by 1. The relevant two integer lists are the selected $-i$ and $\lfloor NQ(t_j)\rfloor$. Both have distinct entries by the gap condition. Sort them in increasing order and use their sums in a grid with side lengths $p,q$. There are $r=Nl+O(1)$ permitted integer sums in $NJ$.

In the sum grid take the first row from left to right and then the last column from the next row to the bottom. Along this chain the sums increase strictly, so at most $\min(r,p+q-1)$ entries qualify. Remove that row and column and repeat. This partitions the grid into chains of lengths $p+q+1-2j$ for $1\le j\le\min(p,q)$. Summing their bounds and dividing by $N^2$ gives, in the limit, the last integral of (377), since $p/N\to e$ and $q/N\to f$. The result extends by approximation in measure. Changing $E$ or $F$ changes the integral by at most the size of the symmetric difference by integration on the board, and for $J$ use $W\le1$. A measurable set of finite measure can be approximated by finite unions of intervals by covering with an interval sequence of total length within $\epsilon$ of its measure and then truncating with tail length below $\epsilon$. The right side is continuous in the three lengths. This proves (377).

**PROVED · From sets to factors.** Let $A^*,B^*$ be the centered decreasing rearrangements of $A,B$ on the unit interval. They are obtained by integrating, over positive heights, the indicators of the centered intervals of the corresponding superlevel lengths. These intervals are nested. For example if $L(u)=|\{A>u\}|$, then $A^*(x)>u$ precisely when $2|x-1/2|<L(v)$ for some $v>u$, up to endpoints. Since $\lim_{v\downarrow u}L(v)=L(u)$ by increasing union, the superlevel lengths agree. Thus the logs have the same integrals by layer integration after adding a constant to make them nonnegative. Use
$$
 c=T_Q(AB),\quad c_0=T_{\rm id}(A^*B^*).
$$
Integrate (377) over the two factor heights. For each $J$ this gives $\int_J c\le\int_{-|J|/2}^{|J|/2}c_0$. The masses coincide. Therefore $\int(c-z)_+\le\int(c_0-z)_+$ at each $z\ge0$, by taking $J=\{c>z\}$ and subtracting $z|J|$. For a common bound $0\le c,c_0\le M$, it follows that
$$
 \int\log(1+c)-\int\log(1+c_0)
       \ge\frac{\int c_0^2-\int c^2}{2(1+M)^2}.
\tag{378}
$$
Indeed $x-\log(1+x)=\int_0^M (x-z)_+/(1+z)^2\,dz$ for $0\le x\le M$ by integrating the second derivative twice. Use the mass equality and the comparison at each $z$, then integrate $\int_0^M(x-z)_+\,dz=x^2/2$.

We need a lower bound on the difference of the two squared norms. In the expansions of $\int c^2,\int c_0^2$ by four factor heights, every corresponding difference $\int W_0 Z_0-\int W Z$ is nonnegative. Here $W,Z$ are two functions as in (377), at possibly different sets and lengths. To see this, apply (377) to $W$ at each superlevel set of $Z$, then integrate in its height. This bounds $\int W Z$ by $\int W_0 Z^*$ where $Z^*$ is the rearrangement about zero. For any centered interval of length $l$, $\int_{-l/2}^{l/2} Z^*$ is the supremum of $\int_J Z$ over sets of length $l$. The upper bound follows from intersecting superlevel sets with $J$, using the smaller length each time. For attainment choose the highest levels first, adding just enough of the level at the cutoff. More precisely take the infimum $z\ge0$ with $|\{Z>z\}|\le l$. For $z>0$ the measures of $\{Z>z\}$ and $\{Z\ge z\}$ bracket $l$ by right and left limits. A measurable part of the level of any required length is obtained by intersecting with a moving half-line, since the resulting length varies continuously. For $z=0$ include the entire positive set and fill with zeros. For $l=0$ the assertion is immediate. This realizes the smaller length at each height except possibly the cutoff itself. Thus the centered interval integral of $Z^*$ is at most that of $Z_0$ by (377). Integrating on the centered superlevel sets of $W_0$ proves the product comparison.

**PROVED · Quantitative gap.** Use the minimizing factors of Section 41.1. If their common lower bound is $m>0$, keep the four heights below $m$ in the product comparison. At these heights all the sets are full, and consequently
$$
 \int c_0^2-\int c^2
 \ge m^4\left\{\int (T_{\rm id}1)^2-\int (T_Q1)^2\right\}
 \ge \tfrac12 m^4 d(Q).
\tag{379}
$$
For the second inequality, the overlap of the two unit score intervals at $t,u$ has length $(1-|Q(t)-Q(u)|)_+$. Thus the difference in braces is
$$
 \iint\min\big(|D(t)-D(u)|,1-|t-u|\big)\,dt\,du
 \ge \iint |D(t)-D(u)|(1-|t-u|)\,dt\,du .
$$
The inequality uses that both arguments lie in $[0,1]$. The last integral equals $\frac12\iint |D(t)-D(u)|$. Indeed split the displacement difference into integrals over heights separating $D(t)$ and $D(u)$. At each height the two portions of $[0,1]$ are adjoining intervals by monotonicity. On their product, if it has positive area, the two mean coordinates differ by $1/2$ and the order is fixed. Finally $\int |D(t)-D(u)|\,dt\ge d(Q)$ for each $u$. This proves (379).

By (376)–(379) the cost at the minimizing factors exceeds the cost at the rearranged factors on the ordinary diagonal by at least a fixed positive multiple of $d(Q)$. The latter cost bounds $V_{1,1}$ from above. For the reverse estimate use ordinary diagonal optimal factors in both objectives, translating the diagonal label variable by the minimizing constant in $d(Q)$. The section difference in $L^1$ is at most $C' d(Q)$. In detail, at $t$ compare translations of the zero extension of the ordinary first factor by a distance $|D(t)-a|$. The interior change in its $L^1$ norm is bounded by the Lipschitz constant times that distance and the two end strips contribute at most twice the sup norm times that distance. Multiply by the bounded column factor and integrate. Since $\log(1+c)$ is 1-Lipschitz on $c\ge0$, we conclude
$$
     c_1 d(Q)\le V(Q)-V_{1,1}\le C_1 d(Q)
      \qquad(0<c_1\le C_1<\infty).
\tag{380}
$$
Equality of rates therefore forces a translate of $Q(t)=t$ almost everywhere. By (261), (375) and subsequence compactness, (380) proves (374) in the regime where $D(S)/k^2$ stays bounded away from zero. Indeed any sequence violating the comparison with constants $c_1/2,2C_1$ there would have a convergent profile subsequence with $d(Q)>0$, contradicting (380).
