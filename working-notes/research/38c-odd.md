### 38.8. Unequal block sizes

**PROVED · Theorem.** Let $n=2k-1$, $E=\{0,2,\ldots,2k-2\}$ and $O=\{1,3,\ldots,2k-3\}$. Among the sets $S$ of $k$ values, the sole maximizer for all sufficiently large $k$ is $E$. For some $c>0$ and all sufficiently large $k$,
$$
        S\ne E \ \Longrightarrow\
          F(S)F(S^c)\le a(k)a(k-1)e^{-c/k}.
\tag{300}
$$
Here and through Section 38.11 take complements among $0,\ldots,2k-2$. This proof uses one more rational inequality. The extra difficulty comes from sets near $O$ even though $|O|=k-1$.

First, put $T=S^c\cup\{2k-1\}$. If along a sequence
$F(S)F(S^c)/(a(k)a(k-1))$ is bounded below by a positive constant, so is $\mathbb V(S)/\mathbb U(S)$ by (49). Thus (271) bounds $W$ and (264) gives $D\to0$. The deletion identity after (272) then gives
$$
 \frac{F(S)F(S^c)}{a(k)a(k-1)}
 =\frac{F(S)F(T)}{a(k)^2}\ \frac{L(S^c)}{L(T)}\ \frac{P_k}{P_{k-1}}
 = (1+o(1))\frac{F(S)F(T)}{a(k)^2}
$$
since the last two factors tend to $1/\rho$ and $\rho$. Therefore the limsup of the left ratio is at most 1 by (275). Equality in the limit requires (276), so it suffices, as in Section 38.3, to consider the following two cases along sequences, passing to subsequences to fix the case. We exclude $S=E$.

* In case I let $d_j={\bf1}_{j\in S}-{\bf1}_{j\in E}$. Compare $S$ and $S^c-1$ with even grids of sizes $k$ and $k-1$.
* In case II let $d_j={\bf1}_{j\in S}-{\bf1}_{j\in O}$. Compare $S-1$ and $S^c$ with those same two grids.

In each case $m=\sum|d_j|$ is positive and $o(k)$, and we put $\eta=m/k$. The conclusion needed is a log loss at least $c'\eta$ for fixed $c'>0$. Write $l=k$ for the plus board and $l=k-1$ for the minus board. On either board the old selected values are $0,2,\ldots,2l-2$. Use $\mathbf e_j$ for the unit vector at the integer $j$. The exact changes in the indicators are
$$
 \begin{array}{c|cc}
 & e^+ & e^-\\ \hline
 \mathrm{I} &\sum d_j\mathbf e_j&-\sum d_j\mathbf e_{j-1}\\
 \mathrm{II}&\sum d_j\mathbf e_{j-1}-\mathbf e_{2k-2}
       &-\sum d_j\mathbf e_j+\mathbf e_{2k-2}.
 \end{array}
\tag{301}
$$
The sums use $0\le j\le2k-2$. In case II the sum of the $d_j$ is one, so both changes still have sum zero. The last plus and minus terms in (301) use the same integer but lie on different boards.

**PROVED · Endpoint convention.** On each size $l$ allow values $-1\le j\le2l$ and labels $-l\le s\le2l$. Use the baseline (285) at size $l$, now with $h^0_{2l}=1$. Keep (286) with $y'_j=(j+1)/(2l)$ and $s'_r=(r+1/2)/l$, clipping arguments in the approximation to $l p^0$. In the approximation to $\log B^0$ extend $b$ by its tangent at 1. To verify this at $j=2l$, extend $H$ by 1 on the right. The vacancy approximation in the proof of (286) then applies to the additional label with zero first correction. In the leading integral $C(y)=\int_0^1 A(x)H(2y-x)\,dx$, differentiation gives $C'(y)=2\int_0^1 A(x)H'(2y-x)\,dx$, using bounded difference quotients and the finitely many exceptional points. This derivative is Lipschitz near 1. Away from crossings of the finitely many knots use the piecewise Lipschitz bounds for $H'$, and on the crossing intervals of total length $O(|y-y'|)$ use its boundedness. Thus $-\log C(y)$ and the stated tangent differ by $O(l^{-2})$ at $1+1/(2l)$. The midpoint estimates and the alternating sums in the proof of (286) still apply with this constant continuation, giving the assertion. All clipped arguments in $l p^0$ change the approximation by only $O(1/l)$.

**PROVED · Comparison of the counting factors.** Denote by $\Delta$ the sum on the two new boards minus the sum on the two old ones. We first show
$$
     \Delta\log C_{D'}\le -c_1\eta+o(\eta),\qquad
     \Delta\log L(D')=\Delta\mathcal J_{\min}
                          +\Delta\log C_{D'}+o(1/k)
\tag{302}
$$
for a fixed $c_1>0$, with $D'$ the selected set on the board in question.

For (299) apply Section 38.7 separately at each size $l$. The old and new boards have the same $3l+1$ labels. Appending a zero incidence column to the old board leaves the determinant, dual, permanent and insertions involving actual cells unchanged. The Fourier argument works modulo $3l+1$ since all possible row indices, and separately all possible column indices, are distinct modulo that number. The norm of the full circulant uses the Fourier maximum on that many labels, and the bound on its rank-one Fourier coefficients uses the same orthogonality on the two lists. Changing the number of labels from $3l$ to $3l+1$ preserves the $O(l)$ size bound and the fixed gaps. The estimates in (292) and (295) hold on the extended universe since there are at most $m+1$ changes and (286) still holds. All common-index and rank comparisons in Section 38.7 use these estimates, $O(l)$ labels and the same translation of actual columns and scores. Thus (299) applies with $\gamma/l$ on both the old and the new board of that size. This proves the second assertion of (302).

Here are details of the cancellation replacing (293). Use common indices for the first $k-1$ rows, first $k-1$ even columns and the common score integers. Pad the shorter lists by zeros, with the identity on missing coordinates for matrices that include the identity. The changes of $T^\pm,\lambda^\pm$ in Section 38.5 still satisfy (294). In fact pair the signed terms in (301) of opposite sign, including the last pair in case II. Their locations differ by at most one. By (286) the unscaled baseline entries on common rows of such a pair differ by $O(k^{-2})$. With the score held fixed the row indices differ by at most one and the same estimate holds on the overlap. In either comparison $O(1)$ endpoints cost $O(1/k)$ each. The resulting average norm is $O(k^{-3/2})$ per pair. There are at most $m+1$ pairs.

The two baseline $p$ matrices, and also the two baseline $R$ matrices of (268), differ in Frobenius norm by $O(k^{-1/2})$. For $p$ the common entries have difference $O(k^{-2})$ and the extra strip has $O(k)$ entries of size $O(k^{-1})$. In the row incidence block of $R$, membership of $i+s$ differs on just one extra even column besides the extra rows or scores. In the column incidence block the row test $0\le j-s<l$ changes on at most one score per common column. This gives the same two counts. It follows from (268) and the bounded norms that the padded matrices $M+zz^\top$ differ in operator norm by $O(k^{-1/2})$. Here $z$ is the normalized gauge vector of the corresponding size, and the padded vectors differ in Euclidean norm by $O(k^{-1/2})$. In the equations after (295), adding $zz^\top$ has no effect by the choice of gauge. The right sides, added on the common space, have average norm $o(\eta)$ by (294), the matrix comparison and $\|\lambda^\pm\|_{\rm av}=O(\eta)$. Replacing one left matrix by the other costs $O(\eta/\sqrt k)$ in average norm since $\|w^\pm\|_\infty=O(\eta)$. Their inverses are uniformly bounded as in (268). Thus the padded sum of the log increments has average norm $o(\eta)$. Substitution in (295) gives
$$
 \frac1{k^2}\sum_{i,j\ {\rm common}}
 \left| k(p^+_{ij}-p^{0,+}_{ij})+
               (k-1)(p^-_{ij}-p^{0,-}_{ij})\right|=o(\eta)
\tag{303}
$$
on common rows and common old columns. Indeed the two scaled baseline entries differ by $O(1/k)$, and for the score term one uses the just-proved norm comparisons for $R$ and $w$, with multiplicity at most $k$ for each score in this average.

Apply (297) on each board. The uniform tail bound and the $O(\eta^2)$ bound for two changes in Section 38.6 still apply with $l=k,k-1$ and $m+1\le2m$. In the terms with one changed entry, the $O(1)$ strips of extra vertex indices, or changed boundary tests, occupy an $O(1/k)$ fraction of the assignments, by fixing all other indices. Every factor is bounded on the scaled grids and one is $O(\eta)$. The different normalizations and the other common scaled factors differ by $O(1/k)$. Hence (303) gives $o(\eta)$ for the sum of the two contributions as in the proof using (293). For a single changed selector in a non-pure cycle, (298) is valid on both grids. The added endpoint also has automatic score range when the marked row-score index is eliminated. The arguments of $A_*$ for the paired terms in (301) differ by $O(1/k)$, and the prefactors $1/l$ differ by $O(k^{-2})$. So the total change from these terms is $o(\eta)$.

For a pure cycle all odd insertions again give zero. An even argument fixed at a marked edge gives (298) restricted to **even** $j$, with a Lipschitz coefficient for that cycle and edge. To check the parity count, removing the marked edge leaves a path. All of its vertices must have the same parity, which forces the missing parity relation when $j$ is even. After the score elimination $s=j-i$ there are exactly two compatible residue assignments among the $2^{2r-1}$ possibilities. The moving-boundary proof of (298) uses real independence of any two selector forms, which is unchanged. This includes the endpoint $j=2l$ even though it was not previously selected. Consequently the two extra even terms in case II of (301) cancel to $o(1/k)$ in any fixed pure cycle. The remaining signed terms have exactly one even deletion and one odd insertion per $d_j\ne0$, except that a formal even deletion in the minus board at $j=2k-2$ in case II can be outside the old grid. At this endpoint the same lower bound $c_2/k$ of Section 38.6 for the term of order two applies. The marked value is fixed without testing old membership there, $h$ is negative and even, and all three other values are old even columns. This justifies counting the formal terms before cancellation even when the actual change at one position is zero. All $m$ even terms therefore give a loss, and all higher fixed pure terms have the favorable sign after the extra pair cancels. Taking the uniform tail small proves the first assertion of (302).

### 38.9. The two dual comparisons

**PROVED · Putting both cases on the same interval.** In cases I and II respectively define
$$
 \begin{array}{c|ccc}
      &t_j & \mu & z(t)\\ \hline
 {\rm I} & (j+1)/(2k)&\sum d_j\delta_{t_j}&0\\
 {\rm II}& j/(2k)&\sum d_j\delta_{t_j}-\delta_1&b'(t)/2 .
 \end{array}
\tag{304}
$$
In both cases $\mu$ has mass zero. Put $N(t)=\mu([0,t])$ and write $f_N(s)=\int G_t(s)\,d\mu(t)$ where
$$
          G_t(s)=g_*(2t-s,t)\,{\bf1}_{0\le 2t-s\le1}.
$$
For any piecewise constant $W$ with finitely many jumps, use the same notation $f_W$ with the measure whose cumulative function agrees almost everywhere with $W$ on $[0,1]$. Explicitly extend $W$ by zero outside, place each signed jump at its location, including 0 and 1, and sum. Set
$$
 Q_0(W)=\int_{-1}^2 f_W^2,\qquad
 q(t)=b'(t)-(1/2-t)b''(t),\qquad h(t)=-b''(t).
$$
By reflection $b$ is symmetric around $1/2$, so $q$ is antisymmetric and $h$ is symmetric. For piecewise smooth continuous $\psi$ with bounded derivative the summation identity
$\int\psi\,d\mu=-\int_0^1\psi' N$ follows by subtracting $\psi(1)$ from every term.

For each board evaluate its new dual at the old row factors and old extended column factors, multiplying the latter by
$\exp(\sigma z(y'_j)/l)$ where $\sigma=1$ for the plus board and $-1$ for the minus board. Clip the argument of $z$ to $[0,1]$. Denote the difference from the sum of old minima by $\Delta\mathcal J_{\rm trial}$. Write
$$
      Z(s)=T(g_* z)(s)=\int_0^1 G_t(s) z(t)\,dt,\qquad
      B_{\rm lin}=-\sum e^+_j\log B^{0,+}_j-\sum e^-_j\log B^{0,-}_j .
$$
Then
$$
 \Delta\mathcal J_{\rm trial}
 = B_{\rm lin}+\frac1k\left\{\int_0^1 z^2-
     (1+O(\eta))\int_{-1}^2(f_N+Z)^2\right\}+o(\eta).
\tag{305}
$$

To prove this, on each board use $\lambda_s$ of (287) and put $z_j=z(y'_j)$. The new section factor $1+c_s$ divided by the old is $1+\Lambda_s$ where
$$
  \Lambda_s=\lambda_s+
       \sum_{j-i=s,\,j\ {\rm new}}p^0_{ij}
                      \left(e^{\sigma z_j/l}-1\right).
$$
Here “new” refers to the full newly selected set. We have $\Lambda_s=O(\eta)$ and $\sum_s\lambda_s=0$. Thus $\sum_s\Lambda_s$ minus the log increments $\sum_{j\ {\rm new}}\sigma z_j/l$ is
$$
      \frac1{2l^2}\sum_{j\ {\rm new}}z_j^2+O(k^{-2})
          =\frac1{2l}\int_0^1 z^2+O((m+1)/k^2).
$$
This uses the exact extended column sums, bounded $z$, at most $m+1$ membership changes and the Lipschitz midpoint estimate for the old even grid. In particular there is no extra linear term involving the changed columns and $z$.

Compare $l\Lambda_s$ with $\sigma(f_N(s'_s)+Z(s'_s))$. For $l\lambda_s$ the signed atoms in (301) have coordinates within $O(1/k)$ of the corresponding atoms of $\sigma\mu$ by (304), including the last pair in case II. Each term agrees up to $O(1/k)$ by (286) except at $O(1)$ labels where the row range can change. Indeed the endpoints of the allowed score interval move by $O(1/k)$ and the label mesh is $1/l$. Exceptional terms are bounded. For the exponential part replace the exponentials by their linear terms after subtracting one, and use the old selection. The total error after scaling by $l$ is $O((m+1)/k)$ per score, by bounded $z$ and $l p^0$. The remaining sum is the midpoint rule for $\sigma Z$ in the second coordinate, with at most two clipped intervals and Lipschitz integrand on the included range, hence error $O(1/k)$. Use zero off the score interval for $f_N,Z$. The extra score sample above 2 costs at most $O(m+1)$ in this comparison at one label.

Consequently the summed absolute error in the scaled quantities is $O(m+1)$ over all labels, and their supremum is $O(m+1)$. Their squared sums differ by $O((m+1)^2)$. The function $(f_N+Z)^2$ has variation $O((m+1)^2)$ by the uniform variation bound on $G_t$ and the integral for $Z$. As in (288) we obtain
$$
        \sum_s\Lambda_s^2=l^{-1}\int(f_N+Z)^2+O((m+1)^2/k^2).
$$
The cubic remainder in the log expansion is $O(\eta)\sum_s\Lambda_s^2$. Replacing $1/l$ by $1/k$ in these formulas costs $O((m+1)^2/k^2)=o(\eta)$. This proves (305).

**PROVED · Evaluation of the linear term.** By (286) with the specified extension, in case I the two arguments of $b$ for $d_j$ are $t_j$ and $j/(2(k-1))=t_j-(1/2-t_j)/(k-1)$. Hence
$$
     k B_{\rm lin}=-\int (1/2-t)b'(t)\,d\mu(t)+O(m/k)
                    =-\int_0^1 qN+O(m/k).
\tag{306}
$$
In case II they are $t_j$ and $(j+1)/(2(k-1))=t_j+(1/2+t_j)/(k-1)$. The extra terms in (301) give
$b(1-1/(2k))-b(1+1/(2(k-1)))=-b'(1)/k+O(k^{-2})$ in $B_{\rm lin}$. Thus
$$
 \begin{aligned}
      k B_{\rm lin}
       &=\int (1/2+t)b'(t)\,d(\mu+\delta_1)(t)-b'(1)+O(m/k)\\
       &= b'(1)/2-\int_0^1 qN+\int_0^1 hN+O(m/k).
 \end{aligned}
\tag{307}
$$
The errors follow from Lipschitz continuity of $b'$ and $m\ge1$.

**PROVED · Centering the second case.** Let $c=\log H$ in this calculation, with derivatives taken off the knots. For the constant function $1$ on $[0,1]$, $f_1=G_0-G_1$. We have
$$
       f_1+T(g_* b')=-2c',\qquad
       \int_{-1}^2 c'f_N=-\tfrac12\int_0^1 hN .
\tag{308}
$$
Indeed write $f_*(s)=1-H(s)$ using the integral in $x$ from $\max(0,-s)$ to $\min(1,2-s)$ with factor $1/2$. In $2f_*'(s)$ the moving endpoints give $G_0-G_1$, and the integrand gives $T(g_* b')+2c'f_*$. Since $2f_*'=-2c'H$, this is the first identity. The second follows by differentiating $\int_0^1 g_*(x,t)\,dx=1$. Its derivative gives $\int c'G_t=-b'(t)/2$, also at the two endpoints by taking one-sided derivatives. The difference quotients are uniformly bounded and the exceptional $x$ at each fixed $t$ form a finite set, so the differentiation is valid. Sum over the atoms and use $\int b'\,d\mu=\int hN$.

Integrate the first of (308) against $c'$, applying $\int c'G_t=-b'(t)/2$ to both terms. Since $b'(1)=-b'(0)$,
$$
       \int_{-1}^2 (c')^2=\frac{b'(0)}2+\frac14\int_0^1 (b')^2.
\tag{309}
$$
In case II put $W=N-1/2$, so by (308) $f_N+Z=f_W-c'$. Then
$$
      \int z^2-\int(f_N+Z)^2
               =-Q_0(W)-\int hW-b'(0)/2 .
$$
Add (307). The constants cancel since $\int h=2b'(0)$ and $\int q=0$. In case I simply put $W=N$ and use (306). In both cases (305) becomes
$$
 \Delta\mathcal J_{\min}\le \Delta\mathcal J_{\rm trial}
 =\frac1k\left\{-Q_0(W)-\int qW
                  +O(\eta)\big(1+Q_0(W)\big)\right\}+o(\eta).
\tag{310}
$$
We used $\int(f_W-c')^2\le2 Q_0(W)+2\int(c')^2$. Here $W$ is an integer or a half-integer function, separate from the scalar statistic of Section 37.

### 38.10. A quadratic inequality for both cases

**PROVED · Statement and use.** Both inequalities below hold for piecewise constant real $W$ with finitely many jumps.
$$
 \begin{aligned}
     Q_0(W)&\ge\int_0^1 (|q|+1/20)W^2 ,\\
     Q_0(W)&\ge(1+1/20)\int_0^1 W^2 +\left(\int_0^1 qW\right)^2 .
 \end{aligned}
\tag{311}
$$
In case I, $|W|\le W^2$ pointwise. In case II, $\int W^2\ge1/4$, so $\int W^2+(\int qW)^2\ge|\int qW|$ by the nonnegativity of $(|\int qW|-1/2)^2$. In both cases (311) gives
$$
           Q_0(W)+\int q W\ge \tfrac1{20}\int W^2 .
$$
Moreover $Q_0(W)\le K\int W^2$ by the bounded multipliers and kernel below. This absorbs the relative error in (310) for large $k$. The remaining $O(\eta/k)$ and $o(\eta)$ errors give $\Delta\mathcal J_{\min}\le o(\eta)$. Hence (302) proves (300) as soon as we establish (311).

**PROVED · Reduction to an integral of two-by-two matrices.** Write
$$
 g_0(t)=g_*(0,t),\quad g_1(t)=g_*(1,t),\qquad
 K(s,t)=H(s)\{2 A'(2t-s)B(t)+A(2t-s)B'(t)\}
$$
with $K$ zero unless $0\le t\le1$ and $0\le2t-s\le1$. Use zero extension of $g_iW$ off $[0,1]$. For almost every $s$,
$$
 \begin{aligned}
   f_W(s)&=(D W)(s)-\int_0^1 K(s,t)W(t)\,dt,\\
   (D W)(s)&=(g_1W)((s+1)/2)-(g_0W)(s/2).
 \end{aligned}
\tag{312}
$$
This is obtained by integrating the derivative in $t$ of $A(2t-s)B(t)H(s)$ on each constant piece of $W$ in $[s/2,(s+1)/2]$. Interior jumps give the atoms of $W$, and at the moving endpoints the two displayed boundary terms remain. This also proves the asserted upper bound on $Q_0$ by $(a-b)^2\le2(a^2+b^2)$ and Cauchy–Schwarz on the integral.

Keep $\|D W\|_2^2$ and the cross term in the square of (312), dropping the nonnegative square of the integral. Write $\omega(t)=(W(t),W(t+1/2))^\top$ on $J=[0,1/2]$. Then
$$
  \|D W\|_2^2=\int_J \omega(t)^\top D_0(t)\omega(t)\,dt,\qquad
  D_0(t)=2\begin{pmatrix}
          d(t)&-p(t)\\-p(t)&d(t+1/2)
         \end{pmatrix},
$$
where $d(t)=g_0(t)^2+g_1(t)^2$, $p(t)=g_0(t)g_1(t+1/2)$. This follows by substituting $s=2t$ and $s=2t-1$, with the overlapping terms on $0\le s\le1$. The cross term has symmetric kernel on $[0,1]^2$ given for $t<y<t+1/2$ by
$$
            R(t,y)=2g_0(t)K(2t,y)-2g_1(y)K(2y-1,t)
\tag{313}
$$
and zero for $y>t+1/2$ or $t>y+1/2$. Indeed the two substitutions give, on $t<y<t+1/2$, contributions $4g_0(t)K(2t,y)$ and $-4g_1(y)K(2y-1,t)$ before sharing between the two orders. Values on boundary lines are immaterial. Denote the two-by-two matrix with entries $R(t+a/2,y+b/2)$ by $\mathcal R(t,y)$, $a,b\in\{0,1\}$, $t,y\in J$. Put $Q(t)=(q(t),q(t+1/2))^\top$. For the first and second inequalities in (311), respectively, take
$$
 \begin{array}{c|cc}
   &P(t)&U(t,y)\\ \hline
   1&D_0(t)-\operatorname{diag}(|Q(t)|)-I/20&\mathcal R(t,y)\\
   2&D_0(t)-(1+1/20)I&\mathcal R(t,y)-Q(t)Q(y)^\top .
 \end{array}
$$
We need only the following finite bounds for each choice:
$$
 \begin{gathered}
 P(t)\ \text{positive definite throughout the two panels},\\
 \int_{J^2}\operatorname{tr}\left(P(t)^{-1}U(t,y)
                 P(y)^{-1}U(t,y)^\top\right)\,dt\,dy <1 .
 \end{gathered}
\tag{314}
$$
In fact subtracting the claimed right side of (311) from the retained terms gives $\int\omega^\top P\omega+\iint\omega(t)^\top U(t,y)\omega(y)$. Put $\psi(t)=P(t)^{1/2}\omega(t)$, using the positive square root by orthogonal diagonalization. In the double integral, the transformed kernel is $P(t)^{-1/2} U(t,y) P(y)^{-1/2}$. The integral of the sum of its squared entries is exactly the trace integral in (314) by cyclic permutation. The corresponding integral for $\psi(t)\psi(y)^\top$ is $(\int\|\psi\|^2)^2$. Thus Cauchy–Schwarz gives the desired nonnegativity.

**NUMERICAL · Rational check.** The following are the upward rounded bounds on the two trace integrals from `code/odd_check.py` in `data/odd-check.txt`. The positive diagonal and determinant tests pass at every listed resolution. At the last one the determinants are bounded below by $5.5084959$ and $6.5403990$, respectively.

| Subintervals per half | First bound | Second bound |
|--:|--:|--:|
| 32 | 1.531306495 | 1.736009721 |
| 64 | 0.984783976 | 1.212312336 |
| 128 | 0.782295875 | 0.995609471 |
| 256 | 0.693872696 | 0.896829593 |

**PROVED · Details for reproducing (314).** Take $p=256$ intervals per half and scale all rational endpoints to multiples of $10^{-12}$, rounding down for lower endpoints and up for upper endpoints throughout. Use the Bernstein bounds and transfer errors after (291) for $A,A',\beta,\beta',L,M$, also using the endpoint bounds for $A(0),A(1)$. Use both signs of the error $10^{-8}$ in (291). On box $i$ for $t$, $2t\in[i/p,(i+1)/p]$. Compute
$$
  b'=2\beta'/\beta,\quad q=b'-(1/2-t)b'',\quad
  g_0=A(0)\beta M,\quad g_1=A(1)\beta L
$$
with the panel functions at $2t$. Use $B'(t)/2=\beta'(2t)$. At $t+1/2$ use the reflected box $p-1-i$, changing the signs of $B',q$ and exchanging $g_0,g_1$ and their corresponding $H$ factors by reflection. This gives both entries of $Q$, the factors in (313) and $P$. With $P=\left(\begin{smallmatrix}a&-b\\-b&d\end{smallmatrix}\right)$ check positive lower endpoints of $a,d,ad-b^2$ and use $\left(\begin{smallmatrix}d&b\\b&a\end{smallmatrix}\right)/(ad-b^2)$ for the inverse.

For $t<y$ in $J$ take boxes $i\le j$ and $r=j-i$. The four entries of $\mathcal R$ in row order are $R(t,y),0,R(y,t+1/2),R(t+1/2,y+1/2)$. In (313), the two arguments of $A,A'$ are $x=2(y-t)$ and $1-x$ for the first entry, and the same for the last. For the lower left entry they are reversed. Here $x$ lies in the union of unit-panel boxes $\max(0,r-1),r$. Use the reflected boxes for $1-x$. Thus, for instance, the first term of (313) is evaluated as
$$
       4g_0(t)H(2t)\big\{A'(x)B(y)+A(x)B'(y)/2\big\}.
$$
Use the corresponding second term with $g_1(y),H(2y-1),1-x,t$. Subtract the outer product when required. Bound the trace by ordinary interval matrix products, using four endpoint products for each multiplication and monotone reciprocal endpoints for a positive denominator. Sum the upper endpoints with weights $2/(2p)^2$ off the diagonal and $1/(2p)^2$ on it, since interchanging $t,y$ transposes $U$ and leaves the trace unchanged. These weights also account for the two triangles in a diagonal box. The last row of the table therefore proves (314) and completes the proof of (300).

**PROVED · Stress test.** In case II one cannot simply exchange the two sets and apply the even-size comparison. There is a net extra atom in the difference from the odd set. The trial perturbation (304) and the two identities (308)–(309) are what center the cumulative function at $1/2$. A missing boundary atom in (308) would leave an error of order $1/k$ in (310), precisely the size of the desired strict loss when $m$ is bounded. A separate risk is the use of (311) for discontinuous $W$. Formula (312) includes both moving boundary terms, so even jumps of the extended function at 0 or 1 are counted.

### 38.11. Exact comparisons for small sizes

**NUMERICAL.** Direct enumeration of the two factors in `code/extreme_check.py` gives the following examples in zero-based coordinates. See `data/extreme-check.txt` for all maximizing masks through 10.

| $n$ | $S$ | $F(S)$ | $F(S^c)$ | Product | Alternating product |
|--:|:--|--:|--:|--:|--:|
| 6 | $\{0,3,4\}$ | 4 | 4 | 16 | 16 |
| 7 | $\{0,2,3,5\}$ | 12 | 5 | 60 | 56 |
| 7 | $\{1,2,4,5\}$ | 10 | 6 | 60 | 56 |
| 10 | $\{0,3,4,7,8\}$ | 52 | 52 | 2704 | 2704 |

The search using `code/extrema.c` and `code/extrema.py` gives the top two distinct products and the minimum, with multiplicities and witnesses, for every $8\le n\le36$. See `data/extrema.txt`. The alternating product attains the maximum in this range. Modulo exchanging the factors at even sizes, the only tie for first place in this range is at 10. The two consecutive end blocks attain the minimum in all these tests. The following sample uses $M_1>M_2$ for the largest and next distinct products.

| $n$ | $M_1$ | $M_2$ | $k\log(M_1/M_2)$ |
|--:|--:|--:|--:|
| 17 | 565774880 | 528357900 | 0.615801 |
| 18 | 3896256400 | 3732232464 | 0.387087 |
| 35 | 1140789186547226694272717760 | 1102855052337805100207948256 | 0.608724 |
| 36 | 16294780090773082200808454400 | 15686154483667560644472957600 | 0.685195 |

**PROVED · Checks on the search.** The lookup uses the tables of Section 12. For even $n$, require bit zero of the mask of $S$ and count both orientations. At odd sizes take all masks of weight $k=\lceil n/2\rceil$. Split after $\min(18,n)$ low bits and enumerate the low parts of the required weight for each high part. For each high part retain the two largest distinct scores and the smallest score, counting equal scores and keeping the least mask for each. Dropping any lower score from the top-two lists cannot miss a global second place because that score already has two distinct larger scores in its own group. The grouped sums fit in unsigned 128 bits by the checked bound $2^{\min(18,n)}k!(n-k)!<2^{128}$. The final sums use Python integers. The program checks the number of masks, the sum against $a(n)$, each reported witness by direct table lookup and the top two and bottom results by enumeration of orders through size 10. The separate verifier repeats this last small search with both orientations and checks the even-size results against Section 37.4.

**PROVED · Scope.** In particular no theorem asserting the maximum at the alternating split for every $n$ is possible. For an arithmetic check without lookup tables, the recursion in Section 12 can be replaced on each of the small displayed sets by starting at position 0, branching over each unused $j$ with $j-i$ absent from a list, and appending $j-i$ before recursing. Each full branch is a different order, and every valid order follows a full branch. At $n=7$ the first displayed seven-value witness has 12 and 5 branches, compared with 14 and 4 at the alternating split. The asymptotic arguments give no cutoff that would bridge all sizes beyond the computations.
