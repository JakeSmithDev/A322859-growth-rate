## 18. A more accurate permanent estimate

**PROVED · Goal for Sections 18–20.** We need only the existence of a single coefficient $\gamma$ in the third line of (75). This allows us to leave several convergent integrals unevaluated. We must still check every possible source of a residue-dependent coefficient at that order. In these sections the expectations are for the original score variable of Section 9.

### 18.1. The next term of the complex permanent

**PROVED.** Use the notation of Section 8 and write $D_B(z)$ for $D(z)$ in (31). At $\Gamma=\Gamma(1)$ put
$$
 \begin{aligned}
 L_B={}&-\tfrac34\sum_a\Gamma_{aa}^2\\
 &+\tfrac1{18}\sum_{a\ne b}
          (9\Gamma_{aa}\Gamma_{bb}\Gamma_{ab}+6\Gamma_{ab}^3),\\
 M_B={}&n L_B+D_B''(1)/(2D_B(1)).
 \end{aligned}
$$
Uniformly under the hypotheses of (28),
$$
 {\cal P}(W)=D_B(1)(1+M_B/n+O(n^{-2})),\qquad |M_B|=O(1).
\tag{85}
$$

First refine (32). The sum for $l\ge4$ through $\lfloor\kappa n\rfloor$ is $O(n^{-2})$. For $l=4,5$ the exponent $l-v$ is at least 2. For $l\ge6$ bound the right side of (32) by $2l C^l(l/n)^2\kappa^{l/3-2}$, summable after removing $n^{-2}$ by the choice of $\kappa$. The circle comparison after (32) has exponentially small remainder. The coefficients of $r(x)$ in degrees 3 and 4 are $1/3,-1/4$ by expanding $\log(1+x)-x+x^2/2$. At degree 4 each moment gives $3\Gamma_{aa}^2$. At degree 6 a single coordinate contributes $O(n^{-3})$ each and $O(n^{-2})$ in total. For two distinct coordinates with three copies of each, one cross pair can be chosen in nine ways, leaving the two internal pairs. Three cross pairs have six bijections. Multiplying by $1/9$ and dividing by two for the order of the two coordinates gives $L_B$. Thus on the disk of radius $R_1$ of Section 8, the polynomial $R(z)$ equals $D_B(z)(1+L_B(z))+O(n^{-2})$ with $L_B(z)$ the same expression using $\Gamma(z)$. Its size is $O(1/n)$ there. In particular $R''(1)=D_B''(1)+O(1/n)$ by the coefficient bounds on a circle about 1 of fixed positive radius within this disk.

For $k\le cn$ with $c$ as in Section 8, apply Taylor's formula to $f(t)=\prod_{j=0}^{k-1}(1-jt)^{-1}$ from 0 to $1/n$. Its derivative at zero is $k(k-1)/2$. On this interval $f\le(1-c)^{-k}$, $(\log f)'\le k^2/(1-c)$ and $(\log f)''\le k^3/(1-c)^2$. This bounds the second-order error by $O(k^4(1-c)^{-k-2}/n^2)$ for $k\ge1$. It sums to $O(n^{-2})$ against $|r_k|\le C R_1^{-k}$ by $(1-c)R_1>1$. The normalized tail beyond $cn$ is exponentially small by (30), and the tails of $R(1)$ and $R''(1)$ are exponentially small by the coefficient bound. Hence $\mathcal P(W)=R(1)+R''(1)/(2n)+O(n^{-2})$. This proves (85).

### 18.2. Deterministic kernels

**PROVED.** We state the elementary convergence facts used in estimating the random coefficients. Put
$$
 {\cal B}(A)=\begin{pmatrix}0&A\\ A^\top&0\end{pmatrix},
 \qquad K_0={\cal B}(P-J_n),\quad R_0=(I+K_0)^{-1}.
$$
Both $R_0-I$ and $Q-I$ have entries of size $O(1/n)$ with uniformly convergent scaled kernels. More precisely, multiplying by $n$ gives a fixed continuous function of the two coordinates and their types plus a uniform $o(1)$. This follows for $R_0$ from the geometric expansion in $-K_0$. For any fixed product length replace $n(P-J_n)$ by $g-1$ using (26). The internal normalized sums converge uniformly to the integrals by uniform continuity on a compact product. The scaled entry tail is bounded by a geometric series as for $\Gamma(z)$ in Section 8.2. This also proves the assertion for $Q$ because
$$
 Q=R_0-zz^\top-ww^\top/2
$$
by the two special directions in (50). The kernels here may be evaluated at $i/n,j/n$ in place of their midpoints, with a uniform $o(1)$ error after scaling.

For later use define $T_0=Q E$, $D=E^\top Q E$, $J=D(I-D)^{-1}$. Entries of $nE,nT_0,nD,nJ$ have uniformly bounded limiting kernels with parity bits as in Section 11. In these four assertions use **unshifted** coordinates $i/n,j/n,k/n$ and half-open membership in $[0,1)$ for reconstructed indices. This makes the incidence tests exact even when an argument is exactly on a boundary. With fixed bits the limiting kernels are uniform limits of bounded functions that are piecewise continuous on finitely many regions defined by linear inequalities, including their separately assigned values on faces.

For $E$ this follows directly from (26) and the two reconstruction formulas of Section 11. For $T_0$ use $E+(Q-I)E$, then use $E^\top T_0$ for $D$. To justify uniform convergence of a product's internal summations, fix the external coordinates and bits and split the internal variables by parity. Inequalities involving only external coordinates are left as stated tests. A boundary hyperplane with a nonzero internal coefficient meets boxes of total volume $O(1/n)$ uniformly in the external coordinates, by fixing the other internal coordinates as in Section 11. On the other boxes the factors have uniform moduli of continuity on their pieces. Thus the internal sums converge uniformly to the corresponding integrals. The latter are continuous on each external piece, including restrictions to faces, because shifting the external coordinates shifts the internal dividing planes by at most a fixed multiple of the displacement. The swept volume tends to zero by the same slicing bound. This proves the assertion for any fixed number of such factors, first for finite piecewise kernels and then for uniform approximations using boundedness. For $J$ sum the powers of $D$. For $l\ge1$,
$$
 |(D^l)_{st}|\le\sqrt{D_{ss}D_{tt}}\ \alpha^{l-1}=O(\alpha^{l-1}/n)
$$
by writing $D^l=D^{1/2}D^{l-1}D^{1/2}$. The uniform tail after scaling proves the assertion.

### 18.3. The limit of the correction in (85)

**PROVED.** For $B=W-J_n$ from Section 10.1 on $d\le\delta$, the bounded coefficient $M_B$ converges in probability to a constant independent of parity. Values on the complement can be set to zero. First, the log series of $D_B(z)$ and its first two derivatives at 1 have uniformly summable tails by the gap in (43). The argument of Section 10.2 shows that every trace of fixed order has a common limit, including the extra $-\int g^2$ at order 1. Thus $D_B''(1)/D_B(1)$ has a common limit by differentiating the exponential.

For the other terms let $K=\mathcal B(B)$, $\Gamma^0=K_0(I+K_0)^{-1}$ and $X=\mathcal B(\Delta)$. We have
$$
 \|\Gamma-\Gamma^0-X\|_F=o_{\Pr}(1).
\tag{86}
$$
Indeed at power 1 of the geometric series this uses $\|W-Z\|_F=o_{\Pr}(1)$. At every fixed power $l\ge2$ telescope, bounding one difference in operator norm by $o_{\Pr}(1)$, one other factor in Frobenius norm and the rest in operator norm. The tails in Frobenius norm are bounded by a geometric series. All entries of $\Gamma,\Gamma^0,X$ have size $O(1/n)$. For the diagonal we need the sharper comparison
$$
 \sum_a\left|\Gamma_{aa}-\Gamma^0_{aa}
                   -({\cal B}(P)^2)_{aa}\right|=o_{\Pr}(1).
\tag{87}
$$
At power 1 all diagonals vanish. For powers $l\ge3$ the sum of absolute diagonal differences tends to zero in probability by the telescoping trace estimate of Section 10.2, inserting a diagonal matrix of phases of norm 1 to align the diagonal terms. The tail is again geometric with this bound. At power 2 the $\|W-Z\|_F$ error contributes $o_{\Pr}(1)$ to the sum by two Frobenius norms. Each remaining diagonal difference of $K^2-K_0^2$ is the sum in one row or column of
$$
  2(P-J_n)_{ij}p_{ij}\xi_{2j-i}
                       +p_{ij}^2\xi_{2j-i}^2 .
$$
The mean is minus the corresponding sum of $p_{ij}^2$. Its variance in squared modulus is $O(n^{-3})$ since the $n$ terms use distinct scores and are $O(n^{-2})$. Summing the expected absolute errors thus costs $O(n^{-1/2})$. The minus sign of the second power in $\Gamma$ gives (87).

In $n L_B$ use $n\Gamma_{aa}$ averaged with weight $1/n$ and products of three scaled entries averaged with weight $1/n^2$. Relation (87) permits replacing every diagonal by its indicated deterministic approximation because the scaled entries are uniformly bounded. Relation (86) permits replacing the off-diagonals by those of $\Gamma^0+X$ since their scaled mean square error with weight $1/n^2$ tends to zero. The deterministic scaled diagonal corrections converge uniformly to the corresponding row or column integrals of $g^2$ by (26). The remaining random terms in the double averages are bounded deterministic coefficients times $\xi_s^j$ with $1\le j\le3$. Each nonzero $X_{ab}$ specifies a single score and at most $2n$ ordered entries specify any one score. Thus the normalized coefficients after grouping by score are $O(1/n)$ and the centered sums have mean squared modulus $O(1/n)$ by independence. Replacing the powers by their means leaves ordinary Riemann sums of the kernels just proved to converge. Omitting $a=b$ in a double average changes it by $O(1/n)$. This proves the assertion about $M_B$.

**PROVED · Stress test.** A Frobenius estimate such as (86) does not control the scaled average of the diagonal. Formula (87) separately accounts for the repeated score in the second power. It also shows that this contribution has a parity-independent limit.
