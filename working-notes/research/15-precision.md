## 15. Enclosing the leading constant

**PROVED · Aim.** We give a finite calculation of $C$ with explicit error bounds. It uses no enumeration data and no theorem about infinite-dimensional determinants. We first express (52) as a determinant of a larger matrix to keep each off-diagonal block simple. We then reduce it to four small determinants using reflection, polynomial integration and triangular elimination. The calculations in this section may be skipped for the existence of the limit and the proof that $\beta=0$.

### 15.1. Two polynomial inputs

**PROVED.** Use the degree-18 and degree-26 trials of Sections 6.4 and 6.5 with the uniform bounds checked there. Let $G$ denote either trial board density from (18), also writing $G(x,y)=0$ off the board. Write $\epsilon$ for the bound on its residuals, $5\cdot10^{-14}$ or $4\cdot10^{-22}$. In both checks $3/5<G<8$ on the board and $H>1/2$. We have
$$
 \|G-g_*\|_2\le30\epsilon=:\eta .
\tag{62}
$$
Indeed (21) gives $D-V<53\epsilon^2$. The analytic bounds in Section 7.2 give $g_*\le 2\cdot4\cdot1=8$. On the interval between two positive numbers $a,b\le8$ the second derivative in $a$ of $d(a,b)$ is at least $1/8$. Integration twice from $a=b$ gives $d(a,b)\ge(a-b)^2/16$. Use (19) at $g_*$ and $\sqrt{16\cdot53}<30$.

**NUMERICAL.** Both determinant runs give $1<\int G^2<1.02$ by exact polynomial integration. For the degree-18 trial the integral is $1.01200983831033128\ldots$.

**PROVED.** This squared norm is evaluated by the score-panel formulas of Section 6.4 with all four polynomials squared, namely
$$
 \int G^2=\int_0^1 L^2[B_0^2,A^2]^*
                 +\int_0^1 M^2 S([A^2,B_0^2]).
$$
The outer panels are equal by reflection, canceling their factor $1/2$. In particular $\int g_*^2<1.03$ by (62), and $|\int G^2-\int g_*^2|\le3\eta$ by factoring the difference and using Cauchy–Schwarz.

### 15.2. Stability of the large determinants

**PROVED.** Use (52) for $n=4m$, sufficient since the full limit was proved in Section 11. Add an identity block on the scores and write
$$
 M_n=\begin{pmatrix} H+zz^\top&E\\ E^\top&I\end{pmatrix}.
\tag{63}
$$
Eliminating the score block gives exactly the determinant in (52). Here $H$ has the matrix meaning of Section 10. Its upper-left and lower-right diagonal blocks are identity matrices. For all large $n$ we have $\|P-J_n\|<1/4$ since its squared Frobenius norm is $\|P\|_F^2-1\to\int g_*^2-1<0.03$. Thus $H+zz^\top\ge(3/4)I$ by the splitting in Section 11. By the estimate for $E^\top$ in Section 10.3,
$$
 2|x^\top E y|\le
 (x^\top(H+zz^\top)x+\|y\|_2^2)/\sqrt2
$$
for real vectors, using $\alpha<1/2$. Hence $M_n\ge(3/4)(1-1/\sqrt2)I>0.21 I$. Also $\|M_n-I\|_F^2=6\|P\|_F^2-1<8$ for large $n$. In this identity the two $E$ blocks contribute $4\|P\|_F^2$, while the upper-left perturbation has two $J_n/2$ blocks and two transposed copies of $P-J_n/2$.

Replace every $p_{ij}$ used in the off-diagonal blocks by $G(x_i,y_j)/n$, preserving the identity blocks and the $zz^\top$ term. Each replacement occurs twice in each of three block pairs. The Frobenius norm of the change tends to $\sqrt6\|G-g_*\|_2$ by (26) and midpoint summation. Riemann sums suffice here since the piecewise polynomial trial is bounded with finitely many straight boundaries. The trace of the change is zero. Denote the modified matrix by $M_n(G)$. Along the segment between the two matrices the inverse has norm at most 5 and the perturbation from identity has Frobenius norm below 3 for all large $n$.

For an invertible real path $I+K+tB$ with positive determinant, differentiation gives
$$
 \frac{d}{dt}\log\det(I+K+tB)
   =\operatorname{tr}((I+K+tB)^{-1}B).
$$
To see this factor the matrix at $t$ out of the matrix at $t+h$. In the remaining determinant $\det(I+hU)$ the linear coefficient is $\operatorname{tr}U$ by expansion in columns. If $\operatorname{tr}B=0$, we may subtract $I$ from the inverse in the trace. The difference has Frobenius norm at most $\|(I+K+tB)^{-1}\|\|K+tB\|_F$. Integrating and using Section 8's trace inequality proves
$$
 \limsup_n|\log\det M_n-\log\det M_n(G)|
                      \le15\sqrt6\,\eta .
\tag{64}
$$
The same calculation shows that any subsequent trace-zero changes of Frobenius norm $o(1)$ have $o(1)$ effect, even for nonsymmetric changes. Indeed the norm lower bound on images of unit vectors persists by the triangle inequality, ensuring invertibility and a constant sign of the determinant along the short segment.

### 15.3. Removing the lattice while preserving parity

**PROVED.** Replace both row coordinates with indices $2j,2j+1$ by their average. Do the same on the score grid, pairing consecutive indices starting with the even index $-n$. Keep the column grid unchanged. For a row-score incidence keep the parity condition on the labels. Evaluate all kernels using the new coordinates, on the board if the required point exists there and zero otherwise. For instance a row-score entry uses $G(x,(s+x)/2)/n$ when parity agrees. This changes $M_n(G)$ by a trace-zero matrix of Frobenius norm $o(1)$. Off the $O(1/n)$-wide strips of its finitely many linear boundaries each entry changes by $O(n^{-2})$ by bounded derivatives on each piece. In those strips $O(n)$ entries change by $O(1/n)$, by the box count of Section 11. The same estimates permit arbitrary bounded scaled choices for the entries of incidence blocks exactly on a boundary.

Within every row pair and score pair take the sum and difference divided by $\sqrt2$. In the sum subspace include also all columns. In the difference subspace there are only rows and scores. Write $x$ for the row variable, $y$ for the column and $s$ for the score. The transformed perturbation from identity has entries $\sqrt{w_i w_j}\,K_{ij}$ with quadrature weights $w_R=w_S=2/n$, $w_C=1/n$. The symmetric kernels in the sum subspace are
$$
\begin{array}{ll}
 K_{RR}=K_{CC}=1/2, & K_{SS}=0,\\
 K_{RC}=G(x,y)-1/2, & K_{RS}=G(x,(s+x)/2)/2,\\
 K_{CS}=G(2y-s,y).&
\end{array}
\tag{65}
$$
In the difference subspace only $K_{RS}$ and its transpose remain. To verify the factors, a pair of equal rows of the row-column block contributes $\sqrt2$ times the original entry to the sum and zero to the difference. The same holds for the column-score block. The row-score block between a pair of each type is a scalar multiple of the two-dimensional identity by the equal-parity condition, hence contributes that same entry to both subspaces. The constant blocks contribute only to the sum subspace. These give (65), including the factor $1/2$ in $K_{RS}$.

Now split into panels $R$, $C_j$ for $j=0,1$ and $S_l$ for $l=-1,0,1$, dropping the $C_j$ in the difference subspace. On the first half of each panel the table gives the coordinate and the weight per unit $t$ for $0<t<1$.
$$
\begin{array}{c|ccc}
 & R&C_j&S_l\\ \hline
 \text{coordinate } r_i(t)&t/2&(j+t/2)/2&l+t/2\\
 a_i&1/2&1/4&1/2
\end{array}
$$
The remaining points are their images under $\mathcal R:(x,y,s)\mapsto(1-x,1-y,1-s)$. Each displayed half-panel uses exactly the same $m$ midpoints $t_p=(p+1/2)/m$. The kernels are invariant under simultaneous reflection because $A,M$ are symmetric and the other panels are defined by reflection. Values at panel endpoints can be assigned by reflection since sums on these boundaries have negligible effect as just shown.

Take normalized sums and differences within each reflection pair, giving a sign $\delta=1$ or $-1$. The two entries contributing to a transformed block are its direct value and $\delta$ times its reflected-column value. This follows by multiplying the reflection-symmetric two-by-two block by the two normalized vectors $(1,\delta)/\sqrt2$. Conjugating further by the diagonal matrix of $\sqrt{a_i}$, with its inverse on the left, gives a matrix with entries of its perturbation from identity equal to $m^{-1}F_{ij}(t_p,t_q)$, where
$$
 F_{ij}(t,u)=a_j\{K(r_i(t),r_j(u))+
                   \delta K(r_i(t),\mathcal R r_j(u))\}.
\tag{66}
$$
The type of each coordinate specifies the kernel in (65). There are four resulting blocks, two of dimension $6m$ and two of dimension $4m$. The norm of an inverse increases by at most $\sqrt2$ under this last similarity because the ratio of the largest to the smallest $a_i$ is at most 2.
