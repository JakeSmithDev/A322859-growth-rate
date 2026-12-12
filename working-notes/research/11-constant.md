## 11. The constant and the parity question

**PROVED · Prefactor theorem.** Along the full sequence there is one constant $0<C<\infty$ such that
$$
 P_n=(C+o(1))\rho^n.
\tag{49}
$$
In the proposed fit this forces $\beta=0$ and $C_{\rm even}=C_{\rm odd}=C$. A convergent trace formula for $C$ is given below. The proof of both asymptotic theorems is independent of the numerical calculations.

### 11.1. Taking the trace limits

**PROVED.** Retain the notation of Sections 9 and 10, including $B_0=P-J_n$. Set
$$
 K=\begin{pmatrix}0&B_0\\B_0^\top&0\end{pmatrix},\qquad
 w=(\mathbf1,\mathbf1)/\sqrt{2n},\qquad z=(\mathbf1,-\mathbf1)/\sqrt{2n}.
$$
The two unit directions $w,z$ are annihilated by $K$. Since $H=I+K+ww^\top-zz^\top$, the inverse on $z^\perp$ satisfies
$$
 QE=\left(I-\tfrac12 ww^\top+
                         \sum_{j\ge1}(-K)^j\right)E .
\tag{50}
$$
Indeed $E^\top z=0$, $H$ acts by 2 on $w$, and on the remaining subspace the inverse is the geometric series since $\|K\|\le b<1$. Truncating the series at $J$ gives a matrix $Q_J$ in parentheses and $D_J=E^\top Q_J E$. The error in the parentheses is bounded by $b^{J+1}/(1-b)$. For every fixed $l$,
$$
 |\operatorname{tr}(D^l-D_J^l)|\le C_l b^{J+1}.
$$
To verify this, telescope the $l$ factors, cyclically move the two $E$ factors adjacent to the inverse error to the ends of a product, and use
$|\operatorname{tr}(E^\top R E S)|\le \|E\|_F^2\|R\|\|S\|$.
All the remaining factors have uniformly bounded norm by the geometric estimate and $\|E\|_F=O(1)$.

For fixed $l,J$, both $\operatorname{tr}(D_J^l)$ and $\operatorname{tr}((B_0^\top B_0)^l)$ have limits independent of parity. We spell out the limiting rule. Expand the block products and eliminate identity matrices. In a cyclic product of $m$ remaining matrices there are $m$ summation indices, each a row, column or score. Ignoring a uniform $O(n^{-2})$ entry error, each matrix entry is $1/n$ times one of the following kernels or its transpose, using the midpoint coordinates of Section 7.
 
* A $B_0$ entry has kernel $g_*(x,y)-1$.
* Each block of $ww^\top$ has kernel $1/2$.
* A row-score entry of $E$ has kernel $g_*(x,(s+x)/2)$ if the row and label indices have equal parity and the argument is on the board. It is zero otherwise.
* A column-score entry of $E$ has kernel $g_*(2y-s,y)$ if the argument is on the board and zero otherwise.

For the row-score kernel, the integer equation $j=(k+i)/2$ requires exactly the stated parity. For the column-score kernel $i=2j-k$ is automatically integral. With the chosen midpoints, membership in the board is exactly membership of the required integer in its range when the parity test holds. Formula (26) proves the entry approximations. Any product error after summation is $O(1/n)$ since at least one factor has an extra $1/n$ and there are $O(n^m)$ terms of bounded scaled size.

Split each summation index by parity, even when a kernel does not use the parity bit. For each fixed assignment of the bits, replace $n^{-1}\sum$ by one half of the integral over its interval. This is a Riemann sum of mesh $2/n$ in each variable with endpoint discrepancies at most $2/n$. The product is bounded and Lipschitz away from finitely many affine boundary hyperplanes. Choose a coordinate with nonzero coefficient. For each choice of the other mesh cells, the plane meets a bounded number of mesh cells in this coordinate, so the boxes meeting that plane have total volume $O(1/n)$. On the remaining boxes the oscillation is $O(1/n)$. Thus the rule gives a limit along both parities. Repeated occurrences of a single summation index use its one parity bit throughout. In particular this argument does not average the two ends of the same incidence independently.

The uniform truncation estimate after (50) now gives the existence of
$$
 d_l=\lim_n\operatorname{tr}(D^l),\qquad
 b_l=\lim_n\operatorname{tr}((B_0^\top B_0)^l).
$$
For the first assertion, for any desired tolerance take $J$ so the error is smaller than a third of it, and then apply convergence at that $J$ to two sufficiently large indices. By positivity, $0\le\operatorname{tr}(D^l)\le\alpha^{l-1}\operatorname{tr}D$ and $0\le\operatorname{tr}((B_0^\top B_0)^l)\le b^{2l-2}\|B_0\|_F^2$. These bounds are summable uniformly in $n$. Also $\|P\|_F^2\to\int g_*^2$ by (26) and midpoint integration. Expanding the two log determinants of (48) in their eigenvalues, taking any fixed finite number of terms and bounding the tails by these geometric series proves
$$
 \log C=-\frac12\int g_*^2
             +\frac12\sum_{l\ge1}\frac{b_l+d_l}{l}.
\tag{51}
$$
This is finite and $C_n\to C>0$. Now (48) and $n(V_n-V)\to0$ prove (49). A nonzero real power of $n$ would force the quotient by $\rho^n$ to vanish or diverge on each parity when the fitted constants are positive and finite. Thus the power is zero and the constants agree.

### 11.2. A smaller numerical determinant

**PROVED.** The numerical calculation may equivalently use
$$
 C_n=e^{-\|P\|_F^2/2}
        \sqrt{\frac{2}{\det(H-EE^\top+zz^\top)}} .
\tag{52}
$$
Indeed $H+zz^\top$ acts by $2,1$ on $w,z$ and by $I+K$ on the remaining space. Eliminating the first identity block in $I+K$ gives $\det(I+K)=\det(I-B_0^\top B_0)$. Also $(H+zz^\top)^{-1}E=QE$. Factor $H+zz^\top$ from the determinant in (52) and use $\det(I-UV)=\det(I-VU)$, obtained by eliminating first one and then the other identity block from $\left(\begin{smallmatrix}I&U\\V&I\end{smallmatrix}\right)$. The result is twice the product of determinants in (48), as claimed. To obtain the matrix for the finite Newton solve, differentiate the row and column sums as in (23). This gives $H-EE^\top$ at an exact solution, with the two diagonal identity blocks replaced by diagonal matrices of current row and column sums off the solution. The gauge term $zz^\top$ makes the null direction invertible.

**PROVED · Stress test.** One might replace the row-score incidence by half its value everywhere to remove parity. That changes products such as $\operatorname{tr}(E^\top E)$ because two appearances of an entry have the same parity constraint. The summation rule above instead assigns parity to each index once. This retains the extra modes but proves that their contribution has the same limit for odd and even $n$.

