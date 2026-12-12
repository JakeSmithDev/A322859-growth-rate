### B.6. How many score indicators are nearly independent?

**PROVED · Sharp range in total variation.** Use the original scores and a uniform valid permutation. Let $I_s$ be the indicator that score $s$ occurs. Let $W_n\subseteq S_n$ be **any deterministic choice** of labels, $d=|W_n|$. Take independent indicators $B_s$ with probabilities $f_s$ from the fitted board (26). Then
$$
 \left\|\operatorname{Law}\big((I_s)_{s\in W_n}\big)
           -\operatorname{Law}\big((B_s)_{s\in W_n}\big)
           \right\|_{\rm TV}\longrightarrow 0
       \quad\Longleftrightarrow\quad d=o(n).
\tag{B.11}
$$
One may also use the continuum probabilities $1-H((s+1/2)/n)$ throughout. Total variation here is half the sum of absolute differences of point probabilities. It equals the sum of the positive differences because the two masses agree. This sum is the largest probability difference over events, by including precisely the points with positive difference.

**PROVED · Relative probabilities.** For disjoint sets of labels, $d$ in total, prescribed vacant or occupied, all at scaled distance bounded below by a fixed positive number from the ends $-1,2$, the joint probability is $(1+o(1))$ times the independent one if $d=o(\sqrt n)$. If all prescriptions are vacancies, no distance condition is needed. There are choices of $\lfloor\sqrt n\rfloor$ central vacancies for which the ratio is bounded away from one. We give a quadratic correction for the ratio and also allow prescribed cells as in (B.1).

A distance assumption for arbitrary occupation prescriptions cannot be omitted. The two labels $2n-2,2n-3$ occur only at the last column, in rows 0 and 1 respectively. Both fitted probabilities are positive, whereas simultaneous use is impossible. Their small absolute probabilities are consistent with (B.11).

The proof uses the same determinant as for $P_n$. A prescribed occupied score with $l$ available cells can require matrix entries of order $1/l$, too large for (28) as stated. We first establish a version of that estimate that tolerates these entries. Sections B.8 and B.9 then prove (B.11), and Section B.10 gives the relative estimates.

### B.7. A permanent estimate allowing a small exceptional part

**PROVED · Lemma.** In (28) replace the entry bound on $B=W-J_n$ by a decomposition $B=B_d+B_e$ such that
$$
 \begin{gathered}
 |(B_d)_{ij}|\le M/n,\qquad \|B_e\|_F=O(1),\\
 \max_i\sum_j |(B_e)_{ij}|+\max_j\sum_i |(B_e)_{ij}|=o(1).
 \end{gathered}
\tag{B.12}
$$
The other hypotheses are unchanged, including $\|B\|\le b<1$ and the unit sums of $W$. The conclusion holds uniformly for common bounds in these hypotheses. Neither summand is required to have zero sums.

Section 8.1 uses only the norm gap, zero sums and bounded Frobenius norm. The formal identity (31) also continues to hold. To replace (32), take the same $1<R_1<R_0$ with $R_0 b<1$. We first bound $\Gamma(z)$ entrywise for $|z|\le R_0$ by
$$
        |\Gamma(z)_{ij}|\le C/n+S_{ij},
 \quad S=S^\top,\quad S_{ij}\ge0,\quad
   \|S\|_F+\operatorname{tr}S=O(1),\quad\max_i\sum_j S_{ij}=o(1).
\tag{B.13}
$$
Here $C>0$ denotes a fixed bound, independent of the prefactor. Write $K=K_d+K_e$ as in (31) using (B.12) and set $A=I+zK_e$. For large $n$ the absolute row and column sums of $A^{-1}$ are at most 2 by the geometric series. The identity
$$
 (I+zK)^{-1}
  =A^{-1}-A^{-1}zK_d A^{-1}
       +A^{-1}zK_d(I+zK)^{-1}zK_d A^{-1}
$$
follows by substituting the inverse difference identity twice. After the first term, the entries are $O(1/n)$. For the last term use the $O(n^{-1/2})$ Euclidean norms of the rows and columns of $K_d$, the inverse norm bound $1/(1-R_0 b)$, and the absolute sums for the two outside multipliers. Since $\Gamma=I-(I+zK)^{-1}$, we may take
$$
             S=\sum_{j\ge1}(R_0|K_e|)^j
$$
where the absolute value is entrywise. The first summand has trace zero, Frobenius norm $O(1)$ and row sums $o(1)$ by (B.12). Its operator norm is bounded by the maximum row sum by symmetry. The Frobenius norms and row sums of the powers therefore sum to $O(1)$ and $o(1)$ respectively. For the traces of powers starting at two sum the square of the first Frobenius norm times the geometric series in the operator norm, proving (B.13).

**PROVED · A bound for the terms with $S$.** For $r$ in (31) let $r_+$ be the power series obtained by taking absolute values of its coefficients. It has constant term 1 and no terms of degrees one or two. It is bounded coefficientwise by $(1+x)e^{x+x^2/2}$. For $0\le x\le1$, write $b_j(x)$ for the coefficient of $y^j$ in $r_+(x+y)$. There are fixed constants $A_1,A_2$ with
$$
 b_0(x)\le e^{A_1 x^3},\quad b_1(x)\le A_1 x^2,\quad
          b_j(x)\le A_2^j/\sqrt{j!}\quad(j\ge2).
$$
The first two follow by summing the series and its derivative at 1 after removing the leading powers. For the last one evaluate at $y=\sqrt j$. Positivity gives a bound of $(2+\sqrt j)\exp(1+\sqrt j+(1+\sqrt j)^2/2)j^{-j/2}$, sufficient since $j!\le j^j$.

Take $Z=\lambda U|G|$ where $G$ is a real standard normal and $U$ independently equals 2 or $-1$ with probabilities $1/3,2/3$, and $\lambda$ is a sufficiently large fixed positive number. Then $\mathbb E Z=0$, and for $t=A_1 x^2$ we have coefficientwise in $y$
$$
         r_+(x+y)\ \le\ b_0(x)\,\mathbb E e^{(Z+t)y}.
\tag{B.14}
$$
Indeed $\mathbb E U^j\ge1$ for $j\ge2$. On $\sqrt j\le G\le\sqrt j+1$ the normal density is at least $c^j$ for a fixed $c>0$ by its formula. This gives $\mathbb E |G|^j\ge c^j j^{j/2}\ge c^j\sqrt{j!}$. Choose $\lambda c\ge A_2$, and use that all the moments of $Z$ are nonnegative. Also, for real $a$ we have $\mathbb E e^{aZ}\le e^{L a^2}$ with fixed $L$. For $|a|\le1$ use centering and the bound $\mathbb E[Z^2 e^{|Z|}]a^2/2$ for the remainder after the linear term, finite by the normal density. For $|a|\ge1$ use $\mathbb E e^{2\lambda|aG|}\le 2e^{2\lambda^2 a^2}$ by completing the square.

Write $\mathbf Z$ for $2n$ independent copies of $Z$. We record, for every fixed $a>0$,
$$
             \mathbb E e^{a\mathbf Z^\top S\mathbf Z}\le e^{O(1)} .
\tag{B.15}
$$
For the diagonal part at any fixed multiplier $b'>0$, independence and $Z_i^2\le4\lambda^2 G_i^2$ give the bound $\prod_i(1-8b'\lambda^2 S_{ii})^{-1/2}=\exp(O(1))$ by (B.13) and $-\log(1-u)\le2u$ for $0\le u\le1/2$. For the off-diagonal part, choose a random subset $D$ of the indices using independent fair bits. Each ordered pair of distinct indices belongs to $D\times D^c$ with probability $1/4$. Conditional on $\mathbf Z$, the off-diagonal form thus equals the mean of $4\mathbf Z_D^\top S_{D,D^c}\mathbf Z_{D^c}$. Convexity of the exponential bounds its exponential by the corresponding mean of exponentials. At fixed $D$ put $T=S_{D,D^c}$. Integrating first in $\mathbf Z_D$ bounds the mean at multiplier $b'$ by
$$
        \mathbb E e^{l\|T\mathbf Z_{D^c}\|_2^2},
          \qquad l=16L(b')^2 .
$$
Taking a vector $H$ of independent real standard normals, the inner exponential equals $\mathbb E_H\exp(\sqrt{2l}\,H^\top T\mathbf Z_{D^c})$ by completing the square. Integrating in $\mathbf Z_{D^c}$ next gives the bound $\mathbb E_H e^{2lL\|T^\top H\|_2^2}$. If $\beta_i$ are the eigenvalues of $TT^\top$, this is $\prod_i(1-4lL\beta_i)^{-1/2}$ by orthogonal diagonalization and the normal density. Since $\max\beta_i\le\|S\|^2=o(1)$ by the row sums and $\sum\beta_i\le\|S\|_F^2=O(1)$ the bound is $\exp(O(1))$ uniformly in $D$. Combining diagonal and off-diagonal parts by Cauchy–Schwarz with $b'=2a$ proves (B.15).

Apply the pairing rule $\mathcal G_S$ of Section 8.2 to the product of (B.14) in the $2n$ variables $y_i$. All its pair weights are nonnegative, even though $S$ need not be positive semidefinite. This gives
$$
 \begin{aligned}
 \mathcal G_S\prod_i r_+(x+y_i)
   &\le b_0(x)^{2n}
        \mathbb E \exp\!\left(\tfrac12(\mathbf Z+t{\bf1})^\top
                                          S(\mathbf Z+t{\bf1})\right)\\
   &\le\exp(C_1 n x^3+O(1))\qquad (0\le x\le1).
 \end{aligned}
\tag{B.16}
$$
For the first inequality one can first retain total degrees through $2k$. The exponential on the right then uses terms through order $k$ by the pairing formula. At each sufficiently large $n$ passage to infinity there is justified by the integrable majorant $\exp(\|S\|\|\mathbf Z+t{\bf1}\|_2^2/2)$, using $\|S\|=o(1)$ and the normal square bound. The left side is the increasing limit of its truncations. For the second inequality use (B.15) and Cauchy–Schwarz on the quadratic and linear terms. The latter costs at most $\exp(2L t^2\|S{\bf1}\|_2^2)$ after taking the square root, using independence. The scalar term costs $\exp(t^2{\bf1}^\top S{\bf1}/2)$. Both logarithms are $O(n x^4)$ by (B.13). This proves (B.16) with the $O(1)$ uniform in $x$.

**PROVED · Reintroducing the dense part.** For this estimate double both $C$ and $S$ in the majorant of (B.13), retaining the letters $C,S$ for these doubled bounds. This preserves every norm and trace condition used for (B.16). In $\prod_i r_+(x+y_i)$ keep degrees at most $2k$ in **all variables together** and apply $\mathcal G_S$ in $y$. Call the resulting polynomial $P_k(x)$. It has nonnegative coefficients, degree at most $2k$ and constant coefficient at least 1. For $X$ real normal of variance $C/n$, using the doubled $C$,
$$
       1+\sum_{l=1}^k 2^l|F_l(z)|\ \le\ \mathbb E P_k(X)
                                    \le\mathbb E P_k(|X|).
\tag{B.17}
$$
Indeed the new $C/n+S_{ij}$ bounds twice the absolute pair entry in (31). For any pairing distribute the two choices on its edges. Use the same normal variable $X$ at every position paired with weight $C/n$, and the $y$ variables for the others. Conversely expanding $X+y_i$ at every position and pairing each kind separately makes exactly these choices. The normal moment rule follows by expanding $\mathbb E e^{aX}=e^{Ca^2/(2n)}$. This proves the first inequality. The second uses positivity.

Choose $0<\eta<1$ with $C_1\eta\le1/(8C)$, then $0<\kappa<1$ with $\kappa/\eta^2\le1/(8C)$ and set $k=\lfloor\kappa n\rfloor$. On $0\le x\le\eta$ the bound (B.16) gives $P_k(x)\le\exp(C_1nx^3+O(1))$. Above $\eta$ use positivity and the degree to bound the polynomial by $(x/\eta)^{2k}P_k(\eta)$. Since $2\log(x/\eta)\le x^2/\eta^2$ there, this is at most $\exp(nx^2/(4C)+O(1))$. The same latter bound holds below $\eta$. On setting $x=|u|\sqrt{C/n}$, the integrand with the standard normal density is therefore bounded by a constant times $e^{-u^2/4}$. Integrating gives $\mathbb E P_k(|X|)=O(1)$, uniformly in $n$.

For each fixed $l\ge1$ we also have $F_l(z)=o(1)$ on this disk. To see this use the symmetric nonnegative matrix $D_{ij}=C/n+S_{ij}$ as entrywise majorant. Its maximum entry tends to zero, and its maximum row sum, trace and Frobenius norm remain bounded. Regard each different coordinate in a pairing term as a vertex, and each pair as an edge, allowing loops and repeated edges. Each vertex has degree at least three, counting a loop twice, since the first two nonconstant coefficients of $r$ vanish. At fixed $l$ there are only boundedly many such terms apart from the assignment of indices, and indices can be summed without distinctness for an upper bound by positivity.

In a connected component with $v$ vertices there are at least $3v/2>v$ edges. Connect its vertices by $v-1$ edges, adding a new vertex by a joining edge until all have been reached. Keep also one more edge, creating just one cycle. There is still at least one unused edge, giving a factor $o(1)$ by the maximum entry bound. Bound all other unused edges by the same maximum. In the kept graph sum away leaves at bounded cost using the row-sum bound until only the cycle remains. Its sum for length $j$ is $\operatorname{tr}D^j$, bounded also at $j=1$, and for $j\ge2$ at most $\|D\|_F^2\|D\|^{j-2}$. This proves the fixed-$l$ assertion, including loops and cycles of length two.

Thus $\sum_{l=1}^{\lfloor\kappa n\rfloor}|F_l(z)|=o(1)$ uniformly on the outer disk, since (B.17) bounds the part past any fixed $L$ by $O(2^{-L})$. Finish as in Section 8.2 following (32). The outer-circle bound (29) is $\exp(O(\sqrt n))$, the difference after subtracting these terms vanishes through degree $\lfloor\kappa n\rfloor$, and (30) bounds the final factorial-weighted tail. This proves the lemma.

**PROVED · Stress test.** Frobenius norm alone does not justify replacing an entry by its mean size in (32). In (B.13) we used the small absolute sums to control the inverse, and the vanishing trace of the first off-diagonal summand to control the full diagonal. The proof of (B.16) avoids treating the entrywise majorant as a covariance matrix. In the decoupled estimate the eigenvalues of $TT^\top$ tend uniformly to zero, while their sum need only stay bounded.

### B.8. Refit after prescribing rows, columns or score states

**PROVED · Setup.** All data here refer to (26). Write $p_{ij}=\nu_{ij}h_s/n$, $\nu_{ij}=A_iB_j$, $f_s=\sum_{2j-i=s}p_{ij}$, $h_s=1-f_s$. Delete $r$ rows and $r$ columns, leaving sets $R,C'$ of order $m=n-r$. We may also forbid cells within the remaining rectangle, at most $b'$ per row, column or score. Call the remaining cells $\mathcal A$ and let $\mathcal A_s$ be those with label $s$. Choose disjoint label sets $W_0,W_1$ required to be vacant and occupied respectively. Use weights $e^{\chi_s}$ on occupied labels, with real $\chi_s$. Assume $|\mathcal A_s|>0$ on $W_1$ and that
$$
 \epsilon=\frac{r+b'+|W_0|+|W_1|}{n}+\max_s|\chi_s|
                   +\sum_{s\in W_1}\frac1{|\mathcal A_s|}=o(1).
\tag{B.18}
$$
Let $N$ be the weighted sum over all bijections from $R$ to $C'$ supported on $\mathcal A$ using distinct labels and meeting the requirements. For $w=(u,v)$ on the retained indices put
$$
 \begin{aligned}
 c_s(w)&=\sum_{(i,j)\in\mathcal A_s}
                \frac{\nu_{ij}}{n}\exp(u_i+v_j+\chi_s),\\
 U_s(c)&=\begin{cases}
  1&s\in W_0,\\
  c&s\in W_1,\\
  1+c&\text{otherwise},
 \end{cases}\\
 L(w)&=-\sum_{i\in R}u_i-\sum_{j\in C'}v_j+\sum_s\log U_s(c_s(w)).
 \end{aligned}
$$
Use the equal-sum gauge $\mathcal U_m$ as in Section 10.1. Write $e$ for the gradient at zero and $M$ for the Hessian there, with inverses taken in this gauge. We claim
$$
 \begin{aligned}
 \log(N/m!)={}&-m-m\log(m/n)-\sum_{i\in R}\log A_i
               -\sum_{j\in C'}\log B_j+\min L+\log C+o(1),\\
 \min L={}&L(0)-\tfrac12 e^\top M^{-1}e+O(\epsilon\|e\|_2^2),
         \qquad \|e\|_\infty=O(\epsilon).
 \end{aligned}
\tag{B.19}
$$
Here $C$ is exactly the constant in (49). In particular $N>0$ eventually under (B.18). All estimates are uniform under common upper bounds tending to zero there.

**PROVED · Fitting the new marginals.** On $\mathcal A_s$ let $P(w)$ have entries given by the summands of $c_s(w)$ multiplied by $U_s'(c_s(w))/U_s(c_s(w))$. Use zero elsewhere. The sum on each label is respectively $0,1,c_s/(1+c_s)$ for the three cases. Let $E(w)$ be the two incidence blocks of Section 10.3 for this matrix. The gradient is the pair of row and column sums of $P(w)$ minus 1. Its Hessian is
$$
             M(w)=H(w)-E(w)E(w)^\top ,
\qquad
 H(w)=\begin{pmatrix}
 \operatorname{diag}(P(w){\bf1})&P(w)\\
 P(w)^\top&\operatorname{diag}(P(w)^\top{\bf1})
 \end{pmatrix}.
\tag{B.20}
$$
Indeed the logarithm of each positive entry has directional derivative $z_{ij}-\sum_{\mathcal A_s}P(w)_{ab}z_{ab}$, where $z_{ab}$ is the sum of the two log increments in that cell. This follows by direct differentiation of $1/c_s$ and $1/(1+c_s)$. The resulting Hessian is nonnegative by Cauchy–Schwarz on each label using its sum at most one. All gradients have equal sums and every Hessian annihilates the gauge difference.

At $w=0$ on an unprescribed score the argument $c_s$ differs from $f_s/h_s$ by $O(\epsilon)$ since at most $2r+b'$ cells were removed from that score, the original $\nu$ are bounded, and the extra log weights are small. Thus its entries in $\mathcal A$ differ from the old ones by $O(\epsilon/n)$ and its sum is at most $\alpha+O(\epsilon)$ with $\alpha<1/2$ as in (33). An occupied requirement gives entries bounded by a constant divided by $|\mathcal A_s|$, since the summands in $c_s$ are between fixed positive multiples of $1/n$. Every row or column uses each score at most once. Hence these entries have row and column sums $O(\epsilon)$ and sum of squares $O(\epsilon)$, the latter by bounding each score's sum of squares by its largest entry. All deleted or prescribed positions of the original matrix had mass $O(\epsilon)$ per retained line. This proves the gradient bound and gives
$$
 \|P(0)-P^\circ\|_F=O(\sqrt\epsilon),\qquad
          \|P(0)-J_m\|\le b+o(1)
$$
with $P^\circ$ the original retained submatrix and $b<1$ as in (33). Indeed for the Frobenius bound the old entries on deleted or prescribed positions contribute $O(n^2\epsilon/n^2)$ in squares, and for the norm use $\|J_n^\circ-J_m\|=r/n$.

On $\mathcal U_m$, $H(0)$ is bounded below by a fixed positive multiple of the identity. The block matrix with identity diagonal and off-diagonal blocks $J_m,J_m^\top$ has least eigenvalue 1 there. The diagonal change is $O(\epsilon)$ and the other change has norm at most $b+o(1)$. In (B.20) the free-score part of $EE^\top$ is bounded above in quadratic forms by $(\alpha+O(\epsilon))H(0)$ by the section inequality of Section 10.3. The remaining part has norm $O(\epsilon)$ by the sum of squares just proved. Hence $M$ has a bounded Euclidean inverse on this subspace.

The sup inverse is bounded there too. Apart from the marginal diagonal, the entries of (B.20) from free labels are $O(1/n)$, since there are $3n$ labels with $O(1/n)$ incidence entries. The terms involving occupied requirements have absolute row sums $O(\epsilon)$ since each column of their incidence matrix sums to 2. For $Mw=y$ use
$$
 (1-O(\epsilon))\|w\|_\infty
     \le\|y\|_\infty+O(n^{-1/2})\|w\|_2+O(\epsilon)\|w\|_\infty
$$
and $\|w\|_2\le O(1)\|y\|_2\le O(\sqrt n)\|y\|_\infty$. For $\|w\|_\infty\le1$ each positive entry of $P(w)$ differs relatively from $P(0)$ by $O(\|w\|_\infty)$ by the displayed directional derivative, bounded by $4\|w\|_\infty$ in that direction. This gives the same absolute row-sum bound for the difference of the Hessians by splitting (B.20), since the row and column sums in each matrix factor there are bounded. Symmetry gives the corresponding operator bound.

Consequently $w\mapsto w-M^{-1}\nabla L(w)$ is a contraction on a sup ball of radius $O(\epsilon)$ about zero. Use twice the inverse norm times $\|e\|_\infty$ as radius and the derivative bound just proved to get ratio at most $1/2$ as in (41), taking zero itself if $e=0$. Its fixed point $w_*$ is a global minimizer by nonnegative second derivatives on segments. Integrating the Hessian from zero to $w_*$ gives
$$
     0=e+Mw_*+O_2(\epsilon\|w_*\|_2).
$$
The Euclidean inverse bound gives $\|w_*\|_2=O(\|e\|_2)$ by absorption and then $w_*=-M^{-1}e+O_2(\epsilon\|e\|_2)$. Taylor expansion with quadratic error beyond the fixed Hessian bounded by $O(\epsilon\|w_*\|_2^2)$, followed by completing the square, proves the second line of (B.19).

**PROVED · Counting at the fitted point.** Denote $P(w_*)$ by $\widetilde P$, and use tildes for the associated quantities of Sections 9–10, keeping all the original score indices and the angles of Section 9.1. The estimates at zero on entries, gaps and label masses hold also at $w_*$ with errors of the same orders by the relative entry bound. The exact identity corresponding to (34) is
$$
 \mathbb E\big[e^{-\widetilde\mu}{\cal P}_m(\widetilde Z)\big]
  =\frac N{m!}\exp\!\left(m+m\log(m/n)+\sum_R\log A_i+
                               \sum_{C'}\log B_j-L(w_*)\right).
\tag{B.21}
$$
Indeed a required vacancy has zero entries. For a required occupation the label mass is 1, so the unused factor $1-\widetilde f_s$ vanishes. Each other unused label gives $1/U_s$ after its exponential is removed. At a used label the entry gives $1/U_s$ and the chosen weight, and higher multiplicities give zero. The exponentials supply $e^m$ since the new label masses sum to $m$, and the normalization gives $(m/n)^m/m!$ after the entry denominators. This proves (B.21).

We verify that the left side tends to $C$. In comparisons with the original matrices pad omitted rows and columns with zeros, without changing their physical indices. We have
$$
       \|\widetilde P-P\|_F+\|\widetilde E-E\|_F=O(\sqrt\epsilon).
\tag{B.22}
$$
Indeed the old omitted strips use $O(nr)$ entries of size $O(1/n)$, and the incidence difference uses each entry difference twice. Using the same angles, we therefore have $\|\widetilde\Delta-\Delta\|_F=O(\sqrt\epsilon)$ deterministically. On retained coordinates the change in $\ell$ is $O(\epsilon)$ in sup norm even deterministically by the absolute line bounds above and $|\xi_s|\le3$. This proves (37) for the modified dimension.

For the exponential moment (39), (38) required only bounded Frobenius norm, since its scaled matrix was bounded in that norm by the original Frobenius norm divided by its regularization parameter. Extend any two lists of unit vectors in the new objective to the original index sets by choosing arbitrary unit vectors for the omissions, embedding into the larger space. The objectives
$\operatorname{Re}\sum_{ij} Z_{ij}(\langle u_i,v_j\rangle-1)$
differ by at most $4\sum|\widetilde p_{ij}-p_{ij}|=O(n\sqrt\epsilon)=o(n)$ by (B.22). Their suprema are $\Theta(Z)-n-\operatorname{Re}\mu$ and the analogous quantity for dimension $m$. Thus the original exponential bound for the supremum in Section 9.3 and (38) prove (39) in the new dimension. This proves (40) too. No moment inequality at a forced mass of 1 is used here.

On the complementary event of small $d$ in Section 10.1, the proof of (41) still gives a bounded sup inverse. In its estimate for $J_0$ use the $O(n^{-1/2})$ Euclidean row bound for the off-diagonal terms from free labels and an additional $O(\epsilon)\|w\|_\infty$ on the right for the forced ones. Absorb the latter in the left side. The derivative estimates use only the bounded absolute line sums. Hence (41)–(42) apply. The complex scaling multiplies each entry by a bounded factor, and the scaled matrix differs from $\widetilde Z$ by $O(d)$ in Frobenius norm. After subtracting $J_m$, the free entries and the constant matrix give the dense part of (B.12), and the forced entries give the exceptional part. Thus the lemma of Section B.7 proves (43).

For clarity we compare the two terms of (43) directly with those on the full board. Both small-perturbation events hold with probability tending to one, and both $d$'s tend to zero in probability. After padding, the two complex scaled matrices minus their respective constant matrices differ by $o(1)$ in Frobenius norm in probability by (B.22), since the padded $J_m$ differs from $J_n$ by $O(\sqrt{r/n})$. On the common event both have fixed norm gaps and bounded Frobenius norms. Thus their determinant exponentials in (43) differ by $o(1)$ in probability by telescoping each trace, including its first term, and using the uniform geometric tails.

We give the comparison for the inverse in (42) separately since an inverse on deleted indices is not defined. On the full space write $z=({\bf1},-{\bf1})/\sqrt{2n}$, and use the padded $\widetilde z$ of dimension $2m$ defined with $\sqrt{2m}$. Complete the smaller $H$ of Section 10.1 by the identity on omitted coordinates, so both have identity diagonal. The two invertible matrices obtained by adding respectively $zz^\top,\widetilde z\widetilde z^\top$ differ by $o(1)$ in norm by (B.22) and $\|\widetilde z-z\|_2=O(\sqrt{r/n})$. Both inverses are bounded by the gaps, hence differ by $o(1)$ by the inverse difference identity. They act as the required restricted inverses on the corresponding incidence columns, which are orthogonal to their gauge vectors. It follows by multiplication that
$$
       \|\widetilde D-D\|=o(1),\qquad
         \operatorname{tr}\widetilde D=O(1),\qquad
          \|\widetilde D\|\le\alpha+o(1)<1/2 .
$$
For the trace use the squared incidence Frobenius bound. Moreover $\mathbb E\|\widetilde\ell-\ell\|_2^2=\mathbb E|\xi_0|^2\|\widetilde E-E\|_F^2=o(1)$ by independence and centering. Both individual squared norms have bounded expectation by the same computation. Thus the two quadratic forms of (42) differ by $o(1)$ in probability by splitting their difference and using the augmented inverses. Both Taylor errors there tend to zero in probability.

By (45) with the new norm and trace bounds, the two expressions in (43), set to zero off their respective events, have bounded absolute moments of a common order greater than 1. Indeed $\|\widetilde\ell\|_2^2\le2\xi^*\widetilde D\xi$ follows from the upper bound 2 on the fitted $H$, as before. Their difference tends to zero in probability by the preceding comparisons, so its first absolute moment tends to zero by Hölder on the event of a difference greater than any fixed tolerance. By (40) the omitted expectations are negligible. The original expectation tends to $C$ by (48)–(49). This proves the first line of (B.19) and eventual positivity.

**PROVED · Stress test.** Prescribing a score to occur can violate two separate hypotheses of the original argument. It forces its mass to 1, and it can produce entries much larger than $1/n$. The first problem is handled by (B.22), both in the comparison of suprema and in that of the Gaussian operators. For the second, the sparse part must still have vanishing squared mass. The reciprocal lengths in (B.18) guarantee this for the patterns to which we will apply (B.19).

### B.9. Proof of the sharp range in total variation

**PROVED · Sublinear samples.** Suppose $d=o(n)$ and use the independent indicators with the fitted parameters. Write $l_s$ for the number of cells of label $s$. A label of length zero has probability zero in both laws and may be omitted. For the random pattern $\omega$ on the remaining labels, the left side of (B.18) with no deletions, forbidden cells or weights has mean
$$
             d/n+\sum_{s\in W_n} f_s/l_s=O(d/n)
$$
by (33), taking $W_1$ to be the occupied labels of the pattern and $W_0$ the vacant ones. Thus this quantity is at most $\sqrt{(d+1)/n}$ except on a set of independent probability $o(1)$ by dividing the mean by the threshold.

Write $p(\omega)$ for the valid permutation probability and $q(\omega)$ for the independent probability. On the indicated typical set the ratio in (B.19) with the original unrestricted count gives
$$
             \log\{p(\omega)/q(\omega)\}
                       =\min L-L(0)+o(1)\le o(1).
\tag{B.23}
$$
Indeed at zero replacing $1+c_s$ by 1 contributes $\log h_s$, and replacing it by $c_s$ contributes $\log f_s$. The original minimum is attained at zero. All other terms cancel and the error is uniform by (B.18). Consequently the sum of positive differences $p-q$ on that set is $o(1)$, as is the sum of negative differences in absolute value **off** it. To finish we also control the decrease within the set.

In fact $e=\sum_{s\in W_n}(B_s/f_s-1)E_{\cdot s}$, since on an occupied label the fitted entries at zero are $p_{ij}/f_s$. Thus independence and centering give
$$
 \mathbb E_q\|e\|_2^2
      =\sum_{s\in W_n}\frac{h_s}{f_s}\,2\sum_{2j-i=s}p_{ij}^2
      =O(d/n)
\tag{B.24}
$$
by $p_{ij}\le C'/n$. After excluding another set of independent probability $o(1)$ we have $\|e\|_2^2\le\sqrt{(d+1)/n}$. On the remaining set both sides of (B.23) tend uniformly to zero by (B.19) and the bounded inverse. The total negative difference in absolute value is therefore $o(1)$, since on the excluded set it costs at most its independent probability. This proves sufficiency. For the continuum parameters the sum of absolute changes of the probabilities is $O(d/n)$ by (26). Independent uniforms on $[0,1]$, one per label, can generate both families by comparison with the two parameters. The chance of any disagreement is at most that sum, bounding the difference of the probabilities of every event.

**PROVED · Linear samples.** For any $W_n$ put
$$
 Y=\sum_{s\in W_n} I_s,\qquad
 a_n=\sum_{s\in W_n} f_s,\quad b_n=\sum_{s\in W_n} f_s h_s,\quad
 q_n=E(h_s\mathbf1_{s\in W_n})_s .
$$
Here $E$ is the incidence matrix on the full board. Let $M_0=H-EE^\top$ on $\mathcal U$ with $H$ as in Section 10.1. Then for every fixed real $t$,
$$
 \log\mathbb E\exp(t(Y-a_n)/\sqrt n)
     =\frac{t^2}{2n}
          \left(b_n-q_n^\top M_0^{-1}q_n\right)+o(1) .
\tag{B.25}
$$
Use (B.19) with no requirements or deletions and $\chi_s=\theta\mathbf1_{s\in W_n}$, $\theta=t/\sqrt n$. At $w=0$ the change in the log objective is
$$
       \sum_{s\in W_n}\log(1-f_s+e^\theta f_s)
                     =\theta a_n+\theta^2 b_n/2+O(n|\theta|^3)
$$
since all third derivatives are bounded uniformly for $|\theta|\le1$. This follows by differentiating the log with denominator at least $e^{-1}$. The positive entries on a selected label at zero are multiplied by $e^\theta/(1-f_s+e^\theta f_s)=1+\theta h_s+O(\theta^2)$. Hence $e=\theta q_n+O_2(\sqrt n\,\theta^2)$ by unit line sums. The Hessian in (B.20) differs in norm from $M_0$ by $O(|\theta|)$, using the relative changes and bounded absolute row and column sums as in Section B.8. The inverses differ by the same order, and $\|q_n\|_2\le\sqrt{2n}$. Subtraction of the unweighted formula in (B.19) proves (B.25).

For independent indicators the centered log moment is $t^2 b_n/(2n)+o(1)$ by the same scalar expansion. This holds also for the continuum parameters with the same centering $a_n$, since both the mean and the sum of the variances change by $O(1)$ by (26). But
$$
                  q_n^\top M_0^{-1}q_n\ge b_n^2/n .
$$
Both halves of $q_n$ sum to $b_n$. Thus $\|q_n\|_2^2\ge2b_n^2/n$, and $M_0\le H\le2I$. When $d\ge c n$ for some $c>0$, at least $c n/2$ selected labels lie away from the two ends by a fixed positive scaled distance, for example $c/8$ for all large $n$. On that closed interior interval $Tg_*>0$ by positivity of the density. Continuity, (26) and (33) give $b_n/n$ bounded below by a positive constant.

It follows at $t=1$ that the two exponential moments themselves differ by at least a positive constant for large $n$ along this subsequence, since both logarithms are bounded and their difference stays positive in the independent law. The second moments are bounded by the same formulas at $t=2$. Truncate the positive test $e^{(Y-a_n)/\sqrt n}$ at a fixed level $K$. The decrease in either expectation is at most its second moment divided by $K$, so a sufficiently large fixed $K$ preserves a positive gap. The expectation difference of any test in $[0,K]$ is at most $K$ times the total variation by separating positive and negative point differences. The latter distance is therefore bounded below on this subsequence. If $d/n$ fails to tend to zero there is such a subsequence, proving necessity in (B.11).

**PROVED · A check on the global constraint.** At $W_n=S_n$, the sum $Y$ is exactly $n$. In (B.25), $M_0({\bf1},{\bf1})/2=q_n$ since $H({\bf1},{\bf1})/2=({\bf1},{\bf1})$ and $E^\top({\bf1},{\bf1})/2=(f_s)_s$. Thus the quadratic term is exactly zero. At the other extreme, a one-sided upper bound on the typical likelihood ratio in (B.23) alone would allow positive mass to move to rare outcomes. The independent second moment (B.24) rules this out.

**PROVED · The actual one-label probabilities.** The equivalence (B.11) also holds with **the true marginals** $p_s^*=\Pr(I_s=1)$. In fact on the entire set of labels,
$$
       \sum_{s:f_s>0}\frac{(p_s^*-f_s)^2}{f_s}=o(1).
\tag{B.26}
$$
Let $a_s=(p_s^*-f_s)/f_s$ on positive labels and zero otherwise. By summing the uniform relative estimate (B.1) for individual cells of a score we get $\max_s |a_s|=o(1)$. This alone would not imply (B.26). Suppose the square root $D$ of the sum in (B.26) is bounded below by a positive constant along a subsequence. Put $v_s=a_s/D$. For each fixed $t>0$ apply (B.19) with $\chi_s=t v_s$, no prescriptions or deletions. Using the value at zero to bound the minimum gives
$$
 \begin{aligned}
 tD
 &\le \log\mathbb E\exp\!\left(t\sum_s v_s(I_s-f_s)\right)\\
 &\le \sum_s\{\log(1+f_s(e^{t v_s}-1))-t v_s f_s\}+o(1)
 \le \tfrac12 t^2 e^{t\max |v_s|}+o(1).
 \end{aligned}
$$
The first inequality uses convexity of the exponential. The last uses $\log(1+y)\le y$, the second-order exponential remainder and $\sum f_s v_s^2=1$. As $\max|v_s|\to0$, this implies $\limsup D\le t/2$ on the subsequence for every fixed $t>0$, a contradiction.

Under the independent fitted law the product of the one-label probability ratios for the independent true-marginal law has mean one and second moment
$$
           \prod_{s:f_s>0}
             \left(1+\frac{(p_s^*-f_s)^2}{f_s h_s}\right)=1+o(1).
$$
Indeed each factor is $(p_s^*)^2/f_s+(1-p_s^*)^2/h_s$, and the product bound follows from (B.26), $h_s\ge1-\alpha$ and $1+x\le e^x$. By Cauchy–Schwarz the mean absolute difference of the ratio from 1 is $o(1)$, which bounds twice the total variation. Restricting to fewer labels cannot increase total variation, since any event of the projection is an event of the full family. This proves the assertion by the triangle inequality.

### B.10. A quadratic correction for prescribed events

**PROVED · Joint event.** Prescribe $r$ cells $\mathcal T$ in distinct rows $I$ and columns $J$, with distinct labels $S(\mathcal T)$. Also prescribe vacant labels $W_-$ and occupied labels $W_+$, disjoint from each other and from $S(\mathcal T)$. Only $W_+$ must stay a fixed positive scaled distance from the ends of the score interval. Let $d=r+|W_-|+|W_+|=o(n)$ and write
$$
 \begin{aligned}
 W_0&=W_-\cup S(\mathcal T),\qquad W_1=W_+,\qquad
                      U=S_n\setminus(W_0\cup W_1),\\
 \tau_s&=\sum_{\substack{2j-i=s\\i\in I\,\mathrm{or}\,j\in J}}p_{ij},
 & B&=\prod_{(i,j)\in\mathcal T}p_{ij}
                       \prod_{s\in W_-}h_s\prod_{s\in W_+}f_s .
 \end{aligned}
$$
Use $e,M$ of (B.19) after deleting $I,J$, with these $W_0,W_1$, no extra forbidden cells and $\chi_s=0$. For the probability $P_{\rm spec}$ of all prescriptions together,
$$
 \begin{aligned}
 \log(P_{\rm spec}/B)
  ={}&\sum_{i\in I,\ j\in J} p_{ij}
     +\sum_{s\in W_0}\tau_s
     +\sum_{s\in W_1}(1-1/f_s)\tau_s\\
     &-\tfrac12\sum_{s\in U}\tau_s^2
       -\tfrac12 e^\top M^{-1}e
       +O(d^3/n^2)+o(1).
 \end{aligned}
\tag{B.27}
$$
All displayed correction terms are $O(d^2/n)$. Thus for $d=o(\sqrt n)$ we have the uniform relative estimate $P_{\rm spec}=(1+o(1))B$. With $d=o(n^{2/3})$ the displayed terms together give the log ratio up to $o(1)$. For the full sublinear range, the first line of (B.19) itself gives relative error $o(1)$ in the event probability by using the exact minimum.

To prove this, observe that prescribing the cells deletes their rows and columns and requires their labels vacant on the remaining board. Each label in $W_1$ has at least $c n$ cells there for some fixed $c>0$ for all large $n$, since $T1$ is positive on the specified compact interval and at most $2r$ cells per label are deleted. Also $f_s$ has a common positive lower bound on $W_1$. Thus (B.18) holds with $\epsilon=O(d/n)$. In (B.19) the log response uses $\|e\|_2^2=O(d^2/n)$ by the sup bound. At zero the score argument on the remaining board is $(f_s-\tau_s)/h_s$. Subtract the original formula for $\log a(n)$ and then $\log B$. On free labels the ratio of score factors is $1-\tau_s$, on required occupations it is $1-\tau_s/f_s$ after extracting $f_s$, and on $W_0$ it is $h_s$, already extracted. The row and column logs of deleted indices cancel those in the prescribed $p_{ij}$. All factorials and powers outside the score terms give
$$
       \log\big(n^r/(n)_r\big)+r-m\log(m/n)=2r+O(r/n).
$$
Indeed the log on the left is the left endpoint sum of $-\log(1-x/n)$ on $[0,r]$ with unit mesh. Its integral is $r+m\log(m/n)$ and monotonicity bounds the error by $-\log(m/n)=O(r/n)$.

Expand the free logs through degree two and the required-occupation logs through degree one. Since $\max_s\tau_s=O(r/n)$, geometric expansion of the derivative bounds the total remainders by $O(n(r/n)^3+d(r/n)^2)$. Finally $\sum_s\tau_s=2r-\sum_{I\times J}p_{ij}$ by unit marginals and inclusion-exclusion. Substitution proves (B.27), absorbing the scalar $O(r/n)$ into $o(1)$. All estimates are uniform in the listed indices.

**PROVED · Labels alone.** When $r=0$, use
$$
 z_s=\begin{cases}
       -1&s\in W_-,\\
       1/f_s-1&s\in W_+,\\
       0&\text{otherwise}.
       \end{cases}
$$
Then
$$
        \log(P_{\rm spec}/B)
              =-\tfrac12 z^\top E^\top M_0^{-1} E z
                             +O(d^3/n^2)+o(1).
\tag{B.28}
$$
Here $e=Ez$ and $M$ can be replaced by $M_0$ because their difference has norm $O(d/n)$. Indeed the change of marginal diagonal and off-diagonal matrix in (B.20) has absolute row sums $O(d/n)$. In the incidence products only the $d$ columns for the prescriptions change, each with entries $O(1/n)$ and sum at most 2 both before and after. Thus the difference of the products has the same row bound. Symmetry gives the norm bound, hence the inverse difference bound, and $\|e\|_2^2=O(d^2/n)$ gives the stated error.

Take just $d$ vacancies on any fixed closed interior interval of positive length, with $d\to\infty$, $d=o(n)$. Each $f_s$ is bounded below by a common $c>0$. Both halves of $Ez$ sum to $-\sum_{W_-} f_s$, so as in (B.25)
$$
          z^\top E^\top M_0^{-1}Ez\ge c^2 d^2/n .
$$
This proves the failure of uniform relative approximation at $d=\lfloor\sqrt n\rfloor$. For $d/\sqrt n\to\infty$ the ratio here tends to zero. One may replace the fitted vacancy probabilities in this comparison by the continuum ones since the bounded log derivative on the vacancy range and (26) change their log product by $O(d/n)$.

**PROVED · Cells alone can have the opposite sign.** Use the first $r$ rows and last $r$ columns with the values in decreasing order. Their scores decrease strictly and the smallest is $2(n-r)-(r-1)$, greater than every score possible in the remaining rectangle. Removing the prescribed block leaves exactly $a(n-r)$ completions because reindexing the remaining rows shifts all the scores by a constant. Hence, for $r=o(n)$,
$$
 P_{\rm spec}=\frac{a(n-r)}{a(n)}
            =(1+o(1))\frac{\rho^{-r}}{(n)_r}
$$
by (49). On the other hand $B\le(\rho^{-1}/n)^r \exp(O(r/n))$ by (26), (21a) and the maximum proved in Section 21.3. Thus
$$
            \log(P_{\rm spec}/B)\ge r(r-1)/(2n)+o(1)
$$
using $-\log(1-j/n)\ge j/n$. This too loses relative independence at $\lfloor\sqrt n\rfloor$.

**PROVED · Stress test.** There is no contradiction between (B.11) and the two different signs here. Total variation bounds absolute probability differences and can ignore outcomes of vanishing total probability. The log correction for an individual rare outcome retains the loss from fitting the remaining marginals and, for fixed cells, the effect of the deleted rows and columns. Even for $r$ of order $\sqrt n$, keeping just the fitted determinant and omitting the cost of refitting in (B.19) would give an incorrect prediction for central vacancies.
