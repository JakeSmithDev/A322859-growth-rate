## 38. The largest summand in the parity decomposition

### 38.1. Alternation and the limiting maximum

**PROVED · Theorem.** Write $S_0=\{0,2,\ldots,2k-2\}$, and use $W,D,\delta$ and the two probability laws of Section 37. For even sizes,
$$
 \lim_{k\to\infty}\frac{\max_S F(S)F(S^c)}{a(k)^2}=1,\qquad
 \lim_{k\to\infty}\max_S\frac{\mathbb V(S)}{\mathbb U(S)}=C .
\tag{275}
$$
In fact a sequence attains the first limit, in the sense $F(S)F(S^c)/a(k)^2\to1$, exactly when
$$
 W\longrightarrow0,\qquad
       \min(|S\mathbin{\triangle}S_0|,|S\mathbin{\triangle} S_0^c|)=o(k).
\tag{276}
$$
Here $\triangle$ is symmetric difference. These are separate restrictions, one on the accumulated imbalance, the other on actual membership. Alternating values give $F(S_0)=F(S_0^c)=a(k)$ exactly. Indeed writing a value as $2j$ or $2j+1$ reduces the forbidden equality to equality of $2j-i$ on $k$ values.

**PROVED · Splitting the incidence matrix.** We first work along an arbitrary sequence with $D\to0$ and $k\to\infty$. In the matrices in (270) use rank order $l$ for the columns. Then
$$
          |y_{j_l}-x_l|\le D/2+1/(4k),
$$
since $\sum_{j<j_l}\delta_j=2l-j_l$. In this section indices of $k$ rows or column ranks run from 0 to $k-1$ and indices of scores run from $-k$ to $2k-1$. Preserve the notation $g_{ij}=g_*(x_i,y_j)$ with an actual value $j$, and define matrices independent of the choice of set by
$$
 \begin{aligned}
 P^\circ_{il}&=k^{-1}g_*(x_i,x_l),\\
 T_{is}&=(2k)^{-1}g_{i,i+s}\,{\bf1}_{0\le i+s<2k},\\
 N_{ls}&=k^{-1}g_*(2x_l-s/k,x_l)\,{\bf1}_{0\le 2x_l-s/k\le1},\\
 R^\circ&=\binom{T}{N}.
 \end{aligned}
$$
Use zero when indices are out of range. Let $J$ have the same size as $R^\circ$, top block $J_{is}=T_{is}\delta_{i+s}$ and bottom block zero, with zero for the same out-of-range entries. We will compare $J$ with $T$ inside products, padding $T$ with the same lower zero block when necessary.

The optimal matrices of Section 37.2 satisfy
$$
      \|p-P^\circ\|_F=o(1),\qquad
      \|R(w_*)-R^\circ-J\|_F=o(1).
\tag{277}
$$
The first statement follows from the entry estimates preceding (270) and Lipschitz continuity. In the top block the selector of $i+s$ is $(1+\delta_{i+s})/2$. In the lower block the first argument of $g_*$ on the actual grid is $2y_{j_l}-s/k=x_{j_l-s}$ when the cell is present, and the same expression is outside the unit interval when absent. Replacing $y_{j_l}$ by $x_l$ in the arguments can change the inclusion test on at most $O(kD+1)$ scores per $l$. Other entries change by $O((D+1/k)/k)$. The Frobenius estimate follows by summing squares. This proves (277).

Put
$$
 X=\begin{pmatrix}0&P^\circ\\ (P^\circ)^\top&0\end{pmatrix}
                   +zz^\top-R^\circ(R^\circ)^\top .
$$
Every matrix just introduced except for a possible identity term has bounded Frobenius norm. We have
$$
 \|(R^\circ)^\top J\|_F+\|R^\circ J^\top\|_F+\|XJ\|_F=o(1),
                    \qquad \operatorname{tr}(R^\circ J^\top)=o(1).
\tag{278}
$$
Indeed the entries of the first two products, of $(P^\circ)^\top$ times the top block of $J$, and of $zz^\top J$ are each $O(D/k)$. To check this, each sum is over a row or score index. The sign is $\delta_{i+s}$ with exactly one of $i,s$ varying. The nonzero range is an interval, since each membership restriction is a pair of affine inequalities. The remaining factors on the interval are bounded by $K/k^2$ with successive changes at most $K/k^3$, using the same Lipschitz bounds as in (264). Any partial sum of the signs has absolute value at most $2k D$. The summation identity of Section 37.2 proves the bound, including for diagonal entries. This gives both product estimates, the trace estimate by summing the diagonal and the estimate for $XJ$ by boundedness of $R^\circ$.

**PROVED · Determinant comparison.** In (270), equations (277)–(278) give
$$
           M(w_*)+zz^\top=I+X-JJ^\top+B,\qquad
                    \|B\|_F+|\operatorname{tr} B|=o(1).
$$
For the trace errors involving (277) use $|\operatorname{tr}(UV^\top)|\le\|U\|_F\|V\|_F$ and observe that the changes to the off-diagonal blocks from $p-P^\circ$ have trace zero. The matrix on the left has a fixed positive lower eigenvalue by (268), so both $I+X-JJ^\top$ and $I+X$ do as well for all large $k$. Also $\|J\|\le\|T\|$ since $|Jv|\le T|v|$ in the top block. The row sums of $T$ are $1+O(k^{-2})$ and the column sums are $1-H_s+O(k^{-2})$ by the two midpoint estimates in Section 37.2. Hence $\|T\|\le b_0<1$ by (25) and the row and column sum bound in Section 10.1.

We use the following comparison of positive definite matrices $A,A+B$. If both have a common positive lower bound on their spectra and both differ from identity by bounded Frobenius norm, then
$$
   |\log\det(A+B)-\log\det A|
                   \le |\operatorname{tr}B|+K\|B\|_F .
$$
Indeed integrate $\operatorname{tr}((A+tB)^{-1}B)$ over $0\le t\le1$. The derivative identity follows by factoring out the current matrix and taking the coefficient of $h$ in $\det(I+hY)$, which is $\operatorname{tr}Y$ by the permutation expansion. The inverse differs from identity by $(A+tB)^{-1}(I-A-tB)$ with bounded Frobenius norm. The trace inequality gives the claim.

Apply this comparison first to drop $B$. Elimination in the two possible orders on the block matrix with diagonal blocks $I+X,I$ and off-diagonal blocks $J,J^\top$ gives
$$
 \det(I+X-JJ^\top)=\det(I+X)\det(I-J^\top(I+X)^{-1}J).
$$
In fact subtracting the multiple $J$ of the lower block row from the upper one gives the first expression by triangularity. Subtracting the multiple $J^\top(I+X)^{-1}$ of the upper block row from the lower gives the second. In the last determinant replacing $(I+X)^{-1}$ by $I$ changes the matrix by a signed $J^\top(I+X)^{-1}XJ$, of trace and Frobenius norm $o(1)$ by (278). The matrix $I-J^\top J$ has a fixed positive lower bound, so the other has one too and the same comparison applies. Lastly $\|p\|_F^2=\|P^\circ\|_F^2+o(1)$. Thus for some $\kappa_k$ independent of $S$,
$$
             \log C_S=\kappa_k+
                  \frac12\sum_{a\ge1}\frac{\operatorname{tr}((J^\top J)^a)}a+o(1).
\tag{279}
$$
Here $\kappa_k=-\|P^\circ\|_F^2/2+\tfrac12\log 2-\tfrac12\log\det(I+X)$. The tails are uniformly summable since each trace is at most $b_0^{2a-2}\|J\|_F^2$.

For $S_0$ the sign factors as $(-1)^i(-1)^s$, so all traces in (279) equal the corresponding traces with $T$. Moreover $C_{S_0}\to C$. Indeed $D=1/k$, $W=1/k$ and $U=0$ for this set, the last by the equality $B(1-y)=B(y)$ and opposite signs at reflected positions. Apply (265), (269), (270) and $L(S_0)=P_k$. The trace with $a=1$ has this same value for every $S$. For $a\ge2$ each term of the expanded trace is the term with $T$ times a sign, so
$$
 \log C_S=\log C-\tfrac12\mathcal E(S)+o(1),\qquad
 \mathcal E(S)=\sum_{a\ge2}
   \frac{\operatorname{tr}((T^\top T)^a)-\operatorname{tr}((J^\top J)^a)}a\ge0 .
\tag{280}
$$
Complementation leaves $\mathcal E$ unchanged. In this comparison all $o(1)$ errors tend to zero along each sequence with $D\to0$.

**PROVED · Consequences.** Combining (265), (269), (270) and (280) on both sets, the log of $F(S)F(S^c)/a(k)^2$ is between
$$
           -K W-\mathcal E(S)+o(1)
       \quad\text{and}\quad
           -c W-\mathcal E(S)+o(1)
\tag{281}
$$
for such sequences. Any sequence with this ratio bounded away from zero has $W=O(1)$ by (263) and (49), hence $D\to0$ by (264). The alternating choice has ratio 1 exactly. Apply (281) to a maximizing sequence to prove the first part of (275). Multiplying the first ratio by $P_k^2/P_{2k}\to C$ gives the second part. By the same reasoning a sequence has ratio tending to one exactly when $W\to0$ and $\mathcal E(S)\to0$. We next identify the second condition in terms of subsets.

### 38.2. Recognizing asymptotic equality

**PROVED.** Suppose first that $\delta_j$ agrees with some $\pm(-1)^j$ except at $o(k)$ positions. Each exceptional position touches at most $k$ entries of $J$, so its difference from the corresponding signed alternating matrix has squared Frobenius norm $O(o(k)/k)=o(1)$. For each fixed power in (280), telescope the factors, bound the changed factor and any second factor in Frobenius norm and all remaining factors in operator norm. This gives a trace difference $o(1)$. The common bound on the tails in (279) proves $\mathcal E(S)\to0$.

For the converse let $a_h,b_h$ count the two signs $+1,-1$ of $\delta_j\delta_{j+h}$ over $0\le j<2k-h$. The trace difference at power two in (280) is at least
$$
           \frac{c_0}{k^4}\sum_{h=1}^{k-1}(k-h)a_h b_h
\tag{282}
$$
for some $c_0>0$. To see this take two distinct rows $i,i+h$ and score indices $s,t$. With $j=i+s$ and $j'=i+t$, the product of the four signs is negative precisely when the two length-$h$ products at $j,j'$ have opposite signs. Each contributes twice the product of four entries of $T$ to the trace difference. Each such entry is at least $\min g_* /(2k)$. The choice of $i$ has $k-h$ possibilities, and already fixing the order of the signs gives $a_h b_h$ possibilities for $j,j'$, with both score indices in range. This proves (282).

If $\mathcal E(S)\to0$, then
$$
           \sum_{h=1}^{\lfloor k/2\rfloor}\min(a_h,b_h)=o(k^2),
$$
since $k-h\ge k/2$ and $\max(a_h,b_h)\ge 3k/4$ there. Choose $\epsilon_k\to0$ so that for all but $o(k)$ such $h$ the smaller count is at most $\epsilon_k k$, for instance the square root of the displayed sum divided by $k$, plus $1/k$. Call these $h$ good and denote the majority sign by $\tau_h$. For each $1\le r\le\lfloor k/4\rfloor$, choose $h$ such that both $h$ and $h+r$ are good. There are at least $\lfloor k/2\rfloor-\lfloor k/4\rfloor$ candidate indices and at most twice the number of bad ones are forbidden.

For $0\le j<2k-h-r$ compare $\delta_j$ and $\delta_{j+r}$ to $\delta_{j+r+h}$. For $h\le j<2k-r$ compare both to $\delta_{j-h}$. These ranges cover all admissible starts, and the products differ from $\sigma_r=\tau_h\tau_{h+r}$ at most $4\epsilon_k k$ times by adding the four possible error counts. For $r,t\ge1$ with $r+t\le\lfloor k/4\rfloor$, choose a start for which all three comparisons at $(j,j+r),(j+r,j+r+t),(j,j+r+t)$ hold. Such a start exists since fewer than $2k-r-t$ fail for large $k$. Thus $\sigma_{r+t}=\sigma_r\sigma_t$, and by induction $\sigma_r=\sigma_1^r$ throughout this range.

Now the signs $d_j=\delta_j\sigma_1^j$ disagree on only $o(k^2)$ pairs at distances at most $\lfloor k/4\rfloor$, by summing the preceding bounds. Divide the $2k$ indices into 20 consecutive blocks with sizes differing by at most one. The union of any two consecutive blocks has diameter at most $\lfloor k/4\rfloor$ for all large $k$. If its counts of the two signs are $a,b$, then $ab=o(k^2)$ and $a+b$ is at least a fixed positive multiple of $k$. Thus all but $o(k)$ of its signs coincide. Overlapping unions have the same majority since their common block has size at least a fixed multiple of $k$. There are a fixed number of unions, so $d_j$ is constant except at $o(k)$ indices. The possibility $\sigma_1=1$ is excluded by $\sum_j\delta_j=0$. This proves necessity of the second condition of (276) and completes the theorem.

**PROVED · Stress test.** The condition $W\to0$ alone would miss a determinant loss. For even $k$, take adjacent pairs of values and select the first member of each of the first $k/2$ pairs and the second member of each remaining pair. Then $W=1/k$, but the distance to either alternating mask is $k$. Conversely, take $k$ a multiple of four, start with $S_0$, remove the first $\lfloor\sqrt k\rfloor$ selected values and insert the last $\lfloor\sqrt k\rfloor$ unselected values. Only $o(k)$ memberships change. For every prefix ending between the affected ranges, $k v_l$ is decreased by $2\lfloor\sqrt k\rfloor$ from its value 0 or 1 for $S_0$. Thus $W$ stays bounded below by a positive constant. These examples also explain the separate uses of the label sums in (264) and the signed rectangles in (282).
