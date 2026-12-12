### 41.3. A finite comparison at the edge of a consecutive set

**PROVED · The slope.** From now on write $A=B$ for the ordinary diagonal factors with equal log means, and $H$ for their vacancy, extended by 1 off $[-1,1]$. These conventions are possible because exchanging coordinates and negating the label preserves the problem, the solution is unique in this normalization and $H$ is even by Section 13.4. Define
$$
 \begin{aligned}
 B^\sharp(y)&=\left(\int_0^1 A(x)H(y-x)\,dx\right)^{-1},
                      \qquad y\in\mathbb R,\\
 \sigma&=(\log B^\sharp)'(0)=A(0)\int_0^1 A(x)H'(x)\,dx>0 .
 \end{aligned}
\tag{381}
$$
In particular $B^\sharp$ restricts to $A$ on $[0,1]$. It is symmetric about $1/2$, strictly increasing on $[-1,1/2]$, and constant to the left of $-1$. Indeed the denominator is $\int A$ less the convolution of the zero extension of $A$ and $1-H$. Use the strict convolution comparison of Section 13.4 with radii $1/2,1$ and with $1-H$ strictly decreasing on $[0,1]$.

For the derivative one may use the $L^2$ limit of the dyadic slopes of $H$ on $[-1,1]$ from Section 7.4, zero outside that interval. This is the meaning of $H'$ in (381). The limit is odd, nonnegative on $[0,1]$, and integrates on any subinterval to the increment of $H$, by passing to the limit for the piecewise affine interpolants. The function $\int A(x)H'(y-x)\,dx$ is continuous in $y$. Indeed translate the zero extension of $A$ under this integral, whose $L^2$ change tends to zero by its Lipschitz bound on the common part and boundedness on the end strips, then use Cauchy–Schwarz. Integrating the resulting continuous function over an interval of $y$ gives the increment of the denominator of $B^\sharp$, by the increment identity and integration first in $y$. This proves continuous differentiability and (381) by oddness at zero. The integral is at least $(\min A)(H(1)-H(0))>0$.

**PROVED · Geometry of a small displacement.** Work along an arbitrary sequence with $0<D=D(S)=o(k^2)$. Subtract the median $j_h-h$ from all selected values, where $h=\lfloor k/2\rfloor$, translating the scores without changing $F$. Continue to write $S,j_i$ for the translated set and list. We have $j_h=h$, $j_i\le i$ on the left and $j_i\ge i$ on the right, by distinctness and order. Put $I=\{0,\ldots,k-1\}$. Pair the holes $v\in I\setminus S$ on the left with the extras $w\in S$ below 0, and the holes on the right with the extras at or above $k$, arbitrarily on each side. The numbers match since both sets have $h$ values below $h$ and contain $h$. If the counts of pairs are $r_-,r_+$ and $r=r_-+r_+$ then
$$
 \sum_{(v,w)}|v-w|=D,\qquad
 D\ge r_-^2+r_+^2\ge r^2/2,\qquad r=o(k).
\tag{382}
$$
The sum on each side is the absolute difference of the sums of all values on that side, since the common values cancel and all displacements have one sign. This also proves equality with the median cost. For $r_-$ pairs the least possible sum is attained by the $r_-$ closest positions on either side of 0, at total distance $r_-^2$, and the same holds at the other boundary.

**PROVED · Price of a replacement.** Use the exact fitted factors $A_i^0=B_i^0,h_s^0$ on $I$ with equal log means. The equality of the row and column factors follows by the same symmetry, since (268) is strictly positive on the subspace of equal means. Use $h_s^0=1$ off the actual score range. Write
$$
 x_i=(i+1/2)/k,\qquad y_v=(v+1/2)/k,\qquad
 B_v^0=\left(\frac1k\sum_{i\in I}A_i^0 h_{v-i}^0\right)^{-1}
$$
also for every outside column needed. Uniformly on $i\in I$, $-2k\le v\le3k$ and $-4k\le s<4k$,
$$
 A_i^0=A(x_i)+o(1/k),\quad h_s^0=H(s/k)+o(1/k),\quad
 B_v^0=B^\sharp(y_v)+o(1/k).
\tag{383}
$$
Here and below we can pad to this label interval since the translated lists lie in $[-k-1,2k]$. For (383) sample $A=B$ first. At score $s$ the clipped interval for $x$ has endpoints on the mesh $1/k$, and the sum for $T(AB)$ is its midpoint sum. The piecewise affine approximation in variation of Section 7.4 gives $o(1/k)$ uniformly over those intervals and translations of the second factor. Indeed the product variation estimate holds on every clipped interval and the number and slopes of polynomial pieces of the approximating slices have fixed bounds. The reciprocal for the vacancy preserves this error. Each marginal has the same uniform error by the identical product estimate for the translated $H$, since $x_i+s/k=y_{i+s}$. The inverse and contraction estimate following (268) now gives log corrections $o(1/k)$. Its hypotheses hold since the sampled entries times $k$ are bounded above and bounded away from zero and each section sum of the sampled product divided by $k$ is bounded. This gives the first two estimates. The last follows from the same midpoint bound with $y_v$ anywhere in the stated range, using the Lipschitz extension of $H$.

It follows that
$$
 T_S=\sum_{(v,w)}(\log B_v^0-\log B_w^0)
 \quad\text{satisfies}\quad
 c_2D/k\le T_S\le C_2D/k
\tag{384}
$$
for fixed positive constants. On the left, $y_v\in[0,1/2]$ and $y_w\le0$. The divided difference of $\log B^\sharp$ between them has a positive lower bound by strict increase up to $1/2$ from $-1$, constancy further out, compactness, and the positive limit $\sigma$ at the only possible meeting point 0. On the right reflect about $1/2$. The upper bound is Lipschitz continuity. The errors $o(1/k)$ in each difference are absorbed since $|v-w|\ge1$. If $D$ stays bounded then all pairs are within $D$ steps of an endpoint, so
$$
                         T_S=\sigma D/k+o(1/k).
\tag{385}
$$

### 41.4. Comparing the minima of the two finite objectives

**PROVED.** Write $\mathcal J_*(S)$ for the minimum of the unnormalized objective in Section 37.2. Then
$$
 \begin{aligned}
 \mathcal J_*(S)-\mathcal J_*(I)
   &= T_S+O\!\left(\frac{rD}{k^2}+\frac{D^2}{k^3}\right)\\
   &= T_S+o(D/k).
 \end{aligned}
\tag{386}
$$
At first use $A_i^0,B_v^0$ for every selected column. Let $c^0_s$ and $c^S_s$ be the section sums of $A_i^0 B_v^0/k$ on $I$ and $S$, and put $\delta_s=c^S_s-c_s^0$. Then
$$
 \max_s|\delta_s|=O(r/k),\qquad
 \sum_s|\delta_s|=O(D/k),\qquad
 \sum_s h_s^0\delta_s=0 .
\tag{387}
$$
Each changed column contributes at most one bounded term divided by $k$ at a score, giving the first bound. For a pair $(v,w)$ translate the interval of scores $v-i$ to $w-i$. At most $2|v-w|$ labels belong to only one interval. On their overlap $A^0_{v-s}$ and $A^0_{w-s}$ differ by $O(|v-w|/k)$ by (383) and Lipschitz continuity. The two column factors have the same bound on their difference. This gives $O(|v-w|/k)$ in the absolute sum for this pair including the unmatched labels. Summing proves the second assertion. For the equality, the extended column equation gives a weighted sum exactly 1 for each column, new or old.

In $\mathcal J_S$ the changes to the two log-factor sums contribute exactly $T_S$. The first derivative in the score log term is $h_s^0$ at $c_s^0$. Thus by (387) the total change to that term is bounded by $\tfrac12\sum_s\delta_s^2=O(rD/k^2)$ using the second derivative bound 1. To estimate the cost of refitting, first retain the old vacancy. With it every column marginal is 1. For each row, changing $v$ to $w$ costs $O(|v-w|/k^2)$ by (383) for the column and vacancy factors and the initial divisor $k$. This gives a row error $O(D/k^2)$. The change to $(1+c_s^S)^{-1}$ is at most $|\delta_s|$, so the additional error in each row or column is $O(D/k^2)$ as well by distinctness and the absolute sum estimate.

The proof at (268)–(269) applies with this residual in place of (267). Indeed the factors and reciprocals are uniformly bounded at the trial, so the entry, section and inverse bounds there hold. The gradient has equal row and column totals. Take increments in the equal-mean subspace regardless of the mean of the initial pair. We obtain exact log-factor increments of sup norm $O(D/k^2)$, and the drop in objective is bounded by $2k$ times the product of the sup norms of the initial gradient and the increment, by convexity. This is $O(D^2/k^3)$, proving (386).

For subsequent use let $p,h$ denote the exact entries and vacancies on $S$ and $p^0,h^0$ the old ones. We have
$$
 \begin{aligned}
 \|h-h^0\|_\infty&=O(r/k),\qquad \sum_s|h_s-h_s^0|=O(D/k),\\
 |p_{iv}-p^0_{iv}|&\le (K/k)(D/k^2+|\delta_{v-i}|)
                   \qquad(v\in I\cap S).
 \end{aligned}
\tag{388}
$$
These follow by the reciprocal formula, (387) and the log-increment bound. In the first estimate $D=O(kr)$ by the range of the pairs. In particular (57) gives the same fixed bound $\alpha=0.735$ on score occupancies for all sufficiently large $k$ along this sequence.

### 41.5. The determinant does not charge for one short shift to first order

**PROVED.** With $C_S,C_I$ defined by (270),
$$
                 \log C_S-\log C_I=o(D/k).
\tag{389}
$$
Identify columns on the two lists by matching common values and using the pairs of (382) otherwise. Let $E$ have the incidence entries of $p$ against the common padded label list, as in Section 10. Use the symmetric matrix
$$
 I_{\rm mat}+K=
 \begin{pmatrix}
 I_{\rm mat}+
   \begin{pmatrix}0&p\\p^\top&0\end{pmatrix}+zz^\top&E\\
 E^\top&I_{\rm mat}
 \end{pmatrix},\qquad z=({\bf1},-{\bf1})/\sqrt{2k}.
$$
Here $I_{\rm mat}$ denotes an identity of the indicated size. Subtracting the bottom block of rows times $E$ from the top block gives the determinant in (270). This matrix and its baseline version have fixed positive lower eigenvalue bounds. Indeed at a vector $(u,v)$ their forms equal the sum of the form with matrix $M+zz^\top$ from (268) at $u$, and $\|v+E^\top u\|_2^2$. The former bounds a positive constant times $\|u\|_2^2$ by (268) and the gauge direction. Since $E$ has bounded Frobenius norm, $\|v\|_2^2\le2\|v+E^\top u\|_2^2+O(\|u\|_2^2)$, proving the assertion. The same lower bound holds on the entire segment $I_{\rm mat}+K_t$ between the two.

Let $\Delta=K_1-K_0$ with 0 the baseline. The diagonal does not change. Differentiating the determinant by multilinearity in columns gives its derivative divided by its value as $\operatorname{tr}((I_{\rm mat}+K_t)^{-1}\Delta)$, since factoring out the current matrix from each differentiated determinant leaves the identity with just one column changed. Applying the exact inverse identity $ (I_{\rm mat}+K_t)^{-1}=I_{\rm mat}-K_t+T_t$, where $T_t=K_t(I_{\rm mat}+K_t)^{-1}K_t$, gives
$$
 \log\frac{\det(I_{\rm mat}+K_1)}{\det(I_{\rm mat}+K_0)}
  =-\tfrac12\operatorname{tr}(K_1^2-K_0^2)
          +\int_0^1\operatorname{tr}(T_t\Delta)\,dt .
\tag{390}
$$
The $T_t$ entries are uniformly $O(1/k)$ by the $O(k^{-1/2})$ row and column norms of $K_t$ and the inverse bound. Also
$$
 \operatorname{tr}K^2=6\|p\|_F^2-1 .
$$
In fact $E$ uses each entry twice, the leading off-diagonal pair uses it twice, the gauge projection has squared norm 1, and the cross term with that pair of blocks is $-2$ by unit marginals.

For the general comparison, summing the entry differences in (388) over common columns gives $O(D/k)$, using at most $k$ entries for each score. The $r$ moved columns have total absolute weight $r$ on each board. Each physical entry contributes a fixed number of matrix entries, so
$$
 \sum_{a,b}|\Delta_{ab}|=O(r),\qquad
 \big|\|p\|_F^2-\|p^0\|_F^2\big|=O(r/k).
$$
For the norm difference use the uniform $O(1/k)$ size of the entries. These bounds and (390) prove (389) whenever $D\to\infty$ by $r\le\sqrt{2D}$.

Suppose next that $D$ is bounded. The matched $p$ matrices now differ in absolute sum by $O(1/k)$. The common columns have this bound already, and for a pair $(v,w)$ the matched entries in any physical row differ by $O(1/k^2)$. This uses (383), (388) and the bounded displacement, since $h^0_{w-i}-h^0_{v-i}=O(1/k)$. Hence the squared norm difference is $O(1/k^2)$. In the column-score incidence block the same $O(1/k)$ absolute sum bound holds. For each moved column compare at a common score using the two row indices $v-s,w-s$. They differ by a bounded number of steps, so the entry difference is $O(1/k^2)$ by (383), (388) and the log-increment bound. The unmatched score intervals cost $O(1/k)$ by their bounded total length. All these parts of $\Delta$ contribute $O(1/k^2)$ to the integral in (390).

In the row-score block the common columns still cost only $O(1/k^2)$ in the integral. The unmatched edges can cost $O(1/k)$ by absolute values alone. For each moved column and row $i$ we must compare the removed entry against score $v-i$ and the inserted one against score $w-i$. Their weights differ by $O(1/k^2)$ as above. For $|s-s'|$ bounded we have
$$
 \|(K_t)_{\cdot s}-(K_t)_{\cdot s'}\|_2=O(1/k)
      \quad\Longrightarrow\quad
 |(T_t)_{is}-(T_t)_{is'}|=O(k^{-3/2}).
$$
Here the columns are label columns. At either end of the segment, among row indices the membership of $i+s$ and $i+s'$ differs at a bounded number of indices. This follows from the bounded shift of an interval modified in at most $2r$ places. Among column indices the membership of the row $v-s$ or $v-s'$ also differs at only a bounded number of indices. For these exceptions use the bound $O(1/k)$ on entries. On either common support the weights differ by $O(1/k^2)$ by (383), (388) and the small increments. This gives the asserted Euclidean bound at both ends and then throughout by convexity of the norm. Multiplying by the inverse and a row of $K_t$ proves the implication.

Consequently the contribution in the trace from each removed and inserted pair at such a row is $O(k^{-3}+k^{-5/2})$, including the transposed positions. There are $O(k)$ pairs. This is $o(1/k)$ after summation, proving (389) for bounded positive $D$ by (390). The two cases exhaust the comparison by subsequences.

### 41.6. Stability under the ordinary diagonal moment bounds

**PROVED.** We claim, for the same sequences as in Section 41.3,
$$
  \log\frac{F(S)}{k!}
     =\mathcal J_*(S)+\log C_S+\frac{\gamma_{11}}k+o(1/k),
\tag{391}
$$
where $\gamma_{11}$ is the same counting correction as on $I$ in Section 22.2, the analogue of the third line of (75). Here we check the hypotheses of the comparison proof of (299), since neither its unmodified occupancy bound nor its even-column baseline applies here.

* The rectangular approximation of $kp$ uses the continuous positive function $A(x)B^\sharp(y)H(y-x)$ on a fixed compact rectangle, at the physical coordinates $x_i,y_v$. Equations (383), (387), (388) and the refitting bound give uniform $o(1)$ error. The entries are bounded above and below away from zero after scaling, so the gap in (33) holds. Use the circulant on $8k$ labels, with the row and column lists separately distinct modulo $8k$ and actual differences in $[-4k,4k)$. Unused labels have zero incidence and can carry independent variables. These facts give the Fourier estimates and rectangle bound of Section 37.2. The number of frequencies remains a fixed multiple of $k$.
* Use the variables of Section 14.2. They have the same analytic moments, fixed bound 7 on $|\xi|$ and (58). By (388) the score bound is $\alpha=0.735$. Thus $p'\alpha<37/50$ and $\kappa q\alpha<1$ for some fixed $p',q>1$, where $\kappa=27/20$. The exceptional-event estimate (40) follows by the disk argument of Section 14.3 with this $p'$. The smaller event in (88)–(89) has complement of probability smaller than any fixed inverse power by the same Fourier and bounded-sum estimates as in Section 38.7, using the exact $h_s$ in the Fourier sums. Keep the larger-event indicator of (60) on the polynomial side of (93). Equation (59) and the two Gaussian restrictions of Section 14.3 still apply by the gap, entry bounds, $O(k)$ labels and this $\alpha$. Thus (60) with exponent $q$ suffices for Hölder on the part between the two events even with fixed polynomial factors in $k$. As checked in Section 22.2, each fixed insertion in (94) costs only a bounded factor on the angle side, and the same holds on the Gaussian side since $|\psi_{X^j}|\le 1+j$. The error with the larger-event indicator is exponentially small. Thus (96)–(99) use the unrestricted analytic moments also here.
* On common indices the scaled entries of $p$ differ by $o(1)$ by (388). In the deterministic kernel comparison of Section 38.7 each internal column not common to both lists costs an $O(r/k)$ fraction, and each score has at most $2r$ row-incidence exceptions $i+s\in I\mathbin{\triangle} S$. The geometric tails there require only the common operator gaps, in particular $\|D_{\rm mat}\|\le\alpha<1$ for the matrix in (44). Hence the comparisons for the scaled inverse kernels, diagonal entries and fixed trace products all hold, with only the indicated exceptions for the two incidence kernels. The bound of $2k$ occurrences of any score in the off-diagonal blocks is unchanged. These are exactly the estimates used there for (85)–(93).
* In both sums the raw forms are now $j-i$ with no change of variables. Their ranks, including the tests of Section 20.3, are those for the ordinary diagonal in Section 22.2. The equalities still admit simultaneous translation of every column and every score. Therefore by the last pivot count of Section 38.7 the fraction bound for changed columns or exceptional $i+s$ among $d$ variables with rank $l$ is $O(r/k)$ relative to $k^{d-l}$. All common terms have the same scaled limits. The order-$1/k$ correction agrees, proving (391).

Subtract (391) for $I$. Together with (386) and (389) this gives
$$
        \log\{F(S)/b(k)\}=T_S+o(D/k).
\tag{392}
$$
Since $D\ge1$, the $o(1/k)$ error is absorbed. Equations (384)–(385) prove (374) and its fixed-displacement refinement when $D=o(k^2)$. To combine with the global case choose common lower and upper constants smaller and larger, respectively, than those obtained in each case. A violating sequence has a subsequence with $D/k^2$ convergent, since these ratios are bounded. A positive limit contradicts Section 41.2 and zero contradicts (392), with $D=0$ giving equality directly. This proves the comparison for all sufficiently large sizes.

**PROVED · Stress test.** The smallest possible change has a cost of order $1/k$. Deleting an edge at each row from the incidence block and inserting it elsewhere has an absolute sum of order 1, large enough for the determinant alone to alter this cost. Equation (390) integrates along the segment, isolating the exact quadratic term. In the remaining trace, continuity between adjacent score columns after the two matrix multiplications cancels the potential first-order effect. The comparison of (391) is needed separately since even a uniform $O(1/k)$ error in each log would leave the sign open.
