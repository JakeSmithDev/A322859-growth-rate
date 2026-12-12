### B.11. The first interactions between individual scores

**PROVED · Joint moments.** Write $C_n$ for (48), $M_0$ for the real Hessian on the gauge space of (B.25), and
$$
      J^{(n)}=nE^\top M_0^{-1}E=nD(I-D)^{-1},
          \qquad b_s=n\sum_{2j-i=s}p_{ij}^2 .
\tag{B.29}
$$
For the equality, on the gauge space $M_0=H-EE^\top$. Multiply this by $Q E(I-D)^{-1}$ using $HQ E=E$ and $E^\top Q E=D$ to get $E$. Both $b_s$ and all entries of $J^{(n)}$ are uniformly bounded by (33) and the $O(n^{-1/2})$ Euclidean column bounds on $E$, since the inverse is bounded.

Let $W$ be any set of $k$ distinct score labels, $k$ fixed. Write $\mathfrak P(W)$ for its partitions into unordered pairs, empty if $k$ is odd. Then uniformly over the labels,
$$
 n^{k/2}\,\mathbb E\prod_{s\in W}(I_s-f_s)
   =\sum_{\mathcal M\in\mathfrak P(W)}
           \prod_{\{s,t\}\in\mathcal M}(-h_s h_t J^{(n)}_{st})+o(1).
\tag{B.30}
$$
One may center by the actual means as well. In particular
$$
         n\,\operatorname{Cov}(I_s,I_t)
                     =-h_s h_t J^{(n)}_{st}+o(1)\qquad(s\ne t).
\tag{B.31}
$$
A diagonal limit in a kernel in this formula uses **two distinct labels** tending to the same point. If the labels coincide, their covariance is the one-label variance, which can have a nonzero limit. The $o(1)$ in (B.28) does not suffice for (B.31).

**PROVED · Enlarging selected angle variables.** In (34) replace $\xi_s$ by a deterministic $\sqrt n\,z_s$ for $s\in W$, with arbitrary complex $z_s$ in a fixed bounded disk, and keep the other angles random. Write $\xi'$ for this vector, $v$ for its deterministic part (zero off $W$), and $Z',\mu',\ell',\Delta'$ for the corresponding data. Denote the expectation over the remaining angles by
$$
              F_n(z)=\mathbb E[e^{-\mu'}\mathcal P(Z')].
$$
We show, uniformly on every such product of disks and in the labels,
$$
 F_n(z)= C_n\exp\!\left(\tfrac12\sum_{s\in W} b_s z_s^2
                   -\tfrac12\sum_{s,t\in W}z_s J^{(n)}_{st} z_t\right)+o(1).
\tag{B.32}
$$
The change in $Z$ is small in absolute row and column sums. Its Frobenius norm can stay bounded away from zero.

Use the original angles as a coupling, including independent unused angles at $W$. The changed cells have entries $O(n^{-1/2})$, with at most $k$ in each row and column. Hence $\|\Delta'-\Delta\|+\|\ell'-\ell\|_\infty=O(n^{-1/2})$ by the absolute line bounds. Also $\|\ell'-\ell\|_2=O(1)$ and $\|\Delta'-\Delta\|_F=O(1)$. This gives (37). The comparison of the objectives in the proof of (B.21) costs only $O(\sqrt n)$ by summing absolute entry changes. Hence (38)–(40) still hold, including the shifted $\mu'$. In (41) the off-diagonal derivative entries in each row have Euclidean norm $O(n^{-1/2})$, since the $k$ exceptions have this bound individually and the others are $O(1/n)$. All absolute line sums are bounded. This proves (41)–(42) by the same derivative bounds. For (43) use (B.12) with the $k$ distinguished score sections as the exceptional part. Multiplication by the bounded scaling factors preserves their absolute line bounds and bounded Frobenius norm. The scaled matrix differs from $Z'$ in Frobenius norm by $O(d)$ with $d=\|\Delta'\|+\|\ell'\|_\infty$, so the required fixed gap holds when $d$ is small.

The terms of degree at least four in the determinant exponent of (43) still agree with the deterministic ones up to $o(1)$ in probability. Indeed the changed perturbation has operator norm tending to zero in probability and bounded Frobenius norm, the two bounds used for telescoping in Section 10.2. In the quadratic trace of that section the linear sum over $W$ is $O(n^{-1/2})$ by direct summation of $O(n)$ terms of order $n^{-3/2}$. The squared sum over $W$ is exactly $\sum b_s z_s^2$. The old mean of those terms was $O(1/n)$, and all remaining labels have the same variance bounds as before. We therefore obtain, in place of (44), the determinant factor
$$
                  C_0(n)e^{\sum_{s\in W} b_s z_s^2/2}
                              +o_{\Pr}(1).
$$

For uniform integrability, use $D\ge0$ and $\|\ell'\|_2^2\le2(\xi')^*D\xi'$ as in Section 10.3. We have $v^*Dv=O(1)$ by (B.29) or the column bounds on $E$, and omitting the original angles on $W$ costs $O(1/n)$ in the squared $D^{1/2}$ norm of the omitted part. Hence
$$
              (\xi')^*D\xi'\le (1+\delta)\xi^*D\xi+O_\delta(1)
$$
for any fixed $\delta>0$, by the triangle inequality and $2ab\le\delta a^2+b^2/\delta$. Take $\delta$ sufficiently small that the strict margin of (45) persists. The moment and error estimates from (43) to (46) follow, with the same argument using Hölder as for (B.21). We have reduced the new expectation to
$$
      C_0(n)e^{\sum b_s z_s^2/2}
                     \mathbb E e^{-(\xi')^\top D\xi'/2}+o(1).
$$

**PROVED · Averaging and coefficient extraction.** Take $X$ a real Gaussian of covariance $D$, constructed by multiplying independent real standard normals by $D^{1/2}$. The last expectation is
$$
     \mathbb E_X e^{\mathrm i v^\top X}
            \prod_{s\notin W} (1+\mathrm i X_s)e^{-\mathrm i X_s}.
$$
This uses the Gaussian identity of Section 10.3 followed by the independent analytic moments of $\eta_s=1+\xi_s$. At each finite size the angular variables are bounded for this integration, and a Gaussian permits every linear exponential by completing the square, justifying the exchange.

Factor out $e^{\|X\|_2^2/2}$ and incorporate it into the density. Its expectation is $\det(I-D)^{-1/2}$, and the tilted Gaussian has covariance $D(I-D)^{-1}=J^{(n)}/n$, by rescaling the independent normals in an eigenbasis, including zero eigenvalues. The remaining multiplier apart from $e^{\mathrm i v^\top X}$ is
$$
      \prod_{s\in W}e^{-X_s^2/2}
      \prod_{s\notin W}(1+\mathrm i X_s)e^{-\mathrm i X_s-X_s^2/2}.
$$
It has modulus at most 1 by $1+x^2\le e^{x^2}$. Its mean absolute difference from 1 under this new law is $O(n^{-1/2})$. Indeed each factor outside $W$ differs by at most $C'|X_s|^3$ by expansion on $[-1,1]$ and the modulus bound beyond. Each inside $W$ costs at most $X_s^2/2$. Telescope and use the Gaussian variances $O(1/n)$ from (B.29) and the finite third absolute moment of a standard normal. The mean squared difference tends to zero as well since the absolute difference is bounded by 2. Furthermore the mean of $|e^{\mathrm i v^\top X}|^2$ stays bounded, by the normal exponential formula since only $k$ entries of $v$ occur and their magnitudes are $O(\sqrt n)$. By Cauchy–Schwarz we can drop the multiplier with $o(1)$ error. Evaluating the remaining normal exponential and using $C_n=C_0(n)\det(I-D)^{-1/2}$ proves (B.32).

For the original angles let $A=e^{-\mu}\mathcal P(Z)$. As in (B.2), inserting $h_s\eta_s$ into $\mathbb E A$ tests vacancy. Hence inserting $h_s-h_s\eta_s=-h_s\xi_s$ tests $I_s-f_s$. For several distinct labels multiply the insertions by independence of the angles at different labels in each permutation term. Thus the left side of (B.30) equals
$$
    \frac{n^{k/2}}{\mathbb E A}
       \left(\prod_{s\in W}(-h_s)\right)
       \mathbb E_W\!\left[\left(\prod_{s\in W}\xi_s\right)
                           F_n\big((\xi_s/\sqrt n)_{s\in W}\big)\right].
$$
The function $F_n$ is entire since it is an exponential times a polynomial in these arguments. Its coefficients are bounded by a common constant by (B.32) and circle integration in each variable at radius 1. Only terms containing every variable survive since $\mathbb E\xi_s=0$. All terms beyond total degree $k$ cost $O(n^{-1/2})$ after the multiplier $n^{k/2}$ by $|\xi_s|\le3$ and the product of $k$ geometric series, with $k$ fixed. The multilinear coefficient is multiplied by $(-1)^k$ because $\mathbb E\xi_s^2=-1$. This sign cancels the one outside.

By the same circle integration in (B.32), this coefficient is $C_n$ times the sum of products of $-J^{(n)}_{st}$ over pair partitions, up to $o(1)$. Indeed diagonal squares cannot occur, and the factorial in the exponential cancels exactly the orders of the different pairs. Since $\mathbb E A=C_n+o(1)$ and $C_n\to C>0$, this proves (B.30). For $k=1$ it gives $\mathbb E I_s-f_s=o(n^{-1/2})$ uniformly. Replacing the centers by the actual means in any fixed product costs $o(1)$ after rescaling by expanding the differences and using (B.30) at the lower orders. This proves (B.31).

**PROVED · Stress test.** The quadratic trace creates a nonvanishing term $b_s z_s^2/2$ when even one variable is enlarged. Dropping it would make (B.32) false. It disappears from (B.30) only at the last step, where a multilinear coefficient of distinct variables is taken. Another issue is that the added scalar $\mu'-\mu$ can be of order $\sqrt n$. The phase in (B.21) and the scaling expansion (42) both retain this scalar until its linear term cancels.

### B.12. The two signs of the covariance

**PROVED · Limits with parity.** For distinct labels approaching scaled coordinates $s,t$ and with parity product $\delta$ equal to $+1$ for the same parity or $-1$ otherwise, (B.31) gives
$$
        \lim n\operatorname{Cov}(I_{s_n},I_{t_n})
                    =-H(s)H(t)\mathsf J_\delta(s,t).
\tag{B.33}
$$
Indeed $J^{(n)}$ is precisely the finite $\mathsf J$ of (C.1). The uniformly convergent kernels there and in Section C.2 are continuous in the two score arguments within each fixed pair of parity types, including their diagonal. The parity dependence is through the product by (65). Formula (26) gives the remaining limits. These observations prove (B.33) for either parity product.

For $\lfloor\sqrt n\rfloor$ vacancies, all approaching $1/2$ uniformly, suppose that the proportion of even labels tends to $\theta$. Write $j_\delta=\mathsf J_\delta(1/2,1/2)$. Then the ratio of the actual probability to the product of the fitted vacancy probabilities tends to
$$
     \exp\!\left(-\tfrac12\big[
       (\theta^2+(1-\theta)^2)j_+
                      +2\theta(1-\theta)j_-\big]\right).
\tag{B.34}
$$
To see this, insert (B.29) in (B.28). All ordered pairs of selected labels are included, with weight $1/n$, and the total weight tends to one. Within each parity product all entries converge uniformly to the corresponding $j_\delta$ by the same kernel limits, and counting the pairs gives the displayed weights. Both errors in (B.28) tend to zero. For instance a centered interval of consecutive labels in one parity gives the first of the two numerical ratios below, and a centered interval of all labels gives the second. One can replace the fitted probabilities by the actual one-label probabilities. By the $k=1$ case of (B.30) each changes by $o(n^{-1/2})$ uniformly, and their logarithms do too because vacancies have a common positive lower bound.

**PROVED · Evaluation of the limits.** The check `code/label_kernel.py` uses `data/green.json` and `data/edge.json`. It restores just the score-score entries of the integral inverse. For $s=i+x/2$, $i=\lfloor s\rfloor$, take the coordinate $x$ if $0\le x\le1$. If $x>1$, replace $s$ by $1-s$ and use panel $-i$ and coordinate $2-x$. Perform the same reduction for $t$, and swap the two arguments if needed so the first reduced coordinate is no larger. Use the upper triangle, taking its continuous value at equality. Denote the product of the two reflection signs by $\zeta$. Evaluate the positive-sign polynomial plus $\zeta$ times the negative-sign polynomial in each of the two systems `full` and `diff` of Section C.2. Indeed $2a_S=1$ in that restoration. Add the `full` result to $\delta$ times the `diff` result. By (C.7) the error is at most $7\cdot10^{-18}$.

Compute the two vacancies by the cosine recurrence in Section 6.6. Their errors are below $10^{-21}$ each by Section 21.1. Since both trial and exact vacancies have magnitude at most 1 at the points tested and the trial kernel has magnitude below 1.7, splitting the product in (B.33) gives error below $8\cdot10^{-18}$. For (B.34) take both kernel endpoints before exponentiation. For each resulting exponent in $[-1,0]$ the Taylor polynomials of degrees 27 and 28 bound the exponential below and above, since the absolute terms decrease to zero and consecutive pairs of the alternating tail have the sign of their first term. All the operations just given are rational.

**NUMERICAL · Limiting scaled covariances.** The intervals in `data/label-kernel.txt` give the following values rounded to ten places. The first line uses distinct labels even when their limiting coordinates agree.

| $s,t$ | Same parity | Opposite parities |
|:--|--:|--:|
| $1/2,1/2$ | $-0.2981526011$ | $-0.0897094440$ |
| $0,1$ | $-0.1257144734$ | $0.0794618419$ |
| $-1/2,3/2$ | $0.0190522025$ | $0.0677032609$ |

For (B.34) the limiting ratios at $\theta=1$ and $1/2$ are in $(0.57556744402036421,0.57556744402036423)$ and $(0.69816241808274764,0.69816241808274765)$, respectively. The corresponding kernels $j_+,j_-$ are about $1.1047977313,0.3324163192$.

**NUMERICAL · Finite matrices.** Starting with both factors 1, `code/label_grid.py` solves the actual finite marginal equations and uses the inverse on the gauge space directly. It adds the projection onto the missing direction, which has no effect on the incidence columns. The predictions from the right side of (B.31) for the three rows above at $n=1024$ are shown here. They are evaluations of the leading term, without an enumeration at size 1024.

| $s,t$ | Same parity | Opposite parities |
|:--|--:|--:|
| $1/2,1/2$ | $-0.2979616153$ | $-0.0897095212$ |
| $0,1$ | $-0.1257144957$ | $0.0794619363$ |
| $-1/2,3/2$ | $0.0190522493$ | $0.0677033713$ |

The file `data/label-grid.txt` also gives the finite quadratic approximations to the two ratios, $0.577854721762,0.699513429158$ at that size.

**PROVED · Stress test.** The two parity types have different interactions even in the same macroscopic band. In particular at limiting coordinates 0 and 1, (B.33) and the strict signs of the enclosures give negative covariance for equal parities and positive covariance for opposite parities for all sufficiently large sizes along the indicated sequences. A model making every pair of score uses negatively correlated would fail even at the first order of the covariance.

### B.13. Exact tests of score independence

**PROVED · Four histograms.** Use zero-based indices, write $n=2m+b$, $b\in\{0,1\}$ and take the $m$ rows $i=2j+b$, $0\le j<m$. In these rows score $s=2q-b$ corresponds to $q=x-j$ for value $x$. Use four lists, in increasing order of $q$,
$$
 \begin{aligned}
   &0,\ldots,m-1, &&1-m,\ldots,0,\\
   &n-m,\ldots,n-1, &&1-m+3j\quad(0\le j<m).
 \end{aligned}
$$
The four histograms in `data/label-hist.txt` have one bin per $m$-bit integer, starting at zero, with bit zero at the first label and set bits meaning occupied. Prefixes on the lines are $n$ and the list number 0 to 3 in this order.

Here is the recursion of `code/label_hist.c`. Retain masks of available values and of conflicts in the current slot. A conflict bit at $x$ means an earlier label equals $x-j$. On choosing any available $x$ outside the conflicts, delete $x$ from the available values, set its bit in the conflicts and shift the latter left one for the next slot. Indeed a previous value $y$ in slot $a$ forbids exactly $y+j-a$ in slot $j$. Just before the final shift, after setting the last bit, the resulting label mask has its bit for $q$ at $q+m-1$. Thus reading a run of $m$ bits starting at $m-1,0,n-1$ or extracting bits $0,3,\ldots,3m-3$ gives the four indices.

The weight added to each of these bins is $F$ of the remaining values. The other parity class has $k=m+b$ slots and cannot meet a score already used in the first class. Compute all these weights by the same recursion on $2k$ possible values, storing each count at the mask of the complement of the values used. For odd $n$, there is one extra possible value $n$ in the weight table. Looking up the complement in the enlarged alphabet includes this extra bit in the index, so an assignment using the extra value never contributes.

Through $n=22$ the bit indices are at most 31 and each weight is at most $11!<2^{32}$. Split the first class by its first two values. Then every histogram bin counts at most $(n-2)!\le20!<2^{64}$ permutations per task. Add tasks using Python integers. For a projection to $d$ labels let $a_z$ be its bins, $T=\sum a_z$ and $m_i$ the sum on bit $i$ set. Write $q_z$ for the product of $m_i$ on set bits and $T-m_i$ on unset bits. Then the independent law using the true marginals has mass $q_z/T^d$ at $z$. The exact total variation and vacancy ratio are
$$
          \frac{\sum_z |T^{d-1}a_z-q_z|}{2T^d},
          \qquad \frac{T^{d-1}a_0}{q_0}.
\tag{B.35}
$$
For lists 0 and 3 the projection starts at bit $\lfloor(m-d)/2\rfloor$, and for lists 1 and 2 it uses the $d$ outermost labels.

**PROVED · Checks.** Reflect the values $x\mapsto n-1-x$ and reverse the slots within each parity. In the selected class $q$ changes to $n-m-q$ and $s$ to $2m-s$. The other class also keeps all its labels distinct since each changes to a constant minus its old value. Thus the left and right histograms agree after bit reversal, and all single-label counts must agree on overlaps and after reflection. Their sum over all labels of this parity is $mT$. For even $n$ the score $2n-2$ forces the cell $(0,n-1)$ and the remaining choices have count $a(n-1)$ by the corner argument of Section B.10. The check `code/label_check.py` tests these identities, the center counts when present against `data/moments.txt`, and all bins by direct enumeration through 9.

**PROVED · Pairs from both parities.** For even $n$ a second calculation gives the full matrix of counts for a chosen list of vacancy tests in each class. A test is a mask at the same bit positions $q+m-1$. Let $F_w(S)$ count the valid orderings of $S$ avoiding test $w$ and include the empty test, so $F_0=F$. The matrix is
$$
           M_{w,u}=\sum_{|S|=m}F_w(S)F_u(S^c).
\tag{B.36}
$$
This follows by the same parity split. In particular it is symmetric. The tests include the single labels and same-parity pairs for the following six comparisons, plus those needed for both central vacancy ratios. The zero-based score pairs are
$$
 \begin{array}{c|cc}
 &\text{same parity}&\text{opposite parities}\\\hline
  \text{center}&(m-2,m)&(m-1,m)\\
  (0,1)\ \text{after scaling}&(0,n)&(0,n-1)\\
  \text{outer}&(-m,3m)&(-m,3m-1).
 \end{array}
$$
For $d=\lfloor\sqrt n\rfloor$, one sample is the projection on list 0 above. The other is a run of $d$ consecutive scores beginning at $\lfloor(n-d)/2\rfloor$.

In `code/label_marks.c` take the values of $S$ in increasing order and reverse the slot numbers, so label bits are $x+j'$ for reversed slot $j'$. Split off the lowest $t=\lceil m/2\rceil$ values, writing $y$ for the last of these. Try all choices of their $t$ slots $L$, leaving slots $R$ for the other values. The only possible common labels of the two parts lie from $y+1+\min R$ to $y+\max L$. Enumerate the lower assignments with no internal conflicts. For every passed test increment the corresponding count indexed by the subset of this interval they use. Sum these counts over subsets of each mask by the successive bit additions of Section 12. In an upper assignment with no internal conflicts, each passed test now contributes the lower count at the complement of its interval mask. This counts the compatible lower assignments exactly once. The lower table depends only on the lower values and $L$, so it can be reused across adjacent sets with the same lower values.

The interval needs at most $m-1$ bits. Each subset sum is at most $t!\le6!<2^{16}$, and the count for one set is at most $m!\le11!<2^{32}$. Complementation reverses lexicographic order for these equal-size sets because it reverses membership at their least differing element. Thus `code/label_marks.py` can pair its table with the reversed table, multiplying blocks of at most 4096 terms in unsigned 64-bit arithmetic since $4096(11!)^2<2^{64}$. Sum blocks in Python integers. For two labels with joint vacancy count $v$ and individual vacancy counts $x,y$, the result for $n$ times covariance is $n(Tv-xy)/T^2$, since subtracting both indicators from 1 preserves their covariance. For several vacancies use the second expression in (B.35) with $a_0$ from (B.36).

**PROVED · A check from a larger board.** The number of valid permutations at size $n+1$ using $(0,0)$ equals the number at size $n$ missing label $-1$. Indeed increasing both coordinates by one raises each score by one, and the added corner has score zero. Requiring both $(0,0)$ and $(n+1,n+1)$ at size $n+2$ similarly counts permutations at size $n$ missing labels $-1,n$. For even $n$ we may interchange the two rows $2j,2j+1$ for every $j$ simultaneously. This exchanges the two classes at each internal label $q$ without changing validity, so the missing label $-1$ can equivalently be tested at 0, and the pair $-1,n$ at $0,n-1$. For odd $n$ the label $-1$ is already in the class used by the histograms. These identities give independent checks from the corner counts of Section B.3.

**NUMERICAL · Distributional test.** The four lists for $4\le n\le22$ give 24544 bins in `data/label-hist.txt`. The checks in `data/label-check.txt` include 596 overlapping marginal comparisons, 9 center counts and 18 corner counts on larger boards. Here are selected total variations (B.35) using the first list. The last column uses the same first list with $d=\lfloor\sqrt n\rfloor$ and gives the **relative** probability of no occupied labels.

| $n$ | TV at 2 | TV at $\lfloor\sqrt n\rfloor$ | TV at $n/2$ | Vacancy ratio |
|--:|--:|--:|--:|--:|
| 8  | 0.073732 | 0.073732 | 0.134883 | 0.864505 |
| 12 | 0.050461 | 0.074137 | 0.145653 | 0.730154 |
| 16 | 0.037750 | 0.062701 | 0.155175 | 0.612907 |
| 18 | 0.033486 | 0.055220 | 0.156375 | 0.654140 |
| 20 | 0.030116 | 0.049290 | 0.158921 | 0.685654 |
| 22 | 0.027345 | 0.044700 | 0.160514 | 0.713307 |

**NUMERICAL · Joint count test.** The checks in `data/label-pairs.txt` cover 1310 entries of (B.36) from `data/label-marks.txt` at even sizes 4 to 22, including direct enumeration for 325 entries through size 8, 94 histogram comparisons and 9 two-corner comparisons. The exact counts at $n=22$ give the following values of $n$ times the covariance.

| Location | Same parity | Opposite parities |
|:--|--:|--:|
| Center | $-0.3009306632$ | $-0.0802436966$ |
| $0,1$ | $-0.1301491737$ | $0.0791537144$ |
| Outer | $0.0191233426$ | $0.0784671128$ |

The two joint vacancy counts for the middle row of this table are $2440112040271638992$ and $2521080683166046272$ out of $8510681144596334784$. At every even size from 4 through 22 the first covariance is negative and the second positive at these locations. The two samples of four central vacancies, single and mixed parity, give $448864955344901568$ and $526960145736158712$ valid permutations at 22, for ratios $0.7133069816$ and $0.8465716577$ to the corresponding products. The single-parity result agrees with the projection of the full histogram.

**PROVED · Stress test.** In the first calculation the final shift would move the top legal bit out of the word at size 22. The histogram reads the bits *before* that shift. In the second calculation reading bit $s/2$ on an odd score would also be wrong. Each class uses $q=\lceil s/2\rceil$, including for negative scores. The map from two missing scores to two fixed corners tests the class distinction and the sign of the score shift by a separate enumeration. The finite values of (B.35) cannot establish either threshold in Sections B.9–10.
