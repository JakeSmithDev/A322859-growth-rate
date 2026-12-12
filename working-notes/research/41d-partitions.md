### 41.7. The first products above the minimum

**PROVED · An inversion statistic.** Restore the original sizes $k=\lceil n/2\rceil$, $\ell=\lfloor n/2\rfloor$. Write $S$ for the $k$-set and $T$ for its complement in $\{0,\ldots,n-1\}$. Let
$$
 \begin{aligned}
 d&=\min\big(\#\{(s,t)\in S\times T:s>t\},
                      \#\{(s,t)\in S\times T:s<t\}\big),\\
 R(S)&=\frac{F(S)F(T)}{b(k)b(\ell)} .
 \end{aligned}
$$
For fixed positive constants $c_3,C_3$ and all sufficiently large $n$,
$$
            c_3 d\le k\log R(S)\le C_3 d ,
 \qquad k\log R(S)=2\sigma d+o(1)\quad\text{for bounded }d .
\tag{393}
$$
Indeed
$$
          d/2\le D(S)+D(T)\le 2d .
\tag{394}
$$
For the upper bound orient the value line by reflection if necessary so $d$ counts $s>t$. Reflection preserves both median distances, since in the new list the offsets $j_i-i$ are reversed and subtracted from the size of the other set. It preserves $F$ by reversing the ordering and reflecting all values, which negates scores up to a translation. Taking 0 for the constant of $S$ counts $d$ in (373), since $j_i-i$ counts the elements of $T$ below $j_i$. Taking $k$ for the constant of $T$ counts the same $d$.

For the lower bound form the binary matrix $B_{st}={\bf1}_{s>t}$. In each column mark the less frequent bit, either one in a tie. The total number of marked entries is exactly $D(S)$. In fact each column is a final segment of ones in the sorted row order. Its majority value can be read in the median row $\lfloor k/2\rfloor$, taking that value in a tie. In comparison to this row all changes from a row on either side have the same sign, so the number of different entries in each row is the absolute difference of the two row totals. These totals are the offsets used for $D(S)$. Likewise the sum of the row minority counts is $D(T)$, by transposing and complementing.

Choose two independent uniform rows $s,s'$ and two independent uniform columns $t,t'$, all independently. Write $z=d/(k\ell)\le1/2$. Then $B_{st}$ and $B_{s't'}$ disagree with probability $2z(1-z)\ge z$. If they disagree there is a disagreement in at least one of the two steps via $B_{s't}$. For a fixed column with minority fraction $p$ the probability of a first-step disagreement is $2p(1-p)\le2p$. The average is at most $2D(S)/(k\ell)$. The other step costs at most $2D(T)/(k\ell)$. This proves (394). If $d$ is bounded, then after orienting, at most $d$ rows have any one, and at most $d$ columns have any one. Hence the medians used in the upper bound are exact for all large $n$ and both distances equal $d$. Apply (374) and its refinement to the two blocks, using $k/\ell\to1$. This proves (393).

**PROVED · Multiplicities.** Write $p(d)$ for the number of partitions of $d$ into positive integers, with $p(0)=1$ for the empty list. For each fixed $d$ there are exactly $2p(d)$ choices with this statistic for all sufficiently large sizes. For one orientation the offsets $j_i-i$ are weakly increasing in $[0,\ell]$ with sum $d$. Conversely every such list determines the set since adding $i$ makes the values strictly increasing in the required range. For $k,\ell\ge d$ each partition, in increasing order and padded with leading zeros, gives one list. Reflection accounts for the second orientation and they are disjoint when $2d<k\ell$. For all $d$ and sizes this reasoning gives an upper bound $2p(d)$.

Consequently for each fixed cutoff $m$ the families $d=0,1,\ldots,m$ are strictly ordered by product for sufficiently large sizes, with every larger $d$ giving larger products than these families. Indeed the lower bound of (393) places all $d$ beyond a fixed larger cutoff above them, and the finitely many intervening values are separated by the distinct limits $2\sigma d$. Products inside a family need not be distinguished by this estimate.

In particular the least product is $b(k)b(\ell)$, attained by the two orientations of consecutive halves. For the second least, swap just the values at the common boundary. This is exactly the list with a single final offset 1 and its reflection. If $m_1,m_2$ denote these two distinct products,
$$
                 k\log(m_2/m_1)\longrightarrow 2\sigma .
\tag{395}
$$
The same reasoning with (374) alone shows that the second least individual $F$ in the range of (373) is attained precisely by $D=1$ for large $k$. Up to translation and reflection this means moving a single extreme value one step outwards, since the offsets are nondecreasing and differ by a total of 1 from a median. All these choices give the same $F$. The lower bound in (374) first excludes all sufficiently large $D$, and then the distinct fixed-$D$ limits exclude $D\ge2$.

**PROVED · A sum at the lower end.** For any $\theta>0$ the complete lower end admits the limit
$$
 \lim_{n\to\infty}\sum_{|S|=k} R(S)^{-\theta k}
          =2\prod_{j\ge1}(1-e^{-2\sigma\theta j})^{-1}.
\tag{396}
$$
For $0<q<1$, summing by the multiplicities of the allowed parts $1,\ldots,J$ gives the finite product $\prod_{j\le J}(1-q^j)^{-1}$ by the geometric series. Its log is at most $\sum_{j\ge1}q^j/(1-q)<\infty$ by integrating $(1-t)^{-1}$ up to each $q^j$. Letting $J$ increase includes every partition and gives $\sum_d p(d)q^d$ by increasing partial sums of nonnegative terms. By (393) the tail in (396) past any cutoff is bounded by the same tail of $2\sum_d p(d)e^{-c_3\theta d}$ for large $n$, and thus tends to zero uniformly. Each fixed family contributes $2p(d)e^{-2\sigma\theta d}$ in the limit, proving the formula.

**PROVED · Stress test.** A split with both colors at both ends might seem to permit small separate median costs after unrelated translations. The disagreement comparison in (394) uses just two entries of a binary matrix and one intermediate entry, without choosing a common shift or an orientation in advance. It rules out unbounded $d$ with bounded total cost. This is needed for the strict ordering and for the uniform tail bound.

### 41.8. Evaluating the lower gap

**PROVED · A rational certificate.** In the setup of Section 14.1 let $U,L$ be polynomials, $1\le U\le3$, $|U'|\le10$, $U=U^*$, $L(1)=1$, with both errors in $R,S$ at most $\epsilon<10^{-10}$. Set
$$
 s_0=U(0)\int_0^1 U(x)L'(x)\,dx,\qquad w=1/U(0)^2 .
$$
Then
$$
        |\sigma-s_0|\le4\cdot10^6\epsilon,\qquad
        |e^{V_{1,1}}-w|\le 1026060\epsilon .
\tag{397}
$$

Indeed correcting $L$ to $H_U=(1+T(UU))^{-1}$ changes it on $[0,1]$ by at most $\epsilon$. Use reflection for negative scores. Thus the row residual at these corrected factors is at most $10\epsilon$. The exact $A$ lies between 1 and 3 by Section 14.1. On the whole log segment from $U$ to $A$ the induced vacancy and board density are at least $1/10$ since $T1\le1$. By the lower derivative bound of Section 14.1 with $1/100$ in place of $1/25$, integrating along the segment and using Cauchy–Schwarz gives
$$
   \|\log A-\log U\|_2\le1000\epsilon,\qquad
   \|A-U\|_1\le3000\epsilon .
$$
Splitting the product inside the section and using the upper bound 3 gives $\|H-H_U\|_\infty\le18000\epsilon$. The difference in the reciprocal row denominators $\int A H$ and $\int U H_U$ is at most $(3000+3\cdot18000)\epsilon$. Multiplying by $U$ and adding the row residual gives $\|U/A-1\|_\infty\le171010\epsilon$. Thus $\|U-A\|_\infty\le513030\epsilon$.

Now $\int_0^1 H'\le1$ and $H'\ge0$ there. Replacing the two $A$ factors in (381) costs at most $6\cdot513030\epsilon$. Integrate $\int U(H'-L')$ by parts, justified by the increment formula in Section 41.3 or by first using the dyadic interpolants. The two endpoint terms and the derivative term give a bound $(6+10)18001\epsilon$ on this last integral. Multiplying by $U(0)\le3$ proves the first inequality of (397).

To verify the second, $A$ has continuous first derivative by Section 41.3. On $0\le s\le1$, $1/H(s)-1$ equals $\int_0^{1-s} A(x)A(x+s)\,dx$. It has continuous one-sided derivative by taking difference quotients, giving $-A(1-s)A(1)+\int_0^{1-s}A(x)A'(x+s)\,dx$ by uniform continuity of $A'$. Thus the integration by parts of Section 6.6 applies with $s=y-x$, interval $[-1,1]$, and with $-2$ replacing $-3$ both in the boundary expression and the full dual. Homogeneity still gives $x\partial_x s+y\partial_y s=s$. The residuals vanish, so $e^{V_{1,1}}=1/A(1)^2=1/A(0)^2$. The derivative of $x^{-2}$ has modulus at most 2 for $x\ge1$, proving (397).

**NUMERICAL · Computation.** The candidate in `data/diagonal-edge.json` has degree 160. The generator `code/diagonal_refine.py` started from the two columns of Section 14.1 and multiplied $U$ by $(3-R)/2$, then $L$ by $2-S$ with the updated $U$. It projected and rounded as in Section 6.6 to denominator $10^{145}$ after each update, then corrected the constant term of $L$ for the endpoint. See `data/diagonal-refine.txt`. The verifier `code/diagonal_edge.py` needs only the final integer coefficients. It uses (397), the shifted cosine bounds and factorial correlations of Section 6.6 on $R,S$, and integration of the polynomial in $s_0$ in ordinary powers. Its range for $U$ lies in $[1.17,1.90]$, the derivative bound is below $3.78$ and the row and score errors are below $2.567\cdot10^{-93}$ and $5.516\cdot10^{-93}$. The resulting rounded values in `data/diagonal-edge.txt` begin as follows, here rounded to 30 places.
$$
 \begin{aligned}
 e^{V_{1,1}}&\simeq0.655453185868347409139322609174,\\
 \sigma&\simeq1.473664666197132787492830465482,\\
 2\sigma&\simeq2.947329332394265574985660930964 .
 \end{aligned}
$$

**NUMERICAL · Exact finite comparisons.** The scan `code/minima.py` with `code/minima.c` compares the lowest two distinct individual factors and products using the same stored tables as Section 38. For $8\le n\le36$ every minimum and second minimum had exactly the value, smallest witness mask and multiplicity prescribed by the consecutive and one-shift choices. The scan rechecks each winning mask and total sum, with full two-factor enumeration directly by permutations at $8\le n\le10$. See `data/minima.txt`. The additional `code/minima_check.py` checks all 72 result rows including direct cases through 11, and gives the two individual counts at each block size in `data/minima-check.txt`. At $n=36$ we obtain
$$
 m_1=5006620130753^2,\quad m_2=5391824268054^2,\quad
           18\log(m_2/m_1)\simeq2.668417884274 .
$$

**PROVED · Scope.** Neither the finite comparisons nor the eventual proof gives an explicit starting size after which the conclusion is guaranteed at every size. For example the lower gap in (395) follows from controlling differences of errors on nearby lists. Merely estimating the leading rates on smooth profiles would miss it.
