### 37.12. Prescribing cells in one successful group

**PROVED · Setting.** Return to $n=2k$. Let the real rows be a uniform successful injection and complete the dummy rows uniformly as in (274v). We need a version of the local estimates that allows a prescribed column to be unused in the injection. We give the reduction to Sections B.8 and B.10, which are independent of this section.

Prescribe $r$ cells $\mathcal T$ in different rows $I$ and different columns $J$. The real prescriptions have distinct scores $S(\mathcal T)$. Require a set $V$ of additional scores to be vacant, disjoint from these. Write
$$
 \begin{gathered}
    D=S(\mathcal T)\cup V,\qquad d=r+|V|,\qquad m=n-r,\\
    B_0=\prod_{ij\in\mathcal T}p_{ij}\prod_{s\in V}H_s,\qquad
    \tau_s=\sum_{\substack{i\ {\rm real},\ j-i=s\\ i\in I\ {\rm or}\ j\in J}}p_{ij}.
 \end{gathered}
$$
All factors here are the exact finite ones of Section 37.9. Write $P_*$ for the probability of these simultaneous prescriptions conditional on success of the real group. We prove, uniformly for $d=o(k)$,
$$
 \begin{aligned}
 \log(P_*/B_0)={}&\sum_{I\times J}p_{ij}+\sum_{s\in D}\tau_s
        -\tfrac12\sum_{s\notin D}\tau_s^2
        -\tfrac12 e^\top M^{-1}e+O(d^3/k^2)+o(1).
 \end{aligned}
\tag{274aa}
$$
Here $e,M$ are the first two derivatives at zero of the function below. In particular for some absolute $K<\infty$ and $\delta>0$ we have
$$
       P_*\le K\exp(Kd^2/k) B_0 \qquad (d\le\delta k).
\tag{274ab}
$$

**PROVED · Reduction.** For this paragraph take $A_i=1$ on dummy rows. On the remaining square, with row and column sets $R,J'$ complementary to $I,J$, write
$$
 \begin{aligned}
 q_{ij}(w)&= A_i B_j\exp(u_i+v_j)/k,\qquad w=(u,v),\\
 c_s(w)&=\sum_{\substack{i\in R\ {\rm real},\ j\in J'\\j-i=s}}q_{ij}(w),\\
 L(w)&=-\sum_a w_a+\sum_{s\notin D}\log(1+c_s(w))
            +\sum_{i\in R\ {\rm dummy},\ j\in J'}q_{ij}(w).
 \end{aligned}
$$
Use the equal-sum gauge $\sum_i u_i=\sum_j v_j$. Form $P(w)$ using the remaining dummy entries $q_{ij}(w)$ and remaining real entries $q_{ij}(w)/(1+c_s(w))$ for $s\notin D$, zero for $s\in D$. Differentiation gives the two marginal errors as gradient. Formula (B.20) holds with incidence matrix using only real cells. Indeed a dummy entry gives just the square of the sum of its two increments times $q_{ij}(w)$ in the quadratic form, while on a real score one subtracts the square of the weighted sum on top of the marginal terms, as in (B.20).

At zero $c_s=(f_s-\tau_s)/H_s$. Here $\tau_s=O(r/k)$ since each removed row or column meets a score at most once. Thus the real entries off $D$ are $p_{ij}/(1-\tau_s)$ and all affected positions have total change $O(d/k)$ per retained row or column, counting omissions. The dummy entries are unchanged on the retained square. This proves $\|e\|_\infty=O(d/k)$. After zero padding, the Frobenius changes of the entry and incidence matrices are $O(\sqrt{d/k})$ since all entries have size $O(1/k)$, there are $O(dk)$ positions in deleted strips or on $D$, and all other changes have size $O(d/k^2)$. The positive lower entry bound on the original matrix gives the norm gap of (33). The free score sums stay below $0.49$ for large $k$ by Section 37.9. The Hessian is nonnegative as in Section B.8 since the section squares use only real cells. In particular the lower bound at zero is at least $1-0.49$ times the marginal quadratic form, which has a fixed gap in the gauge by the same norm and marginal estimates as there.

The remaining inverse and contraction estimates of Section B.8 now apply with $\epsilon$ a fixed multiple of $d/k$ and no forced occupations. Indeed every off-diagonal entry and every entry of the incidence product is $O(1/k)$, including the zeros on dummy indices. The relative derivative bound $4\|w\|_\infty$ there also holds for dummy entries, with 2 in place of 4. This gives a minimizer $w_*$ with
$$
  \|w_*\|_\infty=O(d/k),\qquad
  L(w_*)=L(0)-\tfrac12 e^\top M^{-1}e+O(d^3/k^2),
$$
since $\|e\|_2^2=O(d^2/k)$ and the inverse is bounded on the gauge.

Let $N$ count completions of the prescriptions on the remaining square. At the fitted point the sum of the dummy terms in $L$ is the number of remaining dummy rows, and the sum of free score masses is the number of remaining real rows. The angle cancellation of (274v) on this square consequently gives
$$
 \mathbb E[e^{-\widetilde\mu}{\cal P}_m(\widetilde Z)]
  =\frac N{m!}\exp\!\left(
        m+m\log(m/k)+\sum_{R}\log A_i+
        \sum_{J'}\log B_j-L(w_*)\right).
\tag{274ac}
$$
In detail the entry denominators $k$ supply $k^{-m}$ and every permutation uses each retained row and column factor once. For each free score there is a factor $1/(1+c_s(w_*))$ either from a selected entry or from an unselected score's expectation, besides the exponentials of the score masses. The dummy sum in $L$ adjusts $m$ in the exponential to the number of real rows. There is no random multiplier on dummy entries.

The left side of (274ac) is $C_E+o(1)$. To see that the comparison of Section B.8 applies, use (274v) as the full reference and the same angles on its real scores. The just-proved Frobenius and absolute marginal change bounds persist at $w_*$ by its sup bound. Hence (B.22) holds, the random perturbation difference has the same Frobenius bound times 3, and each retained component of the change in the random marginal errors is $O(d/k)$. In the supremum comparison after (B.22) the dummy entries have multiplier 1, so the factor 4 in the bound by the sum of absolute entry changes still suffices. The original supremum estimate uses the bins for $L/n$ in the second check after (274w). Here $L$ in the binning denotes the objective loss in Section 9.3. These facts give (37), (39) and (40) on the remaining square. All entries have the dense bound of Section 8. The comparison of the trace series, padded gauge inverses and quadratic forms after (B.22) uses only the Frobenius differences, norm gaps and the incidence matrices for the random entries, all verified here. Its moment bound uses the free section sums below $0.49$. This proves the asserted comparison, uniformly for $d=o(k)$.

**PROVED · Taking the ratio.** Divide (274ac) by the full version and solve for the count ratio $P_*$. The deleted row and column factors and $k^{-r}$ give the entry factors in $B_0$ except for the $H_s$. The scalar factorial and exponential terms remaining give $2r+O(r/n)$ in the log by the integral comparison in Section B.10. In $L(0)$ minus the full value at zero each removed score contributes $\log H_s$, providing the missing $H_s$ for the real prescriptions and the additional ones for $V$. Each free score contributes $\log(1-\tau_s)$. The dummy terms contribute minus the total deleted dummy mass. The latter mass plus $\sum_s\tau_s$ is exactly $2r-\sum_{I\times J}p_{ij}$ since the deleted lines have unit sums. Use the quadratic expansion of the free logs with remainder $O(k(r/k)^3)$ as in Section B.10. Substitution proves (274aa).

Every displayed correction term is $O(d^2/k)$ by the entry bound, the estimates on $\tau_s,e$ and the inverse bound. Fix a constant $K>2$ larger than the sum of the implied upper constants including the cubic error for $d\le k$. If no $\delta>0$ gives (274ab) for sufficiently large $k$, choose $k\ge l$ tending to infinity with violations at $d\le k/l$ for each integer $l$. Formula (274aa) along this sequence bounds the ratio by $\exp(Kd^2/k+o(1))$, a contradiction. Increase $K$ for the remaining finitely many cases, or shrink $\delta$ so only $d=0$ can occur in them.

**PROVED · Stress test.** A dummy assignment prescribes a vacant column of the injection. It does not occupy a score. Treating it as a true score constraint would insert an extra $H_s$ for every such assignment. The separate last sum in $L$ and the use of only real cells in $\tau_s$ prevent this error.

### 37.13. How many choices remain for an additional slot?

**PROVED · Statement.** Draw a uniform successful injection of the $k$ real slots into $2k$ columns. For $0\le i\le k$ put
$$
       X_i=\#\{j:\ j\ \text{unused and score }j-i\ \text{vacant}\}.
$$
At $i=k$ this counts available choices for the next slot. For $i<k$ it tests the same score rule again at an existing row coordinate, retaining all earlier scores and columns. Write $v(x)=1/A(x)$. For absolute constants $C_1,c_1>0$,
$$
 \Pr\big\{|X_i-kv(i/k)|\ge x\big\}
       \le C_1 \exp(-c_1 x^2/k)\qquad(x\ge0)
\tag{274ad}
$$
uniformly in $i$. Consequently the fractions $X_i/k$ differ from $v(i/k)$ simultaneously by $O(\sqrt{\log k/k})$ with probability tending to one. The chance of success on drawing a uniformly random remaining value at the next slot tends to $1/A(1)$, the same number as in (274z).

**PROVED · Upper and lower tails.** Denote a falling factorial by $(z)_a$. Use $Y_i=k-X_i$, the number of unused columns with score $j-i$ occupied. With the exact finite factors of Section 37.9 put
$$
        \mu_i=\sum_{j=0}^{2k-1} B_j H_{j-i},
       \qquad k-\mu_i=\sum_{j=0}^{2k-1} B_j f_{j-i}.
$$
Here $\sum_j B_j=k$ and $H_s+f_s=1$, including the endpoint $s=-k$. For $(Z,\lambda)$ equal to either $(X_i,\mu_i)$ or $(Y_i,k-\mu_i)$, we claim that with $K_1$ large and $\delta_1>0$ small,
$$
       \mathbb E (Z)_a\le K_1\exp(K_1 a^2/k)\lambda^a
           \qquad (0\le a\le\delta_1 k).
\tag{274ae}
$$

Expand the falling factorial in ordered distinct columns $j_1,\ldots,j_a$. To be unused they must be assigned to different dummy rows. Sum over the $(k)_a$ possible row lists. For $X_i$ prescribe these assignments together with the $a$ vacancies, all different since $i$ is fixed. Bound each probability by (274ab) with $d=2a$. The product there is $\prod_l(B_{j_l}/k)H_{j_l-i}$. Since $(k)_a\le k^a$, extending the column sum to all lists gives the claimed bound. For $Y_i$, in addition to the dummy assignments choose a real cell for each score $j_l-i$. These choices exhaust the event since occupied scores are used exactly once. For a compatible choice use (274ab) with $2a$ prescriptions. In summing the resulting products of real entries one may drop every compatibility constraint, since they are nonnegative. This gives exactly $\prod_l f_{j_l-i}$ in the enlarged sum, including zero if a score is impossible. The same bound on $(k)_a$ and extension of the column sum give (274ae). Take $\delta_1\le\delta/2$ and $K_1\ge4K$.

For $0<t\le k$ take $a=\lfloor c t\rfloor$ with $0<c\le\min(\delta_1,1/2,1/(8K_1))$. On $Z\ge\lambda+t$ we have $(Z)_a\ge(\lambda+t/2)^a$. For $\lambda>0$ use
$$
   \log(1+t/(2\lambda))\ge\log(1+t/(2k))\ge t/(4k),
$$
the last step by integrating $1/(1+u)$ up to $t/(2k)$. Dividing (274ae) by the lower bound gives at most $K_1\exp(-at/(8k))$, since $K_1a^2\le at/8$. If $ct\ge2$ use $a\ge ct/2$, and otherwise increase the constant to bound the probability by a constant times $e^{-ct^2/(16k)}$. If $\lambda=0$ and $a\ge1$, (274ae) already gives probability zero. For $t>k$ the probability is zero. Applying the two choices of $Z$ thus controls both tails about $\mu_i$.

The finite factors are within $O(1/k)$ of the continuum samples by Section 37.9. The scores $(j-i)/k$ differ by $1/(2k)$ from $y_j-i/k$. Lipschitz continuity, midpoint summation and the row equation give
$$
    \frac{\mu_i}k=\int_0^2 B(y)H(y-i/k)\,dy+O(1/k)
                 =v(i/k)+O(1/k).
$$
Replacing $t$ by $x/2$ for $x$ larger than twice the uniform constant in the unscaled error, and increasing $C_1$ for bounded $x$, proves (274ad). A sum over $k+1$ indices proves the simultaneous assertion by taking $x=M\sqrt{k\log k}$ with $c_1M^2>2$. Since the fractions lie in $[0,1]$, on the high probability event their mean errors are bounded by this same tolerance and the exceptional event costs at most its probability. In particular
$$
     \frac{U(k+1,2k)}{U(k,2k)}=\mathbb E(X_k/k)
                  \ \longrightarrow\ v(1).
$$
Indeed the first $k$ slots of a random injection of $k+1$ slots are uniform, and conditional on those slots the last is a uniform unused column. This verifies (274z) a second way using (274x) with $h=-2$.

**PROVED · Stress test.** The upper tail for $X_i$ alone gives no lower tail with a Gaussian bound. Even its mean would not suffice. The second use of (274ab) represents each occupied label by an actual real cell. This avoids division by a small score mass near the edge, and handles simultaneous conflicts of the chosen labels with the unused columns by discarding only nonnegative terms in an upper bound.
