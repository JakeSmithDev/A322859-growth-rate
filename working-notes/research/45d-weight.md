### 45.5. Preserving the entropy in the repair

**PROVED · Weight target.** Let $k'$ be the number of lengths in the main placement set. There are $2k'$ remaining positions. The initial deletions cost $o(k)$ vertices and the reserve costs $o(k/\log k)$, so $k'/k\to1$ and $k_0-k'=o(k/\log k)$. We need positive edge weights $w_e$ with each degree 1 such that, for any specified $\eta>0$ and finitely many continuous tests $\psi$ of norm at most 1,
$$
 \begin{aligned}
              b/k\le w_e&\le B/k,\\
       \left|\frac1k\sum_e w_e\psi(d/k,x/k)-\iint U\psi\right|
             &\le\eta,\\
        \frac1k\sum_e w_e\log(k w_e)&\le\iint\varphi(U)+\eta .
 \end{aligned}
\tag{497}
$$
Here $b,B$ are positive constants independent of $k$. These estimates are needed only for sufficiently large $k$ at the fixed tolerance.

For a positive Lipschitz $U$ on the triangle bounded away from zero, take $w_e^0=U(d/k,x/k)/k$ on surviving edges. The row degrees on the full board are left sums over $0\le y<2-d/k$ with error $O(1/k)$ by Lipschitz continuity. For position $x$, the two sums use $d/k$ from $1/k$ to $\min(1,(2k-1-x)/k)$ for a start and to $\min(1,x/k)$ for a target. Comparing each sum with the corresponding integral in (491) again gives $O(1/k)$ error including the possible extra interval at the first endpoint. The marginal equations hold everywhere by continuity of the integrals with their moving limits. Deletions change each degree by $o(1)$ by the bound on the number of edges containing a pair. The correction of Section 45.4 is uniformly $o(1/k)$ per edge. This leaves all weights between two positive multiples of $1/k$. The two normalized totals in (497) converge to their targets by the grid sums, since deleting $o(k)$ vertices affects $o(k^2)$ cells and the functions are uniformly continuous on the compact domain. Boundary mesh squares have total area $O(1/k)$. In particular this construction applies to
$$
            U_0(d,y)=P_*(d,y-1)
$$
by (480)–(481). Write $v_e$ for its **corrected** weights, so $b_0\le k v_e\le B_0$ for positive constants $b_0,B_0$ independent of $k$.

**PROVED · Unbounded and vanishing targets.** Now take any $U$ in (491). Write $U_M=\min(U,M)$ with $M\ge2$ and $\tau_M=\iint(U-U_M)$. Then $\tau_M\log M\to0$ since it is bounded by $\int_{U>M}\varphi(U)$ which tends to zero. Extend both densities by zero on the rest of the rectangle $[0,1]\times[0,2]$. On each surviving edge of (492) start with
$$
       a_{d,x}=k\int_{(d-1)/k}^{d/k}
                    \int_{x/k}^{(x+1)/k} U_M(t,y)\,dy\,dt .
$$
These weights are at most $M/k$. With $M$ fixed the number of excluded cells meeting the triangle due just to the diagonal boundary is $O(k)$ and the number lost to deletions is $o(k^2)$. Thus $k^{-1}\sum a_e\psi(e)$ tends to $\int U_M\psi$ by uniform continuity on retained cells, and
$$
       k^{-1}\sum_e a_e\log(k a_e)
                    \le\iint\varphi(U_M)+o(1)
                    \le\iint\varphi(U)+o(1)
$$
by convexity on each cell and the lower bound $-1/e$ on the integrand of excluded cells. In this section $\psi(e)$ abbreviates $\psi(d/k,x/k)$.

The sum of the absolute degree errors of $a$ divided by $k$ is at most $3\tau_M+o(1)$. Here are details for the marginal in which the discretization changes the interval. First include all cells with $d=1,\ldots,k$ and $x=0,\ldots,2k-1$, allowing target indices outside the range. The length and start degrees agree exactly with $k$ times the mass under $U_M$ of the corresponding marginal cells. For the target marginal, compare assigning the mass at $(t,y)$ to $x+d=\lfloor ky\rfloor+\lceil kt\rceil$ instead of $\lfloor k(y+t)\rfloor$. In the absolute sum of unscaled cell masses the difference tends to zero for fixed $M$. To prove this first use a continuous function on the rectangle in place of $U_M$. For each $t$ in one fixed mesh interval the two assignments use, for each output index $j$, the $y$ intervals
$$
      [(j-\lceil kt\rceil)/k,(j+1-\lceil kt\rceil)/k),\qquad
      [j/k-t,(j+1)/k-t).
$$
They are translates at distance at most $1/k$. Integrating the continuous function on them differs in total over $j$ by at most twice its modulus of continuity at $1/k$ plus $O(1/k)$ for the endpoint strips. Here intervals are clipped to $[0,2]$, so at most four entries have different clipped lengths. Integrate also in $t$. For a general $U_M$ use a continuous approximation in integral of absolute error as in (460); each assignment changes in absolute sum by at most that error. This proves convergence for the target bins. Replacing $U$ by $U_M$ costs at most $\tau_M$ in each of the three marginal masses, while the original length marginal and combined endpoint marginal satisfy (491). Removing the excluded cells costs $o(1)$ more in normalized degree sums for fixed $M$. Restricting to surviving vertices proves the asserted error.

First trim all excessive degrees by multiplying the edge weights as in Section 44.5. The lost total weight is at most $3\tau_M k+o(k)$. Hence the sum of the nonnegative deficits is at most $12\tau_M k+o(k)$, since each lost unit is counted at three vertices. Next for each vertex distribute its deficit equally over all incident surviving triples. There are at least $k/2$ such triples. These distributions are added simultaneously using the deficits before addition. Each vertex now has its own deficit filled. Its extra load from all other vertices is at most
$$
               \frac4k(12\tau_M k+o(k))
$$
since two vertices share at most two triples. Each weight increased from its trimmed value by at most $6/k$. In particular the new weights $a'$ satisfy
$$
   0\le k a'_e\le M+6,\qquad
   \|{\bf1}-Aa'\|_\infty=O(\tau_M)+o(1),\qquad
   k^{-1}\sum_e|a'_e-a_e|=O(\tau_M)+o(1)
\tag{498}
$$
with absolute constants in the big-$O$ terms.

Mix in a fraction $\theta>0$ of the weights $v$ above. The lower bound after multiplication by $k$ is now $\theta b_0$. The degrees are still within $O(\tau_M)+o(1)$ of 1. Apply (496) to make them exact. The scaled edge correction is uniformly $O(\tau_M)+o(1)$ with constant independent of $M$. Choose $\theta$ small, then $M$ large, then $k$ large so this is below $\min(1,\theta b_0/2)$. This ensures the first line of (497). The normalized test error is bounded by $\tau_M+O(\tau_M)+O(\theta)+o(1)$, using (498), the total masses and the uniform correction.

**PROVED · Entropy cost of these operations.** If two lists in $[0,D]$ with $D\ge1$ and at most $2k^2$ entries differ in total absolute sum by $k^2\lambda$, the change in the sum of their $\varphi$ values divided by $k^2$ is at most
$$
             \lambda(1+\log D)+\lambda\log(2/\lambda)
                   \qquad(0<\lambda\le1/2).
$$
For an increase at an entry by $h$ the upward change is bounded by $h(1+\log D)$ by the derivative bound above. The downward change is bounded by $-\varphi(h)$ by superadditivity of $\varphi$. Use this latter bound only on the entries with downward change, interchanging the two lists separately at each entry so the argument always increases. Jensen's inequality with padding by zeros bounds that sum by $k^2\lambda'\log(2/\lambda')$, with $0\le\lambda'\le\lambda$ from just these entries. The function is increasing up to $1/2$. Zero difference costs zero.

Apply the estimate to the **scaled** weights in (498), then to the final correction, using $D=M+7+B_0$. For each application $\lambda\le C\tau_M+o(1)$, so the upper limit of the error tends to zero as $M\to\infty$ by $\tau_M\log M\to0$. For the intermediate mixture itself use convexity. The normalized cost of $v$ is bounded independently of $M$, and the cost of $a'$ is bounded below by $-2/e$, so the increase is at most $O(\theta)$ independently of $M$. This proves the last line of (497) in the same order of choices of parameters.

**PROVED · Stress test.** Small total error of the degrees alone permits a deficit of 1 at one vertex. Applying (496) immediately to such a vector could require removing too much weight on some edges. Distributing only the deficits after trimming converts total error into a uniform bound because any two vertices share at most two edges. Mixing the positive weights **after** that step avoids the need for a lower bound depending on the truncation height.
