## 5. Completion and the number of paths

### 5.1. A replacement for every pair

**PROVED.** Fix a row $i$ and column $j$, whether free or occupied. A chosen cell $(a,b')$ is a candidate for $(i,j)$ if $a\ne i$, $b'\ne j$, and the two labels
$$
 \sigma(i,b'),\qquad \sigma(a,j)
$$
are distinct and both unused. Write $N_{ij}(k)$ for the number of candidates after $k$ choices, frozen from $\tau$ onward. For any fixed new label, at most one existing candidate has that first label, since the chosen columns are distinct and row $i$ has distinct labels. At most one has that second label by the analogous column property. Hence at most two candidates are lost in a step, and at most one is added.

Before stopping, any free label has conditional probability at most $3/(n\gamma)$ of being taken, because $D_s\le3/2$, $Z\ge n/2$ and $q_s\ge\gamma$. Thus the expected loss is at most $6N_{ij}(k)/(n\gamma)$.

There is a positive lower bound on the chance to add a candidate during each of the first $k_0=\lfloor n/10\rfloor$ steps before stopping. Among all $n^2$ possible $(a,b')$ the used rows and columns exclude at most $2kn$ cells, and the used labels exclude at most $kn$ more, since each label occurs at most $n$ times. A previously used first or second cross label excludes at most another $2kn$ cells in total. The equalities $a=i$, $b'=j$ exclude at most $2n$ cells. Finally $\sigma(i,b')=\sigma(a,j)$ excludes at most $n$ cells, since for a fixed $a$ there is at most one such $b'$. Thus at least $n^2-5kn-3n\ge n^2/3$ cells remain for all large $n$. Their own labels differ from both cross labels by injectivity in their column and row. Choosing any of these cells therefore creates a candidate, and each has probability at least $(b/n)/(3n/2)$ by (9). In particular one may take $c_0=2b/9$.

Set $C_1=6/\gamma$ and $N=N_{ij}$. We have proved
$$
 \mathbb E[\Delta N\mid\mathcal F_k]\ge
 c_0\,{\bf1}_{k<k_0}-(C_1/n)N(k) \quad (k<\tau).
\tag{15}
$$
Let $\xi_k$ be the actual increment of the stopped process minus its conditional expectation. It has absolute value at most 3. For $n>2C_1$ put $d=1-C_1/n$. Without conditioning on a good run, apply (13) to $\sum_{k<m}d^{m-1-k}\xi_k$. Its absolute value is at most $n^{2/3}$ except with probability at most $2\exp(-n^{1/3}/18)$. Summing over $n^2$ pairs still gives a probability tending to zero. Intersect with (14). On this intersection we can iterate (15) through step $m$, obtaining simultaneously
$$
 N_{ij}(m)\ge c_0 k_0 d^m-n^{2/3}\ge c_2 n
\tag{16}
$$
for some $c_2>0$ and all large $n$. Indeed $m\ge k_0$ and $\log(1-z)\ge-2z$ for $0\le z\le1/2$ by integration, giving $d^m\ge e^{-2C_1}$.

**PROVED · Switch and inverse.** For a free row $i$ and free column $j$ choose a candidate $(a,b')$. Remove it and add $(i,b')$ and $(a,j)$. The new cells have different rows and columns, meet no surviving row or column, and use two different unused scores. This increases the matching size by one. For any pair the candidate count drops by at most five, one for the deleted cell and at most two for each new score. Freeing an old score can only help. Since $5r=o(n)$, (16) permits $r$ successive switches. Resolve all choices by fixed orders. The number of partial preimages of a full matching is at most $n^{2r}$. Each inverse step needs only the pair $(i,j)$ because the current cell in row $i$ identifies $b'$ and the current cell in column $j$ identifies $a$. Reversing the list of $r$ pairs recovers the partial matching. The log multiplicity is at most $2r\log n=o(n)$.

### 5.2. Probability of a typical ordered path

**PROVED.** For each $0\le k<m$ define a deterministic array
$$
 c_e^{(k)}=\log(nw_e)-\log(1-k\lambda_{\sigma(e)}/n).
$$
These arrays are uniformly bounded because $nw_e\in[b,B]$ and $1-k\lambda_{\sigma(e)}/n\in[\gamma,1]$. Take precisely this family in (14). For the actually chosen $e_k$ the conditional mean of $c_{e_k}^{(k)}$ before the stop is $nW_{c^{(k)}}(k)/Z(k)$. On (14), (9) shows that this is
$$
 \frac1n\sum_e w_e c_e^{(k)}+o(1)
$$
uniformly in $k$. Apply (13) to the sum of the centered observations, putting observations and means equal to zero after the stop. With probability tending to one the difference between the sum and its conditional-mean sum is at most $n^{2/3}$, since the increments are bounded by a fixed constant. Intersecting with (14) and (16), we obtain
$$
\sum_{k<m}c_{e_k}^{(k)}
 =\sum_e w_e\log(nw_e)
   -\sum_s\int_0^1\lambda_s\log(1-t\lambda_s)\,dt+o(n).
\tag{17}
$$
For clarity, the first term before replacing $m/n$ by 1 has factor $m/n$, costing $O(r)$. For the score term the sum over cells sharing a label has weight $\lambda_s$. Each integrand has derivative bounded by $1/\gamma$ and absolute value at most $|\log\gamma|$, so the normalized left sum has error $O(1/n+r/n)$ per label. There are $O(n)$ labels. Substitution $u=1-t\lambda_s$ gives the integral $-\lambda_s-(1-\lambda_s)\log(1-\lambda_s)$, also valid for $\lambda_s=0$. The sum of all $\lambda_s$ is $n$.

The probability $\pi$ of any specific ordered path of this good event is the product of its transition probabilities. Its log satisfies
$$
\begin{aligned}
 \log\pi
 &=\sum_{k<m}\big[c_{e_k}^{(k)}-\log n-2\log q(k)-\log Z(k)\big]\\
 &=-2n\log n+3n+\sum_e w_e\log(nw_e)
               +\sum_s\varphi(1-\lambda_s)+o(n).
\end{aligned}
$$
Indeed $\log Z(k)=\log n+O(n^{-1/4})$ by (9) and (14), and
$\sum_{k<m}\log q(k)=\log(n!)-\log(r!)-m\log n=-n+o(n)$
by the factorial estimate and $r\log n=o(n)$. The remaining $+n$ comes from (17). Each error is uniform over the specified paths.

**PROVED · From paths to permutations.** The event has probability $1-o(1)$. If $B_n$ denotes the displayed expression for $\log\pi$ without its error, its number of paths is at least $(1-o(1))\exp(-B_n-o(n))$ by the maximum individual probability. A partial matching has at most $m!$ orders. Each full matching has at most $n^{2r}$ partial preimages under completion. Divide by both factors, use $\log(m!)=n\log n-n+o(n)$ since $0\le\log(n!)-\log(m!)\le r\log n$, and obtain exactly (8).

### 5.3. Conclusion and checks on the proof

**PROVED.** The A322859 labels have the required injectivity. Apply (8) to the weights of Section 3 with $\gamma=\eta/2$, subtract $\log(n!)$, divide by $n$ and use (7). This yields $\liminf n^{-1}\log P_n\ge\Phi(g)$ for each fixed target satisfying (5). Section 3 then gives $\liminf n^{-1}\log P_n\ge V$. Together with Section 2 this proves (1), and continuity of $\exp$ gives $\rho=e^V$.

**PROVED · Stress test.** The weakest part of the completion argument would be extrapolating many early candidates to the end by an independence assumption. Inequality (15) uses a conditional upper bound on the hazard of each of the two required scores. The deterministic contraction factor $d$ in (16) permits a single concentration estimate for their accumulated losses for each pair. No independence among candidates or future leftover pairs is used. In the process estimate the omitted vertex in $D_v$ prevents an order-one jump on occupying $v$. The deterministic arrays in (17) are all fixed before the run, so selecting the array for the current time introduces no assumption of concentration for an adaptively chosen test.
