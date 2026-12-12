### 45.6. Almost all lengths and then every length

**PROVED · Random placement on the main set.** Use the weights of (497). Set
$$
        T=\log k',\qquad r=\lceil k'/T^{10}\rceil,\quad
        m'=k'-r,\qquad q_j=1-j/k'\quad(0\le j\le m').
$$
There are $k'$ lengths and $2k'$ positions, all of weighted degree 1. The weight sum is $k'$ by the lengths. At step $j$ take the variables of Section 4 with $q_w=q_j$ for every vertex, $n$ there replaced by $k'$. Thus each free edge has weight $w_e q_j^{-3}$ for selection with normalizer $Z$. Use the same $D_w$ and error $E_j$ as there, stopping when the error exceeds $1/2$ or after $m'$ choices. Summing over the $k'-j$ free lengths gives (9) with $k'$ exactly as for rows. Before the stop there is an available edge.

We give the changes to the concentration proof because all three types of factors now tend to zero. The vertex inclusion probability is $D_w/(q_j Z)$ on free vertices and differs from $1/(k'q_j)$ by at most $4E_j/(k'q_j)$. Any two vertices occur together with probability at most $4B/((k')^2 q_j^3)$ from the two-edge bound, $k'\le k$ and $Z\ge k'/2$. Hence the escape calculation (11) still holds with a fixed change of constant. In $D_w$ at most six terms can be killed by the newly occupied vertices other than $w$. For
$$
                  W_c=(k')^{-1}\sum_e w_e c_eY_e
$$
the absolute removed sum is bounded by $3\|c\|_\infty\max_w D_w/(k'q_j)$. The reciprocal-factor estimates of (12) apply unchanged since $k'q_j\ge r\to\infty$. Consequently, for each $D_w$ and $W_c$, the drift in absolute value is at most $C(E_j/(k'q_j)+1/((k')^2q_j^3))$ and each increment is bounded by $C/(k'q_j^2)$. Take $c_e=\log(k w_e)$ and the specified tests. These coefficients have a common bound at fixed parameters.

Now $q_j\ge T^{-10}$. Using (13) on centered increments up to each time gives a probability at most $2\exp(-c(k')^{1/3}/T^{40})$ for an error beyond $(k')^{-1/3}$ per variable and time. There are $O((k')^2)$ such choices. On their simultaneous good event up to the stop,
$$
 E_j\le (k')^{-1/3}+C T^{30}/k'
                             +C\sum_{i<j}\frac{E_i}{k'-i}.
$$
The iteration of Section 4.3 bounds $E_j$ by the first two terms multiplied by $(k'/r)^C\le T^{10C}$. This is at most $(k')^{-1/4}$ for large $k'$, excluding early termination. Summing the drift also for $W_c$ gives a uniform $o(1)$ difference from the initial values, since the extra drift is $O((k')^{-1/4}\log(k'/r))$. As in (17), the conditional mean of a selected $c_e$ is $k'W_c/Z$ and the centered sum stays within $(k')^{2/3}$ with probability tending to 1 by (13), taking zero observations after stopping. It follows that on an event of probability tending to one
$$
                  \sum_{\rm chosen} c_e=\sum_e w_e c_e+o(k)
\tag{499}
$$
for all the tests including the log, since $m'/k'\to1$. All these bounds use only the fixed tolerance, weight bounds and number of tests once $k'$ is comparable with $k$.

**PROVED · Number of partial matchings.** The log probability of an ordered path in this event is
$$
 \begin{aligned}
  \sum_{\rm chosen}\log(k w_e)-m'\log k
                -3\sum_{j<m'}\log q_j-\sum_{j<m'}\log Z(j)
   =\sum_e w_e\log(k w_e)-m'\log k-m'\log k'+3k'+o(k).
 \end{aligned}
$$
Indeed the $q_j$ sum of logs is $\log(k'!)-\log(r!)-m'\log k'=-k'+o(k)$ since $r\log k'=o(k)$, and $\log(Z/k')=o(1)$ uniformly. Divide the resulting lower bound on path count by $m'!$. Since $m'\log k'-\log(m'!)=k'+o(k)$ and $k_0-m'=o(k/\log k)$, the log count of partial matchings is at least
$$
               k_0\log k-2k-k\iint\varphi(U)-\eta k-o(k).
\tag{500}
$$
They satisfy the tests to within $\eta+o(1)$ by (497) and (499).

**PROVED · Matching the unused vertices.** Only $r$ main lengths and $2r$ main positions remain uncovered. Their union is balanced and even by Section 45.3 and deletion of actual triples. Use the following steps, keeping the entire reserve unused until now.

1. Cover each uncovered main length with two as yet unused flexible positions. Cover each uncovered main position with an unused flexible length and a further unused flexible position. This uses $2r$ flexible lengths and $4r$ flexible positions. Each step has a choice by the two list properties of Section 45.3. At most $O(r)$ possibilities in any relevant list are spoiled because each previously used flexible vertex lies in at most two triples with the specified main vertex. Here $r=o(b)$ and $b=o(k/L^6)$ with $L=\log k$.
2. Complete the four quotas using flexible vertices only. The still needed numbers of lengths of either parity are $b-O(r)$ each and the position counts are $2b-O(r)$ each. They are balanced because the original quotas and the numbers used above are balanced. They also have even total parity, since the sum of the used main and flexible indices is even, and the main part is even. For every needed odd length use one position of each parity. Both remaining position counts are then nonnegative for large $k$, and even by the parity condition. They require pairs of like parity, exactly as many as the remaining even lengths by balance. Choose an as yet unused flexible length of the required parity at each step. It has at least $c k/L^6$ flexible pairs of the required starting parity by construction, of which at most $O(b)$ touch previously used positions. Thus all these choices can be made.
3. The used flexible vertices now meet the four quotas exactly. Match the rest of the reserve by the predetermined assignment graph and the appropriate choice of edges of (494) on every path. This covers every remaining vertex once.

The resulting perfect matching contains the entire partial matching. The choices in these steps can be made deterministically, so each perfect matching has at most $\binom{k_0}{m'}$ preimages. Indeed its edge set contains exactly one edge for each of the $k_0$ lengths. Selecting the $m'$ original lengths determines all their original edges. The log multiplicity is at most $(k_0-m')\log k=o(k)$. The added edges affect each normalized bounded test by at most $(k_0-m')/k=o(1)$. Taking $\eta$ arbitrarily small in (500), in particular below the required test tolerance, proves (493) and completes the proof of (488)–(490).

**PROVED · Stress test.** A flexible vertex used for one leftover could have invalidated the rest of a preassigned matching. The assignment graph permits **every** choice of vertices that meets the quotas, while the second step enforces those quotas regardless of the parities of the individual leftovers. The reserve itself is large compared with the leftover but small compared with $k/\log k$. It is only the size of the reserve and the leftover that is charged in the inverse count, even when the initial forced list in Section 45.1 has size much larger than $k/\log k$.
