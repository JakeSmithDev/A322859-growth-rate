### 44.3. Upper bound for the joint count

**PROVED · Concentrating on one list.** Take a subsequence attaining the upper limit in (453), assumed greater than $-\infty$. It is finite since there are at most $n^N$ injections. At a fixed level $p$ record the board masses on dyadic squares of side $2^{-p}$ and the word masses for lengths up to $p$ on intervals of this mesh. For the words count sites by their left endpoints. For each level there are finitely many entries $L_p$ independent of $k$, and each entry has $O(k)$ possible values after multiplication by $k$. Choose the largest $p\le\sqrt k$ with $L_p\le\sqrt k$, for large $k$. This goes to infinity. Hence the number of lists is at most $\exp(O(\sqrt k\log k))$. Retain the largest family from the closed set with one common list. This does not change the upper limit.

For this uniform family of $M$ injections put $p_e=\Pr(e\text{ chosen})$. By summing the row entropies,
$$
     \log M\le-\sum_e p_e\log p_e
       =N\log k-k\sum_e (p_e/k)\log(k p_e).
$$
The final sum is bounded above. It is the cost of the mean edge measures with reference mass $1/k^2$ at each grid cell. For the compactness argument in Section B.4 use regular cells $r<vk,l<uk$ on the board rectangles. The $O(k)$ extra cells have total reference mass $O(1/k)$ and edge mass $O(1/k)$, since only boundedly many extra rows and columns occur. Their cost is at least minus their reference mass divided by $e$, by the minimum of $\varphi$. The remaining total mass tends to $s$, so the fixed-mass argument applies by rescaling by a factor tending to one. Indeed if the original mass and cost are $M_0,C_0$, multiplying the mass by $w$ changes the cost to $w C_0+w M_0\log w$. On any fixed dyadic piece the regular grid reference converges to area.

Pass to a subsequence giving board measures $g$ of finite cost and limiting word system $\pi$ as in Section 44.2. These are common limits for **every** sequence of family members. The common list gives identical masses on each fixed mesh for large $k$, with at most the two endpoint cells to adjust for spreading out the word indicators. Uniform approximation of continuous functions on a fine mesh proves the claim. Hence the limit belongs to the closed set. Relations (451) follow by summing over rows and by the exact mark definitions. In using the latter the shifts divided by $k$ converge and tests are uniformly continuous.

**PROVED · Entropy of the marks.** Write $W$ for the whole random string of marks under this family. Fix $m$. Divide into disjoint blocks of length $m$, first taking a prefix of length $j$ for each $0\le j<m$. Subadditivity gives an upper bound for $H(W)$ by the sum of the block entropies plus $2m\log|\mathcal A|$ for the two ends. Average these inequalities over $j$. Every completely contained length-$m$ word now contributes its entropy divided by $m$. For starts in a fixed dyadic interval the sum of their entropies is at most the number of starts times the entropy of their mean law, by concavity. The law averaged over those starts tends to the average of $\pi_m$ there by the common list, as omission of an end strip of $m$ sites costs $O(m/k)$ in mass. Divide by $k$, pass to the limit and then refine the intervals as in Section 44.2. Thus
$$
                  \limsup H(W)/k\le h(\pi).
\tag{458}
$$

**PROVED · Given the marks.** Conditional on $W$, reveal the chosen cells in uniform random order of the rows, independent of the injection. Use the entropy chain rule and weight each available cell by $\exp f_{ab}(r/k,l/k)$ as in Section 2.1. The entropy plus the mean of its test is at most the expected log of the available weight. More explicitly, for a probability law $p$ supported on a list of positive weights $w_j$, subtracting $H(p)+\sum p_j\log w_j$ from $\log\sum w_j$ gives the nonnegative divergence from the normalized weights.

For row $i$ begin with the list (457), and delete choices whose column or label has been used in the preceding reveals. In the completed injection each alternative in the list has **two** other owners. Its column is used in the specified class, and its label is occupied. Neither owner is $i$, by injectivity in its row. If both owners were the same row then its placed cell would have the column and label of the alternative, impossible by injectivity in the column. Given the injection and the time of row $i$, with fraction $t$ of the time interval remaining, each alternative survives with probability $t^2$. The chosen cell survives for certain. With $C=\exp(\max|f|)$ including the extension, concavity of the log therefore gives the row bound
$$
 \begin{aligned}
  \int_0^1\log(C+t^2D_i(f))\,dt
      &\le \log k-2 +D_i(f)/k-1+O_f(k^{-1/2}).
 \end{aligned}
\tag{459}
$$
Indeed tangent-bound at $D_i=k$. At that value the integral is $\log k-2$ plus $\int_0^1\log(1+C/(kt^2))\,dt=O_f(k^{-1/2})$. Substitute $u=t\sqrt{k/C}$. The new integrand is bounded by $\log 2-2\log u$ up to 1 and by $1/u^2$ above 1. The linear term is $(D_i/k-1)(1-\int_0^1 C/(C+kt^2)\,dt)$, and the last integral is $O_f(k^{-1/2})$ by the same split. Also $D_i/k$ is bounded for fixed $f$.

Since $W$ is determined by the injection, its entropy and the conditional entropy add to $\log M$. Sum (459) and subtract the expected tests of the selected cells. The convergence in (457) is uniform over the common list by the sequence statement above, as is convergence of the edge tests since the limits have densities. Equations (455) and (458) give
$$
 \limsup\left(k^{-1}\log M-s\log k\right)
               \le h(\pi)-3s+\mathcal U_f(g,\pi).
$$
Taking the infimum by (456) proves the upper bound in (453).

**PROVED · Stress test.** Knowing just the column owners would leave vacant scores as alternatives with only one competitor. Here the label indicators are also fixed before the row exposure. The cost of describing these extra indicators is included in (458). The only independence in computing $t^2$ is that of the separate reveal times of the two owners.
