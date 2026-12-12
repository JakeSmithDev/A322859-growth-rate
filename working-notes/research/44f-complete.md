### 44.6. Counting the completed injections

**PROVED · Probability of a partial matching.** The log probability of each ordered path on the good event is at most
$$
         -m\log k-m\log\nu+3\nu+
                    \frac m\nu\sum_e b_e\log(k b_e)+o(k).
\tag{465}
$$
Indeed $\sum_{j<m}\log Z(j)=m\log\nu+o(k)$ by the uniform estimate on $W_1$, and (464) gives the sum of the log weights after subtracting $m\log k$. The log of the reciprocal product of the three $q_w(j)$ is at most $-3\log(1-j/\nu)$. The sum of these upper bounds is at most $3\nu$ by the left rectangle inequality for the increasing function $-\log(1-t)$ of integral 1 over $0\le t<1$.

Divide the lower bound on the number of good paths by $m!$, using their total probability $1-o(1)$ and (465). Since $m\log\nu-\log(m!)=m\log(\nu/m)+m+O(\log k)\ge m-O(\log k)$, this gives at least
$$
 \exp\left\{m\log k-2sk-k\mathcal D(g,\pi)
       -O\big((\delta+\epsilon|\log\epsilon|)k\big)-o(k)\right\}
\tag{466}
$$
different partial matchings per good string. To check the constants, $m-3\nu\ge-2sk-\delta k-1$ and $1-m/\nu=O(\delta)$. Thus (463) and its lower bound control the cost after multiplication by $m/\nu$, independently of $M$. By (462) and (464) each required normalized edge test is within $O(\epsilon+\delta)+o(1)$ of its value at $g$.

**PROVED · Restoring the missing power of $k$.** There are $r_0=N-m=\delta k+O(1)$ missing rows including any extra rows. Choose $r_0$ of the unused columns deterministically, for example the first ones. Pair the two sets in increasing order. At each such pair $(i,j)$ use any currently present candidate for the switch in Section 5.1. Initially we have at least $c_\theta k/5$ per pair. Each switch spoils at most five for a given pair, one by deletion and at most two per added label by injectivity. Take $\delta$ small enough, depending on $\theta$, that every step leaves at least $c_\theta k/10$ choices at the next required pair for large $k$. This order of choices of parameters is possible because $c_\theta$ is independent of $\epsilon,M,L$. Each switch removes one cell and adds two, changing any normalized bounded edge test by at most $3/k$.

This gives a factor at least $(c_\theta k/10)^{r_0}$ in counting paths from partial matchings to full injections. Given the output and the **sets** of initially missing rows and selected unused columns, the entire sequence of pairs is determined. In reverse order the cell in row $i$ and the cell in column $j$ determine $j'$ and $i'$ for reconstructing the unique deleted cell $(i',j')$. Hence the full inverse recovers the partial matching and every forward choice. The two sets have at most $\binom{N}{r_0}\binom n{r_0}$ encodings. Their total log cost is $O(\delta|\log\delta|k)+o(k)$ by the factorial estimate. A list of $r_0$ freely chosen pairs would incur a much greater cost. Here the factor $k^{r_0}$ restores precisely the leading power lost in (466).

**PROVED · Distinguishing strings.** The initial string has $sk+o(k)$ nonempty column marks and $sk+o(k)$ occupied labels. The partial matching uses $m$ of each with these marks, so the string obtained by recording the partial matching differs on at most $2\delta k+o(k)$ sites. One switch can change at most two column marks and three label marks. The final string therefore differs from the initial one on at most $7\delta k+o(k)$ sites. For a fixed final string the number of possible initial strings is at most
$$
         \sum_{j\le 8\delta k}
              \binom{k|\mathcal I|}{j}|\mathcal A|^j
             \le\exp(O(\delta|\log\delta| k)+o(k))
$$
for small fixed $\delta$, by applying the same factorial estimate to the largest term. Each changed site affects at most $l$ starts of a word of any fixed length $l$, so all specified word integrals change by $O_l(\delta)+o(1)$ for bounded tests. This also addresses the extra columns at the boundary of the board.

**PROVED · Lower bound.** Multiply the number of strings from (461), the partial count (466) and the number of switches, and divide by the two encoding bounds. Each output has its final string fixed by the injection. The inverse and string bounds therefore cover all multiplicities. Since $N\log k=sk\log k+o(k)$, the normalized log count after subtracting $s\log k$ is at least
$$
          \mathcal F(g,\pi)
             -O_\theta(\delta|\log\delta|)
             -O(\epsilon|\log\epsilon|)-o(1).
$$
For the given neighborhood first choose $\theta$ small, then $\delta$ small, then $\epsilon$ small. Choose the kernel approximations, and choose $L$ large for the finitely many word tests. For all large $k$ the outputs are in the neighborhood by (462), (464) and the tests after the switches. Taking the lower limit and sending $\epsilon,\delta,\theta$ to zero in that order proves (453). There is a feasible profile of finite cost by the product trial of Section 44.4, and the upper bound $\mathcal F\le h(\pi)-2s-\sum\iint\varphi(g_{ab})$ from (454) is uniformly finite. Compactness of the superlevel sets yields attainment. Applying both inequalities to the whole space and subtracting this maximum gives the asserted probability bounds.

**PROVED · Stress test.** The lower bound would break down if the marked sites were sampled independently from their single-site marginals. That would generally lose the desired word frequencies. Conversely a sampled block law can force an entire run of neighboring sites to agree. We use independence of distinct blocks only after excluding within-block edges at cost $O_L(k)$ out of order $k^2$. The switching choices involve additional sites which can coincide with the original ones. The product component in the **block law** lower-bounds the probability of the simultaneous requirements even at those coincidences. Finally, the arbitrary unfilled rows are handled by deterministic ordered pairing, so taking a positive $\delta$ costs no unaccounted $\delta\log k$ term.
