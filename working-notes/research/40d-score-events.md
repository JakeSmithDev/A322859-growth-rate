### 40.4. Which scores are empty or used once

**PROVED · Uniform exponential bounds.** Fix $a>0$, $a\le x\le1$, $N=X$ or $Y$ and give each permutation probability proportional to $x^N$. Denote this law by $\mathbb P_x$. For each score $s$ let $\chi_s$ be any real function of its count bounded by 1 in modulus. In the finite saddle for $x$ use the auxiliary laws
$$
 \pi_s(j)=\frac{x^{d_j}c_s^j}{j!\,U(c_s,x)},\qquad
 M_\chi=\sum_s \sum_{j\ge0}\pi_s(j)\chi_s(j).
\tag{363}
$$
For every fixed $\epsilon>0$ there is $c_\epsilon>0$, uniform over the functions and $x\in[a,1]$, with
$$
 \mathbb P_x\!\left(\left|\sum_s\chi_s(N_s)-M_\chi\right|>\epsilon n\right)
   \le e^{-c_\epsilon n}
\tag{364}
$$
for all sufficiently large $n$. No independence of the actual score counts is asserted.

Multiply the weight of count $j$ at score $s$ by $e^{t\chi_s(j)}$ for small real $t$. Use the finite version of (328) with a separate $U_s$ per score. The finite derivative inverse at $t=0$ is uniformly bounded in sup norm by Section 40.1. The new marginal map and the finite objective have uniformly bounded derivatives through second order in the logs and $t$ in a fixed neighborhood. This follows from the factorial bounds since $|\chi_s|\le1$, the section weights sum to at most 1 per section and the measure of the score set is 3. Thus the contraction gives a finite solution differing in sup norm by $O(|t|)$, without requiring any regularity across scores. Denote the changed finite stationary value by $V_{n,t}$. By stationarity at zero and Taylor's formula,
$$
 n(V_{n,t}-V_{n,0})=t M_\chi+O(nt^2).
\tag{365}
$$
The direct derivative is exactly (363) by differentiating $\log U_s$. This uses the original $c_s$.

We detail why this stationary formula bounds the weighted average. Use (362) about the real reference to change the moments, with the new $U_s$ in (331). The same geometric tails hold. For $X$ use the estimates in Section 40.3 multiplied by $e^{|t|}$, and for $Y$ bound the differentiated series by $e^{|t|}x^{j-1} e^{x|c|}$ for $j\ge1$. The ratios there retain their strict margins by the sup perturbation. Thus (360) holds with a common constant below 1. The estimates of (361) and the net proof of (39) hold by the factorization in Section 40.3 for these bounded reference perturbations. More precisely the matrix has positive entries and exact row and column sums, the score sums are at most $1/2+O(|t|+1/n)$ and the moment bound has uniform slack at zero, so the fixed-vector estimate has a common exponent $p>1$ for sufficiently small $|t|$. The net size bound is uniform for every fixed accuracy. The identity (333) holds with the individual series, since its derivation required only $m_0=m_1=1$ and Taylor expansion at each score, allowing $U_s(0)\ne1$. By (39) and Hölder the modified unrestricted average is at most $\exp(nV_{n,t}+o(n))$. The original one is bounded below by a positive constant times $\exp(nV_{n,0})$ by (355) and Section 40.1. Taking the ratio in the two averages and using (365) gives
$$
 \mathbb E_x\exp\!\left(t\left(\sum_s\chi_s(N_s)-M_\chi\right)\right)
              \le \exp(O(nt^2)+o(n)).
$$
Take a fixed small $t>0$ with the quadratic cost below $\epsilon t n/2$ and divide by $e^{t\epsilon n}$ to bound the upper tail. Apply the same proof to the negatives and absorb the factor 2. This proves (364).

**PROVED · A graph with room for changes.** Given the permutation, label a board cell empty or single when its score occurs zero times or once respectively in the permutation. There are $\delta>0$ and $c>0$ such that with probability at least $1-e^{-cn}$ every row and column contains at least $(1/2+\delta)n$ empty cells, and there are at least $\delta n^2$ single cells, uniformly in $a\le x\le1$.

For any individual row or column the scores on it are distinct. Each has $f_s=c_s h_s\le1/2+O(1/n)$ at the unperturbed finite saddle. Under (363),
$$
 \pi_s(0)=1-f_s+\sum_{j\ge2}(j-1)\pi_s(j)
                  \ge1/2-O(1/n)+\pi_s(2).
$$
On the middle half of the rows of a fixed column, or the middle half of the columns of a fixed row, the score coordinate lies in $[-3/4,7/4]$. Here $T1\ge1/8$ by Section 1. The section mesh and the uniform positive lower bound on $AB$ therefore give a common positive lower bound on $c_s$ there for large $n$. Both $\pi_s(1)$ and $\pi_s(2)$ have common positive lower bounds there since $x\ge a$ and $c_s$ is bounded above. Apply (364) to emptiness and to being single, setting the function to zero off the specified row or column's label set. Take a small enough fixed deviation and sum over the $2n$ lines. This gives the asserted bound for empty cells and even a lower bound of $\delta n$ for the number of single cells in each line, after reducing $\delta$.

**PROVED · Maximum multiplicity.** For any fixed $D>0$, with probability at least $1-o(n^{-D})$ we also have $\max_s N_s\le \lceil\log n\rceil$ and the same multiplicity bound on the auxiliary labels $2p(i)+i$. Here is a conditional count independent of the analytic estimate. Prescribe up to $\lceil\log n\rceil$ cells in different rows and columns. For a further permissible cell $(i,j)$, consider every permutation extending the prescriptions and using $(i,j)$. Exchange its value in row $i$ with that in another unprescribed row $k$. For each of the two new scores, as $k$ varies its value is distinct, since it is $2p(k)-i$ or $2j-k$. At most $n/8$ labels have at least eight occurrences. Excluding those choices and the forbidden rows leaves at least $n/2$ choices. Removing the old two values cannot increase $X$ or $Y$. Inserting the new ones increases either statistic by at most $7+8=15$, including a possible tie of the new scores. The new weight is at least $a^{15}$ times the old. Each result determines $k$ as the row now using $j$ and then determines the original permutation. Thus the conditional probability of that further cell is at most $2a^{-15}/n$. If it was already excluded its probability is zero.

The probability of any fixed $h=\lceil\log n\rceil$ cells on one score of either sign is at most $(2a^{-15}/n)^h$ by successive conditioning. In either case the cells have distinct rows and columns. Sum over at most $6n\binom nh$ choices and use $h!\ge(h/e)^h$ by the integral bound of Section 1. This gives $6n(2e a^{-15}/h)^h=o(n^{-D})$ for every fixed $D$, proving the assertion.
