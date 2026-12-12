## 2. Upper bound by exposing vacant scores

**CITED · Method.** The independent order of exposure comes from the proof of [Luria, Theorem 1.4, Section 4](https://arxiv.org/pdf/1705.05225#page=9). Here we give every score an owner, then use marginal probabilities as weights and interpolate exactly on individual cells.

**PROVED · Proposition.** $\limsup n^{-1}\log P_n\leq V$.

Fix $n\ge2$. Take a uniform valid permutation. There is one, since the reverse permutation gives a strictly decreasing score. Use the $3n$ score labels $S_n=\{-n,\ldots,2n-1\}$, including unused endpoints. Add $2n$ distinct auxiliary rows. Assign them a uniformly random bijection onto the vacant labels. Each real row records its chosen column, which also specifies its score. Each auxiliary row records only its score. The resulting vector $X$ is uniform on $a(n)(2n)!$ outcomes.

Let $p_{ij}=\Pr(p(i)=j)$, $\sigma(i,j)=2j-i$, and
$$
h_k=1-\sum_{\sigma(i,j)=k}p_{ij}.
$$
The summands describe disjoint events, so $h_k$ is the probability that label $k$ is vacant. Each auxiliary row has distribution $(h_k/(2n))_k$. Define
$$
D_n=\frac1n\sum_{ij}p_{ij}\log(np_{ij}).
$$

### 2.1. A weighted exposure inequality

**PROVED.** For a discrete law $q$, put $H(q)=-\sum_z q_z\log q_z$. Suppose $q$ is supported on an available set $E$ and $w_z>0$ on its support, $w_z\geq0$ elsewhere. Then
$$
H(q)\leq \log\sum_{z\in E}w_z-\sum_z q_z\log w_z .
\tag{2}
$$
Indeed, apply concavity of $\log$ to $w_z/q_z$ with weights $q_z$ on the support. The average of these ratios is at most $\sum_Ew_z$. Zero-probability terms are omitted throughout. For any fixed row order, the probability of a vector is the product of successive conditional probabilities. Taking negative logs and expectations expresses $H(X)$ as the sum of the mean conditional entropies. In particular conditioning gives an upper bound of the sum of unconditional entropies by using (2) with each marginal as $w$ and all choices available.

Apply the last observation first to the real permutation. It gives $\log a(n)\le n\log n-nD_n$. When $D_n>2$, we have $n^{-1}\log P_n\le -1+o(1)$, sufficient since $V\ge -1/4$. Hence consider the indices with $D_n\le2$. Put $m_i=\max_j p_{ij}$. Splitting off an atom of mass $m_i$ gives
$$
H(p_{i\cdot})\le\log 2+(1-m_i)\log n.
$$
The binary entropy is at most $\log 2$ and the conditional entropy of the other choices at most $\log n$, both by (2) with unit weights. Therefore
$$
\frac1n\sum_i m_i\leq\frac{2+\log 2}{\log n}.
\tag{3}
$$

### 2.2. Independent clocks, including the auxiliary rows

**PROVED.** Assign independent uniform times in $[0,1]$ to all $3n$ rows, independently of $X$. Ties have probability zero. For each fixed time vector apply (2) conditionally in increasing time order, with each row's unconditional marginal as weights. Take $E$ to be all choices whose necessary resources have not appeared before. These resources are a column and a score for a real row, only a score for an auxiliary row. Conditional support is a subset of $E$. Averaging the last term of (2) over the preceding observations gives precisely that row's marginal entropy.

To bound the first term, fix the entire completed vector and the given row's time $t$. Its actual choice is always available. For a different choice $j$ of a real row $i$, the owner of column $j$ and the owner of score $2j-i$ are both other rows. They are distinct, since an owner of both would have to be a real row $i'$ with $2j-i'=2j-i$, forcing $i'=i$. This is impossible for a different choice. Thus both owners occur later with probability $(1-t)^2$. For an auxiliary row every different label has one other owner, later with probability $1-t$. By concavity of $\log$, the mean log available weight is at most
$$
\int_0^1\log(u^d+m)\,du,
$$
where $u=1-t$, $d=2$ and $m=m_i$ for a real row, or $d=1$ and $m=1/(2n)$ for an auxiliary row. Indeed, if the actual choice has weight $w$, the conditional expected weight available is $w+(1-w)u^d\leq m+u^d$. We conditioned on the completion only for this expectation over clocks, after applying the entropy inequality.

This integral is at most $-d+(3+\log 2)\sqrt m$. Subtract $\int_0^1d\log u\,du=-d$ and bound the difference by $\int_0^1\log(1+m/u^2)\,du$. On $[0,\sqrt m]$ integrate $\log(2m/u^2)$, obtaining $(2+\log 2)\sqrt m$. On $[\sqrt m,1]$ integrate $m/u^2$, obtaining at most $\sqrt m$. By (3) and $(\sum_i\sqrt{m_i})^2\le n\sum_i m_i$, the total error is $o(n)$. Consequently
$$
\begin{aligned}
\log a(n)+\log((2n)!)
&\leq n\log n-nD_n +2n\log(2n)\\
&\quad-\sum_{k\in S_n}h_k\log h_k-4n+o(n).
\end{aligned}
$$
Subtracting both factorial logs gives
$$
\frac1n\log P_n\leq -D_n-1-\frac1n\sum_{k\in S_n}\varphi(h_k)+o(1).
\tag{4}
$$

### 2.3. An exact comparison with the continuum

**PROVED.** Give the cell $[i/n,(i+1)/n)\times[j/n,(j+1)/n)$ constant density $g_n=np_{ij}$. Its marginals are uniform because each row and column sum of $p$ is 1. Also $\int\varphi(g_n)=D_n$. Conditional on this cell, the score has the law of $(2j-i+2U-W)/n$ with independent uniform $U,W$ on $[0,1]$. The cell has mass $p_{ij}/n$. Therefore
$$
Tg_n(s)=\sum_{k\in S_n}(1-h_k)K(ns-k).
$$
For almost every real $z$ we have $\sum_{k\in\mathbb Z}K(z-k)=1$. To see this, condition on $U$ in $2U-W$. Its conditional density is the indicator of a unit interval whose integer translates tile the line up to endpoints. Extend $h_k$ as 1 outside $S_n$. Now $1-Tg_n(s)=\sum_k h_k K(ns-k)\ge0$, so $g_n$ is feasible, including the capacity constraint. Convexity and integration give
$$
\int_{-1}^2\varphi(1-Tg_n)\leq
  \int_{\mathbb R}\sum_k K(ns-k)\varphi(h_k)\,ds
  =\frac1n\sum_{k\in S_n}\varphi(h_k).
$$
The left integrand extended to the line vanishes off the score interval, and the right sum has only finitely many nonzero terms. Substitution in (4) proves the proposition.

**PROVED · Stress test.** The probability $(1-t)^2$ would be incorrect if a score had no owner, or if a competing cell could share both owners. The auxiliary bijection eliminates the first possibility and row injectivity in a fixed column eliminates the second. The interpolation uses the true score kernel of a cell. No assumption of equal occupation of even and odd score labels enters the argument.
