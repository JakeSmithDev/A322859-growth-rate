## 4. A weighted random greedy process

**CITED · Method.** For precedents for completing a greedy placement by replacing a point with two, see [Luria and Simkin, Theorem 1.1 and Algorithm 2.2](https://arxiv.org/pdf/2105.11431#page=3) and [Simkin, Theorem 2.11 and Algorithm 5.2](https://arxiv.org/pdf/2107.13460#page=34). The estimates below are for a single score family with positive vacancy slack.

**PROVED · Counting lemma.** Consider an $n$ by $n$ board whose score labels form a set of size $O(n)$. No label occurs twice in any row or twice in any column. Suppose the cells have weights $b/n\le w_e\le B/n$, each row and column has weight 1, and every label has weight $\lambda_s\le1-\gamma$, for constants $b,B,\gamma>0$ independent of $n$. Let $A_n$ count permutations using distinct labels. Then
$$
 \log A_n\ \ge\ n\log n-2n-\sum_e w_e\log(nw_e)
          -\sum_s(1-\lambda_s)\log(1-\lambda_s)-o(n).
\tag{8}
$$
We give the process and concentration estimates here, and finish the proof in Section 5. The error constants may depend on $b,B,\gamma$ and the bound on the number of labels divided by $n$.

### 4.1. Variables and stopping

**PROVED.** Regard a cell $e$ as a triple of vertices, its row, column and score, with the three types disjoint. Any two different vertices belong together to at most one triple. For a row and a column this is the definition of a cell, and for a row or column with a label it follows from the hypothesis. Put $\lambda_v=\sum_{e\ni v}w_e$, equal to 1 on rows and columns. Let
$$
 L=\log n,\quad r=\lceil n/L^2\rceil,\quad m=n-r,\quad
 q(k)=1-k/n,\quad q_v(k)=1-k\lambda_v/n.
$$
Take $n$ large enough that $0<r<n$. At step $k$, after choosing $k$ disjoint triples, $I_v$ indicates that $v$ is free. For a vertex set $U$ write
$$
 Y_U(k)=\prod_{v\in U}\frac{I_v}{q_v(k)},\quad
 D_v(k)=\sum_{e\ni v}w_e Y_{e\setminus\{v\}}(k),\quad
 Z(k)=\sum_e w_e Y_e(k).
$$
Crucially, $D_v$ omits $v$ even if $v$ has been used. Initially $D_v(0)=\lambda_v$. For $k<m$ choose one triple with conditional probability $w_eY_e(k)/Z(k)$, then occupy its vertices. The process is run up to $m$ choices, subject to the following stop.

Let $E_k=\max_v|D_v(k)-\lambda_v|$ and stop at the first $k$ with $E_k>1/2$, or at $m$ if this never happens. Denote the stop by $\tau$. Freeze the tracked variables and their time arguments after $\tau$. Before the stop there are $n-k$ free rows. Summing their contributions gives
$$
 Z(k)=q(k)^{-1}\sum_{i\text{ free row}}D_i(k)
     =n(1+\theta_k),\qquad |\theta_k|\le E_k.
\tag{9}
$$
In particular there is an available triple at every required step before stopping.

### 4.2. Conditional changes

**PROVED.** Let $\mathcal F_k$ be the history through $k$ choices. In this subsection assume $k<\tau$ and abbreviate $q=q(k)$ and $q_v=q_v(k)$. For a free vertex $v$ its conditional probability of being taken next is
$$
 a_v=\frac{D_v(k)}{q_v Z(k)},\qquad
 \left|a_v-\beta_v\right|\le\frac{4 E_k}{n q_v},
 \qquad \beta_v=\frac{\lambda_v}{n q_v}.
\tag{10}
$$
Indeed the numerator of the error after multiplying by $n q_v$ is $D_v-\lambda_v-\lambda_v\theta_k$ divided by $1+\theta_k$, with absolute value at most $4E_k$. The probability that two specified different vertices are both taken is at most $2B/(n^2 q^3)$, by the one-triple property, (9), and $q_v\ge q$.

For $|U|\le3$ we now obtain
$$
 \left|\mathbb E[\Delta Y_U\mid\mathcal F_k]\right|
 \le C Y_U(k)\left(\frac{E_k}{nq}+\frac{1}{n^2q^3}\right),
\tag{11}
$$
where $\Delta$ means the next value minus the current one, and $C$ denotes constants independent of $n,k$. If a vertex of $U$ is used, both values vanish. Otherwise the expected next value divided by the current one is the probability that all vertices of $U$ escape divided by $\prod_{v\in U}(1-\beta_v)$. This uses $q_v(k+1)=q_v(1-\beta_v)$. The escape probability differs from $1-\sum_{v\in U}a_v$ by at most the sum of the three or fewer pair probabilities. Indeed if $j$ vertices are hit, the excess of $j$ over the indicator of a hit is between 0 and $\binom j2$. The denominator differs from $1-\sum\beta_v$ by at most $4/(nq)^2$ by expansion and is at least $1/8$ since $nq\ge r\to\infty$. Applying (10) proves (11).

For later use let $(c_e)$ be any deterministic array with $|c_e|\le C_0$ and define
$$
 W_c(k)=\frac1n\sum_e w_e c_e Y_e(k).
$$
Both $U_k=D_v(k)$ and $U_k=W_c(k)$ obey
$$
 \left|\mathbb E[\Delta U_k\mid\mathcal F_k]\right|
 \le C\left(\frac{E_k}{nq}+\frac{1}{n^2q^3}\right),
 \qquad |\Delta U_k|\le\frac{C}{nq^2}.
\tag{12}
$$
For the first estimate sum (11) with absolute coefficients. These sums of current absolute terms are at most $D_v\le3/2$ and $C_0Z/n\le3C_0/2$, respectively. For the second estimate the change in reciprocal factors for surviving terms is at most a relative $(1-1/(nq))^{-3}-1\le 48/(nq)$, by integrating the derivative on $[0,1/2]$. For $D_v$ each of the three newly used vertices other than $v$ itself kills at most one term, each at most $B/(nq^2)$. For $W_c$ the total absolute weight removed is at most $(C_0/n)\sum_{u\text{ taken}}D_u/q_u\le 9C_0/(2nq)$. These bounds also cover the step entering the stop. Later all increments are zero.

### 4.3. Simultaneous concentration

**PROVED · Tail inequality.** If successive random differences $X_j$ have conditional mean zero given the past and $|X_j|\le d_j$ with deterministic $d_j$, then for $z>0$,
$$
 \Pr\left(\left|\sum_jX_j\right|\ge z\right)
       \le 2\exp\left(-\frac{z^2}{2\sum_j d_j^2}\right).
\tag{13}
$$
If every $d_j$ vanishes the sum is zero. Otherwise bound $\exp(tX_j)$ by the chord joining its values at $\pm d_j$. Conditional expectation is at most $\cosh(td_j)\le\exp(t^2d_j^2/2)$, where the series comparison uses $(2k)!\ge2^k k!$. Iterating conditional expectation bounds the exponential moment of the sum by $\exp(t^2\sum d_j^2/2)$. On the upper tail the exponential is at least $\exp(tz)$ for $t>0$. Taking $t=z/\sum d_j^2$ and repeating for the negative sum proves (13).

**PROVED · Application.** Track all $D_v$ and any family of at most $n$ deterministic arrays $c$ bounded by a common $C_0$. For each process in (12) subtract the conditional mean from each increment. The centered increments are bounded by $2CL^4/n$, since $q\ge L^{-2}$. By (13) the probability that any one partial sum exceeds $n^{-1/3}$ in absolute value is at most $2\exp(-c_* n^{1/3}/L^8)$ for some $c_*>0$. There are $O(n^2)$ choices of process and end time, so with probability tending to 1 none exceeds this bound.

On that event, for $k\le\tau$, (12) gives
$$
 E_k\le a+C\sum_{j<k}\frac{E_j}{n-j},\qquad
 a=n^{-1/3}+CL^6/n .
$$
The $L^6/n$ term bounds the sum of $1/(n^2q^3)$ over all steps. Induction gives $E_k\le a\prod_{j<k}(1+C/(n-j))$ because expanding the product by the last factor selected gives 1 plus the sum of each new factor's increment times the preceding product. This is at most $a\exp(C\sum_{i=r+1}^n 1/i)\le a(n/r)^C\le aL^{2C}$, using the integral of $1/x$. For sufficiently large $n$ it is less than $n^{-1/4}$. This excludes a threshold crossing, including on the last step. Summing (12) also for the $W_c$ gives
$$
 \max_{k\le m} E_k\le n^{-1/4},\qquad
 \max_{k\le m,c}|W_c(k)-W_c(0)|=o(1)
\tag{14}
$$
with probability tending to 1. For the second assertion the error is at most $a+C n^{-1/4}\log(n/r)$. These are uniform deterministic error bounds on the displayed event. Here and below $o(1)$ refers to $n\to\infty$ with the target bounds fixed.
