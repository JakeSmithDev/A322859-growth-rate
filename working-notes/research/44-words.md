## 44. The entropy of columns and occupied scores

### 44.1. Counting with local restrictions

**PROVED · What is counted.** For A322859 at size $2k$, write the value used at position $2r+a$ as $j$. Mark column $j$ with the parity $a$. In either parity mark $j-r+k$ as occupied. We keep all **three** marks at each integer in one word. For example, positions $0\le j<2k$ assigned to the odd group and with the even score mark absent are exactly the unused columns available to the even group at its next slot. We can also take just the even group and mark its unused columns directly.

We give the exponential count for restrictions on these marks, including the frequencies of words of every fixed length and their variations across the board. A word need not have a frequency predicted by the density of the points. For example, in a region where half the marks of a given kind are present, their local pattern may alternate. The formula below charges separately for the frequencies and their dependence. It gives another proof of the main rate by dropping the restrictions. Its completion step works even when a small fixed fraction of the rows remain to be filled.

**PROVED · General notation.** Fix positive coprime $u,v$. Keep any nonempty subset $R$ of the row classes modulo $u$. Put
$$
 k=\lfloor n/(uv)\rfloor,\qquad s=v|R|,\qquad
 i=ur+a,\qquad j=vl+b,\qquad a\in R,\quad 0\le b<v .
$$
Use just the rows $0\le i<n$ in the chosen classes, with all $n$ columns. There are $N=sk+O(1)$ rows. Count injections into the columns with distinct scores $uj-vi$. For each $a,b$ choose integers $c_{ab,k}$ with $c_{ab,k}/k\to c_{ab}\in[0,v]$. An edge, meaning the cell $(i,j)$, has label
$$
             (a,b,q),\qquad q=l-r+c_{ab,k}.
\tag{450}
$$
Indeed its score is $uv(q-c_{ab,k})+ub-va$, and the score modulo $u$ gives $a$, modulo $v$ gives $b$. Thus distinctness of labels is equivalent to distinctness of scores. Shifts can be used to put a score test of interest at the column which it tests.

For the integer sites $z$ with $z/k$ in $\mathcal I=[-v-1,u+v+1)$ record a letter consisting of
$$
 \begin{aligned}
 C_b(z)&\in R\cup\{\emptyset\}
      &&\text{the class using column }vz+b,\text{ or }\emptyset
                                    \text{ if unused or absent},\\
 B_{ab}(z)&\in\{0,1\}
      &&\text{the indicator that label }(a,b,z)\text{ is used}.
 \end{aligned}
$$
All columns and labels fit for large $k$. Write $\mathcal A$ for this finite alphabet. Outside the recorded interval use the empty letter. At $y\in[z/k,(z+1)/k)$ the empirical $\pi_m(y,w)$ is the indicator that the word of $m$ letters starting at $z$ is $w\in\mathcal A^m$. Keep the measures $\pi_m(y,w)\,dy$ for every $m\ge1$ and $w$. Also keep the empirical measures $G_{ab}$ of the edges with mass $1/k$ at $(r/k,l/k)$ for each chosen edge of type $a,b$. All these coordinates use weak convergence. Take the closure of the indicated interval and the board $[0,v+1]\times[0,u+1]$ as compact ambient spaces. Thus a basic neighborhood makes finitely many continuous test integrals close to their specified values. One can metrize this topology on bounded masses by summing the distances from Section B.4 truncated at 1 with weights $2^{-j}$ in any enumeration of the coordinates. A finite initial list controls the sum up to the tail, and the sum controls each individual distance.

**PROVED · Feasible limits of finite cost.** The limiting $G_{ab}$ must have nonnegative densities $g_{ab}$ on $[0,v]\times[0,u]$ with finite $\iint\varphi(g_{ab})$, extended by zero. Here finite cost refers to the function defined below. The $\pi_m(y,\cdot)$ are probability vectors. Almost everywhere in $y$, summing $\pi_{m+1}$ over either the first or the last letter gives $\pi_m$. We call this consistency stationarity at $y$. Use
$$
 \begin{aligned}
 A_{ab}(y)&=\pi_1(y)\{C_b=a\},\qquad
 A_{\emptyset b}(y)=\pi_1(y)\{C_b=\emptyset\},\\
 D_{ab}(z)&=\pi_1(z)\{B_{ab}=1\}.
 \end{aligned}
$$
The following relations hold almost everywhere, with the first imposed on $[0,v]$, the others on $\mathcal I$.
$$
 \begin{aligned}
       \sum_b\int g_{ab}(t,y)\,dy&=1 &&(a\in R),\\
       A_{ab}(y)&=\int g_{ab}(t,y)\,dt,\\
       D_{ab}(z)&=\int g_{ab}(t,z+t-c_{ab})\,dt .
 \end{aligned}
\tag{451}
$$
For a probability vector $p$ put $H(p)=-\sum\varphi(p_i)$, and define
$$
      h(\pi)=\inf_{m\ge1}\frac1m\int_{\mathcal I}H(\pi_m(y))\,dy .
$$
The infimum is also the limit. Entropy of a joint law is at most the sum of the two entropies. Indeed the difference is the divergence from the product law, nonnegative by (B.8). Splitting words into lengths $j,l$ and using stationarity proves subadditivity of the integrated entropies $H_m$. For fixed $j$ write $m=pj+r$ with $0\le r<j$. Then $H_m\le p H_j+r|\mathcal I|\log|\mathcal A|$, using the divergence from the uniform law for the last bound. Divide by $m$ and take the infimum over $j$ to obtain the limit.

For these profiles put
$$
 \begin{split}
  \mathcal D(g,\pi)&=\sum_{a,b}\iint
       g_{ab}(t,y)\log\frac{g_{ab}(t,y)}
       {A_{ab}(y)D_{ab}(y-t+c_{ab})}\,dt\,dy ,\\
  \mathcal F(g,\pi)&=-2s+h(\pi)-\mathcal D(g,\pi).
 \end{split}
\tag{452}
$$
A zero numerator contributes zero. By (451), a zero denominator has zero mass under $g_{ab}$, and the integrals of the two subtracted log factors against $g_{ab}$ are $\int\varphi(A_{ab})$ and $\int\varphi(D_{ab})$. Thus $\mathcal D$ is finite here. Set $\mathcal F=-\infty$ on all other profiles.

**PROVED · Joint count theorem.** Let $M_n(E)$ count the injections above with joint empirical data in $E$. Then
$$
 \begin{aligned}
 \limsup_{n\to\infty}
       \left(\frac{\log M_n(K)}k-s\log k\right)
      &\le \sup_K\mathcal F &&(K\text{ closed}),\\
 \liminf_{n\to\infty}
       \left(\frac{\log M_n(O)}k-s\log k\right)
      &\ge \sup_O\mathcal F &&(O\text{ open}).
 \end{aligned}
\tag{453}
$$
Use $\log0=-\infty$ and $\sup\emptyset=-\infty$. The superlevel sets for finite thresholds are compact. In particular the rate under the uniform successful law is $\max\mathcal F-\mathcal F$ at speed $k$. Sections 44.2–6 give the proof. Only (13), the entropy estimates and elementary approximation arguments of the earlier sections are needed.
