## 25. The threshold for a Poisson prediction

**PROVED · Sharp comparison for zero collisions.** Let $u\ge v\ge1$ be coprime as in Section 24, let $X$ count unordered pairs of points with equal scores in a uniform unrestricted permutation, and let
$$
 \lambda=\mathbb E X=\frac{N_{n,u,v}}{n(n-1)},\qquad \tau=v/u .
$$
For arbitrary sequences of such pairs,
$$
 \frac{\Pr(X=0)}{e^{-\lambda}}\longrightarrow1
          \quad\Longleftrightarrow\quad u/\sqrt n\longrightarrow\infty .
\tag{122}
$$
If $u/\sqrt n\to0$ this ratio tends to zero. If $u/\sqrt n\to b\in(0,\infty)$ and $\tau\to t$, it tends to $\exp(-K(t)/b^2)$, where
$$
 K(t)=\frac{1-t/2}{6}-\frac{t}{30}+\frac{t^2}{360}
                       +\frac{(2t-1)_+^5}{120t^4}.
\tag{123}
$$
Use zero for the last term at $t=0$. In particular $K(t)\ge1/12-1/30=1/20$. The approximation of the entire distribution in absolute probability has a different range of validity, as shown below.

### 25.1. A strict gap at every fixed slope

**PROVED.** In the notation of Section 24,
$$
 -1/(2u^2)\ \le\ V_{u,v}+A_{u,v}\ \le\ -1/(420u^2).
\tag{124}
$$
The lower bound follows from (56) because the $j=2$ term is $-A_{u,v}$ and $\sum_{j\ge3}1/(j(j-1))=1/2$. For the upper bound write $K_0=T_{u,v}1$, $f=T_{u,v}g$ and use $F,\Pi$ from Section 13.3. The score cost has $\psi(f)\ge f^2/2+f^3/6$ by its series. We have $\int f^3\ge1/(u+v)^2$ by integrating the tangent line of $x^3$ at $1/(u+v)$ and using $\int f=1$. The quadratic term has tangent $K_0(f-K_0)$ in addition to $K_0^2/2$, whose integral is $A_{u,v}$. Therefore
$$
 \Phi_{u,v}(g)+A_{u,v}
 \le -\int g\log g+\int g Z-\frac1{6(u+v)^2}
 \le \log\int e^Z-\frac1{24u^2},\qquad Z=-\Pi F/u.
$$
We used the pushforward identity, the zero row and column means of $g-1$ and the entropy bound proved in Section 13.3.

Here $\int Z=0$ and $\int Z^2\le11/(180u^2)$ because the norm calculation in Section 13.3 is exact at every $\tau$ and $\tau/15-\tau^2/180$ increases up to $11/180$ on $[0,1]$. Moreover $Z\le2/3$. For $u\ge2$, both marginal means of $F$ are at most 1, $F\ge0$, and its mean is $1-\tau/3$. This gives $Z\le(1+\tau/3)/u$. For $u=v=1$, $F=1-|x-y|$ and
$Z=x(1-x)+y(1-y)+|x-y|-2/3$.
If $x\ge y$ this equals $2x-x^2-y^2-2/3\le1/3$, and interchange of $x,y$ covers the rest.

For $z\le2/3$, $e^z\le1+z+(9/14)z^2$. At $z\le0$ integrate the bound $e^t\le1$ for the second derivative between $z$ and zero. At $0<z\le2/3$ the series starting at degree two has successive term ratios at most $2/9$. Thus $\log\int e^Z\le(9/14)\int Z^2$ by $\log(1+x)\le x$. Subtraction gives $(9/14)(11/180)-1/24=-1/420$, proving the upper bound.

By (114) we have
$$
 \log\frac{\Pr(X=0)}{e^{-\lambda}}
   =n(V_{u,v}+A_{u,v})+\log C_{u,v}-\tfrac12
                    +\frac{N_{n,u,v}}{n^2(n-1)}+o(1).
\tag{125}
$$
The two terms after $n(V+A)$ and before the remainder are bounded, and their sum tends to zero if $u\to\infty$, by Section 24. If $u/\sqrt n\to0$ the upper bound of (124) proves convergence of the log ratio to $-\infty$. If the ratio tends to one there can be no bounded subsequence of $u$, by this same argument on any such subsequence. Then (125) and (124) force $n/u^2\to0$. The converse is (115), proving (122). At the critical scale use (55) and (56) through degree $j=3$. The remaining tail is at most $1/(3u^3)$ by telescoping from $j=4$, and the term in (55) is uniform. This gives $V_{u,v}+A_{u,v}=-K(\tau)/u^2+O(u^{-3})$, proving (123) and the asserted critical limit.

### 25.2. An absolute probability bound for the number of collisions

**PROVED.** Put $L=\lfloor(n-1)/u\rfloor$. For $n\ge6$ let $Y$ have the Poisson law of mean $\lambda$, that is, $\Pr(Y=j)=e^{-\lambda}\lambda^j/j!$ for $j\ge0$. Then
$$
 \sup_{B\subseteq\{0,1,\ldots\}}|\Pr(X\in B)-\Pr(Y\in B)|
           \le 120\min(1,\lambda)\, L/n .
\tag{126}
$$
In particular the entire law is close in this absolute metric whenever $u\to\infty$, even in regimes where the zero-count ratio tends to zero. If $L=0$ both counts vanish surely. Otherwise $\lambda>0$.

Call an unordered pair of equal-score cells a pattern. Fix one pattern $a$ with prescribed values at two rows. Transform the original uniform permutation by swapping the first prescribed value into its row from the row currently holding it, then do the same for the second prescribed value. Let $X^a$ be the number of realized patterns afterwards. The output permutation is uniform conditional on realizing $a$. More precisely, its two swap partners, in order, are uniform on all rows and on all rows except the first prescribed row, independent of each other and of the output. To verify this, any permutation realizing $a$ and either permitted list of partners determine the original permutation uniquely by reversing the swaps. In the reverse direction the second swap cannot have disturbed the first prescribed value, so both partners are recovered by the forward rule. This is a bijection from the original permutations to the indicated product set.

We claim that
$$
 \mathbb E|X^a-X-1|\le 30L/n .
\tag{127}
$$
Count the possibility that $a$ was already present together with old patterns that can be lost. These are all among patterns meeting a prescribed row or column, since a nonprescribed row whose value changes originally held a prescribed value. Each cell has at most $2L$ same-score partners, so there are at most $8nL$ patterns through the two rows and two columns, with expected occurrence at most $8L/(n-1)$.

A new pattern other than $a$ that meets a prescribed row or column must share one whole cell with $a$. There are at most $4L$ choices. The remaining assignment has conditional probability at most $1/(n-2)$ in the output. Finally a new pattern disjoint from the prescribed rows and columns must be realized in the output and have a row among the two swap partners. By their independence from the output, this contributes at most
$$
 N\frac{4}{(n-1)(n-2)(n-3)}
 \le \frac{4n^2 L}{(n-1)(n-2)(n-3)} .
$$
Adding the three bounds gives at most $(9.6+6+14.4)L/n$ for $n\ge6$. This proves (127).

Here are the scalar estimates needed to pass to the law. For $h(j)={\bf1}_{j\in B}$ put $\bar h=\mathbb Eh(Y)$ and $p_j=\Pr(Y=j)$. Define $f(0)=0$ and
$$
 f(k+1)=\frac{\sum_{j=0}^k p_j(h(j)-\bar h)}{\lambda p_k},
             \qquad k\ge0 .
$$
Using $k p_k=\lambda p_{k-1}$ gives
$\lambda f(k+1)-k f(k)=h(k)-\bar h$.
For $1\le k\le\lambda$, bounding the lower sum by the last term $p_{k-1}$ times the geometric sum with ratio $(k-1)/\lambda$ gives $|f(k)|\le 1/(\lambda-k+1)$. For $k>\lambda$ use the negative of the tail starting at $k$ in the numerator for $f(k)$, and the ratio bound $\lambda/(k+1)$. This gives $|f(k)|\le (k+1)/(k(k+1-\lambda))$. In either case $|f(k)|\le2$ and $|(k-\lambda)f(k)|\le1$. The scalar equation therefore implies
$$
 |f(k+1)-f(k)|\le \min(4,2/\lambda)\quad(k\ge1).
$$
Each of the $N$ patterns has probability $p=1/(n(n-1))$. Thus
$$
 \mathbb E(h(X)-\bar h)
      =\sum_a p\,\mathbb E(f(X+1)-f(X^a)).
$$
Indeed $\mathbb E[X f(X)]$ equals $\sum_a p\,\mathbb E f(X^a)$ by conditioning on each pattern. Both arguments of $f$ in the displayed difference are at least one. Telescope, apply (127), and use $Np=\lambda$ to prove (126).

### 25.3. A finite relative log bound by the same swaps

**PROVED.** For $n\ge6$ and $L/n\le1/128$,
$$
 \left|\log P_n(u,v)+\lambda\right|\le 42\lambda L/n .
\tag{128}
$$
This independent estimate uses no asymptotic permanent theorem. It controls the log of a small probability when the absolute bound (126) is too large.

Write $D_F$ for avoiding a specified family $F$ of patterns. The reverse permutation makes all these events have positive probability. For a partial assignment $B$ of $k\le6$ distinct values in distinct rows, put $p_B=1/(n)_k$. Let $F_0$ consist of members of $F$ meeting none of its rows or columns. Forcing the $k$ assignments in order by the same swaps as in Section 25.2 gives the uniform law conditioned on $B$. The proof by reversing the partners works with the $j$-th partner permitted to be any row outside the $j-1$ previous prescribed rows. Each pattern of $F_0$ initially present survives because the only nonprescribed rows changed originally held prescribed values. Thus $\Pr(D_{F_0}\mid B)\le\Pr(D_{F_0})$ and
$$
 \Pr(B\mid D_F)
 \le \frac{p_B}{\Pr(D_F\mid D_{F_0})}.
$$

Induct on the size of $F$ to get $\Pr(B\mid D_F)\le 2p_B$ simultaneously for all such assignments. The empty family is immediate. If $F_0=F$ the denominator is one. Otherwise the induction hypothesis bounds every individual pattern probability conditional on $D_{F_0}$ by $2p$. There are at most $4knL$ patterns outside $F_0$ in $F$, by the cell count in Section 25.2. A union bound leaves the denominator at least $1-8kL/(n-1)\ge1-57.6/128>1/2$. This proves the induction. For $k=2$, applying $1/(1-x)\le1+2x$ on $[0,1/2]$ now gives the sharper $\Pr(B\mid D_F)\le p(1+39L/n)$.

For the reverse bound on a pattern $a\notin F$, start the two-swap forcing procedure on a uniform permutation conditioned on $D_F$. Any event determined by at most six adaptive queries of a value or its preimage has probability at most twice its unconditional probability under this conditioning. In fact each possible answer transcript specifies at most six assignments. For a deterministic query strategy the event is a disjoint union of such transcripts, so the just-proved upper bound applies after summation. To find the swap partners it suffices to query the images of the two prescribed rows and preimages of the two prescribed values. The second partner is read after updating the first swap in these data. Testing a given pattern in the output requires at most two further row queries.

Since $D_F$ held, a violation in the output must be a new pattern. Use the last two probability bounds in the proof of (127), now with multiplier two by the transcript estimate. In the disjoint case test both presence in the output and intersection with the swap partners, using the same queries. The failure probability is at most $2(6+14.4)L/n\le41L/n$. Under the original unrestricted input law, the probability of avoiding $F$ in the output is therefore at least $\Pr(D_F)(1-41L/n)$. But this output law is precisely the original law given $a$. Bayes' formula now gives
$$
 p(1-41L/n)\le\Pr(a\mid D_F)\le p(1+39L/n).
$$
List the $N$ patterns in any order. The probability of avoiding them all is the product of one minus these conditional probabilities, using earlier patterns as $F$. If $L=0$ there is nothing to prove. Otherwise each conditional probability $p'$ is at most $2p\le1/2$ and
$0\le-\log(1-p')-p'\le(p')^2\le4p^2\le p L/n$
by the series and $n\ge6$. Summing the log errors gives (128).

### 25.4. Exact tests with a moving slope

**PROVED · Generating function.** We compute the full distribution on two families of boards. Expand $\sum_\pi z^{X(\pi)}$ in powers of $t=z-1$. For each realized colliding pair choose either 1 or $t$ from $1+t$. The term marks a graph on cells, with selected pairs as edges. Each nontrivial connected component has constant score by transitivity, and its prescribed cells lie at corresponding positions of one path in the rows with step $u$ and one path in the columns with step $v$. In increasing row order the values increase with the same integer multiples of their step. Distinct components must use disjoint rows and columns. There is no constraint on unmarked collisions. After choosing the prescribed cells, all other assignments are free.

When $2u\ge n$, the $m=(n-u)_+$ row pairs are disjoint. A choice of $i$ of them requires $i$ disjoint column pairs with step $v$. If a path of consecutive such steps has $s$ vertices, there are $\binom{s-j}{j}$ ways to take $j$ edges with no common endpoints. Indeed their increasing initial indices in $1,\ldots,s-1$ have gaps at least two. Subtracting $0,1,\ldots,j-1$ gives an ordinary $j$-subset of $1,\ldots,s-j$. Let $C_i$ be the coefficient of $x^i$ in the product of these matching polynomials over the paths of column residues. The answer is
$$
 \sum_{i=0}^m\binom mi C_i\, i!\,(n-2i)!\, t^i,
$$
by the bijections between the two lists of pairs.

When $3v\ge n$ and $u<n/2$, row and column paths have at most three vertices. For each coordinate there are three possible shapes of a marked component, a consecutive pair, a two-step pair, and a triple. The two pairs have weight $t$. The connected graphs on a triple have weight $3t^2+t^3$ by choosing the two edges of a tree or all three edges. At most one marked component lies in any path. For step $u$ the numbers of paths on three and two vertices are $B=(n-2u)_+$ and $A=n-u-2B$, by counting two-step pairs and consecutive pairs. Thus the polynomial for row shapes is
$$
 (1+x)^A(1+2x+y+w)^B,
$$
using $x,y,w$ for the three shape types in order. Use step $v$ for the column polynomial. For shape counts $i,j,k$, multiply the two coefficients of $x^iy^jw^k$, then multiply by
$$
 i!\,j!\,k!\,(n-2i-2j-3k)!\ t^{i+j}(3t^2+t^3)^k.
$$
The factorials pair up components of each shape. Within one pairing the order of the cells is forced. Summing gives the required polynomial.

For clarity the implementation groups $l=j+k$. Each shape coefficient is $\binom B l\binom l k$ times the degree-$i$ coefficient of $(1+x)^A(1+2x)^{B-l}$. In the product with the matching factorials, $\binom l k^2 j!k!=l!\binom l k$. To compute coefficients $a_i$ of $(1+x)^a(1+2x)^b$, start at $a_{-1}=0,a_0=1$ and use
$$
 (i+1)a_{i+1}=(a+2b-3i)a_i+(2a+2b-2i+2)a_{i-1}.
$$
This follows by multiplying the derivative by $(1+x)(1+2x)$ and comparing coefficients with $(a+2b+(2a+2b)x)$ times the original polynomial. Finally expand each $t^i=(z-1)^i$ by the binomial theorem. The coefficients of $z^j$ are the exact counts of permutations with $j$ collisions.

**NUMERICAL.** Running `code/moving.py` gave `data/moving-counts.txt` with every integer coefficient and `data/moving.txt` with the probability comparisons. All 61 complete distributions checked by enumeration through size eight agree, as do the 30 applicable zero-count tests against the independent slope tables. All outputs have nonnegative entries, sum to $n!$, and have the first moment of Section 24.1. Here the distance is the left side of (126), computed as one minus the sum of the lesser of the two probabilities at each index in the finite support. This equality holds because summing the positive differences gives the supremum, and both laws have mass one.

| $n$ | $(u,v)$ | $\Pr(X=0)$ | $e^{-\lambda}$ | Distance |
|---:|:---:|---:|---:|---:|
| 12 | $(5,4)$ | 0.61110149 | 0.61579049 | 0.01202247 |
| 48 | $(17,16)$ | 0.58224853 | 0.58332716 | 0.00322534 |
| 192 | $(65,64)$ | 0.57583342 | 0.57609459 | 0.00080643 |
| 288 | $(97,96)$ | 0.57513695 | 0.57531042 | 0.00053751 |
| 288 | $(192,1)$ | 0.71625375 | 0.71653131 | 0.00046271 |
| 288 | $(287,1)$ | 0.99652778 | 0.99653380 | 0.00001204 |
| 288 | $(288,1)$ | 1 | 1 | 0 |

**PROVED · Stress test.** A small bound on total variation alone could give a poor estimate of the probability of zero collisions when $\lambda$ grows. Formula (122) uses (125) and the strictly negative gap (124) to test relative error. The finite lower estimate in (128) also needs care with conditioning. The swap partners are independent of the output under a uniform input. Under avoidance conditioning we use only the six-query domination, which follows from the induction before the lower estimate. No independence of the partners under that conditioning is assumed.
