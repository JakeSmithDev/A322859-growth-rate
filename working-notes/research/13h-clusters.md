### 13.10. An eventual finite ordering uniform in the direction

**PROVED · Theorem.** There is an absolute $n_0$ such that for $n\ge n_0$, any two distinct positive primitive pairs in (56e) satisfy
$$
                B_n(u',v')>B_n(u,v)\qquad(u<n).
\tag{56o}
$$
Each pair is in larger-first order. The quantifiers allow **both** pairs to change arbitrarily with $n$. We obtain the stronger comparison (56j) for $n>u\ge v\ge2$, $n$ sufficiently large and $(1-q)/u$ sufficiently small, even with the auxiliary nonprimitive interpretation. In particular this covers all $0\le q<1$ when $u$ is sufficiently large. Section 40.8 will extend (56o) to all the pair penalties simultaneously. We give no practical value for $n_0$.

**PROVED · A polynomial for separated patterns.** Set $t=1-q\in(0,1]$, $H=\lfloor(n-1)/u\rfloor$. A pattern of size $b\ge2$ consists of the cells
$$
   (i+u d_j,\,l+v d_j),\qquad
       0=d_1<d_2<\cdots<d_b\le H ,
$$
with integer coordinates all in $[0,n)$. Two patterns are incompatible if they share any row or any column, including when identical. Give a pattern the weight
$$
       w_b=\sum_F(-t)^{|E(F)|}
$$
over connected simple graphs on its $b$ points. Let $R(z)$ be the sum of $\prod_{P\in\mathcal A} w_{|P|}z^{|P|}$ over all unordered sets $\mathcal A$ of pairwise compatible patterns, with empty term 1. Then
$$
        Z_n(u,v;q)=\frac1{n!}\int_0^\infty e^{-x}x^n R(1/x)\,dx .
\tag{56p}
$$
Indeed, in a permutation expand the product of $1-t$ over all its counted pairs. In the graph of selected edges, a connected component of size at least two lies on a single translate of the integer multiples of $(u,v)$, by adding signed steps along paths. Sorting the component from its earliest row gives one pattern, and every two of its cells form a counted pair. All connected edge choices there sum to $w_b$. Edges joining different components are unselected, even if they could have been selected. Conversely a compatible set of patterns with such choices prescribes $j=\sum |P|\le n$ cells and has $(n-j)!$ completions. This gives (56p) by $\int_0^\infty x^{n-j}e^{-x}\,dx=(n-j)!$, from integration by parts down to exponent zero.

**PROVED · A connected sum bound.** For any finite graph on $b$ vertices the analogous sum over connected spanning subgraphs has absolute value at most $t^{b-1}$ times the number of spanning trees. Order the possible edges and, from a connected choice, retain each selected edge in order if it joins two current components. The retained edges are acyclic and have the same components as the chosen edges after each step, hence give a spanning tree. For any output tree, each extra selected edge must have its whole tree path earlier, since such a path caused its rejection. Conversely adding any subset of exactly these eligible extras to the tree gives that output. Inductively all earlier tree edges were retained, the next extra has its path and is rejected, and a tree edge cannot be joined by earlier retained tree edges without a cycle. Thus the sum for each tree with $a$ eligible extras is $(-t)^{b-1}(1-t)^a$. This proves the bound, also with $t=1$ and for one vertex.

Rooting at the first vertex and listing each other vertex's parent bounds the number of trees by $b^{b-1}$. In particular for some absolute $c$,
$$
                 |w_b|\le(ct)^{b-1}(b-1)! .
$$
Indeed $m!\ge(m/e)^m$ by $\sum_{i=1}^m\log i\ge\int_1^m\log x\,dx$, and $b/(b-1)\le2$.

**PROVED · An absolutely converging logarithm.** For an ordered list $P_1,\ldots,P_p$ of patterns, allowing repetitions, let $G$ have vertices $1,\ldots,p$ and an edge for each incompatible pair of indices. Put $U(G)=\sum_F(-1)^{|E(F)|}$ over connected spanning subgraphs. As a formal power series,
$$
 \log R(z)=\sum_{p\ge1}\frac1{p!}\sum_{P_1,\ldots,P_p}
            U(G)\prod_{i=1}^p w_{b_i}z^{b_i},
                  \qquad b_i=|P_i|.
\tag{56q}
$$
To verify this, exponentiate the right hand side. The term with $k$ factors assigns $p$ labelled places to $k$ ordered nonempty blocks of given sizes $p_j$ in $p!/\prod p_j!$ ways. Division by $p!$ recovers the factors $1/p_j!$ and division by $k!$ forgets block order. Choosing a connected spanning subgraph on each block produces every spanning subgraph once, by its unique components. The resulting sum of signs is $(1-1)^{|E(G)|}$, leaving exactly compatible lists. Repetitions are incompatible and each unordered set then occurs $p!$ times. This gives $R$. All operations are finite at each degree because $b_i\ge2$.

Group terms by $L=\sum_i(b_i-1)$, so $p\le L$ and $B=\sum_i b_i=L+p\le2L$. For $|z|\le2/n$ the total of absolute values at fixed $L$, taking the absolute value **after** forming $U(G)$, is at most
$$
                            n(Ct/u)^L
\tag{56r}
$$
for an absolute $C$. Use the preceding tree bound on $U(G)$. For fixed sizes and a fixed tree, root it at vertex 1. There are at most $n^2 H^{b_1-1}/(b_1-1)!$ choices at the root, by choosing offsets and the anchor. Given the parent $j$, the child $i$ has at most
$$
                2 b_i b_j\, n H^{b_i-1}/(b_i-1)!
$$
choices. Specify a row or column coincidence and the two cells witnessing it. Once the offsets are given this fixes one coordinate of the child anchor. The other has at most $n$ options. The factorials cancel those in the weight bounds. Since $H\le n/u$, these estimates and $|z|^B$ contribute at most $n(8ct/u)^L$ times $\prod_i b_i^{\deg_i}$ before summing trees and dividing by $p!$. Summing that last product over the trees costs at most
$$
            \left(\prod_{i=2}^p b_i\right) B^{p-1}
                   \le 2^L(2L)^{p-1}.
$$
In fact allow arbitrary parent choices for every nonroot vertex and use $b\le2^{b-1}$. The factor $(2L)^{p-1}/p!$ is at most $e^{2L}$ by the exponential series. The lists of positive $b_i-1$ summing to $L$ number $2^{L-1}$ by inserting breaks in a row of $L$ units. This proves (56r).

For $t/u\le 1/(2C)$ the right side of (56q) therefore converges absolutely. Its exponential may still be grouped by total degree, since replacing all terms by their absolute values gives a finite exponential. It equals $R$ by the formal identity. In particular $R(z)>0$ on the real interval in question, the sum is its real logarithm and $|\log R|\le 2Cnt/u$ there.

**PROVED · Variation of the third group.** Use a prime for parameters $u+1,v-1$, throughout with $v\ge2$. We can keep the same offset bound $H$ for both parameter pairs, counting empty anchor ranges as zero. The difference of the two $L=3$ groups in (56q) is
$$
                        O(t^3 n/u^4).
\tag{56s}
$$
For these bounded sizes fix the offsets and expand $U$ over connected graphs on the indices. Each required incompatibility is a union of possible row and column equalities between two specified cells. Expand its indicator by inclusion-exclusion, that is, one minus the product of one minus the equality indicators. Each resulting term imposes a nonempty list of equalities per graph edge, with an absolute constant bound on the total number of terms.

Consider the row equalities on the $p$ anchors. In each component of this system all anchor differences are prescribed as $u$ times integer differences of offsets, added along paths. An inconsistent cycle stays inconsistent since $u$ remains positive. Otherwise relative to one free anchor all cell rows in this component are translates by $u$ times integers of magnitude at most $pH$. If their integer span is $s$, there are $(n-us)_+$ choices, where $x_+=\max(x,0)$. Indeed the free integer must keep both extreme translates in $[0,n)$. This also treats isolated components. The column calculation is separate and gives factors $(n-vs)_+$ with possibly different spans. The total number of free anchors on the two axes is at most $p+1$. Take a spanning tree in the original connected graph and select one imposed equality for each of its edges. The row and column subgraphs of those edges are each forests, decreasing the combined number of components from $2p$ by $p-1$. Additional edges can only decrease it further.

Each factor is at most $n$ and varies by at most $2pH$ on changing the coefficients. Telescoping the product therefore gives variation $O(H n^p)$, also at the zero cutoffs. There are at most $H^3$ offset lists. Multiplication by the weight bounds and $|z|^{3+p}$ gives $O(t^3 H^4/n^3)$ as claimed. For all groups $L\ge4$ together the two separate bounds (56r) already give $O(t^4 n/u^4)$.

**PROVED · The two leading groups.** Write
$$
 \begin{aligned}
 r_d&=(n-ud)_+,\quad c_d=(n-vd)_+,\quad
 N=\sum_{d=1}^H r_dc_d,\qquad A=\sum_{d=1}^H(d-1)r_dc_d,\\
 D&=N-N',\quad h=u-v+1,\quad K=\lfloor n/(u+1)\rfloor .
 \end{aligned}
$$
Let $I$ count ordered incompatible pairs of size-two patterns, including identical patterns. In (56q) the first two groups give
$$
                   -tNz^2+(3t^2-t^3)Az^3-\tfrac12t^2 Iz^4.
\tag{56t}
$$
A pair has weight $-t$, and the three paths and triangle on three points give the second weight. A triple of span $d$ has $d-1$ choices of middle offset. For two patterns of size two, $U$ is $-1$ precisely at an incompatibility. These are all possibilities.

For $d\le K$ we have $r_dc_d-r'_dc'_d=h d^2$, by multiplying $(r_d-d)(c_d+d)$, including the possible zero first factor. For $d>K$ the new product is zero. Hence
$$
 D\ge h K(K+1)(2K+1)/6\ge (h/192)(n/u)^3,\qquad
                0\le A-A'\le H D,
\tag{56u}
$$
since $n\ge u+1$ implies $K\ge n/(2(u+1))\ge n/(4u)$.

To bound $I$, the number of ordered pairs of row placements of spans $d,e$ sharing at least one endpoint is
$$
     R_{de}=(2-{\bf1}_{d=e})r_{\max(d,e)}+2r_{d+e}.
$$
Coincidences at the two left endpoints or two right endpoints give the first term, coinciding with each other precisely when $d=e$. The two cross coincidences give the second. Write $C_{de}$ for the analogous expression with $c$ replacing $r$. Then
$$
 I=\sum_{d,e=1}^H
       \big(R_{de}c_dc_e+C_{de}r_dr_e-R_{de}C_{de}\big).
$$
The last product changes in total by $O(nH^3)$, since each factor is at most $4n$ and changes by at most $6H$. In the first two terms the parts from the maximum, say $e\ge d$, combine to $(2-{\bf1}_{d=e})r_ec_e(c_d+r_d)$. This cannot increase. When $r'_e>0$ the sum $c_d+r_d$ stays fixed and the product $r_ec_e$ decreases, and otherwise the new expression is zero.

For the cross parts let $a=d+e$. We have $r'_a c'_d c'_e\le r_a c_d c_e$. When $r'_a>0$ take logarithms of the ratio and bound above by
$$
                         -a/r_a+d/c_d+e/c_e\le0,
$$
using $\log(1+x)\le x$ and $c_d,c_e\ge r_a$. When $r'_a=0$ the inequality holds directly. In the other cross part $c'_a r'_d r'_e-c_a r_d r_e\le a r'_d r'_e$ by $c'_a-c_a\le a$. Since $n/(u+1)<K+1$,
$$
\begin{aligned}
 \frac1{n^2}\sum_{d,e=1}^H(d+e)r'_d r'_e
 &\le 2\sum_{d=1}^K d(1-d/(K+1))\sum_{e=1}^K(1-e/(K+1))\\
 &= K^2(K+2)/6 \ \le\ 9D/16 .
\end{aligned}
$$
The last inequality follows from (56u) and $9(K+1)(2K+1)-16K(K+2)=2K^2-5K+9>0$. Including the factor two of the cross parts gives
$$
                    I'-I\le(9/8)n^2D+O(nH^3).
\tag{56v}
$$

**PROVED · Central comparison and tails.** On $7n/8\le x\le9n/8$ put $z=1/x$. By (56s)–(56v) and the bound for $L\ge4$,
$$
 \log\frac{R'(z)}{R(z)}
 \ \ge\ t D z^2\left(1-\frac9{16}(nz)^2-O(t/u)\right)
 \ \ge\ c_0 t D/n^2
\tag{56w}
$$
for an absolute $c_0>0$ once $t/u$ is sufficiently small. Indeed the relative errors are bounded by constant multiples of $tH/n$, $t H^3/(nD)$ and $t^2 n^3/(u^4D)$, each $O(t/u)$ by (56u). The explicit loss is at most $36/49$. Thus $R'(1/x)-R(1/x)$ on this interval is at least $c_0 t D e^{-2Cnt/u}/n^2$ using $e^a\ge1+a$ and (56r). Here $R'$ denotes the polynomial at the new parameters.

To control the integral elsewhere, for any fixed $a>0$ the sum of the absolute nonconstant coefficients of either polynomial, weighted by $(a/n)^j$ at degree $j$, is at most
$$
 \exp\left(n\sum_{b\ge2}a^b(ct/u)^{b-1}\right)-1
        \ \le\ C_a(t n/u)\exp(C_a nt/u)
\tag{56x}
$$
for sufficiently small $t/u$. Indeed drop compatibility and use the exponential series for unordered compatible sets bounded by all ordered lists divided by their factorials. For one pattern use the root placement bound above and the bound on $w_b$. The geometric sum is $O_a(t/u)$ and $e^s-1\le s e^s$ for $s\ge0$.

The integrated monomial has weight $(n-j)!/n!\le(e/n)^j$, since the geometric mean of the $j$ largest factors of $n!$ is at least the geometric mean of all factors. Thus all $j\ge n/16$ cost at most (56x) with $a=e^2$ times $e^{-n/16}$. For $j<n/16$ the normalized integral for that monomial has density $e^{-x}x^{m-1}/(m-1)!$ for $m=n-j+1$. Its exponential moment at $s<1$ is $(1-s)^{-m}$ by substitution. With $s=1/32$, integration against $e^{-sx}$ bounds the probability below $7n/8$ by
$$
        \exp\{7sn/8-(15n/16)(s-s^2/2)\},
$$
and integration against $e^{sx}$ bounds the probability above $9n/8$ by
$$
        \exp\{-9sn/8+(n+1)(s+s^2)\}.
$$
Here $\log(1+s)\ge s-s^2/2$ and $-\log(1-s)\le s+s^2$ follow by integrating $1/(1+x)\ge1-x$ and $1/(1-x)\le1+2x$ up to $s$. Both exponents have negative linear coefficient. This tail estimate includes $j=0$, so the central interval receives at least half the mass of $e^{-x}x^n/n!$ for large $n$.

In the difference (56p) the constant coefficients cancel. For $1\le j<n/16$ use (56x) with $a=e$ and the just-proved exponential tail. Combining the two ranges, the absolute cost outside the interval is at most $C_1 t e^{-c_1 n}$ for absolute positive constants once $t/u$ is sufficiently small. Indeed choose a small upper bound on $t/u$ to absorb both $C_a nt/u$ into half the smaller exponential decay rate times $n$, and a further fixed fraction absorbs the factor $n/u\le n$. Decrease this bound once more to ensure $2Ct/u<c_1/2$. Since $D\ge1$, the central gain in (56w) then dominates for all sufficiently large $n$. This proves the claimed strict comparison, uniformly down to arbitrarily small positive $t$.

**PROVED · Handling bounded steps and completing (56o).** For each fixed pair of positive integers $u\ge v$, including nonprimitive ones, the auxiliary statistic satisfies
$$
        \lim_{n\to\infty} n^{-1}\log Z_n(u,v;0)
                               =\mathcal V(u,v).
\tag{56y}
$$
Here $\mathcal V$ is the continuum function of Section 13.4 **without** primitive reduction. To verify this extension of (53), give the cell $(i,j)$ the label $(b,l)$ where $0\le b<u$, $i=ua+b$, $l=j-va$. Repeated labels are exactly the forbidden pairs. Their physical score is $k=ul-vb=uj-vi$. Use all labels with $-vn\le k<un$. If $g_0=\gcd(u,v)$ then every multiple of $g_0$ in this interval occurs $g_0$ times and other integers never occur. Indeed after division by $g_0$ the congruence for $b$ has a unique solution modulo $u/g_0$ by coprimality, with $g_0$ lifts. There are thus exactly $(u+v)n$ labels. They are distinct along any row or column.

The entropy bound in Section 13.1 needs the sum of the translates of the noise kernel over **all** labels before deleting the unused ones. At fixed $b$, the translates by $ul-vb$ have spacing $u$. Conditional on the row noise the density is constant $1/u$ on an interval of length $u$. Thus the sum at fixed $b$ equals $1/u$ almost everywhere, and summation over $b$ gives one. Convexity applies to the separate labels even where their physical scores coincide. For the lower bound each separate label samples its section at row mesh $u/n$, now using the prescribed residue $b$ directly. The sum of weights on it is $T_{u,v}$ of the target at $k/n$ up to $O(1/n)$ as before. In the score Riemann sum the weight $1/n$ repeated $g_0$ times at each multiple becomes $g_0/n$, exactly the mesh. The same approximation and counting arguments prove (56y).

When $v\ge2$ and $u\ge v+1$ are below the large-$u$ cutoff, Section 13.6 gives a strict increase of $\mathcal V$ from $(u,v)$ to $(u+1,v-1)$ since $u+v\ge5$. Thus (56y) gives eventual strict increase at $q=0$ for each of these finitely many steps. Take the largest of the resulting board-size thresholds. For primitive starting pairs in (56e), if $v'\ge v$ use Section 13.7. If $v'<v$, we have $u\ge v+1$, so apply the unit transfers just established down to $v'$, then increase the larger coordinate to $u'$ by Section 13.7. Once the larger coordinate reaches $n$ the fraction stays one. The first step is strict since $u<n$, and the endpoints have the actual score interpretation. This proves (56o).

**PROVED · Stress test.** A bound on $\log R$ at either parameter alone to relative order $1/u$ need not distinguish a unit transfer when $u-v=1$. Even a smooth expansion of the second group would have to handle the cutoff $d+e$ crossing a board boundary. Formula (56v) keeps the loss from that crossing with a strict margin in (56w). The third group is estimated by its change, since bounding the two terms separately could cost as much as the main gain. Finally $R$ was proved positive only on the central range used for the comparison. Discarding the rest of the integral would be unjustified. The absolute tail estimate includes the same factor $1-q$ as the gain.
