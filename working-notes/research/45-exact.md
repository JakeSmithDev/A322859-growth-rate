## 45. Exact obstruction to extending a parity

### 45.1. From neighborhoods to individual counts

**PROVED · Exact lower tail at the next slot.** Use the two sampling rules of Section 44.8. Let $j_k$ be nonnegative integers with $j_k=o(k)$. Restrict to indices at which $j_k>0$ or $k\equiv0,1\bmod4$. Then
$$
                  \lim_{k\to\infty}
             \Pr_l(X_k=j_k)^{1/k}=\exp(-I_{l,1}(0))
                  \qquad(l=1,2)
\tag{488}
$$
along any such infinite sequence. At the excluded indices the probability is zero by Section 37.17. In particular, if $S(k)$ counts the exact obstructions, equivalently the ordinary Skolem pairings with the endpoints labeled, then
$$
         \boxed{\displaystyle
          \lim_{\substack{k\to\infty\\ k\equiv0,1\bmod4}}
                 \frac{S(k)^{1/k}}{k}
                    =\frac{1}{e\, W_*(1)^3}.}
\tag{489}
$$
The constant is that of (483). For a full valid permutation, the probability in (488) uses the count of all possible completions by the other parity. Its constant is specified by (472), with the point constraint there reduced to the following smaller problem:
$$
 \begin{aligned}
        -I_{2,1}(0)=
         \max_{U}\left\{-3-\iint\varphi(U)+J(1-r)\right\}
                    -M_2,\qquad r(y)=\int_0^1 U(d,y)\,dd .
 \end{aligned}
\tag{490}
$$
Here $0\le d\le1$, $0\le y\le 2-d$, with $U$ zero off that triangle. The maximum is over nonnegative finite-cost densities with
$$
 \begin{aligned}
             \int U(d,y)\,dy&=1 &&(0\le d\le1),\\
       \int_0^1\big(U(d,y)+U(d,y-d)\big)\,dd&=1 &&(0\le y\le2)
 \end{aligned}
\tag{491}
$$
almost everywhere. Indeed $U(d,y)=G(1-d,y)$ in Section 44.10. The sum of the start and target densities must be 1. That proof and (472) give (490) with the same cancellation as for rule 1.

**PROVED · What needs a new argument.** The upper bounds follow at once from the closed upper bounds of Section 44.8 on $[0,\eta]$ and lower semicontinuity as $\eta\downarrow0$. The construction of Section 44.6 is insufficient for the lower bounds, since a single switch can alter the number of available columns. To get the exact count, use a different matching problem.

Take two disjoint kinds of vertices, called lengths $1,\ldots,k$ and positions $0,\ldots,2k-1$. The triples are
$$
       (d,x,x+d),\qquad 1\le d\le k,\quad 0\le x<2k-d.
\tag{492}
$$
The distance coordinate $d$ in a discrete triple is in integer units. In (491) it is in units of $k$. No pair of vertices lies in more than two triples. Two positions determine a length, and a position and a length allow either sign of the length, subject to the interval. Every vertex lies in at least $k$ triples and at most $2k$ triples. For lengths the number is $2k-d$, and for position $x$ it is $\min(x,k)+\min(2k-1-x,k)$.

Call a vertex set balanced if the number of positions equals twice the number of lengths. Its parity is the sum modulo 2 of all the vertex indices, including the lengths. Each triple is balanced and even. The whole set is even precisely at the admissible sizes by the sum test of Section 37.17, or by summing $k(2k-1)+k(k+1)/2$. Removing a matching preserves balance and parity.

**PROVED · Matching statement.** Consider deleting any $o(k)$ vertices in such a way that the remaining set is balanced and even, with $k_0$ lengths. For any fixed $U$ in (491), any fixed finite collection of continuous tests on the triangle and any positive tolerance, the number of perfect matchings of this remaining set whose measures
$$
                \frac1k\sum_{(d,x,x+d)}\delta_{(d/k,x/k)}
$$
are within the tolerance of $U(d,y)\,dd\,dy$ on all the tests has log at least
$$
               k_0\log k-2k-k\iint\varphi(U)-o(k).
\tag{493}
$$
As a lower bound this means that an arbitrarily small fixed positive multiple of $k$ may be subtracted in place of the $o(k)$ term for all sufficiently large $k$. It holds uniformly if the number deleted is bounded by any given $o(k)$ function. Equivalently, a violation of this uniform statement would supply a sequence of deletions violating the conclusion along a subsequence.

We prove (493) in Sections 45.2–6. The key point is that the vertices left over from a random placement can have any arrangement. We reserve a small set admitting a matching even after specified numbers of its flexible vertices have been used. Matching almost all the remaining vertices at the required exponential rate will require repairing fractional degrees on a board with holes.

**PROVED · Implication for (488).** Write $j=j_k$. If $j>0$, reserve the $j$ largest lengths, assign them in increasing order to distinct starts in $[\lceil3k/2\rceil,2k)$ and require their targets to be distinct. All targets are at least $2k$ for large $k$. Each earlier start or target forbids at most one start at the next step, so there are at least $(k/3)^j$ lists for large $k$. Remove the $j$ lengths and their starts from (492) and remove $j$ more positions from $[0,k/2)$. Choose these last positions deterministically to make the remaining parity even. For the last removal either parity is available since $j=o(k)$. Balance holds. At $j=0$ take no deletions, in which case the original parity is even by assumption.

Apply (493) with $k_0=k-j$. For each matched length $d$ put the smaller endpoint in slot $k-d$, also using the assigned starts at reserved lengths. The matched targets are exactly the unused endpoints of the pairs. The reserved starts have distinct targets outside the board. Hence targets are distinct, the injection is successful, and exactly the $j$ additionally removed positions are available at offset $k$. The injection recovers all assigned starts by their lengths and therefore the entire matching. The log of the number obtained is at least
$$
                  k\log k-2k-k\iint\varphi(U)-o(k),
$$
since $j\log3=o(k)$. Keeping $k_0$ in the leading term of (493) is important for this calculation. The reserved edges change bounded tests by $o(1)$.

For rule 1 take the optimizer from (480). Subtract the log total from Section 44.7 to get (488). Taking $j=0$ without that subtraction gives (489) by (481). For rule 2, choose $U$ maximizing (490). Every injection obtained has $k!L(S^c)$ odd completions with $S$ its set of starts. We may require $r_S$ arbitrarily close to $r$ in cumulative distance by finitely many continuous tests in (493). To see this, control its integrals up to a fixed fine mesh by tests of $y$ approximating each interval indicator from both sides, using thin boundary strips. The target density $r\le1$ by (491), the spread from each atom into its mesh cell changes these continuous tests by $o(1)$, and both cumulative functions are 1-Lipschitz. Thus the mesh estimates control the whole distance. Equations (274d) and continuity of $J$ now give the additional normalized log contribution $J(1-r)-1$ after removing the extra $\log k$, to arbitrarily small error. Subtracting $M_2$ proves the lower bound in (488) for the full law.
