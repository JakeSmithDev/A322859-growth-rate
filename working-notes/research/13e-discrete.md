### 13.7. A comparison on finite boards

**PROVED · Exact monotonicity.** There is a separate finite result for coordinatewise comparison in Section 13.4. Write $X_{u,v}$ for the number of unordered pairs of permutation points with displacement $(du,dv)$ for some positive integer $d$, with the point in the earlier row taken first. Here $u,v$ are any positive integers. For coprime $u,v$ this counts all unordered pairs with equal score. For other pairs of parameters it is an auxiliary statistic, since we require an integer multiple of the specified displacement. Put
$$
          Z_n(u,v;q)=\mathbb E\,q^{X_{u,v}},\qquad
                   0\le q\le1,\qquad 0^0=1
\tag{56i}
$$
under the uniform permutation law. For fixed $n,q$ this quantity is nondecreasing in both integer coordinates. If $q<1$ and both starting coordinates are below $n$, every increase of either coordinate is strict. If one coordinate is already at least $n$ then $Z_n=1$. Thus at $q=0$ the strict comparison holds for the actual counts of any two different coordinatewise ordered primitive pairs, provided the starting pair is not already unrestricted. For example $a(n)$ is the second smallest count among positive primitive directions up to interchange for every $n\ge3$.

The proof uses positions in each residue class modulo $u$, in increasing order. Their block lengths differ by at most one. In a block of length $k$, fill the slots $0,\ldots,k-1$ by a list of distinct values $x_j$. The count $X_{u,v}$ is the sum over the blocks of the number of pairs with $x_j-vj$ equal. Indeed a row displacement $du$ forces a common block and slot displacement $d$, and equality of these differences requires exactly the value displacement $dv$. A common translation of the slot indices in any one block does not change its equalities. Inversion of the permutation exchanges the two displacement coordinates, so $Z_n(u,v;q)=Z_n(v,u;q)$.

**PROVED · Balancing two lengths for the avoidance problem.** Fix a set of $a+b$ distinct available values and two blocks of lengths $a\ge b+2$ and $b\ge0$. The number of ways to fill both with distinct differences inside each block can only increase if their lengths become $a-1,b+1$. Color the first block red and the second blue. Take red slots $0,\ldots,a-1$ and blue slots $a-b-1,\ldots,a-2$, empty when $b=0$. Draw one edge for each used value $x$ between its slot $j$ and its label $x-vj$, on two disjoint vertex sets. The edges incident with any vertex must have different colors, so degrees are at most two.

Start at the red-only slot $a-1$ and follow the path, using the other edge whenever there is one. The path must terminate at a vertex of degree one. A finite graph of degree at most two cannot return to its degree-one start or enter a cycle from outside, since a vertex receiving the entering edge as well as the two cycle edges would have degree at least three. The other end cannot be a slot. Indeed the path between slots has even length, so the last edge would be blue, whereas every degree-one slot is red. It ends at a label. Exchange red and blue throughout the path. All double incidences retain both colors and only the starting slot changes its color set. The new red slots are $0,\ldots,a-2$, the new blue slots $a-b-1,\ldots,a-1$, as desired. The values stay at their slots. This is an injection since the uncolored graph and the start determine the same path in the output. To recover the original fill, align the new blocks as above and flip again.

**PROVED · Pair penalties.** The same comparison holds for the sum of $q^X$ over fills, with $X$ the number of within-block equal pairs. For $0<q\le1$ a label now may have any number $D$ of incident edges. Suppose $j$ are red. Its factor is
$$
 q^{\binom j2+\binom{D-j}2}
      =q^{\binom D2}\exp\!\left(\lambda j(D-j)\right),
                      \qquad \lambda=-\log q .
$$
At that label we can choose a partial pairing of its incident edges, each pair required to have opposite colors. We claim the factor is a sum over such pairings of nonnegative weights depending only on $D$ and the number $h$ of pairs.

Indeed, set $\theta=j(D-j)$, $m=\lfloor D/2\rfloor$, $b_i=i(D-i)$ and $p_h(\theta)=\prod_{i=0}^{h-1}(\theta-b_i)$ including $p_0=1$. The number of partial pairings with $h$ opposite pairs is
$$
              \binom jh\binom{D-j}h h!=p_h(\theta)/h!,
$$
since $(j-i)(D-j-i)=\theta-b_i$. We have $p_{m+1}=0$ at every allowed $\theta$, by taking $i=\min(j,D-j)$. Write $\theta^l=\sum_{h=0}^m A_{lh}p_h(\theta)$ on this finite set, initializing $A_{00}=1$ and all other entries of the first row to zero. Multiplication by $\theta$ gives
$$
            A_{l+1,h}=b_h A_{lh}+A_{l,h-1},
$$
with missing indices zero. Thus the entries are nonnegative and the row sum is at most $(1+D^2)^l$ by induction. The exponential series now gives each pairing of size $h$ the finite nonnegative weight
$$
                c_{D,h}=q^{\binom D2}h!
                       \sum_{l\ge0}\lambda^l A_{lh}/l! .
$$
This proves the claim. When $D=0,1$ only the empty pairing with weight one occurs. When $D=2$, using $j=0,1$ shows that $c_{2,0}=q$ and $c_{2,1}=1-q$.

Expand the product over the labels by choosing the pairings, keeping the original colored fill as well. Split each label vertex into separate vertices for its matched pairs and individual unmatched edges. All vertices again have degree at most two and every pair of incident edges has opposite colors. The path and inverse just proved apply without changing the pairings. The weight of an augmented fill is unchanged because the original degrees and the pairing sizes are unchanged. Summing these weights gives the desired inequality for all $q$ in (56i), including the unweighted avoidance case already proved directly.

**PROVED · Strictness and conclusion.** To increase $u$ by one, start with the original block lengths and an extra block of length zero. Transfer one slot from a longest to a shortest block whenever the difference is at least two. This terminates since the sum of the squared lengths drops by $2(a-b-1)>0$ at each transfer. Lengths then differ by at most one, so the resulting list is the required one up to order. Block order is immaterial by permuting whole lists of values. At each transfer condition on the assignments of all other blocks. Their weights remain fixed and nonnegative, so summing the two-block comparison over these assignments proves the inequality.

When $u,v<n$, the first transfer has $a\ge2,b=0$. In its output place 0 at red slot $a-2$ and $v$ at the single blue slot $a-1$. Fill the other red slots with any $a-2$ remaining values in decreasing order. Complete the other blocks in decreasing order too. Thus each block has distinct differences. The last red and single blue edges meet at the same label $-v(a-2)$, which occurs just twice between these two blocks. Pair them there for $q>0$, giving the augmented output weight $1-q$. Every other label on the two blocks occurs at most once. The path starting at slot $a-1$ now ends at another slot, so this output is outside the image. The same argument with the unsplit vertex applies at $q=0$. This proves strict increase for $q<1$. Inversion proves the comparison for increases in $v$. Using the displacement definition even at intermediate nonprimitive pairs permits the two coordinate changes in succession. The statement for $a(n)$ follows since the only smaller positive primitive pair in the coordinate order is $(1,1)$ and all others besides these two are at least $(2,1)$ after interchange.

**PROVED · Stress test.** Moving the last value directly into the shorter block can conflict with a difference already there. For instance with $v=1$, red values $(3,2,1)$ and blue value 0 in the indicated alignment, slot 2 carrying 1 would meet the blue label $-1$ in slot 1. Following the path moves the other incident colors as needed. For positive $q$, repeated labels of degree three or more can branch, so an alternating path on the original graph need not be well defined. The partial pairings resolve the branching with nonnegative weights and are kept in the inverse. The argument compares entire blocks at fixed $v$, without a claim of a finite-size version of (56e).
