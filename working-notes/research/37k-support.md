### 37.17. When can every unused column be blocked?

**PROVED · A pairing obstruction.** For an injection $q_0,\ldots,q_{k-1}$ into $n\ge k$ columns write
$$
               t_r=q_r+i-r,\qquad 0\le r<k.
$$
These targets are distinct exactly when the injection is successful. Column $j$ has unavailable score $j-i$ exactly when $j$ is a target. Thus the number $X_i$ of available columns is $n-k-b$, where $b$ counts targets in the board that are not starts $q_r$. Targets outside the board do not block a column.

For $n=2k$ and $i=k$, the obstruction $X_k=0$ means exactly that the ordered pairs $(q_r,t_r)$ partition the $2k$ columns. Their distances are $k-r$, each positive distance $1,\ldots,k$ appearing once. Conversely, given any such partition, orient each pair from smaller to larger and place its smaller endpoint in row $k$ minus its distance. This is a bijection. No reversal or other symmetry is divided out. Thus $X_k=0$ counts Skolem pairings. In particular, if it occurs, then
$$
 \sum_r q_r=\tfrac12\left(k(2k-1)-\frac{k(k+1)}2\right)
           =\frac{3k(k-1)}4 .
$$
Integrality requires $k\equiv0,1\pmod4$.

**CITED · Existence of pairings.** [Skolem, Theorems 1 and 2](https://www.mscand.dk/article/viewFile/10490/8511#page=1) gives necessity and sufficiency of this condition for a partition into pairs at distances $1,\ldots,k$. For the support at other rows we also use [Ichishima, López, Muntaner-Batle and Oshima, Theorems 2 and 3](https://upcommons.upc.edu/server/api/core/bitstreams/676abd16-0fa3-4494-b0bc-f2ac88fd1fd1/content#page=5). Theorem 2 gives the ordinary pairing, and Theorem 3 gives the hooked version for $k\equiv2,3\pmod4$. The latter uses $2k+1$ positions with the penultimate position omitted.

**PROVED · Small sizes.** To avoid empty index ranges in general constructions, for sizes 1, 4 and 5 one may use the following pairs on one-based positions in order of distance. The rows of this display each have the required distances and cover every position exactly once.
$$
 \begin{array}{ll}
  1 & (1,2)\\
  4 & (6,7),\ (1,3),\ (2,5),\ (4,8)\\
  5 & (1,2),\ (7,9),\ (3,6),\ (4,8),\ (5,10).
 \end{array}
$$

**PROVED · Full support using the cited existence results.** For $k\ge1$, $-1\le i\le k$, every integer in
$$
      \left[\max\{0,n-2k+{\bf1}_{0\le i<k}\},\ n-k\right]
\tag{274as}
$$
is possible, except 0 when $n=2k$, $i\in\{-1,k\}$ and $k\equiv2,3\pmod4$. No other values occur. Indeed at most $k$ targets can block a column, and at $0\le i<k$ one target is $q_i$ itself. The bijection gives the exception at $i=k$. Reversing both rows and columns changes the queried offset to $k-1-i$ and the targets to $n-1-t_r$, giving the reflected case.

To realize the remaining possibilities for $i=k$, fix the desired $0\le b\le\min(k,n-k)$. On $2b+1$ consecutive columns one can put disjoint pairs at distances $1,\ldots,b$ leaving one hole in the upper half, including the midpoint. Indeed pair symmetric positions in the first $2\lceil b/2\rceil$ columns for the odd distances. Pair symmetric positions in the last $2\lfloor b/2\rfloor+1$ columns except for their midpoint for the even distances. This leaves a hole of zero-based index $h=2\lceil b/2\rceil+\lfloor b/2\rfloor\ge b$. The rule includes $b=0$. If $b=k$ and $n>2k$, this already works, while $b=k$ and $n=2k$ is the pairing case.

If $b<k$, work in the final $k+b$ columns with coordinates starting at zero there. Use the preceding $b$ pairs in the first $2b+1$ of this interval, directed to the right, and put the start of distance $b+1$ at the hole. Its target is at least $2b+1$. Place the starts for distances $b+2,\ldots,k$ in increasing order in the remaining $k-b-1$ positions to the right. The new targets are strictly increasing beginning with that of the hole. Each is either a used column or past the board since the interval ends at the last column. The $b$ original pair endpoints are exactly the blocked unused columns. Assign each start its row by $r=k-\text{distance}$.

For $0\le i<k$ the signed lengths $i-r$ run from $-(k-1-i)$ to $i$, including zero. Take $b\le\min(k-1,n-k)$ and split it as $b_++b_-$ with $0\le b_+\le i$, $0\le b_-\le k-1-i$, possible by taking $b_+=\min(i,b)$. We need $b$ directed pairs with lengths $1,\ldots,b_+$ and $-1,\ldots,-b_-$ and a singleton for length zero. They fit on $2b+1$ columns. Use an ordinary or hooked pairing of each order according to its residue, with the empty arrangement for order zero. Direct the two groups to the right and left respectively. With no hooks concatenate and append the singleton. With one hook concatenate and use its hole for the singleton. With two hooks reverse the positions of the second block before orienting it. Overlap the last two positions of the first block with the first two of the second. The first block uses only the second position of the overlap and the second block uses only the first. The two blocks now fill $2b$ positions. Append the singleton.

Use the leftmost $k-1-i-b_-$ columns for the remaining negative lengths and the rightmost $i-b_+$ for the remaining positive lengths. Assign the lengths on each side in increasing absolute value as the starts move outwards. Their targets are distinct, lying in the same exterior interval as their start or outside the board. The middle has at least $2b+1$ columns by $n\ge k+b$, so insert the directed pairs and the singleton there. Each assigned length determines its row uniquely. Exactly $b$ targets are unused columns, completing the proof.

**PROVED · Independent construction for the even board.** At $n=2k$ the interior construction can dispense with the two existence theorems. Use the simple $2b_\pm+1$ column layouts with a hole for both signs and put the singleton in either hole. The width required including the exterior starts is $2b+2+k-1-b=k+b+1\le2k$. Thus on the even board only attainability of zero at the next slot needs the cited existence theorem.

**PROVED · Stress test.** The actual row order matters. At an existing row offset, at least one unused column is always available on the $2k$ board. At the next offset, one can be blocked everywhere even though (274ad) puts this event below $C_1e^{-c k}$ with $c>0$, since $v(1)>0$. The pairing bijection distinguishes a rare obstruction from an impossible one.

### 37.18. Exact extension histograms and comparison with the variance

**PROVED · Algorithm.** Store a mask $A$ of unused columns and a mask $S$ with a bit at $k+q_r-r$ for each slot already filled. For an offset $i$ define
$$
      K_i=A\ \mathbin{\&}\ \mathop{\rm NOT}(S\mathbin{\gg}(k-i)).
$$
Bit $j$ is set precisely if column $j$ is unused and $j-i$ vacant. Recursing through the set bits of $K_r$ therefore visits each successful injection exactly once. For the last slot $r=k-1$ all choices can be counted together. With $j\in K_r$ the count for offset $i$ begins at $|K_i|$ and loses one if $j\in K_i$. If $i\ne r$ it also loses one if $j+i-r\in K_i$. The two columns are different for $i\ne r$, and for $i=r$ only the first test is used. Thus among the $|K_r|$ choices, the number losing at least one is the intersection size of $K_r$ with the union of $K_i$ and its translate by $r-i$. The number losing two uses their intersection instead. Omit the translate when $i=r$. Bit shifts implement these translates exactly after intersecting with $K_r$. At this step $|K_i|\ge(k+1)-(k-1)=2$ for every offset, so the index after subtracting two is nonnegative.

The files `code/group_extend.c` and `code/group_extend.py` use these operations with a separate direct last step as a test. For $k\ge3$ the branches are divided by the first two columns $j_0,j_1$. The exceptions $j_1=j_0$ and $j_1=j_0+1$ are precisely the immediate column and score conflicts. All bits fit in 64 bits since the largest stored index is $3k-1$, the largest shift of a column mask is $k$ and $k\le12$ in the program. Each count is at most $(2k)!/k!\le24!/12!<2^{64}$.

**NUMERICAL · Direct tests.** The output through $k=10$ is `data/group-extend.txt`, with the comparison of both last-step implementations through $k=9$ recorded in `data/group-extend-runs.txt`. The largest run, at $k=11$, has its own files `data/group-extend11.txt` and `data/group-extend11-runs.txt`. A separate check with ordinary permutations and sets in `code/extension_check.py` tested all 199 offsets on 33 rectangles, through $k=6$ with $k\le n\le2k+1$ and $n!/(n-k)!\le2{,}000{,}000$. It checked (274as) including the exception. For the $2k$ boards it also compared the histograms where both were run and checked their totals against the injection counts. The 88 histogram checks are in `data/extension-check.txt`. Selected results at $i=k$ follow.

| $k$ | Successful injections | No next value | $\mathbb E X_k/k$ | $\operatorname{Var}(X_k)/k$ |
|--:|--:|--:|--:|--:|
| 4 | 799 | 6 | 0.63329161 | 0.16798219 |
| 5 | 11,296 | 10 | 0.61508499 | 0.14610018 |
| 8 | 94,536,905 | 504 | 0.63324490 | 0.15299964 |
| 9 | 2,529,388,456 | 2,656 | 0.63302083 | 0.15215475 |
| 10 | 75,630,588,601 | 0 | 0.63281495 | 0.15141230 |
| 11 | 2,499,205,597,368 | 0 | 0.63268329 | 0.15082058 |

**PROVED · Checks of the first moments.** Reflection requires equal histograms at $i,k-1-i$. The first moment numerator at $i=k$ is exactly $y_{k+1,2k}$, by taking the next value as part of the injection. At $0\le i<k$ it must be even. Swap the original and additional values at the duplicated offset. The collection of scores stays unchanged and the two columns are distinct, so this is a fixed-point-free involution.

**NUMERICAL · Variance comparison.** The program `code/extension_grid.py` uses the finite factors of `code/group_grid.py` and solves the positive system with $T$ in (274ah). It checks the two constructions of $g$ in Section 37.14, the two-sided variance identity, (274ai) on the grid and reflection, identifying the two empty endpoint labels for reflection of $i=k$. Here are grid values of $v_k-\chi_k$ from `data/extension-grid.txt`, in floating-point arithmetic. For the middle column of offsets the index is $\lfloor(k-1)/2\rfloor$.

| $k$ | Quarter | Middle | Next slot |
|--:|--:|--:|--:|
| 8 | 0.13887607 | 0.13756113 | 0.14654451 |
| 128 | 0.13990249 | 0.13749389 | 0.14529448 |
| 512 | 0.13995360 | 0.13749365 | 0.14522890 |
| 1,024 | 0.13996211 | 0.13749363 | 0.14521794 |

The grid gives an approximation to the limiting variance. The finite-$k$ variance in the first table uses exact injection counts. For example, at $k=8$ the next-slot grid entry is about $0.00646$ below the finite variance per slot.
