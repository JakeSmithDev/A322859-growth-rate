## 12. Exact counts and tests of the prefactor

### 12.1. Two ways of enumerating the same objects

**PROVED · Decomposition.** For clarity start both indices at zero and use $[n]_0=\{0,\ldots,n-1\}$. Let $F(S)$ be the number of orders $x_0,\ldots,x_{k-1}$ of the $k$ elements of $S$ with distinct $x_j-j$. Since $2p(i)-i$ has the parity of $i$, only positions in the same parity compete. On $i=2j+r$ the score is $2(x_j-j)-r$ where $x_j=p(2j+r)$. Hence
$$
 a(n)=\sum_{\substack{S\subseteq[n]_0\\ |S|=\lceil n/2\rceil}}
            F(S)F([n]_0\setminus S).
$$
For even $n\ge2$ complementation pairs equal products, so one can require $0\in S$ and double the result. Translation of $S$ preserves $F$. Reflecting all values by $x\mapsto d-x$ and reversing their order transforms the list of differences into its negative in reverse order plus the constant $d-k+1$. This also preserves $F$. In particular one can compute a table for representatives and then use it for all translates and reflections that fit. The decreasing order is always valid, so $1\le F(S)\le k!$.

**PROVED · Row search.** At the next slot keep a bit for each remaining value and a mask of values banned by previous differences. After choosing a remaining unbanned bit $b$, remove $b$ from the remaining mask, include it in the banned mask and shift that mask left by one. For a fixed previous difference the forbidden value increases by one for each new slot. Bits shifted beyond the largest value cannot come back. The recursion counts each valid order once by its sequence of choices. To parallelize, give each thread a prefix by taking successive digits modulo $k,k-1,\ldots$ of its integer index and choosing the indicated remaining bit in increasing order. The product of the radices is exactly the number of unrestricted prefixes. Abort a forbidden prefix and search all completions of every surviving one. In the two-slot shortcut with remaining low and high bits, choosing the high bit first cannot block the lower one in the second slot. Choosing the low one first can block the high one, so that term tests the extra shifted bit.

The implementation in `code/direct.py` and `code/direct.cu` uses this method through $k=12$. The inputs fit unsigned 32-bit masks, $12!<2^{32}$ and $(12!)^2<2^{64}$. Prefix counts for one set are disjoint, so their sums fit the same single-set bound. The outer sum uses Python integers. This search shares its basic recurrence with the row method in the supplied archive. The next method provides an independent calculation.

### 12.2. Cutting the value set

**PROVED · Table indices.** Use a width $W=2k+1$, or $W=2k$ when no board of width $2k+1$ is needed for this $k$. Anchor the largest chosen value at $W-1$. Of the two orientations take one with at most $\lfloor k/2\rfloor$ selected values below $k$. In fact if the span is $d$ the two masks with maximum $W-1$ are reflected into one another about the midpoint of $[W-1-d,W-1]$. An element and its reflection have sum $2(W-1)-d\ge W-1\ge2k-1$, so at most one is below $k$. Thus the two counts below $k$ sum to at most $k$.

Write $t_0$ for the count below $k$ and choose an integer $2\le T\le\lfloor k/2\rfloor$. If $t_0>T$ cut at $c=k$ and put $t=t_0$. Otherwise cut at the $(T+1)$st smallest selected value and put $t=T$. In the latter case $c\ge k$. Write $u=k-t$ for the right side size in this section only. The row and column indices of the table are the distance sets
$$
 A=\{c-1-x:x\in S,\ x<c\},\qquad
 B=\{x-c:x\in S,\ x\ge c\}.
$$
All $t$-subsets of $[c]_0$ are permitted for $A$. All $u$-subsets of $[W-c]_0$ containing $W-1-c$ are permitted for $B$, also requiring $0\in B$ if $t=T$. Thus $k\le c\le W-u$ in that case. These rules cover every input. An entry is the number $F$ of the reconstructed set, independent of the choice of threshold. The default is $T=\max(2,\lfloor(k-3)/2\rfloor)$ for $4\le k\le17$. The last calculation uses $k=18,T=8,W=36$.

**PROVED · Cross conflicts.** Choose the set $U$ of $t$ original slots for the lower values. For the other slots use $V=\{k-1-j:j\in[k]_0\setminus U\}$. Give a lower value of distance $a$ assigned to slot $i\in U$ local label $a+i$ and an upper value of distance $b$ assigned to reversed slot $l\in V$ local label $b+l$. Their original differences are respectively
$$
 c-1-(a+i),\qquad c-k+1+(b+l).
$$
Within each side local labels must be distinct. Across the cut the only forbidden pairs of labels have sum $k-2$. Subtract $\min U$ and $\min V$ separately from the two lists of labels. Write
$$
 h=\max(0,k-1-\min U-\min V).
$$
Only shifted labels in $[h]_0$ need to be retained, and the conflict partner of $j$ is $h-1-j$. If $h=0$ there are no cross conflicts, because the minimum sum before shifting already exceeds $k-2$.

For any $P\subseteq[h]_0$ let $L(A,U,P)$ count bijections from $A$ to $U$ with distinct labels whose shifted list contains $P$. Use the corresponding $R(B,V,P)$ on the upper values. With $\bar P=\{h-1-j:j\in P\}$, each table entry is
$$
 \sum_{U:\,|U|=t}\quad\sum_{P\subseteq[h]_0}
             (-1)^{|P|}L(A,U,P)\,R(B,V,\bar P).
$$
Indeed each pair of valid partial bijections contributes $\sum_{P\subseteq I}(-1)^{|P|}$ where $I$ is the set of its cross conflicts in left coordinates. This is 1 for $I=\varnothing$ and $(1-1)^{|I|}=0$ otherwise. The slot choice is determined by the complete order.

### 12.3. Computing the tables

**PROVED · Histograms.** For each side separately, assign distances in decreasing order to unused slots. In the mask of occupied labels subtract the current distance, so its bits now give forbidden slots. After using a slot, set that bit in the mask and shift the whole mask left by the gap to the next smaller distance. This is exactly subtraction of the new distance. At the end restore the last distance, subtract the minimum slot and retain just $h$ bits. Bits above the 32-bit mask may be discarded because they only move up and before subtracting the minimum slot the largest label needed is at most $k-2$. No tested slot exceeds $k-1$. Count each leaf in the histogram of its exact retained subset. For every bit in turn, add the entry with that bit set to the corresponding entry with it clear. After processing a set of bits the resulting count includes all supersets formed by adjoining any of the processed bits, by induction on that set. After all bits this gives $L$ or $R$.

One may omit $P$ if for some $j$ the sum of its $j$ smallest elements is less than the sum of the $j$ smallest normalized slots plus $j(j-1)/2$. Those $j$ labels require $j$ distinct slots and $j$ distinct nonnegative distances. Apply the test to $\bar P$ on the other side as well. Passing the tests is only a necessary condition. All remaining entries are obtained by the histogram search.

**PROVED · Exact inner products.** Concatenate the surviving $(U,P)$ as columns, insert the sign on the left, and take matrix products with the transposed right arrays. Split this common index into groups of size at most 65536 including padding. For a nonnegative count $m$ each balanced base-255 digit is $m-255q$ with $q=\lfloor(m+127)/255\rfloor$, after which replace $m$ by $q$. The digits lie in $[-127,127]$, and the sign can be applied to each digit. Every final carry is checked for zero. The signed 8-bit products accumulate into signed 32-bit integers since $65536\cdot127^2<2^{31}$. This bound covers any order of addition and every intermediate partial sum. Recombine the digit products with their positional powers of 255 in unsigned arithmetic modulo $2^{64}$. The true result lies in $[1,18!]$ and $18!<2^{64}$, so the residue is the integer itself. The uncompressed histogram and each of its subset sums are bounded by $12!<2^{32}$. The optional packed histogram is used only on sides of size at most 8. Store pairs of counts in the two 16-bit halves of one word and process every bit except bit zero, which is handled at extraction. Each sum is bounded by $8!<2^{16}$, so there is no carry between halves.

**PROVED · Why two digits suffice for the eight-slot searches.** In the runs using the two-byte shortcut the eight distances lie in $[0,25]$ and the eight slot numbers in $[0,17]$. Among the $64$ cells of this assignment problem there are at most $43$ different sums. Within each label order the cells arbitrarily and join consecutive cells into a path. This gives at least $64-43=21$ edges, each representing a forbidden pair of cells with different row and column. Keep any 21 edges. Among pairs of retained edges at most 20 share a vertex, because the retained graph is a union of paths and a path of $j$ edges has $j-1$ such pairs.

In a uniform bijection each retained edge occurs with probability $1/(8\cdot7)$. Two edges sharing a cell occur together with probability at most $1/(8\cdot7\cdot6)$ and disjoint ones with probability at most $1/(8\cdot7\cdot6\cdot5)$ by specifying three or four cells. Since $\mathbf1_{m>0}\ge m-\binom m2$ for integer $m\ge0$, the probability of at least one violation is at least
$$
 21/56-20/336-190/1680=17/84 .
$$
Thus every count on that side is at most $8!(1-17/84)=32160<(255^2-1)/2$. This bound is independent of the separate device check on discarded carries.

**PROVED · Reuse and symmetry.** Translating all distances on one side by $a\ge0$ translates its local labels by $a$. A required shifted label below $a$ is then impossible. Otherwise shift the required mask right by $a$ and use the histogram for the distances normalized to minimum zero. An interval of length $h$ before translation suffices since only nonnegative shifts are used. The same distance masks can be used in several cuts, selecting exactly those with largest bit index less than $c$ on the left.

Translating all slots on one side has no effect after subtracting the minimum slot. Thus in `code/fold.py` one can group every left column with the same normalized $U$ and same $P$. Use the largest $h$ for a group of slot sets and treat the missing high bits of shorter requirements as unrestricted. Sum all the corresponding right counts before taking products, always reversing $P$ in the original $h$ positions. The left sign is common. A normalized $U$ can have at most $k-t+1$ translates since its span is at least $t-1$. A merged right count is therefore at most $(k-t+1)(k-t)!$, checked to fit the implementation's bound before use. This grouping is distributivity of the finite sum, with every original term assigned once.

In the balanced case $W=2k$, $t=k/2>T$, $c=k$, the right sets are exactly the left sets with highest bit $k-1$ present, a final segment in the numeric ordering of masks. Interchanging $U,V$ and reversing the required mask is an involution preserving the two impossibility tests. Hence the right matrix can also be obtained from that part of the left matrix by permuting the columns and undoing the signs. The corresponding square subtable must be symmetric. `code/middle.py` checks the involution as well as this symmetry. A digit column can be skipped in a product if every digit in it on one side is exactly zero. The implementations test these zeros directly.

### 12.4. Recombination and independent checks

**PROVED.** The two recombinations use different lookups and integer sums. `code/combine.py` does binary searches and splits products into 20-bit digits. The sum of at most $2^{19}$ products of two digits is below $2^{59}$, and the final shifted sums use unbounded integers. In `code/combine_fast.c` the zero-based rank of a mask with ones at $x_1<\cdots<x_j$ among masks of that weight in increasing numeric order is
$$
 \sum_{i=1}^j\binom{x_i}{i}.
$$
There are $\binom{x_j}{j}$ masks with smaller highest position, and those with the same highest position are ranked recursively on the lower bits. Take the binomial coefficient as zero when the top is smaller. For the right index, delete the mandatory high bit and, when present by the cut rule, the mandatory low bit, preserving numeric order. The code tabulates the rank contributions of two 14-bit pieces, including the low popcount in the upper piece's starting index. Each partial sum for a fixed high part of $S$ includes at most $2^{18}$ products below or equal to $(18!)^2$. Thus it fits 128 bits since $2^{18}(18!)^2<2^{128}$. The last addition again uses unbounded integers. The fast lookup is compared against 1600 deterministic random masks per size using the binary search implementation.

**PROVED · Separate CPU check.** `code/spot.c` uses the original labels $x+s$ with reversed position $s=k-1-j$, a common shift of $x-j$. Split the ordered set of values into the lowest $\lfloor k/2\rfloor$ values and the rest. Choose their two sets of reversed slots, and search each half separately using explicit occupied labels. Retain the scores from the smallest possible upper label to the largest possible lower label, the only interval where a collision could occur. Its length is at most $k-1$ because the two adjacent values differ by at least one. For the lower histogram add counts for all subsets, by the same bit induction as for supersets with the direction reversed. At each upper leaf query the complement of its retained labels. This gives exactly the compatible lower assignments without any signed sums. All these contributions are nonnegative and the total is bounded by $k!$. Two structured checks are consecutive values and the set of evenly spaced values $\{0,2,\ldots,2k-2\}$. The latter has $F=a(k)$ by writing $x_j=2p(j)$.

**PROVED · A third recombination, by spans.** The extra check in `code/orbits.c` and `code/orbits.py` walks the stored entries directly. Let $M$ be the set with maximum $W-1$ obtained from one such entry and $d=\max M-\min M$. Reflect $M$ in the midpoint of $[W-1-d,W-1]$ to get $M'$. This is an involution. Whenever both orientations occur in the tables, check equality of their counts and use only the smaller numeric mask, or the unique mask if $M=M'$. When only one occurs use that one. Give weight two to a representative with $M\ne M'$ and weight one otherwise. For each $n=2k,2k-1$ shift the representative down by every integer in $[W-n,\min M]$ and multiply by the count for the complement in $[n]_0$. The latter is looked up with the reflected orientation preferred, using a table of ranks generated by scanning masks in numeric order with a separate counter for each weight. Every translate fits exactly once because its maximum determines the shift. Reflection in $[0,n-1]$ bijects the translates of the two orientations, takes complements to complements, and preserves both factors. This proves the weighting rule even when some sets are individually symmetric. Each partial sum for $2^{16}$ entries is at most $2^{16}\cdot 2\cdot20\cdot(18!)^2<2^{128}$, since $W-k+1\le20$ bounds the number of shifts.

There are $\binom{W-1}{k-1}$ anchored masks. If $D$ entries are stored, the number whose reflections are stored too must be $2D-\binom{W-1}{k-1}$. Indeed every missing mask has a distinct stored reflection, by Section 12.2. For each span $d=k-1,\ldots,W-1$, a fixed mask contains its endpoints. Its remaining positions come in $\lfloor(d-1)/2\rfloor$ pairs, with one extra central position when $d$ is even. It therefore contributes
$\binom{\lfloor(d-1)/2\rfloor}{\lfloor(k-2)/2\rfloor}$
fixed masks if $k$ or $d$ is even and zero otherwise. The code checks the total number of fixed masks, repeated entries, orbits, represented masks and translated subsets, as well as every repeated value. The recombinations share the input tables. They test indexing and summation, while the nonnegative CPU search tests the generation of individual entries.
