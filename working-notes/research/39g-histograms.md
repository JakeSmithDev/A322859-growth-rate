### 39.10. An exact test using all multiplicities

**PROVED · Algorithm.** For each ordering on a subset in Section 12.1, record the sorted list of multiplicities that are at least two. Unrecorded points occur singly. In the two parity blocks these lists can simply be concatenated and sorted. The two score sets have opposite parity, and within either block the full label is an affine function of the block difference with nonzero slope. Thus the counts for each possible pair of lists multiply. The translation and reflection symmetries of Section 12.1 preserve the entire list. When the two blocks have equal size, interchanging them transposes the matrix of products, so one can restrict the first block to contain 0 and add the transpose.

The histogram calculation enumerates *all* orders in each block, without pruning. For blocks of size $k\le13$ keep four masks giving the binary digits of the multiplicity at each possible next cell. More precisely, after using slots $0,\ldots,j-1$, at position $v$ in these masks record how often the difference $v-j$ has occurred. When a value is used, add one at its bit by the four carry operations and shift all masks left by one. This gives the invariant for $j+1$. Counts fit four bits. Bits shifted beyond position 31 never return to a usable value, since the entire width is at most 26 and all shifts are to the left.

The integer weights $a_0,\ldots,a_{13}$ for the multiplicities in the histogram index are
$$
 (0,0,1,7,29,67,77,108,54,18,34,26,13,24).
$$
Start the index at zero and add $a_{v+1}-a_v$ on increasing a multiplicity from $v$ to $v+1$. Thus even when bits leave the mask their contribution to the index stays in place. The index is the sum of weights of the multiplicities. At each $k$, generate the lists of total at most $k$ starting with minimum part 2. Include the empty list, then for each possible first part $i$ recurse with minimum $i$ and budget reduced by $i$. This generates each sorted list exactly once because the first part and remaining budget are determined. The program checks injectivity of the index on the full generated set before use. Intermediate lists, ignoring singletons as well, belong to this same set.

With $r=\min(k,5)$ in the main run, the mixed-radix prefixes of Section 12.1 number $N=k!/r!$. Each prefix gets all $r!$ suffixes by visiting each remaining value in turn. A group of 128 threads among $g$ groups processes at most $128\lceil N/(128g)\rceil r!$ leaves. The code requires this to be below $2^{32}$ before accumulating in local unsigned 32-bit bins. The final bins use 32 bits through $k=12$, and 64 bits at 13, sufficient for $k!$. The combination uses unsigned 128-bit integers for blocks of outer products, since the entire nonnegative sum of products is at most $26!<2^{89}$. Python integers accumulate across blocks. The programs are `code/defects.py` with `code/defects.cu` and `code/defects_pair.py` with `code/defects_pair.c`.

**PROVED · Checks.** Let $H_n(v)$ be the count at sorted list $v$. With $l_s$ the number of cells of score $s$, for $2\le r\le\lceil n/2\rceil$,
$$
 \sum_v H_n(v)\sum_{u\in v}\binom ur=(n-r)!\sum_s\binom{l_s}r .
$$
Each choice of $r$ cells on one score has distinct rows and columns, leaving $(n-r)!$ permutations. For a check involving two labels, choose one pair of cells on each of two distinct scores, with the scores taken in increasing order. Reject shared rows or columns. For $n\ge4$ the number of accepted choices times $(n-4)!$ must equal
$$
 \sum_v H_n(v)\sum_{i<j}\binom{v_i}2\binom{v_j}2 .
$$
Both sides count permutations equipped with such marked pairs. In the inner sums, equal multiplicities in different positions are counted separately. The checks in `code/defects_check.py` use these identities, the total $n!$, the empty-list count $a(n)$ and a direct enumeration of every permutation through size 9.
