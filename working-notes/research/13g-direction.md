### 13.9. A finite table for all active displacements

**PROVED · What is being counted.** For $1\le v\le u<n$ put
$$
                 B_n(u,v)=n!\, Z_n(u,v;0).
$$
All other cases follow by coordinate interchange or by the value $n!$ when a coefficient reaches $n$. The interpretation as avoidance of repeated scores is for primitive pairs only. Section 13.7 gives $B_n(u,v)$ for any pair as the block count with step $v$ on $u$ classes, so the subset calculation of Section 22.4 also applies to the auxiliary statistic at nonprimitive pairs. In `code/direction_counts.py` this uses the same compiled functions as the test there. The data from that calculation are `data/direction-counts.txt` and `data/direction-counts27.txt`. Use $a(n)$ in the column $(2,1)$.

In the auxiliary case $(2,2)$ use (52a)–(52b) with $x-2i$ in each block. For an odd slot mask $U$, form a mask with a bit at $2j$ for each bit at $j$ in $U$. The intersection with the allowed-value mask moved by $-s$ therefore has population $c_s$ at difference $s$. The slots have $k\le14$, the width is at most 27 and the shifts have size at most 26, so the relevant output bits lie in an unsigned 32-bit word. Translating the slots by one translates all differences by two and again preserves their multiplicities. Thus the weight $k+1-w_U$ of Section 12.9 applies. Compute the first sign sum for all allowed sets of size at most $k$ containing zero. Every other nonempty allowed set is obtained by shifting such a mask left by its number of trailing zeros. Copy these values, then take the bit differences of Section 12.9 over all value bits. The result for each $k$-set is positive and at most $k!$, so arithmetic modulo $2^{64}$ recovers it exactly. When $k!(n-k)!<2^{64}$ the two block counts can be multiplied in an unsigned 64-bit word. Otherwise the code converts both inputs to unbounded integers before multiplying. This second case occurs at 26 and 27, since $13!\,12!<2^{64}<(13!)^2$. The outer sum uses unbounded integers throughout. This calculation uses `code/twostep.py` and `code/twostep.cu` with output `data/twostep.txt` and `data/twostep27.txt`.

**PROVED · Faster sign sums for the ordinary diagonal.** For $b(n)=B_n(1,1)$ there is just one block. For $n\ge1$ take both the allowed-value and the slot sign sums in (52a)–(52b). A term with one set empty vanishes. For nonempty $T,U$ let $T_0,U_0$ denote their translates to minimum zero, with widths $w_T,w_U$. The contribution summed over translations for a fixed pair of translated sets is
$$
 (-1)^{|T_0|+|U_0|}(n+1-w_T)_+(n+1-w_U)_+
                 [z^n]\prod_s(1+c_s(T_0,U_0)z).
\tag{56n}
$$
Indeed the widths give the numbers of possible shifts, and all shifts just translate the list of difference counts. This term is invariant under interchange and under simultaneous reflection of both translated sets within their spans. Interchange negates the differences. The two reflections send $s$ to $w_T-w_U-s$.

Choose a maximum size $K$. Form all reflection classes of nonempty translated sets of width at most $K$, in increasing order of the smaller mask in each class. For classes $P\le Q$ take the smaller mask in $P$ and each mask in $Q$. Multiply (56n) by $|P|(2-{\bf1}_{P=Q})$. Indeed simultaneous reflection gives the same sum over $Q$ for each member of $P$, and interchange gives the extra factor two exactly for different classes. For instance, a two-member class paired with itself has four ordered pairs, represented by two terms of weight two. Reflecting just one set can change the coefficient. For example $T_0=U_0=\{0,1,3\}$ gives difference counts $3,1,1,1,1,1,1$. Reflecting just $U_0$ gives $2,2,2,1,1,1$ by listing the nine differences. At $n=4$ the coefficients are $\binom64+3\binom63=75$ and $6+12\binom32+8\binom31=66$.

The code computes a range of degrees at once as in Section 12.9. Each piece takes a consecutive interval of the larger class indices. All smaller class indices range from zero through that index. The lower degree may be raised to the width of the smallest representative in the piece, since all lesser degrees have translation multiplicity zero. The $2K-1$ differences are taken from the two ends in turn, finishing with zero. Their lengths before either subset restriction are $1,1,2,2,\ldots,K-1,K-1,K$. Thus the descending coefficient recurrence and the upper bound for its short-word updates in Section 12.9 apply directly. The sums within thread groups there apply here too, with zero weight on unused positions. A second orientation of the larger class has weight zero when its reflection is identical to the first.

**PROVED · Verifying long integer products.** The diagonal calculation maintains residues modulo $2^{64}$ and $M=65535$. In the second recurrence reduce a nonnegative update $x$ to
$$
                       (x\bmod 2^{16})+\lfloor x/2^{16}\rfloor .
$$
This preserves its residue since $2^{16}\equiv1\bmod M$. The new value remains below $2M$ by induction. The input to reduction is at most $(K+1)2M$ with $K\le26$, safely within 32 bits, and the reduced result is at most $M+54$. For a negative sign replace the reduced coefficient $z$ by $2M-z$. The multiplicities are bounded by $4K^2$. The second sum from a device launch of at most $2^{29}$ positions is at most $2^{29}\cdot2M\cdot4K^2<2^{64}$, so we can reduce that sum on the host. For the first residue unsigned wrap already has the desired meaning.

With combined subtotals $a,b$ in these two rings represented by their least nonnegative residues, the final count is
$$
                   a+2^{64}\big((b-a)\bmod M\big).
$$
This is the unique integer in $[0,2^{64}M)$ with both residues because $2^{64}\equiv1\bmod M$. For $n\le24$ the actual count is in this range by $24!<2^{64}M$. For $25,26$ the sufficient bound $b(n)\le a(n)<2^{64}M$ uses Section 13.7 and the integers in Section 12.5. To check the data by pieces, the number of reflection classes at width at most $j$ is the formula of Section 12.9 with $k=W=j$. Thus the sorted indices for those classes form a known prefix, and every larger index contributes zero to $b(j)$. The merger checks for missing and repeated indices through the required prefix, performs the two sums with unbounded host integers and tests the bound on the answer. The source files are `code/diagonal_sum.py`, `code/diagonal_sum.cu` and `code/diagonal_read.py`.

**NUMERICAL · Overlap.** Two runs at maximum size 16 and 18 reproduced every value of $b(n)$ on their overlap. Every answer through 18 agrees with the counts on consecutive sets, checked from `data/minima.txt` from 4 up. The outputs include the raw signed-sum residues by piece and the final residues in `data/diagonal-sum16.txt`, `data/diagonal-sum18.txt`, `data/diagonal-read16.txt` and `data/diagonal-read18.txt`. At $(2,2)$ the two calculations agree from 3 through 18.

**NUMERICAL · Crossing the word boundary.** The first 129 pieces at maximum size 25 give $b(19),\ldots,b(24)$ as follows. See `data/diagonal-read24.txt`. The two residues at 24 are $1706333459970625017$ and $35024$. Recovering that count needs the second modulus.

| $n$ | $b(n)$ | $n$ | $b(n)$ |
|--:|--:|--:|--:|
| 19 | $62395131973755$ | 22 | $162620408199641115$ |
| 20 | $818456924866815$ | 23 | $2452698322587379741$ |
| 21 | $11271715349614463$ | 24 | $38599821607389728249$ |

**NUMERICAL · Direction table.** Through 24 the 2300 active triples with $1\le v\le u<n$ include 1405 with coprime displacements. Every one of 4048 single coordinate increases within this range strictly increased the count. Of 1771 transfers $(u,v)\mapsto(u+1,v-1)$ the only exception to strict increase was the equality $B_4(2,2)=B_4(3,1)=18$. Of these transfers 576 have primitive endpoints on both sides. The table and comparisons are `data/directions24.txt` and `data/direction-check24.txt`.


**PROVED · Independent checks on the polynomial weights.** For a direct enumeration order the two points of a pair by row and use only positive column displacements. If the displacement is $(i,j)$ with $i,j>0$, add one to $X_{i/d,j/d}$ for every common positive divisor $d$. This visits exactly the displacements in the definition of (56i). Let $c_l$ count permutations with $l$ hits of a given displacement and its positive multiples. Then
$$
            \sum_l c_l=n!,\qquad
            \sum_l l c_l=(n-2)!\sum_{d\ge1}(n-du)_+(n-dv)_+ ,
$$
since the placement of one ordered pair leaves $(n-2)!$ unrestricted completions. Each of these identities, equality of the two orientations and agreement at $c_0$ with the other algorithms is checked.

For each change of parameters write $c_l'$ for the new counts. The difference $n!(Z_{\rm new}-Z_{\rm old})$ vanishes at one. On dividing it by $1-q$ the coefficient at $q^j$ is $\sum_{l=0}^j(c_l'-c_l)$, by multiplying back. Test the Bernstein coefficients of the resulting polynomial as in Section 6.4, with degree one less than the larger input degree. Strict positivity of all these coefficients implies positivity on $[0,1]$. In the exception of (56j) the coefficient at the left endpoint may vanish.

**NUMERICAL.** Exhaustive permutation counts in `data/direction-penalties.txt` cover all 165 triples $(n,u,v)$ with $1\le v\le u<n\le10$. For all 324 single coordinate and fixed-sum unit increases staying in that triangle, the Bernstein comparisons succeeded with exactly the stated exception. The code is `code/direction_penalties.py --last 10` and `code/direction_check.py`. Ten changes have a negative ordinary power coefficient after division, including one with primitive endpoints. Appendix D gives this example directly.

**PROVED · Stress test.** The linear factors used for (56n) count subsets of cells. The coefficient before the sign sums can greatly exceed the final count. Bounding just $b(n)$ could not justify using a short word for that coefficient and then applying a real division to its residue. The reconstruction above makes all sign sums and multiplicities polynomial operations in two separate rings and takes the final bound into account only after both sums are complete.
