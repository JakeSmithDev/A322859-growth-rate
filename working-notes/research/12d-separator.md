### 12.10. Separating the scores

**PROVED · A time and space bound.** The coefficient method in Section 12.8 admits an exponential speedup using more space. For $u\ge v\ge1$ coprime with $u<n$, put $k=\lceil n/u\rceil$, $q=\lfloor n/u\rfloor$ and
$$
 d=\begin{cases}
  \min(q,\lfloor(n-k+1)/2\rfloor), &v=1,\\
  q,&v>1 .
 \end{cases}
$$
The count for this direction takes at most
$$
 \begin{aligned}
 &2^{n+k-3d}7^d\operatorname{poly}(n) &&\text{bit operations},\\
 &4^d\operatorname{poly}(n) &&\text{bits of working storage}.
 \end{aligned}\tag{52c}
$$
For $(2,1)$ we have $d=\lfloor(n+2)/4\rfloor$, and for $u\ge3$ we have $d=q$. Indeed in the latter case $n\ge3q$ and $k\le q+1$. When $u\ge n$ the factorial formula already suffices.

Choose disjoint sets of $d$ values called left and right, and call the remaining values middle. We require that the scores $x-vi$ for a class of $l\in\{q,k\}$ slots can be partitioned into two groups so that a first-group score never uses a right value and a second-group score never uses a left value.

* For $v=1$ use the bottom and top $d$ values. Take $s<d$ as the first group. A right value gives $x-i\ge n-d-(k-1)\ge d$. A left value gives $x-i<d$.
* For $v>1$ choose $d$ values of residue zero and $d$ of residue one modulo $v$. Each class has at least $\lfloor n/v\rfloor\ge d$ members. Use residue zero for the first score group and all other residues for the second. The label $x-vi$ has the residue of $x$.

Fix selected middle values $M$, write the other two selections as $A,B$, and fix the selected slots outside the first $d$ in the given class. Let $I$ vary over the subsets of those first $d$ slots, so the full selected slot set $U$ depends on $I$. Form two square arrays of order $2^d$ with entries in the ring of polynomials in $z$ truncated after degree $l$,
$$
 \begin{aligned}
 L_{A,I}&=\prod_{s\ \mathrm{first}} (1+c_s(A\cup M,U)z),\\
 R_{I,B}&=\prod_{s\ \mathrm{second}}(1+c_s(B\cup M,U)z).
 \end{aligned}
$$
Here $c_s$ uses $x-vi$. In each product the omitted outer values cannot occur. Each entry can be calculated in polynomial time by listing the cells and grouping equal scores. Compute two products $LR$, in one setting to zero the columns of $L$ for negative slot sign and in the other those for positive slot sign. Subtract their coefficients of degree $l$ in that order. Summing these arrays over the $2^{l-d}$ choices of fixed slots gives precisely $Q_{l,v}(A\cup M\cup B)$ by (52a). For each $M$ store the two arrays needed for the class sizes, take the indicated powers and sum with signs over $A,B$ as in Section 12.8. Then discard the arrays and pass to the next $M$.

Here are explicit arithmetic details of the product bound. For a product with block rows $(A,B),(C,D)$ in the first matrix and $(E,F),(G,H)$ in the second, use
$$
 \begin{aligned}
 S&=(A+D)(E+H),& T&=(C+D)E,\\
 W&=A(F-H),& X&=D(G-E),\\
 Y&=(A+B)H,& Z&=(C-A)(E+F),\\
 J&=(B-D)(G+H).
 \end{aligned}
$$
Distributing in the given order gives
$$
 \begin{pmatrix}
 S+X-Y+J & W+Y\\ T+X & S-T+W+Z
 \end{pmatrix}
 =
 \begin{pmatrix}
 AE+BG&AF+BH\\ CE+DG&CF+DH
 \end{pmatrix}.
$$
Thus $d$ levels give $7^d$ scalar products. At level $i<d$ at most a fixed constant times $7^i4^{d-i}$ additions are needed, with sum at most a constant times $7^d$ by the geometric series. Keeping the inputs and outputs of each unfinished node while processing its children in sequence costs a constant times $\sum_{i=0}^d4^{d-i}$ entries. The arrays outside the recursion obey the same bound. The loops over fixed slots and middle values need only binary counters. There are at most $2^{n-2d}2^{k-d}$ products for each class size and sign. These observations give the factors in (52c).

For the bit cost, we can do each of the two unsigned products by evaluating at a power of two $b>2^d(1+n^2)^k$ and working modulo $b^{l+1}$. Choose the smallest such power. Before evaluation each coefficient through degree $l$ in an output entry is at most $2^d(1+n^2)^k$ by the cell bound in Section 12.8 applied to the product of both score groups. So digits zero through $l$ of the unsigned result are exactly the coefficients, without carries. Evaluation takes multiples of $z^{l+1}$ to zero in the ring. All the additions and subtractions inside the recursive product are valid in that ring, even if their own digits carry. The words for this calculation take $O(n^2\log(n+1))$ bits. After extraction, integer summation, taking powers at most $u$ and the final subtraction all cost polynomially many bit operations per entry by the bounds of Section 12.8. This proves (52c).

**NUMERICAL.** The unaccelerated leaf size of one in `code/seven.py` exercises every recursive level. At $n=12$ the results were $40738880,105155892,138177336,226832832$ for $(2,1),(3,1),(3,2),(4,3)$, respectively. At $(1,1)$ the run ended at $n=9$ with $12657$. All sizes starting at zero in these runs matched `code/subset_sums.py`. The log is `data/seven.txt`.

**PROVED · A possible error in the split.** If the middle has length $k-2$ for $v=1$ and $d\ge1$, the last left value at slot zero and the first right value at slot $k-1$ both give score $d-1$. The score product would then allow both cells. The inequality $n-2d\ge k-1$ in this case is what makes the factorization valid.

### 12.11. Three boards from complementary slot sets

**PROVED · A second way to use separation.** For the computation at $(2,1)$ one can avoid the polynomial arithmetic entirely. We use more memory than required for (52c). Let $K$ be odd, $3\le K\le19$, set $a=(K+1)/2$, $m=K-1$, $W=2K=2a+m$, and represent sets on $[W]_0$ by bit masks. Let $R_b$ reverse exactly $b$ bits, retaining leading zeros. Split a mask into its lowest $a$ bits, its middle $m$ bits $M$ and its highest $a$ bits. Write $X$ for the bottom $a+m$ bits, and $Y$ for the top $a+m$ bits read in reverse order. Their high $m$ bits are $M$ and $R_m(M)$ respectively.

For $X\subseteq[K+c-1]_0$, $U\subseteq[K]_0$, let $D_c(X,U)$ count maps on the slots $U$ into $X$ with distinct scores $x-i<c$. For $l=K,K-1$ we have
$$
 Q_l(T)=\sum_{U\subseteq[l]_0}
           D_a(X,U)D_a\big(Y,R_K([l]_0\setminus U)\big).
 \tag{52d}
$$
In fact $x-i<a$ requires $x\le a+K-2$, while $x-i\ge a$ requires $x\ge a$. Reflecting $x\mapsto W-1-x,\ i\mapsto K-1-i$ changes the score to $K-(x-i)$, below $a$ exactly when the original score was at least $a$. Every map counted on the left has a unique set of slots $U$ of the first kind. The two parts have disjoint score ranges and may repeat values, so their counts multiply. This also proves (52d) when a slot is absent. The reversal on the right still uses **$K$ bits** when $l=K-1$. If the bottom bit of a prefix is zero, subtract one from every allowed value and from the threshold, computing $D_{a-1}$ on the shifted mask. This operation is a bijection, including for the empty mask.

**PROVED · Recurrence.** To compute $D_c$, start with count one for the empty slot set and zero for every other set. Process $s=w-K$ for $1\le w\le K+c-1$. If $D$ denotes the old array, use the simultaneous update
$$
      D_{\rm new}(U)=D(U)+
                 \sum_{\substack{i\in U\\ s+i\in X}}D(U\setminus\{i\}).
 \tag{52e}
$$
A map either misses the new score or uses it in one unique slot, whose value is then fixed. This proves the recurrence by induction. At step $w$ no value above $w-1$ has been used, since $s+i\le w-1$. For $w\le K$ only the last $w$ slots are active. The newly active slot $K-w$ can only take value zero. If present it must use the new score, so only the old set with that slot deleted contributes, conditional on bit zero. If absent, use the whole update on the active old slots. This proves the compact indexing in `code/separator.cu`. When the active slots are in natural order the new slot is at the low bit, and in reversed order it is at the high bit. The available slots in the latter case are obtained by reversing the relevant bits of the prefix mask. For $w>K$ the available bits before reversal are the low $K$ bits after shifting by $w-K$.

On the right, consecutive choices of $M$ often share many low bits of $R_m(M)$. A saved array after step $w=K+c-1-h$ can be reused whenever the first $m-h$ low bits of that reversed middle mask agree and the outside selection is unchanged. This follows from the prefix dependence just proved. The code stores at most the requested number of such levels, separately for each endpoint status. A new request checks the longest retained prefix first and recomputes all missing steps.

**PROVED · The outer cases.** We need only nonempty allowed sets. Translate their minimum to zero and call $w_T=1+\max T-\min T$ the width. There are $(n+1-w_T)_+$ translations on a board of size $n$. Both $Q_l$ are invariant under translating the set, and under reflecting it and reversing the $l$ slots. We use the pairs of endpoint bits in the order lowest, highest.

1. For $(1,1)$ the width is $W$, so we need only $Q_K^2$. For $M<R_m(M)$ a reflection exchanges the entire matrix of outside selections with the transposed matrix for $R_m(M)$. Include the matrix at $M$ with multiplicity two. For equality include the full matrix once.
2. For $(1,0)$ the width is at most $W-1$. Use the full matrix at each retained $M\le R_m(M)$. When the inequality is strict, also take the matrix for $(0,1)$ at $M$. Reflecting this second matrix produces exactly the missing $(1,0)$ selections at $R_m(M)$.
3. Every translated mask with minimum zero is in one of these cases. The $(0,0)$ case never occurs after translation. For each case and each $n=W,W-1,W-2$ take the translation weight just given. In the last two cases of $n$ the products are $Q_K Q_{K-1}$ and $Q_{K-1}^2$, respectively.

For each endpoint status there are $r=2^{a-1}$ rows on each side. A row index $i$ corresponds to the outer $a$ bits $2i+1$ if the endpoint is present and $2i$ if it is absent. These bits are read inward from the endpoint in question. Each matrix entry uses the same middle bits on the two sides in the orientations given above.

**PROVED · Multiplication.** Fix $M$ and a size $j$ of the left slot mask in (52d) for $l=K$. Order these masks by putting the masks omitting bit $K-1$ first, then those containing it. Within either group use increasing order of the other bits. On the right use the $K$-bit complements in the left order, with the slot reversal already accounted for in storage. Multiply the two $r$-row arrays, transposing the one on the right, and add over $j=0,\ldots,K$. For $l=K-1$ one can reuse the same arrays. Pair the first group of size $j-1$ on the left with the second group of size $j$ on the right. If the left mask is $U$, this right mask is the complement in $[K]_0$ of $U\cup\{K-1\}$ as required in (52d). This accounts for all $U\subseteq[K-1]_0$ as $j$ ranges from 1 to $K$. The implementation saves the previous left array for these products. Each of the two groups is padded separately to a multiple of 32 with zero contributions, preserving the alignment.

**PROVED · Stress test.** In the second endpoint case the reflection for $Q_{K-1}$ reverses the $K-1$ actual slots when justifying invariance. Inside (52d) the high scores are still represented using indices $K-1-i$. These are different operations. For instance, at $K=3$, the high value $x=2$ in slot $0$ has score 2. Its reflected value is 3, and it needs index 2 to have score below the cut 2. Reversing just two bits there gives index 1 and loses this cell.

### 12.12. Exact arithmetic and coverage of the three boards

**PROVED · Bounding the partial tables.** Suppose $U$ has $j$ slots $i_0<\cdots<i_{j-1}$. For the full prefix of length $K+c-1$, the set of scores for slot $i_h$ is the integer interval $[-i_h,c-1]$. These intervals are nested. At slot $i_h$ every earlier choice forbids exactly one of its scores, and distinct choices of that score give distinct values at that slot. Hence the full table entry is $\prod_h(c+i_h-h)$. Since $i_h\le K-j+h$, for any allowed prefix the bound is
$$
 D_c(X,U)\ \le\ \min(|X|,c+K-j)^j .
 \tag{52f}
$$
The cardinality bound counts arbitrary maps, and we use $0^0=1$. Intermediate counts in (52e) obey the same bound since they only restrict the score range. For $K\le19$, $c\le10$, $(29-j)^j\le10^{19}<2^{64}$ for $0\le j\le19$. To check the maximum, the ratio of successive terms is $(28-j)(1-1/(29-j))^j$ for $0\le j\le18$. Both factors decrease and at $j=18$ their product is $10^{19}/11^{18}>1$ since $11^{18}=5559917313492231481$. Thus no partial table addition overflows an unsigned 64-bit word.

**PROVED · Signed digits.** For each side of a product take the smallest number $d\ge1$ such that the bound in (52f), using $c+|M|$ as an upper bound on $|X|$, is at most $127(256^d-1)/255$. Nine digits suffice. Repeatedly write the nonnegative current value as $256v+b$, $-128\le b\le127$, with $v$ the quotient rounded up if the ordinary remainder is at least 128. To see that the final quotient is zero, put $B_d=127(256^d-1)/255=256B_{d-1}+127$. If the current value is at most $B_d$, a quotient exceeding $B_{d-1}$ would require at least $256(B_{d-1}+1)-128>B_d$. Apply this argument $d$ times down to $B_0=0$. The code checks the final carry as well. Signed expansions may need a ninth digit even for an input below $2^{64}$.

Compute all digit pairs in one ordinary signed-byte matrix product by stacking the digit arrays on each side. The padded inner length is at most $\binom{19}9+62=92440$, since each of the two groups adds at most 31 and the central binomial coefficient bounds all the smaller orders by Pascal's identity. Every signed 32-bit dot product, including any partial sum, has absolute value at most this length times $128^2$, below $2^{31}$. At zero-based digit positions $i,j$, multiply the resulting signed integer by $2^{8(i+j)}$ and sum in the ring modulo $2^{128}$. This restores (52d) by distributing the product of the digit expansions. In the code, for a shift $h<64$ the signed product is extended to two words and shifted left with the high bits of the low word carried into the high word. For $64\le h<128$ only the low word shifted by $h-64$ enters the high word. Shifts of at least 128 contribute zero. Adding low words produces a carry exactly when the modular sum is smaller than the addend. These are the rules for addition and multiplication by powers of two in the stated ring. Since $t=|T|\le38$, we have
$$
          t\le Q_l(T)\le t^l\le38^{19}<2^{100}\qquad(t>0).
$$
Constant maps give the lower bound. Thus both reconstructed words determine the actual integer.

**PROVED · Outer products.** The host keeps separate sums by board size $n$ and allowed cardinality $t$. For each $t$, record the number of masks, the sum of $Q_K$, the sum of $Q_{K-1}$ when $n<W$, and the sum
$$
 H_{n,t}=\sum_{T\subseteq[n]_0,\ |T|=t}Q_{\lceil n/2\rceil}(T)Q_{\lfloor n/2\rfloor}(T).
$$
All sums for $t=0$ of the functions or products are zero. For $n=W-2$ the $Q_K$ sum is included as a check. For $n<W$ also check $Q_K\le t Q_{K-1}$, since restricting to the first $K-1$ slots leaves at most $t$ extensions. There are at least $\max(0,t-K+1)$ extensions per such map, since each of the $K-1$ forbidden scores rules out at most one last value.

Let $b=2^{64}$, $x=x_0+bx_1$, $y=y_0+by_1$ be one pair of factors. Form
$$
 z_0=x_0y_0,\quad z_1=x_0y_1+x_1y_0+\lfloor z_0/b\rfloor,\quad
 z_2=x_1y_1+\lfloor z_1/b\rfloor .
$$
Then $xy=(z_0\bmod b)+b(z_1\bmod b)+b^2 z_2$. The first product is below $2^{128}$, the middle expression below $2^{102}$ because $x_1,y_1<2^{36}$, and the last is below $2^{72}$ because $xy<2^{200}$. For each retained $M$ the three parts are accumulated separately in unsigned 128-bit integers. Including the reflection multiplicity, there are at most $4\cdot512^2$ terms, each with translation weight at most 38. Even $4\cdot512^2\cdot38\cdot2^{100}<2^{126}$, so all these partial sums, including the single-factor sums, fit. Across at most $2^{18}$ choices of $M$ each field therefore fits in 192 bits. Packing the fields at that spacing and using unbounded integer addition cannot pass a carry between fields. Unpack and recombine the parts with unbounded arithmetic. In particular no $H_{n,t}$ is reduced modulo $2^{128}$.

**PROVED · Checking the allowed sets.** Independently of the product arrays we can count every size of mask expected in each block of middle values. For the check reinsert the omitted reflected middles, once each. For $n=W$ the both-endpoints case with $j=|M|$ contributes $\binom{2a-2}{t-j-2}$ choices. In the one-endpoint case use the orientation with minimum zero. Before a translation by $n-h$ the selected bits must lie below $h$. If $M$ is empty take $1\le h\le n$. Otherwise $h$ must be at least $a$ plus the bit length of $M$. This leaves
$$
          \min(a,h)-1+\max\{0,\min(W-1,h)-(a+m)\}
$$
free outside positions. The first term excludes position zero and the second excludes position $W-1$. Choose $t-j-1$ of these free positions and sum over $h$. Binomial coefficients with an impossible lower index are zero. This proves the per-block mask test. Over all blocks the result must be $\binom nt$ for $1\le t\le n$.

**PROVED · Checking the functions.** For each single-factor sum and product sum let $V_t$ be its value over all $t$-sets, and $E_j$ the number of maps on the full alphabet using exactly $j$ different labels. For a product, the map is the ordered pair of maps on its two classes. Let $b$ denote the total number of slots. Each map with $j$ different labels occurs for exactly $\binom{n-j}{t-j}$ allowed sets, giving
$$
       V_t=\sum_{j=0}^t\binom{n-j}{t-j}E_j .
 \tag{52g}
$$
Recover $E_t$ in increasing order by subtracting the known terms. In particular $E_n=\sum_t(-1)^{n-t}V_t$ by the same cancellation as (52b). For the products $E_n=a(n)$. For the single factors every $E_j$ with $j>b$ must vanish. At $1\le j\le b$ every $E_j$ is positive, since one may use $j$ labels in a weakly decreasing list of length $b$, split at the class boundary if present. Scores in either list strictly decrease. The upper bound
$$
             E_j\le\binom nj\sum_{i=0}^j(-1)^{j-i}\binom ji i^b
$$
follows by dropping score constraints and summing over subsets of a chosen $j$-set to require every label.

Two more checks use only the first two nonempty sizes. Clearly $V_1=n$. For two labels at distance $d$, a score collision within a class requires the lower label followed by the higher at separation $d$. Along each chain of slot indices modulo $d$, the sequence must therefore consist of higher labels followed by lower labels. A chain of length $h$ has $h+1$ choices, including a chain of length zero. When the class size is $ld+s$, $0\le s<d$, the product of choices is $(l+2)^s(l+1)^{d-s}$ since there are $s$ longer chains and $d-s$ shorter ones. Multiply over classes and sum over $1\le d<n$ with weight $n-d$ to obtain $V_2$. These tests and (52g) are in `code/separator_read.py`.

### 12.13. Entrywise checks of the score cut

**PROVED · Reference calculation.** For the first test use (52a) directly on the unreduced value mask. Enumerate all $2^K$ slot masks with no translation. At size $K-1$ set the contribution to zero if the last slot is present. Process the whole difference range from $1-K$ to $2K-1$, using (52a) at the desired degree. The extra differences for a shorter slot interval have multiplicity zero. Work modulo $2^{128}$ throughout. For any unsigned two-word number $x=x_0+2^{64}x_1$, multiplication by $c_s$ uses the low word of $x_0c_s$ and the high word of that product plus $x_1c_s$ reduced to 64 bits. Negating first the low word, then negating the high word and subtracting a borrow if the original low word was nonzero, gives the additive inverse. The partial sums use the halving rule of Section 12.9. When there are at least 1024 such partial sums for a mask, 256 threads first sum their respective residue classes modulo 256, then pair these classes by the same halving rule. Otherwise add the four 32-bit pieces separately and carry from low to high, dropping the last overflow. With fewer than 1024 pieces per column the column sums including carries fit easily in 64 bits, since $1024\cdot 2^{32}<2^{64}$. These calculations recover the exact $Q_l$ by the bound of Section 12.12. They bypass the score split, the partial map tables, the matrix products and the regrouping of digits.

**PROVED · A second check at the smaller size.** There is also a direct comparison to the generator in Section 12.9. There the data for $K-1$ slots run only through $W-2$, and only sets of size at most $K-1$ are needed. Normalize a one-endpoint mask by reflecting if needed so that bit zero is present. It has the form
$$
       T=2i+1+2^a M'+2^{a+m} h,\qquad
       0\le i<2^{a-1},\quad 0\le h<2^{a-2},
 \tag{52h}
$$
in the required width, with $M'=M$ or $R_m(M)$. The high prefix in the opposite orientation has bottom $a$ bits $R_a(h)$, even since $h<2^{a-2}$. Its row index is $R_a(h)/2$. Use the entry with the two row indices exchanged for the reflected matrix. The mask arises at exactly one choice of retained $M$, orientation and external indices by the endpoint rules. Keep its smaller-class low word if the size bound holds and $T$ does not exceed its own reflection in its actual width. This is exactly the orientation choice in Section 12.9.

Within each $(M',h)$ save the words by increasing $i$ and save the length of the list. A high part $h$ occupies $2^{a-1+m}$ consecutive positions in the array indexed by $T$ with bit zero deleted. A coefficient file of $2^B$ possible positions with $a-1\le B\le a-1+m$ thus contains $2^{B-a+1}$ consecutive middles for a single $h$. Visit $h$ in increasing order, then the middles in increasing order and finally the saved lists. This is exactly the increasing order of the masks before deletion of bit zero, omitting only those excluded by the common filter. The comparison checks the lengths as well as the words. The files `code/separator_sum.c` and `code/separator_cross.py` implement these operations.

**NUMERICAL · Complete small tests.** For $K=3,5,7,9,11$ the new calculation reproduced all three counts at each size, including $a(20),a(21),a(22)$. All the entries of (52d) used in each of the five runs agreed with the first reference calculation. These are the observed totals in the five `separator-read` logs.

| $K$ | Retained middles | Entries compared | $a(2K)$ |
|--:|--:|--:|--:|
| 3 | 3 | 44 | $256$ |
| 5 | 10 | 672 | $500000$ |
| 7 | 36 | 10496 | $4572668112$ |
| 9 | 136 | 165888 | $676739353112$ |
| 11 | 528 | 2637824 | $8510681144596334784$ |

For $K=11$ a separate run with three levels of saved prefixes produced the same block digests as the run without saved prefixes. The second check agreed on all $131709$ common masks, using 64 files of coefficients. See `data/separator-comparison11.txt`. For $K=19$ a pilot with six middle masks including the full mask matched 1664 direct evaluations. Separate runs on two devices using respectively three and two levels of saved prefixes gave the same digests, integer subtotals and smaller-class file digests for a test of 64 middles. They included 1920 direct evaluations on each device. The logs are `data/separator19-dense.txt`, `data/separator19-test0.txt` and `data/separator19-test1.txt`.

**PROVED · Limits of the comparison.** The second check compares a residue. A change of $2^{64}$ in a smaller-class count would pass it. The first check compares the full integer but tests only selected entries in the largest calculation. Neither a digest nor a successful comparison of totals alone establishes entrywise equality outside the range actually tested.

### 12.14. A positive calculation for the full alphabet

**PROVED.** There is an independent polynomial-time way to test the largest individual counts, including both words of a wide value. For slot step $v\ge1$, $k\ge1$ and $n\ge v(k-1)$, put $c=n-v(k-1)$. Then there are nonnegative integer coefficients $d_j(k,v)$, with $d_k=1$, such that
$$
                Q_{k,v}([n]_0)=\sum_{j=0}^k d_j(k,v)(c)_j,
 \qquad (c)_j=c(c-1)\cdots(c-j+1),\quad (c)_0=1 .
 \tag{52i}
$$
The coefficients can be computed in $O(k^4)$ integer operations using $O(k^2)$ integers. This applies to every class size in Section 12.8 since $k=\lceil n/u\rceil$ there gives $v(k-1)\le u(k-1)<n$.

Indeed a score available at slot $i$ lies in $[-vi,n-1-vi]$, and specifying it uniquely specifies a value. Partition the scores into the negative integers, $[0,c)$ and $[c,\infty)$. The central interval is common to all slots. The negative portions are nested increasing with sizes $vi$, while the right portions are nested decreasing with sizes $v(k-1-i)$. There are no value restrictions other than membership in the alphabet.

Fix the number $b$ of slots assigned to the right. Label every slot by its portion. For the negative slots choose scores in increasing slot order, and for the right slots in decreasing slot order. At a negative slot $i$ with $l$ earlier negative slots, the number of choices is $vi-l$. At a right slot with $r$ earlier right slots the number is $v(k-1-i)-(b-r-1)$ since the $b-r-1$ later choices all lie in the present interval. A nonpositive number of choices means the labeling contributes zero. The central slots have $(c)_j$ choices if there are $j$ of them. The three ranges do not intersect. Hence for fixed $j$ we can sum products of the two end factors independently of $c$.

For each $b$, start with weight one at $(l,r)=(0,0)$. Scan slots in increasing order. The center label adds the weight to the same state of the next array, the negative label adds the weight times its factor at $(l+1,r)$, and the right label adds the weight times its factor at $(l,r+1)$. Use only positive factors, forbid a right label if $r=b$, and forbid any other label if all remaining slots must go right. By induction each path has its product of end factors. The factor at a right slot uses the prescribed total, so it is known in this scan despite the reverse order used to count its choices. At the end add each weight to $d_{k-l-b}$. The all-center path has weight one and is the unique path contributing to $d_k$. There are $k+1$ choices of $b$, $k$ layers and at most $(k+1)^2$ states per layer, of which only two layers are stored. All integers have polynomial bit size by counting at most $3^k$ paths with end factors at most $vk$ and including at most $k$ factors bounded by $n$ in the last evaluation.

**NUMERICAL.** The standard-library program `code/full_alphabet.py` agrees with direct slot sign sums on 193 small inputs, including intervals with $c=0$. For step one and 19 slots the answers at alphabet lengths 36, 37 and 38 are
$$
 \begin{aligned}
  Q_{19}([36]_0)&=4451698952922995361137069568,\\
  Q_{19}([37]_0)&=8317019861242902830535219712,\\
  Q_{19}([38]_0)&=15256313341403261033943816704 .
 \end{aligned}
$$
The last integer agrees in full with the dense pilot in Section 12.13. The logs `data/full-alphabet.txt` and `data/separator-audit11.txt` include the last two coefficient lists and checks of all full-alphabet entries in the five smaller runs.

**PROVED · Stress test.** The expression for a right slot must use the number of **later** right slots. At $v=1$, $k=3$ with slots 0 and 1 on the right and slot 2 central, the two right ranges have lengths two and one. There is one injection of those two slots. Subtracting the number of earlier slots at each would give $2(1-1)=0$. The prescribed total $b$ corrects this dependence.
