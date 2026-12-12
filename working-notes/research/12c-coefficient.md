### 12.8. A polynomial-space formula using all allowed values

**PROVED · An independent algorithm.** There is an exact calculation of $a(n)$ with $2^{n+\lceil n/2\rceil}\operatorname{poly}(n)$ bit operations using just polynomial working space. It also gives a different way to make the large tables of $F$ if more storage is available.

For sets $T$ of allowed values and $U$ of slots in $[k]_0$, define
$$
 c_s(T,U)=|\{(x,i)\in T\times U:x-i=s\}|,\qquad
 Q_k(T)=\sum_{U\subseteq[k]_0}(-1)^{k-|U|}
       [z^k]\prod_s(1+c_s(T,U)z).
\tag{52a}
$$
The product may be taken over $1-k\le s\le n-1$ for $T\subseteq[n]_0$. For $k=0$ take $Q_0=1$. For $k>0$ the coefficient counts unordered selections of $k$ cells, with at most one of each difference. For a selection using a slot set $U_0$, sum the signs over the supersets of $U_0$ in $[k]_0$. This gives $(1-1)^{k-|U_0|}$, hence forces the use of every slot. Since there are $k$ cells, this is exactly one per slot. Thus $Q_k(T)$ counts functions of the $k$ slots into $T$ with distinct differences. Repeated **values** are allowed here.

Put $k=\lceil n/2\rceil$ and $l=n-k$. We get
$$
 \begin{aligned}
 a(n)&=\sum_{T\subseteq[n]_0}(-1)^{n-|T|}Q_k(T)Q_l(T),\\
 F(S)&=\sum_{T\subseteq S}(-1)^{k-|T|}Q_k(T)\quad (|S|=k).
 \end{aligned}
\tag{52b}
$$
Indeed the functions on the two parity classes face no common score restrictions. In the first sum, if their union of images is $T_0$, summing over its supersets forces $T_0=[n]_0$ by the same binomial identity. This forces a permutation. In the second sum the one function is forced to cover $S$, so each value in it occurs once. This proves both formulas without using the cut tables.

To compute the coefficient in (52a) retain only the degrees from zero through $k$. Initialize $e_0=1$ and the others zero. At each score set
$$
               e_j\gets e_j+c_s e_{j-1},\qquad j=k,k-1,\ldots,1.
$$
Descending order implements multiplication by the stated linear factor. With $|T|,|U|\le n$ there are at most $n^2$ cells, so even intermediate coefficients at these degrees are bounded by $(1+n^2)^n$, by counting subsets or allowing ordered choices with repetition. Each of the sign sums has at most $2^n$ terms. Thus all the integers including products need only $O(n\log(n+1))$ bits for $n\ge2$. Loop over $T$, then each of the two lists of slot subsets, computing and discarding the factors for each $T$ in turn. The arithmetic of each subset, including the calculation of $c_s$ by listing the cells, takes polynomial time, even with digit-by-digit multiplication. The working arrays, subset indices and running totals take polynomial space. This proves the bound.

**PROVED · General scores.** For positive coprime $u\ge v$ and scores $up(i)-vi$, the analogous time bound is $2^{n+\lceil n/u\rceil}\operatorname{poly}(n,\log(u+1))$ with polynomial working space. On position $i=uj+b$ the score is $u(p(i)-vj)-vb$. Distinct residues $b\bmod u$ have distinct residues $-vb\bmod u$, and on one residue we need distinct $p(i)-vj$. Replace $x-i=s$ in (52a) by $x-vi=s$, calling the result $Q_{k,v}$. If $n=uq+r$, $0\le r<u$, the product of two factors in (52b) becomes $Q_{q,v}(T)^{u-r}Q_{q+1,v}(T)^r$. This gives the same proof. For the cost, when $u\ge n$ every class has at most one member, so the answer is $n!$. Otherwise there are at most $n$ factors and one only needs to group the at most $n^2$ cells by equality of their labels. Sorting by repeated comparison, for example, needs polynomially many operations on integers of $O(\log(nu+1))$ bits. Reduction of signed integer coefficients to this case is justified in Section 13.2.

### 12.9. Sharing the calculation across all subsets

**PROVED · Reductions and precision.** In the second formula of (52b) all required $T$ have size at most $k$. For $k>0$, $Q_k(\varnothing)=0$. Translating $T$ preserves $Q_k$, and reflecting $T$ while reversing the slots does too. In (52a), translations of $U$ merely translate the list of $c_s$ with possible extra zeros. For each nonempty $U$ with minimum zero use multiplicity $k+1-w_U$ where $w_U=1+\max U$. There are exactly $2^{k-1}$ such masks. For allowed sets on a board of width $W$, use the smaller binary mask after translating to minimum zero in each orientation. Before reflection the number of nonempty translated sets of sizes through $k$ is $\sum_{i=0}^{k-1}\binom{W-1}i$ by requiring bit zero. To count fixed masks, start with one singleton. For each width $w=2,\ldots,W$ the endpoints are fixed, and the remaining $w-2$ bits comprise pairs with one extra bit if $w$ is odd. For center bit $b\in\{0,\ldots,w\bmod 2\}$ add
$$
        \sum_{j=0}^{\lfloor(k-2-b)/2\rfloor}
                          \binom{\lfloor(w-2)/2\rfloor}{j}.
$$
Adding the fixed count to the pre-reflection count and halving gives the number of representatives, since all nonfixed orbits have size two.

A further test in `code/coefficient_check.py` counts the representatives in each file separately. The files fix a high part $i$ after ignoring bit zero and the next $B$ bits, with $B=25$. The file at $i=0$ uses the preceding formula with width $\min(W,B+1)$. For $i>0$ write $b$ for its bit length. The high $b$ bits are fixed, the low bit is 1, and $m=B+1-b\ge0$ bits lie between the high and low $b$ bits. Compare the high part with the reversed low part. The first bits match. Let $h=k-1-\operatorname{popcount}(i)$ count the remaining budget of ones. For each position $j=b-2,\ldots,0$, a 1 in $i$ requires a 1 to keep matching, reducing $h$ by one. A 0 allows a first strict inequality by using a 1 in the reflected position, contributing
$$
                  D(m+j,h-1),\qquad D(a,d)=\sum_{r=0}^d\binom ar ,
$$
since $j$ later positions and the middle $m$ bits are then free. Continue matching that 0 with a 0. A negative budget gives zero counts. In the case of equality throughout, the middle bits must themselves be at most their reversal. Add
$$
             \tfrac12\left(D(m,h)+
                  \sum_{r=0}^{m\bmod2}D(\lfloor m/2\rfloor,
                                                  \lfloor(h-r)/2\rfloor)\right).
$$
Indeed the last sum counts fixed strings and the other strings occur in pairs. This counts every allowed first strict comparison or full equality of the outside parts, without using any of the stored masks.

For $k\le18$ keep all $e_j,Q_k$ and subset sums modulo $2^{64}$. Both steps in (52a)–(52b) are polynomial operations with integer coefficients. Since $1\le F(S)\le k!<2^{64}$, the unsigned result of the second step is the exact integer, even if intermediate terms wrap. This limit on the working precision does not apply to the outer sum for $a(n)$.

**PROVED · Several sizes at once.** Let $K$ be the largest requested slot count in a batch and $J$ the smallest. Use one list of nonempty $U\subseteq[K]_0$ with minimum zero, and one recurrence through degree $K$. Degree $k\in[J,K]$ gives the required coefficient with slot multiplicity $\max(0,k+1-w_U)$ and sign $(-1)^{k-|U|}$ when that multiplicity is positive. The zero padding of the score list does not change a coefficient. A batch may include $T$ of size bigger than $k$. Discard their entries at that $k$. For the last run $K=18$ we keep coefficients starting at 16 through width 33 and 17 through width 35, and just 18 thereafter. These are the widths needed to combine sizes $2k-1,2k,2k+1$ up to 36.

Here is a check of the shortcuts in `code/coefficient.py` and `code/coefficient.cu`. For a batch of mask width at most $w\ge K$, process the $w+K-1$ differences by taking $1-K,w-1,2-K,w-2,\ldots,-1,w-K+1$ and then the remaining $0,\ldots,w-K$. At zero-based step $i$, no degree above $i+1$ can be nonzero, and any degree below $J-(w+K-2-i)$ cannot reach $J$ with the remaining factors. Only the other updates are needed. A bit intersection and population count give $c_s$ because each allowed slot $i'$ contributes once if $s+i'\in T$. Negative differences shift the allowed-value mask left, so high bits discarded before that shift cannot reach a slot below $K$.

For each new difference $s$, also compute the coefficient recurrence on the host using the upper bound $\min(w,K+s)-\max(0,s)$ instead of $c_s$. This is the total number of cells on that difference, so monotonicity of the nonnegative coefficient operations gives upper bounds. A second bound on degree $j$ at every step is $K^{2j}/j!$ because $\sum c_s=|T||U|\le K^2$ and its $j$-th power counts every choice of $j$ distinct scores in all $j!$ orders. Take the smaller bound. When it is below $2^{32}$, the update may use just the low 32 bits and extend the answer with zeros. Reduction commutes with that update, and the new exact coefficient then fits the shorter word. Both bounds are nondecreasing along the ordered list for each degree. This justifies the initial segments of shorter updates specified in the code.

In each group of 32 adjacent threads, consecutive positions enumerate the odd slot masks for one value set, or for several sets when $2^{K-1}<32$. For a group for one set of length $d=\min(32,2^{K-1})$, the code adds values at offsets $d/2,d/4,\ldots,1$. After offset $h$ the first $h$ positions in this group contain the sums of the original positions in each residue class modulo $h$, since the classes modulo $2h$ get paired. These positions never read beyond the group. Only the first position adds its answer to the global sum, using atomic addition to prevent lost updates. In a padded final group the unrequested masks either have no output or multiply zero coefficients. Reversing a value mask on the host uses three swaps of subwords followed by a byte reversal and a right shift to remove vacated low bits. The shift uses the binary exponent of the original positive mask. Every such integer has at most 36 bits and is exact in the 53-bit significand used for this operation.

**PROVED · Applying the second sign sum.** For each orientation of each translated set $T$ containing zero, write its $Q_k(T)$ to the position obtained by deleting bit zero. Initialize other values to zero. Sets containing more than $k$ values are irrelevant, since no subset of a target $S$ can be that large. At index $y$, denoting the bits after deletion, subtract the value for the set without bit zero. For $y>0$ this latter entry has index $\lfloor y/2^{1+b}\rfloor$ where $b$ is the number of trailing zero bits of $y$. Indeed the set with mask $2y$ translates to the odd mask $y/2^b$. This earlier index is at most $y/2$, so processing descending dyadic ranges with a barrier after each range permits in-place updates. For $y=0$ the subtrahend is zero. Now for each remaining bit subtract from each entry having it set the corresponding entry with it cleared. By induction this sums over clearing any subset of the bits processed, with sign $(-1)$ to the number cleared. At the end it gives (52b) for all anchored $S$ of size $k$. The updates for the lowest bits may be grouped in disjoint blocks since they stay in each block.

For the largest width, retain the raw array for width $W-1$ and process sets containing both endpoints $0,d=W-1$ in two passes according as bit 1 is absent or present in $S$. For a subset $A\subseteq\{2,\ldots,d-1\}$ form
$$
 B(A)=Q_k(A\cup\{0,d\})-Q_k(A\cup\{0\})
                         -Q_k(A\cup\{d\})+Q_k(A).
$$
For the first pass start with $B(A)$, and for the second start with $B(A\cup\{1\})-B(A)$. Only the first term of each $B$ can require the new width. Contributions to the same array position in the second pass are added atomically. The other three terms are lookups in the shorter array after translation. Applying the bit subtractions on $2,\ldots,d-1$ finishes (52b), since the starting expressions already take the differences at both endpoints and at bit 1 when required. Retain only entries of size $k$, including the required endpoints and bit 1 if present. Finish the shorter array by the unsplit procedure. At width 36 the two large work arrays thus need $8(2^{34}+2^{33})$ bytes.

Finally index the array of translated $k$-sets by the rank formula of Section 12.4 after deleting bit zero. The implementation uses three groups of twelve bits with the earlier popcount as offset. For each $n$ take every subset of size $\lceil n/2\rceil$ and its complement. Translating both to minimum zero gives the two indices for the decomposition of Section 12.1. Both complementary orientations are included for even $n$. Each sum for a fixed high part has at most $2^{18}$ products, so the 128-bit bound of Section 12.4 applies, with the aggregate in unbounded integers. The special cases $a(0)=a(1)=1$ are immediate. The source is `code/coefficient_join.py` and `code/coefficient_join.c`. The older table lookup is invoked only for the optional comparison.

**NUMERICAL · Replications.** The polynomial-space code `code/subset_sums.py` recovered every $a(n)$ through 14. At $(3,2)$ it gave $18833376032$ at 14 and at $(1,1)$ it gave $82297$ at 10. The three full outputs in `data/subset-sums.txt`, `data/subset-32.txt` and `data/subset-11.txt` include comparisons with permutation search through 8. In `data/coefficient-test.txt` the CUDA sign sums agree with separate NumPy evaluations without slot translation, on tests through 36-bit masks. The test includes sums with three different coefficient degrees obtained at once.

At widths 27 and 29 the split and unsplit calculations produced the same entries for all the translated $13$- and $14$-sets. The logs in `data/coefficient-check14.txt`, `data/coefficient-check15.txt` and `data/coefficient-split.txt` give the exact counts through 30. At $k=4$ through 15 they check **195,892,544** individual values of $F$ against the cut method. At $k=15$ alone, all $145,422,675$ values with minimum zero on width 31 agree. See `data/coefficient-buffers15.txt` for the combined checks and `COMMANDS.md` for the generator logs and instructions.

**PROVED · Stress test.** If one stopped at (52a), a value could appear twice while a different value was missing. Even $Q_2(\{0,1\})=3$ while $F(\{0,1\})=1$. Indeed the two constant functions as well as the decreasing one have distinct differences. The second subtraction in (52b) is necessary. A second possible error would be to treat the 64-bit residues as exact nonnegative counts before the last subtraction. Only $F$ is used as an integer in the multiplication of the two recovered tables.
