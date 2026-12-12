### 43.9. Two exact enumerations

**PROVED · Enumerating parents.** Both enumerations produce the valid permutations in row order. Keep the set of unused columns and two masks $M_0,M_1$. At row $r$ the first mask contains the columns blocked by the scores already present, and the second contains those blocked at row $r+1$. Bits past the last column are ignored. Choose any unused column $j$ outside $M_0$, remove it from the unused set and update
$$
             (M_0,M_1)\gets(M_1,\{i+1:i\in M_0\cup\{j\}\}).
$$
Indeed equal scores at rows differing by 2 require columns differing by 1 in the same direction. A score at row $r$ cannot block a column at row $r+1$. Starting from empty masks proves the invariant by induction and leaves exactly the valid choices. The programs assign disjoint prefixes to threads. A prefix with an illegal move contributes zero.

**PROVED · First enumeration.** In `code/insert.c` store each score $s$ at bit $n+s$. A score above $n$ rules out exchange with row $2n-s$. This row is later than the current row $r$ since $2n-s=r+2(n-j)>r$. Mark that row and, upon reaching any marked row, mark its chosen column. For $s<n$ with $n+s$ even, mark column $(n+s)/2$ directly. At the end the union of the two column sets counts each forbidden exchange once. Add the bit for $s=n$ to count all forbidden moves. The last row $r=n-1$ gives $n+s=1+2j<2n$, odd, so its new score needs no further update for this calculation. Its column must still be counted if the row is marked.

If the last value is $n-1$ then reduction succeeds. Otherwise the row $i$ with value $n-1$ has already been recorded. The replacement score $2j-i$ is distinct from the two removed scores by (416) on the smaller board. It therefore suffices to test this score against the bit mask at the start of the last row. The program records the histogram of $T$ separately for reducible and irreducible parents and saves examples at both extremes.

**PROVED · Second enumeration.** In `code/reduction.c`, on reaching a valid permutation store the two arrays of values by row and rows by value. Compute $T$ directly by (416) using the complete score mask. Use copies of the arrays and successively reduce the active size $k+1$ to $k$. For a fixed point $p(k)=k$ remove score $k$. Otherwise use the inverse array to find $i$ with $p(i)=k$ and put $j=p(k)$. Stop if $2j-i$ is occupied. If it is vacant, replace the two removed scores by it and set $p(i)=j$ and the inverse at $j$ to $i$. The dropped entries are outside the active range. This maintains both arrays and all current scores, giving the depth $D_n$ at termination.

For every size $n$ write $h_{n,l}$ for the number of parents of depth $l$ and $e_{n,l}$ for the sum of $T$ over them. The inverse of each legal move recovers that parent. Thus
$$
        h_{n+1,l+1}=e_{n,l},\qquad
        h_{n+1,0}=a(n+1)-\sum_l e_{n,l}.
\tag{449}
$$
These identities also compute a final depth histogram at one size beyond the direct enumeration. Both programs restrict to $n\le19$. The used scores and the tests have bit indices from 0 through $3n<64$, and the column and row sets use at most 19 relevant bits. All shifts of the sets are on unsigned integers, so ignoring high bits cannot affect later relevant bits as the shifts only increase the indices. The counts and the weighted counts are bounded by $20!<2^{64}$ since a valid parent contributes at most $n+1$ moves.

**PROVED · Summaries from the histograms.** Under the uniform law on the parents, sum $T,T^2$ with the two histograms combined, then divide by $a(n)$. This computes the mean and second moment. The first line of (440) holds at every size. For total variation from the unconditioned law use
$$
 \|Q-U\|_{\rm TV}
     =\frac12\left(1-d_{n+1}
                  +\mathbb E_n\left|1-\frac{a(n)T}{a(n+1)}\right|\right).
$$
The first term inside the parentheses comes from unreachable children. For each parent sum the absolute differences $|1/(a(n)T)-1/a(n+1)|$ over all its children to get the expectation in the second term. The depth law uses probabilities $h_{n,l}/a(n)$. For total variation from the geometric law, include its whole tail $d^{n+1}$ past $n$ in the sum of absolute differences before dividing by 2. For these last comparisons the program uses the rational midpoint of the printed bounds on $d$. Changing $d$ within an interval inside $(0,0.6)$ of width $10^{-18}$ changes the distance by less than $10^{-17}$. Indeed the sum of absolute changes in the tails $d^l$, $l\ge1$, is bounded by $10^{-18}\sum_{l\ge1}l(0.6)^{l-1}=10^{-18}/(0.4)^2$, by the difference of powers and the geometric sum. Subtracting successive tails and dividing the sum of absolute differences by 2 gives the claim.

**NUMERICAL · Insertion.** See `data/insert.txt` and `data/insert16.txt` for the histograms and witnesses. The independent checker `code/insert_check.py` directly built and retested all 719,142 moves through $n=9$, verified the total against $a(n)$ at every size and checked (418) and (446). The final first moment numerator gives 5,677,122,597,394 reducible permutations among 8,936,781,587,252 at size 17. Selected comparisons from `data/insert-check.txt` follow. The last column is the first total variation distance in (440).

| $n$ | $\min T$ | $\max T$ | $\mathbb E_n T/(n+1)$ | $\operatorname{Var}_n T/n$ | $\|Q-U_R\|_{\rm TV}$ |
|--:|--:|--:|--:|--:|--:|
| 8  | 3 | 7 | 0.52087624 | 0.05599114 | 0.06128632 |
| 11 | 4 | 9 | 0.52314549 | 0.05926100 | 0.05291867 |
| 12 | 4 | 10 | 0.50284258 | 0.06010207 | 0.05542093 |
| 15 | 4 | 12 | 0.50750016 | 0.06061043 | 0.04531347 |
| 16 | 4 | 13 | 0.49346678 | 0.06116855 | 0.04908269 |
| Limit | | | 0.46357473 | 0.06295422 | 0 |

**NUMERICAL · Reduction.** See `data/reduction.txt` for both lists through size 15 and `data/reduction-check.txt` for the derived list at 16. The check `code/reduction_check.py` compared the two counts of $h_{n,0}$, $\sum_{l\ge1}h_{n,l}$, $e_{n,0}$ and $\sum_{l\ge1}e_{n,l}$ wherever both methods apply. Through size 10 it also ran an independent recursion on sets, testing reduction by explicit repeated deletion and recomputation of the scores. It compared both lists on a total of 573,209 valid parents. Here the last column gives distance from the limiting geometric law, and the second counts those that reduce all the way to size zero.

| $n$ | $h_{n,n}$ | $d_n$ | $\Pr(D_n\ge2)$ | $\mathbb E D_n$ | TV |
|--:|--:|--:|--:|--:|--:|
| 4  | 11 | 0.78571429 | 0.78571429 | 3.14285714 | 0.73586611 |
| 8  | 1,781 | 0.68700353 | 0.47639011 | 2.55736981 | 0.20621569 |
| 12 | 1,582,038 | 0.65494069 | 0.43296679 | 2.08390692 | 0.09220767 |
| 14 | 74,579,062 | 0.64559061 | 0.41952464 | 1.94054955 | 0.07331161 |
| 15 | 556,188,492 | 0.64126768 | 0.41392770 | 1.88520092 | 0.06656833 |
| 16 | 4,525,055,326 | 0.63850422 | 0.40967559 | 1.84381243 | 0.06163897 |
| Limit | | 0.59077432 | 0.34901429 | 1.44363939 | 0 |

**PROVED · Stress test.** Conditioning the parent on at least one successful reduction cannot be omitted in computing children of depth two or more. For instance $h_{4,4}=11$ while $h_{4,l}=0$ at $1\le l\le3$ because every valid permutation of size at most three reduces completely. The latter fact follows by inspection of the valid orders $012,120,201,210$ at size three and both orders at size two. The four orders listed have $T=3,3,3,2$ respectively by (416), giving $3+3+3+2=11$. In general the numbers for the next size use the sums of $T$ over each depth separately, as in (449).
