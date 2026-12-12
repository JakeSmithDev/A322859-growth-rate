### 43.8. Every possible number of legal moves

**PROVED · Exact support.** Put $m=\lfloor n/2\rfloor$, $l=\lceil n/2\rceil$ and $n\ge1$. The possible values of $T(p)$ form the full integer interval
$$
 \boxed{\quad
  l+1-\left\lfloor\frac{2l-1}3\right\rfloor
     \ \le\ T(p)\ \le\
  l+1+\lfloor m/2\rfloor-{\bf1}_{m=2}.
       \quad}
\tag{446}
$$
In particular the lower and upper constants $1/6$ and $3/4$ for the proportion of legal moves are both sharp in the limit. The construction below gives a permutation directly from $n$ and the desired count.

**PROVED · Coordinates measured from the new corner.** Read the board in terms of positive distances to column $n$ and distances in half-rows to the new row. More precisely, use the lists
$$
 A_i=n-p(n-2i)\quad(1\le i\le m),\qquad
 B_t=n-p(n-2t+1)\quad(1\le t\le l).
$$
Together they contain $1,\ldots,n$ once each. Put $D_i=A_i-i$, $E_t=B_t-t$. The scores on the two groups are $n-2D_i$ and $n-1-2E_t$. Thus the lists of differences must each have distinct entries, and that condition suffices.

Call $i$ a targeted index of $A$ when $i=-D_j$ for some $D_j<0$, and similarly $t$ is targeted in $B$ when $t=-E_s$ for some $E_s<0$. These indices belong to their respective lists, since all entries are positive. They are exactly the rows forbidden by the high scores of (416). Put
$$
        L_+=\{D_i:D_i>0\},\qquad h=\#\{t:E_t<0\}.
$$
A low score of the parity of $n$ forbids an exchange in a column whose distance from column $n$ lies in $L_+$. Write $J_A,J_B$ for the number of targeted indices of each list at which the entry lies in $L_+$. These count the exchanges forbidden twice. The $m$ scores of the parity of $n$ each issue one prohibition, including the possible prohibition of direct appending. The remaining group issues $h$. No move is forbidden more than twice. Consequently
$$
                T=l+1-h+J_A+J_B .
\tag{447}
$$
This also proves the improvement for $m=2$. The only possible negative $D$ then occurs at $i=2$ with $A_2=1$. It targets 1, where $A_1$ cannot equal its own positive difference $A_1-1$. Thus $J_A=0$ and $J_B\le h$. The other bounds in (446) follow from (417) since $n-\epsilon=2l-1$.

**PROVED · The lower part of the interval.** Fix $0\le h\le\lfloor(2l-1)/3\rfloor$. Let $q=\lfloor h/2\rfloor$ and choose $a\in\{h+1,h+2\}$ so that $m+a$ is odd. Set
$$
 \begin{aligned}
     A_i&=m+a-i &&(1\le i\le m),\\
     B_{q+1+r}&=2r &&(1\le r\le q),\\
     B_{2q+1+r}&=2r-1 &&(1\le r\le h-q).
 \end{aligned}
\tag{448}
$$
If $a=h+2$, set $B_{q+1}=h+1$. Fill the still empty $B$ indices in increasing index order with the remaining values in decreasing order. These are the values $m+a,\ldots,n$.

To verify the layout, $h\le l-1$ and $h+q+1\le l$ by the bound on $h$. For the latter, $h=2q$ implies $l\ge3q+1$, and $h=2q+1$ implies $l\ge3q+2$. Thus all indices fit. The specified $B$ values fill $1,\ldots,a-1$, while $A$ fills $a,\ldots,m+a-1$ and $a\le l+1$. Empty ranges cause no change to this rule.

All $D_i=m+a-2i$ are distinct odd integers. Their targeted $A$ indices are odd and at these indices $A_i$ is even. Since $L_+$ contains only odd numbers, $J_A=0$. On the first specified $B$ block in (448), $t-B_t=q+1-r$ runs through $1,\ldots,q$. On the second it is $2q+2-r$, running through $q+2,\ldots,2q+1$ for $h=2q$, or $q+1,\ldots,2q+1$ for $h=2q+1$. These are disjoint target lists with $h$ members in total. The optional entry at $q+1$ has $E_{q+1}=h-q\ge0$. The decreasing remainder has strictly decreasing differences bounded below by $m+a-l\ge a-1$, larger than the optional difference when present. Thus the $E_t$ are distinct.

Every targeted $B$ index in the first specified block carries an even value and none lies in the second block since its indices begin at $2q+2$. If the optional entry at $q+1$ is targeted, then $h$ is odd and this entry $h+1$ is even. All other targeted $B$ entries lie in the decreasing remainder and are at least $m+a$, above every $D_i$. Thus $J_B=0$. This proves $T=l+1-h$.

**PROVED · The upper part before the last value.** Fix $j\ge1$ with $2j<m$, and set $a=m-2j$. Take
$$
   A_i=m+a-i,\qquad
   B_t=a-t\ (1\le t<a)
$$
and again fill the remaining $B$ positions with $m+a,\ldots,n$ in decreasing order. These lists use all values once and the $D_i$ are distinct. The initial $B$ block has differences $a-2t$, at most $a-2$. The remaining block has distinct decreasing differences at least $m+a-l\ge a-1$. Here
$$
       L_+=\{2,4,\ldots,m+a-2\}.
$$
The targeted $A$ indices are $2,4,\ldots,2j$. Their entries are even and lie between $m+a-2j=2a$ and $m+a-2$, so $J_A=j$. Each negative $E_t$ comes from $t<a$ and targets $2t-a\in[1,a-1]$, where the entry is $2a-2t$, positive even and at most $a-1$. Thus $J_B=h$. This gives $T=l+1+j$.

**PROVED · The last value for even $m$.** Only $m=2q\ge4$, $j=q$ remains. We first give $A$ and one number $b$ left for $B$. Start from $A_i=m+2-i$, and apply the following changes.

* At $m=4$ take $A=(3,5,2,1)$ and $b=4$.
* If $q$ is odd, set $A_q=q+1$, $A_{q+1}=1$ and $b=q+2$.
* If $q$ is even and $q\ge4$, set $A_{q-1}=2$, $A_{q+1}=m+6$, $A_m=q+1$ and $b=q+3$. Also reserve $B_1=1$ in just this case.

In all three cases set $B_{b-(1+(n\bmod 2))}=b$, and fill the remaining $B$ positions with all unused values in decreasing order. We check both lists.

For $m=4$, $D=(2,3,-1,-3)$ and the entries at targets 1 and 3 are 3 and 2. For the other two cases the starting differences were $m+2-2i$, ranging from $m$ to $2-m$ in steps of $-2$. The starting targeted indices were $2,4,\ldots,m-2$ with entries $m,m-2,\ldots,4$.

* For odd $q\ge3$, replace differences $2,0$ by $1,-q$. They are new odd values. The old even targets are retained and $q$ is added. At the old target $q+1$ the entry changes from $q+1$ to 1, and the new target $q$ carries $q+1$. Thus the targeted entries are the positive differences $4,6,\ldots,m$ and 1.
* For even $q\ge4$, replace differences $4,0,2-m$ by $3-q,q+5,1-q$. They are distinct odd values. The target $m-2$ carrying 4 disappears, and $q-3,q-1$ are added with entries $q+5,2$ respectively. None of the retained even targets has changed its entry. Thus again the targeted entries are precisely the positive differences.

In particular the $A$ differences are distinct and $J_A=q$. The lists in the three cases leave unused, besides $b$ and the possible reserved 1, only values at least $m+2$. Indeed in the first case the unused values are 4 and $6,\ldots,n$. In the second, $q+2$ is omitted and 1 added relative to the initial list. In the third $q+3$ is omitted and $m+6$ added, with $m+6\le n$ since $m\ge8$. The assigned index of $b$ is at least 2 and strictly below $l$ in each case. The entry $b$ there gives difference 1 for even $n$, 2 for odd $n$. When $n$ is even the decreasing remainder has differences at least $m+2-l=2$. When $n$ is odd its last entry is $m+2$ with difference 1, and earlier differences are at least 3 by the decreasing order. The reserved 1, when present, gives difference 0. Hence all $B$ differences are distinct and nonnegative. We have $h=0$, proving the last value of (446).

**NUMERICAL · Checks.** The program `code/insert_support.py` constructed all 19,220 cases for $1\le n\le256$. For each it checked that the values form a permutation, computed the scores and evaluated (416). Through $n=40$ it also built all 13,508 resulting moves of these examples and retested the permutations directly. See `data/insert-support.txt`.

**PROVED · Stress test.** Maximizing the number of high scores of opposite parity is not by itself enough to minimize $T$. A column blocked by a low score may already lie in a targeted row. In (448) the choice of parity of $m+a$ rules out this overlap for all small targeted values. At the upper end we deliberately arrange for the overlap to occur.
