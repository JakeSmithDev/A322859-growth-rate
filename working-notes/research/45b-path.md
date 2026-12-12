### 45.2. A path with two matchings

**PROVED · Absorbing any three vertices of the right types and parity.** Suppose a length $d$ and two distinct positions $x,y$ satisfy $x+y+d\equiv0\bmod2$. The distance between $x,y$ need not be $d$. We construct four further lengths and eight further positions with the following properties.

* The twelve further vertices can be partitioned into four triples of (492).
* Together with $d,x,y$ they can be partitioned into five such triples.

The further vertices avoid any specified set of $o(k)$ forbidden vertices as well as the three prescribed ones, for all sufficiently large $k$.

Choose $h$ of parity $x$ in $[0,2k-1-d]$, a position $X$ of parity $x$ and a position $Y$ of parity $y$. Consider the path on positions
$$
       x,\quad X,\quad h,\quad h+d,\quad Y,\quad y .
$$
Insert a midpoint in each of the four steps other than the central step of length $d$. All these midpoints are integral by the parity condition. The resulting path has nine edges, of lengths in order
$$
       a,a,b,b,d,c,c,e,e,\qquad
       (a,b,c,e)=
      \tfrac12\big(|X-x|,\ |h-X|,\ |Y-h-d|,\ |y-Y|\big).
\tag{494}
$$
If all positions are distinct and the five lengths are distinct, these are permitted lengths. Indeed each half-difference is then a positive integer at most $k-1$. The even-numbered edges, beginning with the second, cover precisely the internal positions, using each further length once. The odd-numbered edges cover every position of the path, using all five lengths once. Taking each edge with its length gives the two matchings.

For the avoidance and distinctness assertions choose $h,X,Y$ independently and uniformly in the indicated sets. Each has at least $\lfloor k/2\rfloor$ possibilities. A nonconstant affine expression in these variables takes any one prescribed value with probability $O(1/k)$ by fixing the other two variables. The eight internal position expressions are
$$
      X,\ h,\ h+d,\ Y,\ (x+X)/2,\ (X+h)/2,\
                          (h+d+Y)/2,\ (Y+y)/2 .
$$
They are nonconstant, and no two have identical linear parts except $h,h+d$, which always differ. The four signed expressions for the new lengths in (494) have nonzero linear parts distinct even up to sign. Thus any zero, any prohibited value, any repeated position or length and any coincidence with a prescribed vertex costs $O(1/k)$ per test, allowing both signs for absolute values. There are $o(k)$ such tests. Their union therefore has probability $o(1)$, which proves the construction.

**PROVED · Why this path helps.** We can prescribe a collection of $o(k)$ possible triples satisfying just the parity test. They may share prescribed vertices. For each, take a separate path with internal vertices and extra lengths disjoint from the prescribed vertices of every triple and from all other auxiliary vertices. This is possible successively by the construction above. If some of the prescribed triples are then selected, with no two selected triples sharing a vertex, take the odd edges on their paths and the even edges on all others. This matches all auxiliary vertices and exactly the prescribed vertices in the selected triples. The two descriptions of a length in (494) do not create a repeated length in either matching, because its two occurrences have opposite edge-index parity.

### 45.3. Reserving flexible vertices

**PROVED · Parameters.** Work inside the balanced even set of (493), keeping the initial deletions off limits. Put $L=\log k$ and set
$$
    m=\lfloor k/L^3\rfloor,\qquad b=2\lfloor k/(2L^8)\rfloor .
$$
Choose a flexible set consisting of $m$ lengths of each parity and $2m$ positions of each parity. We will allow exactly $b$ of the flexible lengths of each parity and $2b$ of its positions of each parity to be used outside the reserve. These quotas together are balanced and even.

The flexible set can be chosen with the following properties for some absolute $c>0$.

1. For every remaining length there are at least $c k/L^6$ pairs of flexible positions at that distance, for **each** prescribed parity of the smaller position.
2. Every remaining position occurs in at least $c k/L^6$ triples with a flexible length and another flexible position.

To prove this, sample each remaining vertex independently with probability $p=m/(4k)$. Each list in the two tests initially contains at least $k/3$ possibilities for large $k$. For the first test there are at least $\lfloor k/2\rfloor$ choices before the initial deletions. For the second use the degree bound after (492). Each deleted vertex costs at most two possibilities by the bound on the number of triples containing a pair. Thus the mean count in each test is at least $kp^2/3$. Changing one sampled indicator changes that count by at most two. Equation (13) applied to the conditional expectations as in Section 44.4 bounds the probability of losing half the mean by $2\exp(-c' k/L^{12})$ for a constant $c'>0$. Summing over the $O(k)$ lists leaves failure probability tending to zero. The mean number sampled in any length class is at most $m/4$ and in a position class at most $m/2$. The same inequality with change bound one shows that with probability tending to one no required size is exceeded. Add vertices of each type and parity to reach the required sizes. Enlarging the set preserves the properties.

**PROVED · A sparse assignment of partners.** For any one of the four types, let $t$ be the flexible count and $q$ its quota. Thus $(t,q)$ is $(m,b)$ or $(2m,2b)$ and $q=o(t)$. Add $t$ compulsory vertices of that same type. Reserve also $2t-q$ disjoint pairs of new vertices as partners. A flexible or compulsory length needs a pair of positions. Use one even position and another position of the parity of that length. A flexible or compulsory position needs an even length and a position of its own parity. In every case a vertex of the type in question and a partner pair constitute an abstract triple satisfying the parity test of Section 45.2. Choose all these new vertices disjointly over the four constructions and outside the flexible set. Each type has order $k$ available vertices, whereas the total used here is $O(m)$.

We need only $O(t\log t)$ abstract triples so that after **any** $q$ flexible vertices of this type are used elsewhere, the surviving flexible vertices and all the compulsory vertices can be assigned bijectively to the pairs. Give each flexible vertex a different dedicated pair among the first $t$. Independently connect each compulsory vertex to each of the $2t-q$ pairs with probability $p'=40\log(t)/t$, less than 1 for large $t$. Interpret each connection as one abstract triple. We claim that one choice has $O(t\log t)$ connections and the following two properties.

* Any $j\le\lceil t/2\rceil$ pairs have at least $j$ compulsory neighbors.
* Any $j\le\lceil t/2\rceil$ compulsory vertices have at least $j$ neighbors among the last $t-q$ pairs alone.

For either failure, choose the $j$ vertices and a list of $j-1$ possible neighbors containing all their neighbors in the indicated pool. This gives at most $(2t)^{2j}$ choices. At least $jt/4$ connections must be absent since each pool has size at least $3t/4$ for large $t$. The probability of their absence is at most $\exp(-p'jt/4)$. The sum over $j\ge1$ of the bounds tends to zero by the geometric series. The expected number of random connections is at most $80t\log t$, so the chance of exceeding $320t\log t$ is at most $1/4$. This proves existence.

After the $q$ uses, assign every surviving flexible vertex its dedicated pair. There are now $t$ unassigned pairs, including all the last $t-q$. For any subset of $h$ unassigned pairs, there are at least $h$ compulsory neighbors. This follows from the first property at $h\le\lceil t/2\rceil$. Otherwise failure would leave $j=t-h+1$ compulsory vertices having no neighbors in the subset, with at most $t-h=j-1$ possible neighbors among the last $t-q$ pairs, contrary to the second property.

For completeness this subset condition gives an assignment. Choose a matching of maximum size between the $t$ unassigned pairs and the $t$ compulsory vertices. From an unmatched pair search along all edges to compulsory vertices and back along matched edges to pairs. If an unmatched compulsory vertex is reached, a shortest such path alternates unmatched and matched edges, starting and ending with unmatched edges. Interchanging them increases the matching size, impossible. Otherwise all the neighbors of the reached pairs are matched to reached pairs, none to the initial unmatched pair. This contradicts the subset condition. Hence the matching covers all $t$ pairs.

**PROVED · Installing the paths.** Apply Section 45.2 to all dedicated and possible random connections chosen in the four constructions. Each becomes a path using its own further vertices. The initially deleted vertices and all prescribed vertices are forbidden as auxiliary vertices. The total number of vertices in the resulting reserve is $O(m\log m)=O(k/L^2)=o(k/\log k)$, so the successive avoidance assertion applies. For any use of exactly the four quotas of flexible vertices, the assignments just proved give disjoint abstract triples covering all remaining prescribed vertices. Select the corresponding paths as in Section 45.2. Thus the entire remaining reserve has a matching in the actual triples (492).

In particular, the original reserve is balanced and even. Indeed choose any four subsets of the prescribed quota sizes. Their union is balanced and even, and the rest of the reserve is partitioned into actual triples. The vertices left for the main placement, after removing the **entire** reserve, therefore form a balanced even set.
