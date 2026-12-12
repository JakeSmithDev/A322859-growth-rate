### 13.8. A finite transfer when a score has at most two cells

**PROVED · Short sections.** For integers $u\ge v\ge2$, $u<n\le2u$ and $0\le q<1$,
$$
                   Z_n(u+1,v-1;q)>Z_n(u,v;q)
\tag{56j}
$$
except for equality at $(n,u,v,q)=(4,2,2,0)$. The exceptional pair of starting coefficients is nonprimitive. This proves the finite transfer for actual score avoidance whenever the two endpoint pairs are primitive in this range, including transfers by several units since $2u\ge n$ persists. If the larger coordinate reaches $n$, the fraction thereafter stays one.

For the proof write $m=n-u$, $E=n-v$, $t=1-q$ and $h=E-m+1$. There are $m$ disjoint ordered row pairs $(i,i+u)$ since $2u\ge n$. Higher multiples cannot occur. The directed graph $G$ on the values has the $E$ edges $(j,j+v)$. Its components are the $v$ residue classes, each a directed path, possibly an isolated vertex. A row pair counts just when its two images form a directed edge. Write $R_d(H)$ for the expectation of $q$ to the number of hits of the directed graph $H$ by $d$ specified disjoint ordered pairs, whose images are sampled uniformly without replacement among its vertices. In particular $Z_n(u,v;q)=R_m(G)$.

After increasing $u$ by one we have $m-1$ row pairs. For the new value classes concatenate any two paths of $G$ by adding the directed edge $e$ from the last vertex of one to the first vertex of the other. We have
$$
              Z_n(u+1,v-1;q)\ \ge\ R_{m-1}(G+e).
\tag{56k}
$$
Indeed invert the assignment. Values in each path give a block listing their assigned rows, in path order. The differences are the row numbers minus $u+1$ times the indices in the path. Their equalities are exactly the hits on successive positions, since a step of two or more would require row displacement at least $2(u+1)>n-1$. The block comparison in Section 13.7 allows the $v-1$ path lengths to be balanced without decreasing the sum of weights over assignments. The balanced paths give exactly the inverted model at steps $v-1,u+1$. This proves (56k).

**PROVED · Comparing the deletion and the addition.** For an edge $f$ let $G_f$ be $G$ with both endpoints of $f$ deleted, using the same definition for the new edge $e$. For $m=1$ there are no row pairs after the change and the old hit probability is positive. For $m\ge2$,
$$
 \begin{aligned}
 R_{m-1}(G+e)-R_m(G)
  =\frac{t}{n(n-1)}
      \left(\sum_{f\in G} R_{m-1}(G_f)
               -(m-1)R_{m-2}(G_e)\right).
 \end{aligned}
\tag{56l}
$$
In passing from $m$ to $m-1$ pairs with $G$ unchanged, the removed pair costs a factor $q$ only if it maps to some $f$. This has probability $1/(n(n-1))$ for each $f$ and leaves a uniform assignment on the other vertices. For the new edge at most one of the $m-1$ pairs hits it. Conditioning on which pair does so gives exactly the subtracted term by the same argument.

Put $D=(n-2)(n-3)>0$. Let $d\le2$ count the edges of $G$ incident to the two endpoints of $e$, so $G_e$ has $E-d$ edges. This bound holds because the endpoints are ends of separate paths. For each $f$ identify the vertices of $G_f$ with those of $G_e$ by keeping common vertices fixed and matching the others arbitrarily. At most $d$ edges of $G_f$ are missing from $G_e$ under this correspondence, since each such edge must originally have touched an endpoint of $e$. Also $G_f$ has at most $E-1$ edges. Using the same random assignment of the first $m-2$ pairs, then one extra pair for $G_f$, gives
$$
\begin{aligned}
 R_{m-1}(G_f)&\ge R_{m-2}(G_e)-
                 t((m-2)d+E-1)/D,\\
 R_{m-2}(G_e)&\ge 1-t(m-2)(E-d)/D .
\end{aligned}
\tag{56m}
$$
Indeed one additional hit can decrease a weight in $[0,1]$ by at most $t$ and removing a hit only increases it. Each specified pair maps to each specified directed edge with probability $1/D$. Sum the expected possible losses. This argument needs no independence of the hits.

**PROVED · The remaining inequalities.** First take $h\ge2$. The bracket in (56l) is at least
$$
 h-\frac{t}{D}
 \left(h(m-2)E+(m-2)(m-1)d+E(E-1)\right)
$$
by (56m) and $E-h=m-1$. When $m=2$ use $E\le n-2$ to bound $E(E-1)$ by $D$, giving strict positivity. Suppose $m\ge3$. Set $d=2$ and $t=1$ for a lower bound and multiply by $D$. The result
$$
       h(D-(m-2)E)-2(m-2)(m-1)-E(E-1),\qquad E=m+h-1,
$$
is a concave quadratic in $h$. Its minimum on $2\le h\le n-m-1$ occurs at an endpoint. At 2 the expression increases with $n\ge2m$ and at $n=2m$ equals $(3m-4)(m-3)$. At $n-m-1$ it equals
$$
 (n-2)\big((n-m-1)^2-(n-3)\big)-2(m-2)(m-1).
$$
This increases for $n\ge2m$ since the term in parentheses starts at $(m-2)^2$ and its increment is $2(n-m-1)>0$. At $n=2m$ the full expression equals $2(m-1)(m-2)(m-3)$. Only $m=3,n=6,h=2$ needs more. There $v=2$, and $G$ consists of two paths of three vertices. Each $f$ touches another edge, so we can use $E-2$ in place of $E-1$ in the first line of (56m). This gives strict positivity.

When $h=1$ we have $u=v$, so the $E=m$ value edges are disjoint too. Join two of their paths by $e$. The residual graphs $G_e$ and $G_f$ are matchings with $m-2$ and $m-1$ edges respectively, with isolated vertices as needed. Identify the vertices so that all $m-2$ edges are common by mapping their ordered endpoints to one another. Thus in the first line of (56m) only one edge is missing, while $d=2$ in the second. The bracket of (56l) is at least
$$
     1-t\big((m-2)^2+m(2m-3)\big)/D .
$$
At $n=2m$ the difference between $D$ and the parentheses is $(m-1)(m-2)$. Since $D$ increases with $n$, the only possible equality is $n=4,m=2,t=1$. At this size $Z_4(2,2;q)=1-t/3+t^2/12$ because the two ordered row pairs each have two target edges out of 12 and both hit in two of the 24 assignments. Also $Z_4(3,1;q)=1-t/4$ by its single pair with three targets. The difference is $t(1-t)/12$, verifying the exception. This proves (56j).

**PROVED · Stress test.** Deleting the endpoints of a target changes the law of later hits. Even when all target edges are disjoint, two of the row pairs hit together with a probability that generally differs from the product of their hit probabilities. Formula (56l) retains the residual graphs, and (56m) uses a comparison after a bijection of their vertex sets. The bound $2u\ge n$ is used twice, for disjoint row pairs and for interpreting the concatenated graph by adjacent positions alone. Below this threshold there can be longer-range hits.
