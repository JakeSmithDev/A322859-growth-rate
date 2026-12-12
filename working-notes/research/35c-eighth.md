### 35.14. An oscillation of period eight at the next order

**PROVED · Theorem.** Keep the original slope and write $N_r(n)=\#\{0\le i<n:i\equiv r\bmod 2\}$. There are a function $b_{12}$ of period dividing 12 and strictly positive constants $U_8,V_8$ such that the next coefficient of (129) is
$$
 \begin{aligned}
 c_6(n)&=b_{12}(n)+L_8(n),\\
 L_8(n)&=\sum_{r=0}^1\left(
     U_8\cos(\pi N_r(n)/2)+V_8\sin(\pi N_r(n)/2)\right).
 \end{aligned}
 \tag{242a}
$$
The least joint period through order six is 24. Any polynomial-coefficient linear recurrence for $a(n)$ must have order at least **twelve**. In particular the obstruction from two linked squares in Appendix D.5 survives at this order. It is essential to include terms with seven cells as well as those with eight.

**PROVED · Reduction to four systems.** We prove a more precise version of the translation test for this order. Its exceptional systems are shown below. A digit denotes an edge, a string of digits denotes a vertex incident to those edges, and dots separate vertices. The digits after the slash are occurrences of pins, with possible identifications to be specified. The three columns denote the three families in (221), up to permutation.

| Type | Family 1 | Family 2 | Family 3 |
|:--|:--|:--|:--|
| $\mathcal B$ | $135.46/02$ | $034.25.16$ | $23.14.056$ |
| $\mathcal C$ | $01.35/246$ | $034.25.16$ | $23.14.056$ |
| $\mathcal D$ | $01.24.36/57$ | $34.05.26.17$ | $23.145.067$ |
| $\mathcal G$ | $23.014/567$ | $24.35.06.17$ | $34.25.16.07$ |

Start with (222) through order six, merging coordinates and removing private variables as in Sections 35.2–35.4. We use the group on generators $e_a$ of Section 35.4. Hereafter a pair of generators summing to zero is a link. Unpinned vertices give the relations. If $2r-I\le5$, (225) and its exhaustion already give denominators dividing 6. So a new denominator can be needed only at
$$
       2r-I=6=j_0+p,\qquad \delta=12-r,\qquad 6\le r\le12 .
 \tag{242b}
$$
By the translation lemma this can matter only for a leading integrand and unmarked cuts. Indeed taking another order of a weight leaves at most five for $j_0+p$. At the last allowed length a marked cut is exempt from the translation test. Thus we may assume no score pins, so at least one family has no missing entries. If every family has at most one missing entry we can prescribe constants as in Section 35.4. We may take family 1 to have at least two missing entries. At $r=12$ all vertices are pairs. At $r=11$ parity requires $\delta\ge3$. At $r=10$ the only positive deficit is 2, so two missing entries leave only pairs. At $r=9$ each deficit is 1. These cases need no new denominator.

We record two details of the group test. First, whenever a family has no missing entries, summing its relations imposes $\sum e_a=0$. A family consisting of pairs and one triple, with no missing entries, imposes just this total sum together with the pair relations. Second, a connected component of the graph of links gives one free generator if bipartite and a generator of order two otherwise, before any other relations. This follows by propagating signs as in Section 35.4. Killing any one generator kills its link component. With at most one additional triple relation and a finite final group, there is at most one surviving free generator before the triple, since a single linear equation can lower real dimension by at most one. The coefficient of this generator in the triple must have magnitude 1, 2 or 3. In the cases of 1 and 3, doubling the relation shows that 6 kills the group. With magnitude 2 a new denominator is possible only if the third entry comes from a surviving component with an odd cycle. In that case two entries of the triple use like signs of the free generator. In particular the latter component cannot have only a single link.

**PROVED · Six edges.** Here $I=r=6$. Two families with no missing entries are impossible, since their two expressions for the total would give a dependence of the six columns of rank six. Take family 3 to have no missing entries. It cannot have a single vertex, because no two edges at such a vertex could share another vertex, and there must be other unpinned vertices. Its size is 2 or 3.

If family 3 has size 3 it is a perfect matching. The other sizes must be 1 and 2, as neither can be 3. Every other vertex has degree at most 3 by distinctness of the third-family neighbors. There are at most two triples. If there are two, one must be in a family of size 2 with a pair and one missing entry. Given the total sum and the pair, the triple relation there is equivalent to killing the generator of the missing entry. We are reduced to links, possible zero relations and at most one triple. Each link component has even size because it contains the matching partners of all its members. An odd-cycle component therefore has at least four members, leaving at most two in the free component. The preceding test suffices.

If family 3 has size 2 the other sizes are both 2. Each vertex of either other family meets at most two distinct third-family vertices, so both consist of two pairs with two missing entries. If family 3 has degrees 4 and 2, its relations amount to one link and the total sum. With five links on six nodes there is at least one tree component, including an isolated node as a tree. In fact a connected graph on $s$ nodes requires at least $s-1$ links by adding one new node at a time from a starting node. A component with a cycle requires at least $s$ links since removing a cycle link preserves connectedness. Finiteness after the total relation now implies exactly one free component, a tree. In a tree of maximum degree three and $s$ nodes, each side of the bipartition has at least $\lceil(s-1)/3\rceil$ nodes by counting the $s-1$ links. Its imbalance, the absolute coefficient in the total sum, is at most 2 for $s\le6$, and at most 1 if an odd-cycle component is present since then $s\le3$. This gives denominators dividing 2.

For degrees 3 and 3 in family 3, the first two families give four links, forming paths and possibly even cycles since they are two partial matchings. Each cycle would leave an extra free generator beyond the two from six nodes minus four links. Thus there are just two paths, allowing isolated nodes, by finiteness after the two remaining relations. Along each path the third-family vertex alternates between the two triples since two edges may not share two vertices. Let $a_i,b_i$ be their respective counts on path $i$. The two relations, up to signs, have determinant of magnitude $|a_1b_2-a_2b_1|=3|a_1-b_1|$, since each triple has three members. The path counts differ by at most one. The determinant is nonzero by finiteness, so multiplying by the cofactor matrix gives denominator 3.

**PROVED · Seven edges.** Here the deficits are $3,1,1$. Family 1 has two unpinned vertices. The other two have three each. Take family 3 to have no missing entries. If family 2 has one missing entry, its three links and the total sum kill that missing generator. The third-family triple reduces to the total sum given its two links. Family 1 has at most one triple. Each surviving component of links has even size since it avoids the missing generator of family 2. A surviving odd-cycle component would use at least four nodes and the killed component at least one, leaving at most two for the free component. Again the one-triple test suffices. Hence assume both families 2 and 3 have no missing entries, each giving two links and the total sum.

If family 1 has three missing entries, it adds two links. The six links on seven nodes leave just one free tree component as in the preceding tree argument. Its imbalance is at most 3. Magnitude 1 or 3 gives denominators dividing 6, and magnitude zero violates finiteness. For magnitude 2 to matter there must be an odd-cycle component. The tree then has at most four nodes and must have four with bipartition sizes 1 and 3, since smaller trees have imbalance at most one. Thus we have a three-leaf star and a triangle. At either a degree-three node or on a triangle the three link colors are different. This specifies the system up to relabeling, since the missing nodes of each of families 2 and 3 in its links form its triple. This is $\mathcal C$. In the table the star has center 1.

If family 1 has two missing entries, it has a pair and a triple. Consider just the four links from families 2 and 3. A two-node component is impossible since its nodes would belong to the same triple of the other family. At most one node can be isolated since it lies in both triples. A cycle would use all four links and leave three isolated nodes. Thus there are three paths, necessarily of sizes $3,3,1$. Give the endpoints of the first path value $x$ in the group and its center $-x$, and similarly $y,-y$ on the other path. The isolate has value $z=-x-y$ by the total relation.

The family-1 triple must meet each vertex of each other family once. To list the possibilities, place the nodes in a $3$ by $3$ array of their other two vertices. Index the triples by zero and the two path pairs in each family by $1,2$, in corresponding order. The isolate occupies $(0,0)$, the centers $(1,1),(2,2)$ and the ends $(i,0),(0,i)$ for $i=1,2$. A selection of three in distinct rows and columns is either the diagonal or one pair of ends and the opposite center. For the diagonal the new relation is $2z=0$. The remaining pair gives $2x=0$, $2y=0$ or $x+y=0$. The first two give exponent at most two and the last would leave infinite order. Otherwise exchange the paths if necessary to give the relation $2x=y$. The remaining nodes are the isolate $-3x$, the first center $-x$ and the two ends $2x,2x$. The isolate cannot pair with an end and the first center paired with one end gives $x=0$. Pairing the isolate with the first center or pairing the two ends gives $4x=0$. The latter is $\mathcal B$.

The former has first-family blocks $02.135/46$ and the same other families as $\mathcal B$. It forces a merge in the homogeneous system. In fact take the three families as $X,Y,S$, write $X_4=h,X_6=j$ and $S_{056}=g$. Subscripts naming a block give its common value. Substitution in (221) gives both $X_{02}$ and $X_{135}$ equal to $(h+j)/2$, both $Y_{034}$ and $Y_{25}$ equal to $(h+j)/2+g$, $Y_{16}=j+g$, $S_{23}=g$ and $S_{14}=g+(j-h)/2$. These assignments give the full solution since the seven unpinned equations have rank seven in eight variables, leaving just one free coordinate at fixed pins. A change of family order can be accommodated by negating whole families in (221), so the forced merge holds in any order. This rules out this case.

**PROVED · Eight edges.** Here the deficits are $4,0,0$ or $2,2,0$. In the first case families 2 and 3 give perfect matchings and family 1 has two unpinned vertices. The two matchings together form an eight-cycle or two four-cycles. Their links cannot repeat. On a single eight-cycle the relations from family 1 have coefficients of magnitude at most four in the one alternating generator. For one coefficient to have magnitude four it must use all four nodes of a sign, leaving just two of the other sign for the second vertex since at least two entries are missing. The second coefficient then has magnitude two. In all cases a nonzero coefficient of magnitude at most three is available. This suffices.

For two four-cycles each contributes one generator. In the resulting two by two matrix of relations from family 1, the magnitude of each entry is at most two, since an unpinned vertex uses at most two nonadjacent positions on either cycle. A magnitude two forces any other nonzero entry in that column to have opposite sign. There cannot be two entries of magnitude two in one column. Indeed the alternating sum of (221) around that square cancels the paired coordinates of families 2 and 3, so the two first-family vertices would be equal in the homogeneous solution space. If all entries are nonzero the determinant has magnitude at most three. With at most one magnitude two this follows by the triangle inequality. With two, the two products in the determinant have the same sign and magnitudes either 4 and 1 or 2 and 2. Thus the only remaining case requiring consideration has a zero and two magnitudes two on opposite corners. If both other entries vanish, 2 kills the group. Otherwise one vertex occurs twice on one square and once on the other, while the second has the opposite pair on the latter square. These data specify $\mathcal G$, since on each square the two link colors alternate, an image for one node determines the others, and any of the four images is possible. The remaining first-family occurrences are pins.

With deficits $2,2,0$ take family 2 to give the perfect matching and family 1 to have three pairs and two missing entries. Family 3 has three vertices. Two missing entries leave only pairs. With one missing entry the triple imposes a zero relation on its missing generator given the total and the pairs. With no missing entry the degrees are $4,2,2$ or $3,3,2$, and the former imposes only the two links in addition to the total. In the latter case we have one extra link and then one triple relation, since the total is already imposed.

The links from families 1 and 2 give an eight-node path, a four-node path and a square, or a two-node path and a six-cycle. Indeed the two ends are the missing entries of family 1 and the cycles are even of length at least four. For the last triple to require a new denominator, the family-3 link must produce an odd cycle in one component and leave another free with two like signs used by the triple. A link joining two bipartite components would leave their union bipartite. A two-node path cannot contribute two like signs or admit an extra internal link. Thus we need a path of size four and a square. If the new link is inside the path, the free square must have its two signs partitioned between the two triples, since the coefficient of one triple on it is of magnitude two. This forces their two family-3 coordinates equal by the alternating sum on the square. If the link is in the square it joins opposite nodes. Each triple takes one remaining square node and two like signs of the path. The two alternatives for which triple takes which square node are equivalent by rotating the square halfway. This is $\mathcal D$, with the path on nodes $5,0,1,7$ in that order.

The group test gives denominators dividing four in all the exceptional cases. For $\mathcal B$ it gives $4x=0$. For $\mathcal C$ the star has imbalance two and the triangle has a generator killed by two. For $\mathcal D$ use the one-triple test, and for $\mathcal G$ use the determinant. For the other systems it gives a divisor of 6, or such a lift was obtained by the constant solution. This proves that (224) holds for step 24 through order six, and for step 12 outside the listed exceptions. In those exceptions only family 1 has pins. If these are column pins the velocities are zero or 2 in the stretched coordinates. Solving for the velocities divided by 2 with denominator four and multiplying by 24 gives an element of $2\Lambda$ satisfying (224) for step 12. It remains to consider row pins.

### 35.15. Lattices and weights of the exceptional terms

**PROVED · Coordinates.** Put family 1 in rows. First take families 2 and 3 in columns and scores respectively. We display complete solutions in stretched coordinates $X=i,Y=2j,S=Y-X$. Only $Y$ must be even. Thus when specifying a free column we use an arbitrary even value for it and measure its integral in the variable $Y/(2n)$. The displayed systems have $I-r=1$ free coordinate at fixed pins on seven edges and two on eight edges. The solutions below realize all the specified free parameters. Substitution in (221) checks the equations, and the dimension count then gives exhaustion.

For $\mathcal B$ take $h=X_0$, $j=X_2$, $a=(h+j)/2$, $b=(3h+j)/4$. With $g=S_{056}$,
$$
 \begin{aligned}
 X_{135}&=a,\quad X_{46}=b,\\
 (Y_{034},Y_{25},Y_{16})&=(h+g,a+g,b+g),\\
 (S_{23},S_{14})&=(g+(h-j)/2,g+(h-j)/4).
 \end{aligned}
 \tag{242c}
$$
The free column is $Y_{034}$. The other two columns are even exactly when $j-h$ is a multiple of 8, which makes every coordinate integral.

For $\mathcal C$ take $(h_0,h_1,h_2)=(X_2,X_4,X_6)$, and for $\mathcal G$ take $(h_0,h_1,h_2)=(X_5,X_6,X_7)$. In both cases put $a=(h_1+h_2)/2$, $b=(h_0+a)/2$. For $\mathcal C$ with $g=S_{056}$ we have
$$
 \begin{aligned}
 X_{01}&=a,\quad X_{35}=b,\\
 (Y_{034},Y_{25},Y_{16})&=(a+g,b+g,h_2+g),\\
 (S_{23},S_{14})&=(g+b-h_0,g+h_2-a).
 \end{aligned}
 \tag{242d}
$$
Use the free column $Y_{034}$. For $\mathcal G$ with $g=S_{25}$ and $d=S_{07}$,
$$
 \begin{aligned}
 X_{014}&=a,\quad X_{23}=b,\\
 (Y_{24},Y_{35},Y_{06},Y_{17})&=(b+g,h_0+g,a+d,h_2+d),\\
 (S_{34},S_{16})&=(g+h_0-b,d+h_2-a).
 \end{aligned}
 \tag{242e}
$$
Use the free columns $Y_{35},Y_{06}$. The two cases require $h_2-a$ and $b-h_0=a-b$ to be even integers. Equivalently
$$
       h_i=r'+2q_i,\quad r'\in\{0,1\},\qquad
                  -2q_0+q_1+q_2\equiv0\pmod4 .
 \tag{242f}
$$
Indeed the conditions say $h_2-h_1$ is a multiple of four and $h_1+h_2-2h_0$ a multiple of eight. Hence $h_1,h_2$ have the parity of $a$, and $h_0$ does too. Substitution now gives the displayed congruence, which in turn implies $q_1\equiv q_2\bmod2$ and both requirements. All rows and scores are integral under these conditions.

For $\mathcal D$ take $h=X_5$, $j=X_7$, $c=(h+j)/2$, $w=(j-h)/4$, $u=X_{36}$, $g=S_{067}$. Then
$$
 \begin{aligned}
 X_{01}&=c,\quad X_{24}=u-w,\\
 (Y_{05},Y_{17},Y_{26},Y_{34})&=(c+g,j+g,u+g,u+w+g),\\
 (S_{23},S_{145})&=(g+w,g+2w).
 \end{aligned}
 \tag{242g}
$$
In orientation 1 choose $Y_{05},Y_{26}$ freely. Then $u=Y_{26}-Y_{05}+c$. For orientation 2 exchange columns and scores by replacing $(Y,S)$ by $(-S,-Y)$, which preserves (221). Now choose the new column $-g$ and the integer row $u$ freely. In each orientation the necessary and sufficient congruence is again $8\mid j-h$, since $w$ must be even. In all formulas the row and column boxes still apply. Every nonfree row other than the pins is a convex average of them, except in (242g) where the extra rows involve $u$.

**PROVED · Identifying pins.** In $\mathcal B,\mathcal D$ the two pinned occurrences must be different variables, since otherwise their midpoint forces a merge. In (242d) and (242e) identifying $h_1,h_2$ would force a merge with $a$. The allowed identifications are $h_0=h_1$ and $h_0=h_2$. In either case the two distinct pins differ by a multiple of eight by (242f). For each displayed system the expressions for the variables in the same family are distinct linear forms, also after either allowed identification. For the latter check, denoting the repeated pin by $h$ and the single pin by $j$, the two intermediate rows are $a=h+(j-h)/2$ and $b=h+(j-h)/4$. In (242d) the column offsets relative to $g$ are $a,b$ and one of $h,j$. The score offsets are zero, $(j-h)/4$ and $\pm(j-h)/2$. In (242e), within the two groups distinguished by $g,d$, the nonzero differences in both the columns and the scores are $\pm(j-h)/4$ and $\pm(j-h)/2$. This gives the claimed distinctness. It is a test of identities of variables, with no exclusion of coincidences of their numerical values.

Every exceptional pin list on a displayed system uses precisely its indicated pins, in the following sense. By equality in (223) no edge in the component can have been removed. Thus any singleton must be pinned. Since all pins are rows and $I=2r-6$, the number of remaining unpinned row vertices is fixed. With no identification, all available pins have already been forced by the singletons. When there is an identification, besides the compulsory single pin $j$ the other pin could in principle be $h,a$ or $b$. In rows $h,a,b,j$ the offsets from $h$ in units of $(j-h)/4$ are $0,2,1,4$. Prescribing $j$ together with $a$ or $b$ solves for this unit with denominator 2 or 3 respectively. The other coordinates are then integer combinations of the unit, $j$ and freely chosen $g,d$ as applicable. Thus only pinning $h$ can obstruct step 12. In particular the exceptional pair of pins is intrinsic to the colored partition even after an identification.

**PROVED · Colored multiplicities.** Here a color means one of the three fixed coordinate families. As in (229), multiply the $\kappa_l$ over all vertices and divide by the order of the group of color-preserving permutations of the edges. The results are as follows. An identification counts as one vertex of degree two in this rule.

| Type | Choices of colored structure | Group order | Product of the $\kappa_l$ | Weight per choice |
|:--|--:|--:|--:|--:|
| $\mathcal B$ | 1 | 1 | $-8$ | $-8$ |
| $\mathcal C$ | 1 | 1 | $4$ | $4$ |
| $\mathcal C$ with an identification | 2 | 1 | $-4$ | $-4$ |
| $\mathcal D$ | 2 | 2 | $4$ | $2$ |
| $\mathcal G$ | 1 | 2 | $-2$ | $-1$ |
| $\mathcal G$ with an identification | 1 | 1 | $2$ | $2$ |

Here are the symmetries giving the table. Because the exceptional pin list is intrinsic, a symmetry must preserve it. It therefore preserves the partial partitions obtained by deleting the pinned occurrences, also when two such occurrences come from one vertex.

* For $\mathcal B$ the two three-node paths have different roles in the row triple. Each path is fixed with its link colors, leaving just the identity. Interchanging the two non-row families reverses both paths, preserving the row grouping.
* For $\mathcal C$ the colored star and triangle are each rigid. Exchanging the two non-row colors switches the two leaves with row pins $h_1,h_2$ and fixes the triangle node with pin $h_0$. Hence the two identifications give two different colored cases, exchanged under this color switch.
* For $\mathcal D$ one may reverse the path or preserve it. Once this choice is made, the two square nodes belonging to triples have specified images, and either the identity or the half-turn of the square realizes those images. The square has no further freedom because its alternating link colors fix the images of the neighbors of any given node. The two orientations are distinct, since the other two families have different degree lists.
* For $\mathcal G$ the shared row occurs twice on one square and once on the other. Its single occurrence fixes that entire square by propagation of the colors. The first square can be fixed or rotated halfway, exchanging $h_1,h_2$. Thus the two identifications are equivalent and making one removes this symmetry. Interchanging the two non-row families is possible by reflecting the two squares across the diagonals through the pinned positions, which preserves the identifications.

For example the two triples in the non-row families of $\mathcal C$ each contribute 2 and their four pairs together contribute 1. The row pairs multiply to 1, with a further factor $-1$ on identification. For $\mathcal B$ the row factor is $-2$ instead. For $\mathcal D$ the three row pairs give $-1$, the four pairs of family 2 give $1$, and the remaining pair and two triples give $-4$. For $\mathcal G$ the two perfect matchings together contribute 1 and the rows contribute $-2$, changing to 2 after identification. This verifies the products in the table.

### 35.16. Integrals giving the period-eight component

**PROVED · Definition.** In the coordinates of Section 35.15, divide all $X,Y,S$ by $n$. Use the product over edges of $g_*(X,Y/2)$. Integrate that product over the indicated free coordinates, with Lebesgue measure in $Y/2$ for each free column and in $u$ for a free row, keeping every cell in the unit square. Define six integrals as follows, using the interior limits of the integrand at pinned endpoints.

* $B$ is the integral for $\mathcal B$ at $(h,j)=(0,1)$.
* $C_1,C_2$ are the integrals for $\mathcal C$ with just $h_1=1$ or just $h_2=1$, respectively, and the other two pins zero.
* $D_1,D_2$ are the integrals for the two orientations of $\mathcal D$ at $(h,j)=(0,1)$.
* $G$ is the integral for $\mathcal G$ at $(h_0,h_1,h_2)=(0,1,0)$. Exchanging $h_1,h_2$ gives the same value. Indeed it exchanges two opposite positions of the first square by the half-turn above, and the two choices of free column on it differ by a translation at fixed pins.

Complementing every endpoint leaves the integral unchanged by reflecting both board coordinates. This carries each free index to its reflection and preserves the product by the symmetry of $g_*$. An identified pair of pins gives the same corner value as the original three-variable formula at the corresponding repeated endpoint. We will prove that
$$
 \begin{aligned}
       U_8&=4B+2(C_1+C_2)-G-D_1-D_2,\\
       V_8&=C_1+C_2-G/2 .
 \end{aligned}
 \tag{242h}
$$

**PROVED · Corner reduction.** Each system has $p$ distinct pins with $p=2$ or 3 and $s=1$ or 2 free indices according as the number of edges is 7 or 8. Its sum with the factors $1/n$ per edge starts at $n^{p-6}$ since the number of edges is $s+6$. We need the coefficient $p$ orders further in the normalized sum. Its lattice is the product of the pin condition (242f), or the two-variable version $8\mid j-h$, with an independent $\mathbb Z^s$ in the actual free indices. No residue dependence occurs in the leading integrand, so we use this whole lattice for that integrand. The translations guaranteed on $2\Lambda$ remain available. All unmarked tests except the pin boxes either follow from the convex averages of the pins and can be dropped or involve at least one free coordinate with nonzero coefficient. Internal joins of the leading factors can be marked by their continuity as in Section 35.2.

Use the multilinear interpolation of the $2^p$ integrals at the corners of the pin cube, with independent unit boxes in the free indices. At the required order this replacement changes the coefficient only by a function of period dividing 12. To verify the hypotheses of Section 35.6, the only exceptional list of $p$ unmarked directions on the given component is its full set of pin directions, by Sections 35.14–35.15. The replacement uses a subset of the same box tests. For the difference of the two sums the integrated leading terms at all simultaneous pin endpoints cancel by construction. Apply the induction of Section 35.6 with step 12. The only dimension change in that proof is the possible occurrence of two surviving free coordinates instead of one. The common linear changes of variables still give identical constant measure factors on both sides. In the last layer the free-index lattice is a translate of the same full lattice in dimension $s$. On a bounded scaled domain each moved unmarked plane involving the free coordinates meets $O(n^{s-1})$ mesh cells, including a strip of width $O(1/n)$ around it. Indeed use a lattice basis and fix all but one coordinate on which the normal is nonzero. At most a bounded number of values of the last coordinate qualify. Marked planes either satisfy this estimate or have leading weight zero on the whole limiting layer. In the latter case the weight at its shifted version is $O(1/n)$ by the bounded first derivatives. The other cells have oscillation $O(1/n)$. Hence the normalized error on the last layer is $O(1/n)$, as required for the cancellation after its outside $1/n$. This proves the replacement, including the two-dimensional case.

**PROVED · Corner phases.** Use (231) with modulus 4, vector $(-2,1,1)$ in (242f), and vector $(-1,1)$ for two pins. The term from the root 1 has periods dividing 2. For the root $-1$ every pin sum is an ordinary or alternating affine sum with length $N=N_{r'}(n)$. Its coefficients have period dividing 4 by splitting into even and odd indices. Only the roots $\zeta=\mathrm i,-\mathrm i$ remain. At these roots every component of the vector is nonzero modulo four. Thus the endpoint formula following (231) applies to every factor.

For two pins the denominator product is 2, and the two mixed terms are $-(\zeta^N+\zeta^{-N})$ times their common integral. The equal corners have constant phases. Summing over the two roots and dividing by $4\cdot2$ gives $-\tfrac12\cos(\pi N/2)$ times the mixed integral. For three pins the terms with only $h_0$ equal to 1, or only $h_0$ equal to 0, have phases $(-1)^N$ and need not be retained. For either other singleton and its complement the phase numerator is $\zeta^{-N}-\zeta^N$. The denominator at $\mathrm i$ is $(1-\mathrm i^{-2})(1-\mathrm i)^2=-4\mathrm i$. The conjugate gives the same real quotient. After the factor $1/4$ their total is $\tfrac14\sin(\pi N/2)$ times that corner integral. The error in these normalized calculations is $O(n^{-p-1})$ by the affine summation bound of Section 35.6. Applying the multiplicities of Section 35.15 gives exactly (242h). In particular there are two identified $\mathcal C$ terms contributing to the cosine but only one identified $\mathcal G$ term.

**PROVED · Passage to the full logarithm.** A component contributing to this part must attain equality in (223), so there are no attachments, no vertices merged by forced equality and no outside pins. In each listed case all the score vertices are repeated. Thus every edge in the component is random and none is a singleton in both other families. Any other components must together have order zero. To see the effect on $[t^R]F_n(t)$, let $L^{(7)}(n),L^{(8)}(n)$ be the portions just calculated for seven and eight edges, including both parity classes. The term at order six, up to period 12, is
$$
             \sum_{j=7,8} L^{(j)}(n)\,[t^{R-j}]F^{[0]}(t).
 \tag{242i}
$$
In fact an exceptional component starts at order $6-p>0$. Giving any additional order to the remaining components requires an order strictly less than six from each group. Those coefficients have period dividing 12 by Section 35.4. At equality, the coefficient of the factorial difference (220) apart from $1/R!$ is independent of adjoining the exceptional component since $h=2\ell$. There are $\binom Rj$ choices of its positions, giving the factors $1/j!$ already used in the table and $1/(R-j)!$ for the rest. Every leading term on those remaining positions is permitted and the positive starting order prevents double counting. This proves (242i).

On refining the analytic expansion in Section 35.1 to a common period with 24, each Taylor coefficient has period dividing 24 through order six. The comparison on the overlapping disks of Section 27.2 therefore gives this property at $t=1$. More precisely subtract the coefficient at $n$ from that at $n+12$ in (242i). This kills the unrecorded part. The resulting identity for the Taylor series is the corresponding difference of $(t^7 L^{(7)}(n)+t^8 L^{(8)}(n))F^{[0]}(t)$, so it continues to $t=1$ by the same disk argument. In the logarithm the coefficient of order six is divided by the leading value, with only products of lower-order coefficients and powers of the inverse leading value added. All such products have period dividing 12. The extra $nV_n$ has only period 2. This proves (242a) with (242h).

### 35.17. Signs, frequencies and independent tests

**PROVED · Integral verification.** Use the degree-26 rational trial of Appendix C. Its density differs from $g_*$ by less than $2\cdot10^{-21}$, and both are bounded by $13/10$. The integration domains have measure at most one in the specified variables. Telescoping a product of $k$ factors bounds the error by
$$
                  2\cdot10^{-21} k(13/10)^{k-1}.
 \tag{242j}
$$
For $B,C_1,C_2$ use the free normalized column $t$ and split the unit interval into eighths. The rows are multiples of $1/4$ and all column translates differ from $t$ by multiples of $1/8$. In (242e) the two squares have independent free columns at fixed pins. Take the product of the two univariate four-factor integrals, again on eighths. All these subdivisions isolate the breakpoints of the density since its column factor changes at $1/2$ and its score panels change at 0 and 1.

For $D_1$ use $t=Y_{05}/2$ and $l=Y_{26}/2$ in the scaled coordinates. The domain and the two moving rows in (242g) are
$$
 0\le t\le3/4,\quad 0\le l\le7/8,\quad
 -1/8\le l-t\le1/4,\qquad u=2(l-t)+1/2,\quad u-1/4 .
$$
Indeed the other two columns are $t+1/4,l+1/8$ in unit coordinates, and the last inequality imposes the two row boxes. The scores are $2t,2t-1/4,2t-1/2$. For $D_2$ use $t=-g/2$ and $l=u/2$, so
$$
       1/4\le t\le1,\quad 1/8\le l\le1/2,\qquad dt\,du=2\,dt\,dl.
$$
The columns are $t,t-1/8,t-1/4$. The scores belong to the list $2t-1/2,2t-1,2(t-l),2(t-l)-1/4$. Thus on the mesh of eighths in $t,l$, cut each small square along the diagonal where their fractional parts in mesh units agree. Every moving argument of every panel is affine in $t,l$ or $t-l$ separately, and every boundary of a panel or of the domain is a line of this subdivision.

Write the two local fractional parts in decreasing order as $X,Y$, so $0\le Y\le X\le1$. Substitute the affine arguments $(a+bz)/8$ as in Section 35.9, replacing $6^{d-i}$ there by $8^{d-i}$ and $6^d$ in the denominator by $8^d$. Group the factors as $P(X)Q(Y)R(X-Y)$. For integers $i,j\ge0$,
$$
           \int_0^X Y^i(X-Y)^j\,dY=\frac{i!j!}{(i+j+1)!}X^{i+j+1}.
$$
At $X>0$ scale to the unit interval, integrate the first factor and differentiate the second by parts $j$ times to get the factorial quotient. At $X=0$ the identity holds as written. Consequently multiplying the coefficients of $Q$ and $R$ by their index factorials, convolving and dividing coefficient $a$ by $(a+1)!$ gives the integrated polynomial after raising degrees by one. Multiply by $P$, divide each coefficient by its new degree plus one and add to integrate in $X$. The area factor is $1/64$ for $D_1$ and $2/64$ for $D_2$. This describes the exact rational integrations in `code/eighth.py`.

**NUMERICAL.** The following wider intervals contain the results of these integrations with the allowance (242j) and the propagated errors of (242h). See `data/eighth.txt` for the full endpoints.

| Constant | Lower | Upper |
|:--|--:|--:|
| $B$ | $0.5981060$ | $0.5981061$ |
| $C_1$ | $0.6666672$ | $0.6666673$ |
| $C_2$ | $0.4256955$ | $0.4256956$ |
| $G$ | $0.5428929$ | $0.5428930$ |
| $D_1$ | $0.2046650$ | $0.2046651$ |
| $D_2$ | $0.4565229$ | $0.4565230$ |
| $U_8$ | $3.373068642118220725$ | $3.373068642118220728$ |
| $V_8$ | $0.820916273392067495$ | $0.820916273392067496$ |

**PROVED · Consequences.** In particular (242h) is strictly positive in both components. Even the coarser rational tests $B>0.59,C_1>0.66,C_2>0.42$, $G<0.55,D_1<0.21,D_2<0.46$ from the preceding calculation suffice. Put $z=\exp(\pi\mathrm i/4)$. On even $n$ both $N_r$ equal $n/2$, and on odd $n$ they are $(n-1)/2,(n+1)/2$. Hence
$$
 L_8(n)=\Re\left[(U_8-\mathrm iV_8)\,z^n
   \left(1+\cos(\pi/4)+(1-\cos(\pi/4))(-1)^n\right)\right].
 \tag{242k}
$$
This has all four primitive eighth roots as nonzero frequencies, since both real factors $1\pm\cos(\pi/4)$ are positive. They are absent from every function of period dividing 12 by the geometric sum over 24 terms. They must therefore occur in $c_6$. In particular any joint period through order six is a multiple of 8 and also of 12 by (216). Conversely 24 is a period throughout.

In $P_n/(C\rho^n)$ the first occurrences of these four frequencies are still at order six, since products of lower-order coefficients have period dividing 12. The proof of Section 35.8 now applies on the 24 residues through order six. At the four additional first occurrences it forces four more roots of the leading polynomial there, so the recurrence order is at least twelve. It also forces four further singularities of (237), at $(\rho\lambda)^{-1}$ for $\lambda=z,-z,\bar z,-\bar z$. Explicitly the fifth power of $z'\,d/dz'$ on the generating function with argument $z'$ gives a nonzero multiple of $-\log(1-r)$ along $z'=r/(\rho\lambda)$, plus bounded terms, since the expansion error after this operation contributes $O(n^{-2})$ per term before the radial factor. This proves the assertions of Section 35.14.

**NUMERICAL · Incidence enumeration.** The separate enumeration `code/eighth_patterns.py` produced the log `data/eighth-patterns.txt`. For six, seven and eight edges it found respectively zero, three and four types with exponent four before testing forced merges, allowing family permutations. There were three forced coincidences. With row pins, after allowing their identifications and restoring colors, the program found one structure of weight $-8$, two of weight $-4$, one of weight 4, one of weight $-1$ and three of weight 2, matching Section 35.15.

**PROVED · Verification method.** In each family enumerate the possible sets of unpinned positions and partition them recursively, placing the least remaining position into each possible block of size at least two. Each partition occurs once because the block containing the least remaining position is unique. Require $I=2r-6$, at least two missing entries in the first family, no more in the second than the first, and none in the third. Order tied families by their degree lists. One fixed partition per third-family degree list suffices by relabeling edges. Exclude every pair of positions linked in any two of the partitions. These are exactly the restrictions used in the search for candidate types.

To test the resulting group, place one column of zeros and ones for each unpinned vertex, with ones at its incident edges. Swap rows or columns and subtract integer multiples of one from another to clear a pivot row and column. If an entry is not divisible by the pivot, divide with remainder and move the nonzero remainder to the pivot. Its absolute value decreases, so the step terminates. Each operation has an integer inverse and preserves the isomorphism type of the quotient by the column span. A missing pivot gives an infinite group. On a diagonal matrix with all pivots present the least annihilating integer is the least common multiple of the absolute diagonal entries, by testing the individual coordinate generators. Compare exceptional types by all permutations of edge and family labels. Solve (221) by rational elimination to check forced equalities. After each allowed identification in Section 35.15 compute the automorphism count by all permutations of the edge labels, preserving the three colors, and compare the resulting full colored types by the least tuple in each orbit. The hand exhaustion above does not require these enumeration totals.

### 35.18. A uniform-weight test and a failed estimate

**PROVED · Test formulas.** Set all limiting cell weights to 1, retaining the systems and their multipliers in Section 35.15. Define
$$
        \ell_n(t_1,\ldots,t_k)=(n-\max_i t_i+\min_i t_i)_+ .
$$
It counts the integer translations putting all the arguments into $[n]_0$. For two distinct pin variables $h,j$ in $\mathcal B,\mathcal D$ put $j=h+8s$. Then the unnormalized sums in those cases are
$$
 \begin{aligned}
 B(n)&=\sum_s \ell_n(0,8s)\ell_n(0,2s),\\
 D_1(n)&=\sum_{s,d}\ell_n(0,8s,4s+2d,2s+2d)\ell_n(0,2s,d,d+s),\\
 D_2(n)&=\sum_s \ell_n(0,8s)\ell_n(0,2s)^2 .
 \end{aligned}
 \tag{242l}
$$
The column index shifts in $\mathcal B$ are $0,2s,s$. In $\mathcal D$ orientation 1 put $d=(Y_{26}-Y_{05})/2$ in integer coordinates. The free row in (242g) is then $h+4s+2d$ and the other moving row is $h+2s+2d$. The column index shifts are $0,2s,d,d+s$. In orientation 2 the free row and column have respective shifts $(0,-2s)$ and $(0,-s,-2s)$. These observations give the three formulas.

In $\mathcal C,\mathcal G$ use $h_1=h_0+4u-2v,\ h_2=h_0+4u+2v$. These are exactly the solutions of (242f), since $u=(h_1+h_2-2h_0)/8$ and $v=(h_2-h_1)/4$. Put $J=\ell_n(0,4u-2v,4u+2v)$. Then
$$
       C(n)=\sum_{u,v}J\ell_n(0,-u,v),\qquad
       G(n)=\sum_{u,v}J\ell_n(0,u)\ell_n(0,v).
 \tag{242m}
$$
Indeed the column shifts in (242d) are $0,-u,v$, and the two separate column shifts in (242e) are $u,v$. Restrict the $C(n)$ sum to $v=-2u$ or $v=2u$ for the identifications $h_0=h_2$ or $h_0=h_1$, respectively. Restrict the $G(n)$ sum to $v=2u$ for its single type of identification. All sums are finite after omitting zero summands, since $|8s|,|d|,|4u|,|4v|$ must be smaller than $n$ in their respective formulas.

**NUMERICAL.** With uniform weights the six integrals in the order $B,C_1,C_2,G,D_1,D_2$ gave
$$
          3/4,\quad 3/4,\quad 5/8,\quad 21/32,\quad 17/64,\quad 9/16 .
$$
In `code/eighth_uniform.py` the unnormalized counts in (242l)–(242m), including identifications, were checked by direct loops through $n=18$. On each residue modulo 24 we used the first six positive sizes to interpolate a polynomial of degree at most five for each raw count. The coefficients are obtained by summing, at each node $a$, its observed value times $\prod_{b\ne a}(x-b)/(a-b)$. This gives the prescribed values since each basis polynomial is one at its own node and zero at the others. All 384 checks on the next two sizes matched. We took the linear coefficient for seven-edge terms and the quadratic coefficient for eight-edge terms, since the respective normalizations are $n^{-7}$ and $n^{-8}$. After taking the weighted combination let $f(j)$ be that result at residue $j$. For every residue, $(f(j)-f(j+12))/2$ matched (242a)'s $L_8$ with $U_8=273/64,\ V_8=67/64$. The raw counts, residual classes and comparisons are in `data/eighth-uniform.txt`. The interpolation is only a finite check.

**PROVED · Removing lower orders from the permutation counts.** With $Y,L,\mathcal D$ as in Section 35.10, put $Z(n)=n(Y(n)-L(n))$. For $E$ the one-step backward shift define $\mathcal E=(1-E^{12})\mathcal D$. Then
$$
                  \mathcal E Z(n)=\mathcal E L_8(n)+O(1/n).
 \tag{242n}
$$
Indeed before the error $O(1/n)$, subtracting $L_8$ from $Z$ leaves a quartic with constant leading coefficient, a cubic term of period two, a quadratic and a linear term of period dividing four, and a constant-order term of period dividing twelve. This follows by expanding (129) through order six and using (217) and (242a). As in (238), all five shifts lower the quartic degree. Four of their lengths are even, three are divisible by four and one by twelve, so they kill all the stated terms. None kills the eighth-root frequencies.

**NUMERICAL · Failure at finite sizes.** The rational procedure of Section 35.10 applied to (242n) gave $[770.79353,770.80411]$ at 34 on the left and $-53.96909827$ rounded on the right. At 36 the values were $[-1561.26223,-1561.24737]$ and $-13.13466037$. The exact counts through 36 therefore do not resolve this term even to its sign in every residue. The log `data/eighth-counts36.txt` of `code/eighth_counts.py` records all weights, tests and forecasts.

**HEURISTIC · A third forecast.** The coefficient of the newest observation in $\mathcal E$ is one. Setting the error in (242n) to zero formally forecasts the next observation, just as in Section 35.10. Although the asymptotic error in the recovered log probability is one order smaller using (242n), the difference spans 24 sizes and the unknown error constant can be large. The arithmetic interval for this extrapolation does not bound its prediction error.

**PROVED · Stress test.** Keeping only the two squares of $\mathcal G$ would give sine coefficient $-G/2$ and even the wrong sign. Treating the two identifications of $\mathcal G$ as distinct would give an extra cosine coefficient $-G$. The first error is prevented by the seven-node cases in Section 35.14. The second is prevented by the half-turn, which preserves the colors and exchanges the two pins. This illustrates the limitation of using an intersection denominator in isolation.
