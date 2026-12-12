## 35. Oscillations of periods three, six and eight

**PROVED · Theorem.** For A322859 the least joint periods of the coefficients in (129) through orders one, two, three, four and five, respectively, are
$$
                    2,\qquad 2,\qquad 4,\qquad 4,\qquad 12 .
\tag{216}
$$
More precisely $c_4$ has period dividing 4, and for some function $b_4$ of period dividing 4,
$$
 \begin{aligned}
 c_5(n)=b_4(n)
 &+A_6\cos(\pi n/3)+B_6\,\sin(\pi n/3)/\sqrt3\\
 &+A_3\cos(2\pi n/3)-B_3\,\sin(2\pi n/3)/\sqrt3 .
 \end{aligned}
\tag{217}
$$
All four named amplitudes are strictly positive. They are given by the integrals in Section 35.7. In particular any nonzero linear recurrence with polynomial coefficients for $a(n)$ must have order at least eight. Sections 35.14–35.17 raise the bound to twelve by finding the next four frequencies at order six.

We give a way to check short periods without listing the expressions for the coefficients. A parameter reduces this question to sums of products of cell weights. Three partitions of the cells specify equalities of rows, columns and scores. After eliminating variables that can be solved for over the integers, only very small incidence systems can contribute a new period at the orders in question. For the factor of three, all contributing systems use six cells. The weights of the partitions matter, including their signs.

### 35.1. An analytic interpolation of the permanent

**PROVED.** Keep the finite optimizer $P$ of (26) fixed throughout this section. In the notation of Sections 8 to 10 put
$$
 \begin{aligned}
 P(t)&=J_n+t(P-J_n),\qquad Z(t)=P(t)+t\Delta,\\
 F_n(t)&=\mathbb E\big[e^{-t\mu}{\cal P}(Z(t))\big].
 \end{aligned}
\tag{218}
$$
Thus $F_n(0)=1$ and $F_n(1)=P_n e^{-nV_n}$ by (34). For each fixed $n$ the function is entire by the absolutely convergent exponential series, uniform in the angles on compact sets of $t$. We will use three facts.

* On the real interval $0\le t\le1$, $F_n(t)$ has uniform expansions in inverse powers of $n$ through every fixed order, with periodic coefficients and a strictly positive leading coefficient $F^{[0]}(t)$ independent of residue.
* The coefficients are analytic near this interval. At $t=0$ taking a fixed Taylor coefficient commutes with the expansion.
* The same conclusions hold for $\log F_n(t)$ for all large $n$, with leading coefficient $\log F^{[0]}(t)$.

Define $H_t$ by using $P(t)$ in the coordinate matrix $H$ of Section 10. Denote the corresponding inverse on $\mathcal U$ by $Q_t$. Use $t E$ for the random perturbation, so that
$$
 \ell_t=t\ell,\qquad D_t=t^2 E^\top Q_t E .
$$
For real $t\in[0,1]$ the scaled entries of $P(t)$ have common positive lower and finite upper bounds and the operator norm gap is uniform since $P(t)-J_n=t(P-J_n)$. Let $w_0=(\mathbf1,\mathbf1)/\sqrt{2n}$. On $\mathcal U$ we have
$$
 H_t=tH+(1-t)(I+w_0 w_0^\top),
$$
because the off-diagonal blocks $J_n$ at $t=0$ annihilate pairs of zero sums and act as the identity on $w_0$. Thus $H_t\ge tH$ as quadratic forms there. In particular
$$
 t^2\|E^\top w\|_2^2\le\alpha t^2 w^*H w\le\alpha w^*H_t w
 \qquad(w\in\mathcal U),
$$
so $D_t$ retains the bound $\|D_t\|\le\alpha<1/2$. Its trace is bounded and its diagonal is $O(1/n)$ by the same column bounds on $E$ as in Section 10.3.

For the moment estimate (39) the loss term for unit vectors is now
$$
 L_t=\sum_{ij}P(t)_{ij}(1-\operatorname{Re} z_{ij})\ge t L,
$$
while the coefficients of $\xi_s$ are $t d_s$, with $L,d_s$ as in Section 9.3. Hence their squared sum is at most $2\alpha L_t$. The net of that section still suffices after recording the two numbers $L/n$ and $n^{-1}\sum (J_n)_{ij}(1-\operatorname{Re}z_{ij})$ at a fixed mesh of size $\epsilon$. Both are in $[0,2]$. Take actual representatives as there. This changes the objective by $O(\epsilon n)$ and multiplies the number of descriptions by at most a constant depending on $\epsilon$. This proves (39) uniformly for the new integrand. Thus the part on $d>\delta$, for any fixed $\delta>0$ and $d$ as in Section 10.1 before multiplication by $t$, is exponentially small in absolute mean.

On $d\le\delta$, (41)–(43) apply with $H_t,Q_t,t\ell,t\mu$. Indeed the base gap, entry bounds and derivative estimates are uniform. The absolute row and column sums of $Z(t)$ are bounded by 2 since $Z(t)=(1-t)J_n+t Z$. As in (44) the term of trace length two contributes $-t^2\|P\|_F^2$ to the trace difference, since the random perturbation has entries $t p_{ij}\xi_{2j-i}$. Thus the deterministic leading factor to use is
$$
 C_n(t)=\frac{\exp(-t^2\|P\|_F^2/2)}
 {\sqrt{\det(I-t^2 B_0^\top B_0)\det(I-D_t)}} ,
 \qquad B_0=P-J_n .
\tag{219}
$$
The estimates (45)–(48) apply with $D_t$. All error bounds are uniform in real $t$ since the column bounds, operator norms and strict margins in those estimates are uniform. Section 11.1 gives a common limit of (219) along all residues for each $t$. In (50) replace $K$ by $tK$, $E$ by $tE$, and in the other traces use $t B_0$. The same geometric bounds show the limits are bounded above and away from zero. This proves the asserted leading term.

For the higher powers apply Sections 26.3 to 26.5. We specify the changes to check uniformity and the form of the resulting sums. The deterministic matrix $K_0$ for the base is multiplied by $t$. Its eigenvalue bounds stay uniform on adding identity. Hence so do all kernel estimates in (131)–(134), which already include multiplication of the kernel by a real number in $[0,1]$. For $I-D_t$ the same conclusion follows from the product rule and the common norm bound on $D_t$. In detail, the leading kernels and each fixed number of derivatives obtained by these products are bounded uniformly, as the internal intervals have bounded length and the moving cuts are unchanged. The geometric series estimate in (132) uses a common contraction for this family. The derivative recursion (133), residual multiplication and integration in (134) thus use only uniform bounds. This gives expansions of the inverse matrices, $D_t$, $J(t)=(I-D_t)^{-1}-I$ and (219).

For (88) use the original restrictions, and for (89) multiply the first sum by $t^2$ and use $(I+tK_0)^{-1}$ and $t\Delta$ in the second. The proof of that estimate uses only the common $O(1/n)$ entry bounds of the inverse minus identity and of $P$. We need a uniform probability bound for each $t$, so the intersection event can depend on $t$. With these restrictions the two small exponents in Section 26.4 use $t\mu,D_t$ and the initial term $t^2\|P\|_F^2/2$ in the determinant exponent. In the latter estimate the two-perturbation trace of $t\Delta$ cancels that initial term up to (89). Every other estimate there uses the uniform operator and entry bounds just verified. In particular the polynomial iteration uses $Q_t$ and the residual of $Z(t)$. Each polynomial at fixed accuracy contains a bounded number of sums and products, with the same types of scaled kernels as before and extra powers of $t$. The moment identity (94) uses $D_t,J(t)$ in the Gaussian calculation and the same angle distribution. The bounded trace, diagonal estimates, moment margin and polynomial growth bounds used in Section 26.5 are all uniform. Thus (136) holds with left side $F_n(t)/C_n(t)$ and these substitutions. The finite sums with their cuts and periods independent of $t$ give uniform expansions by the proof there. In that argument any positive powers vanish for each $t$ by boundedness. This proves the first fact.

**PROVED · Bounded complex neighborhoods.** To apply Section 29.2 we check boundedness in disks about the real interval. Write $t=t_0+z$, $0\le t_0\le1$. On $d>\delta$ use the scaling bound (38) at $Z(t)$. The real part in the maximization changes by at most $C n|z|$ from its value at $t_0$ because the absolute sum of the entries of $Z-J_n$ is $O(n)$. Also $|\mu|\le3n$. The proof of (39) therefore gives a moment bound $\exp(O(n|z|)+o(n))$ on the whole space. By Hölder and (37) the exceptional part is still exponentially small on a sufficiently small disk for fixed $\delta$.

On $d\le\delta$, the contraction and expansion (41)–(43) remain valid for all sufficiently small $\delta,|z|$ with common constants. To see this, $H_t$ on $\mathcal U$ differs from $H_{t_0}$ by $O(|z|)$ in operator norm, hence has the required lower bound on norms of images of unit vectors. The inverse difference formula gives $\|Q_t-Q_{t_0}\|=O(|z|)$. The row estimates for the inverse in Section 10.1 use only the entry bounds and this lower bound, and $P(t)-J_n$ still has a norm gap. Thus all estimates through (43) hold with ordinary transposes. The absolute value of its random exponential is at most
$$
 \exp\!\left(\tfrac12 \xi^*\big[D_{t_0}
               +C(|z|+\delta)E^\top E\big]\xi\right).
$$
Indeed $|\ell^\top(t^2 Q_t-t_0^2 Q_{t_0})\ell|\le C|z|\|\ell\|_2^2$, and $\|\ell\|_2^2=\xi^*E^\top E\xi$. The real matrix in brackets has bounded trace and norm strictly below $1/2$ by taking $\delta$ and then the disk radius small enough. Equation (45) gives bounded mean, and the other factor in (43) is uniformly bounded by the trace estimates of Section 8. The bound on the disks follows.

Apply the analytic comparison lemma of Section 29.2. Its proof gives uniform convergence to the leading coefficient on smaller disks. This limit is positive at each real center. On shrinking a disk further we may use the series of the log about this positive value for both $F_n$ and its limit, since both are within half that value of the center value for all large $n$. On the real interval $F_n$ is real by conjugation of the angles, hence positive for all large $n$ by uniform convergence there. The real log expansion follows by its convergent series with a geometric remainder. The same comparison lemma or substitution into the locally convergent log series proves the second and third facts. No assertion of convergence of a Taylor series about zero all the way to 1 is required.

### 35.2. Three partitions and the power of a sum

**PROVED · Exact Taylor coefficients.** Fix a degree $R$ and take $n\ge R$. We compute $[t^R]F_n(t)$ using $R$ labeled positions, called edges below. Use
$$
 \kappa_l=(-1)^{l-1}(l-1)!\quad(l\ge1),\qquad
 f_n(k)=n^k/(n)_k .
$$
Each edge $a$ uses a cell $(i_a,j_a)$ and is of one of two kinds. An ordinary edge carries $(B_0)_{i_a j_a}$, and a random edge carries $p_{i_a j_a}$ with the additional variable $\xi_{2j_a-i_a}$ before averaging. Partition all edges into row blocks, and independently into column blocks. Also partition the random edges into score blocks of sizes at least two. In each of the three partitions multiply by $\kappa_l$ for every block of size $l$. All variables in a given block must agree in the coordinate named by that partition. Different blocks may take equal values. Give each ordinary edge a private score, determined by its cell, without a partition weight. Discard terms with an ordinary edge alone in its row block or alone in its column block. Let $h$ be the number of random edges alone in **both** their row and column blocks. The additional scalar weight of these data is
$$
 \frac{1}{R!}\sum_{i=0}^h(-1)^{h-i}\binom hi f_n(R-h+i).
\tag{220}
$$
Multiply all weights, sum over the allowed cells, then over the partitions and edge kinds.

To verify this rule, first expand the permanent about $J_n$ as in Section 8.1. The $k$ selected edges must have distinct rows and distinct columns. In ordered positions they contribute the multiplier $f_n(k)/k!$. The factor $e^{-t\mu}$ adds $R-k$ unselected random edges with multiplier $(-1)^{R-k}/(R-k)!$, since $\mu=\sum_{ij}p_{ij}\xi_{2j-i}$. Choosing which $k$ positions are selected and using $1/R!$ accounts for both factorials.

Impose distinctness of the selected rows by summing over their partitions with weights $\kappa_l$. For a fixed assignment of the row values, the sum over compatible partitions factors over sets of equal values. On a set of size $m$ it equals the sum of the signs of permutations of these $m$ elements, since each block of size $l$ may be ordered as a cycle in $(l-1)!$ ways, with sign $(-1)^{l-1}$ by splitting into transpositions. For $m>1$ composition with a fixed transposition pairs opposite signs, and for $m=1$ the sum is 1. This is exactly the required indicator. Apply the same rule to the columns. Extend both partitions by singletons on all unselected positions. An ordinary edge with a singleton in either partition gives zero upon summing that variable, because the corresponding row or column sum of $B_0$ is zero and the private score adds no restriction.

By the moment rule of Section 9.1,
$$
 \log\mathbb E e^{z\xi}=-z+\log(1+z)=\sum_{l\ge2}\kappa_l z^l/l! .
$$
Exponentiation shows that a moment of $m$ labeled occurrences is the sum of products of $\kappa_l$ over their partitions with no singletons. Indeed, ordering block sizes and then distributing the $m$ labels gives the factor $m!/\prod l!$, and the factorial in the exponential removes the order of the blocks. Independence gives the stated score partitions with equality required inside each block. Finally every edge in a nonsingleton row or column block must be selected and all ordinary edges must be selected. Only the $h$ indicated random edges admit both choices. Summing those choices gives (220).

**PROVED · Factorial powers.** For fixed $k$ the coefficient of $n^{-\ell}$ in $f_n(k)$ is a polynomial in $k$ of degree $2\ell$ with leading coefficient $1/(2^\ell\ell!)$. In fact
$$
 \log f_n(k)=\sum_{j\ge1}\frac{1}{j n^j}\sum_{i=0}^{k-1}i^j ,
$$
convergent for $n>k$. The inner sum is polynomial of degree $j+1$ with leading coefficient $1/(j+1)$, by summing $(i+1)^{j+1}-i^{j+1}$ and solving by induction starting from $\sum 1=k$. Upon exponentiating, only $\ell$ copies of the term with $j=1$ can reach degree $2\ell$. A forward difference reduces polynomial degree by one and multiplies the leading coefficient by the old degree, by binomial expansion. Thus (220) vanishes at that order when $h>2\ell$, and for $h=2\ell$ it gives exactly $h!/(R!2^\ell\ell!)$ independently of $R-h$.

**PROVED · Lattice description.** Each row, column and score block is a vertex, with the private scores included. On an edge the three corresponding coordinates satisfy
$$
                  X+S=Y,\qquad X=i,\quad Y=2j .
\tag{221}
$$
Let $m$ be the dimension of the real solution space of these homogeneous equations and $\Lambda$ its lattice of integer solutions, of rank $m$ by the integer elimination in Section 28.2. The only range restrictions needed are $0\le X<n$, $0\le Y<2n$, with $Y$ even. In a basis of $\Lambda$ the ranges give a bounded multiple of $[-n,n]^m$, since all scores are determined by their incident coordinates. The congruence and all residue tests for the weights can be assigned by splitting the lattice into cosets of $2\Lambda$.

Each edge has a factor $1/n$, then a scaled weight $g_n(i,j)=np_{ij}$ for a random edge or $g_n(i,j)-1$ for an ordinary edge. By Section 26.2 on the unshifted grid these have expansions on the unit panels in $X/n,Y/n,S/n$ with residues modulo 2. The leading factors are $g_*(X/n,Y/(2n))$ and this function minus 1. Their internal joins are continuous. A fixed Taylor degree and an order $\ell$ of (220) consequently give a sum normalized by $n^{-m}$ with an outside multiplier
$$
                n^{-j_0},\qquad j_0=R+\ell-m .
\tag{222}
$$
The linear tests in the normalized sum are all cuts on single vertex coordinates at integer multiples of $n$. This includes any separate panel endpoint values. The leading factors are products of the continuous one-variable factors of the optimizer, or sums with constants. Section 28.1 therefore permits marking all internal joins of the leading integrand. Its unmarked cuts are just the row and column box faces.

We give a power bound that also works after fixing some of the coordinates. Call a coordinate fixed at a specified level a pin. Only independent pin lists on the real solution space are considered. A list of $p$ such pins leaves dimension $m-p$. First merge two vertices in the same family if their coordinates agree on the entire homogeneous solution space. This identifies the two solution lattices bijectively, since copying back a merged coordinate preserves integer values. No independent list can pin the same merged variable twice. Two different triples after merging cannot share two vertices, because their third coordinates would then agree by (221). Edge multiplicities are still counted in $R$.

Take any $r$ edges independent as equations even after restricting their coefficient rows to unpinned variables. Use $I$ for the number of different unpinned vertices they touch. Their unpinned solution dimension in these variables is $I-r$. Then
$$
                  j_0+p=R+\ell-(m-p)\ \ge\ 2r-I.
\tag{223}
$$
In particular $j_0\ge0$ by taking no edges and no pins. To see (223), start with the chosen edges. Add the remaining edges of each component they meet, in an order such that each newly added edge touches an earlier vertex. Components are defined by chains of shared vertices. Each added edge increases the dimension by at most one. If it introduces any new unpinned variables, it introduces at most two, and (221) solves for one of them. With none it cannot increase dimension. Equality in the bound of one requires two new unpinned vertices.

In a component of $R'$ entirely new edges the first one gives dimension at most two, so altogether the dimension is at most $R'+1$. To attain this upper bound the first edge must have three unpinned vertices and every subsequent edge two new unpinned vertices. The resulting $2R'+1$ vertices have total degree $3R'$, so at least $R'+2$ have degree one by summing degrees. A degree-one vertex after merging was also a singleton before merging. An edge with two such vertices must be a random edge counted in $h$, since ordinary edges have nonsingleton row and column blocks and random edges have nonsingleton score blocks. Three degree-one vertices on one edge are impossible. Hence $R'\ge2$, and at least two edges of this component are counted in $h$. The number of components attaining that extra dimension is thus at most $h/2\le\ell$. This proves (223).

At equality in (223) all $h=2\ell$ edges of this kind are used in the components attaining the extra dimension, two per such component. There can be no additional edges attached to the chosen ones. The last attached edge would have had to introduce two new unpinned vertices, both of final degree one, requiring another edge in $h$. Also no component separate from the chosen ones can contain any pin. Indeed without pins its dimension is at most $R'+1$, and equality in this last bound already requires two edges in $h$. Otherwise a pin lowers the dimension from at most $R'$ by at least one, since translating all coordinates of its family, with a compensating translation as in (221), varies its value. Either way a pin precludes equality in the total bound. Components before and after merging cannot be joined by the merging operation, because one can translate the variables of different components independently.

Finally at equality no merging was needed within the components consisting of the chosen edges alone. In those components the equations after merging are independent, so the same rows before merging were independent too, since a linear dependence would persist. A genuine merge would then lower the dimension, contrary to the bijection of solution spaces. These observations allow us to calculate the weights of the exceptional components in the original partitions.

### 35.3. A period test using simultaneous translations

**PROVED · Lemma.** On a full lattice in its real span, sum a piecewise smooth function of $z/n$ with the normalization $n^{-m}$, where $m$ is the lattice dimension. Use a coset with rational offset, and finitely many tests
$$
                    A_i z\ \lessgtr\ n b_i+c_i
$$
with rational data in lattice coordinates. As in Section 27.1 take smooth extensions to the required finite orders and bounded domains in scaled coordinates. A test can be marked when its smooth weight vanishes on the limiting plane. Fix a positive integer $D$ and work on one residue of $n$ modulo $D$. A list of tests admits a translation if there is a single lattice vector $l$ such that
$$
                   A_i l=D b_i
           \quad\text{for every test in the list}.
\tag{224}
$$
If every independent list of fewer than $p$ tests and every independent list of $p$ unmarked tests admit a translation, then the sum has an expansion through order $p$ with period dividing $D$ and error $O(n^{-p-1})$. We use this with $p$ a nonnegative integer. For $p=0$ the leading assertion is just the Riemann limit and the boundary-box error $O(1/n)$.

For the proof, first an expansion through each fixed order with *some* period exists. Section 26.1 proves this by eliminating one grid variable at a time. Fixed rational offsets in a test or in the lattice add only fixed rational offsets to the affine bounds on the last coordinate. On splitting residues to fix rounding, comparing two such bounds again gives a rational test with an offset, and a shifted endpoint in a smooth factor is expanded by Taylor's formula. Thus the same finite elimination applies. In the applications with initial offsets zero this is exactly the unshifted conclusion of that section.

Argue by induction on $p$, with arbitrary offsets allowed. Compare $n$ and $n+D$ as in (141). Common-site Taylor terms at order $i\ge1$ can use the full old domain to accuracy $p-i$, subtracting the old-only layers. The full sums have the required periods by the induction hypothesis without marks. Partition all changes by the first failed test, using the same ordered list on both sizes. In a changed test the linear form lies in a bounded interval around $n b_i+c_i$, and the sites have total normalized weight $O(1/n)$ by the boundary-box count. At $p=1$ any marked changing test has contribution $O(n^{-2})$ by vanishing on the limiting plane. Identically constant tests are evaluated for large $n$ before doing this.

In the other cases take the changing test $i$ and a translation $l$ in (224) for this test alone. The possible differences $A_i z-n b_i$ between the two right sides, including the endpoints when appropriate, form a fixed finite list on the chosen residue. Indeed $z\mapsto z+l$ maps the entire coset to itself and the values of the form on it have a fixed rational spacing. On a nonempty individual layer, write
$$
                  z=n l/D+z_0+w,\qquad w\in L_i ,
$$
where $L_i$ is the original lattice intersected with $\ker A_i$, of dimension $m-1$. The fixed offset $z_0$ is obtained from one solution on that residue, then all sizes are covered by translating. A basis is given by the integer elimination of Section 27.1 after clearing denominators and dividing out the gcd of the row. Every other test now has velocity $b_j-A_j l/D$ in the variable $w$. A list of its projected forms is independent exactly when the old forms together with $A_i$ are independent. For such a list subtract $l$ from a simultaneous translation for the combined old list to obtain a translation in $L_i$ with precisely the required projected velocities. This is why denominators need not accumulate through successive eliminations.

Each layer contributes an outside $1/n$. Taylor expansion after substitution treats the fixed offset and the change of scale from $n$ to $n+D$. For an unmarked changing test the leading restriction still vanishes on the projected marked planes and the induction applies through order $p-1$. For a marked changing test the leading restriction is zero. The Taylor corrections in both cases need at most order $p-2$, so all necessary projections have translations even without marks. The same reasoning covers subtractions of the old-only layers from the common-site expansion. Thus the difference through order $p$ has coefficients fixed on the chosen residue. All coefficients of the original sum below order $p$ already have this property by induction. As in Section 27.1 the only possible remaining variation at order $p$ of the difference is an increment of a periodic coefficient of the original sum under $n\mapsto n+D$. A constant increment around a finite cycle is zero. This proves the lemma.

**PROVED · Consequence for (221).** We can use (224) on each coset of $2\Lambda$ by the following sufficient condition. For a list of pinned vertex coordinates, allow arbitrary integer values at the pins and solve all of (221) over the rationals. If the solutions can always be chosen with denominators dividing $q$, then for the integer velocities of the cuts we may take $D=2q$. Indeed multiply the solution for those velocities by $2q$ to get a vector of $2\Lambda$. In our applications $D$ is even, so the coefficient data depending on residues modulo 2 are unchanged as well.

### 35.4. The small incidence systems

**PROVED · Reduction.** Consider any independent list of $p$ pins for a term of (222) with $j_0+p\le5$. We prove that $q=6$ always suffices in Section 35.3. In fact $q=2$ suffices except for the cases specified below, all at $j_0+p=5$.

After the merging in Section 35.2 take a maximal independent set of the homogeneous equations (221). Their coefficient rows are independent after deleting the pinned columns. Otherwise a nonzero combination would be supported on the pins. As a linear form on the original homogeneous solution space it vanishes, contradicting independence of the pin list there. If an unpinned coordinate occurs in just one of the remaining equations, remove that equation. Such equations can be solved in reverse order using their private coordinate with coefficient $1$ or $-1$, putting zero in unused coordinates whenever needed. No new denominator is introduced. Dropped dependent equations hold automatically since the original system is homogeneous and they are linear combinations of the chosen ones.

Let $r$ be the number of equations left after these removals. At $r=0$ there is nothing more to solve. Otherwise let $I_1,I_2,I_3$ count the unpinned vertices still occurring, according to the three families, and let $I=I_1+I_2+I_3$. We refer to an occurrence of a pinned vertex in one of these $r$ edges as a missing entry in its family. Count occurrences even when two involve the same pin. Each unpinned vertex counted in $I$ occurs at least twice. Write
$$
 \delta_i=r-2I_i,\qquad \delta=\delta_1+\delta_2+\delta_3 .
$$
In each family $\delta_i$ counts the missing entries plus the sum of degree minus two over the unpinned vertices. Thus $\delta_i\ge0$ and $\delta_i\equiv r\bmod 2$. Since $I\ge r$ by independence, and by (223),
$$
                0\le\delta\le\min(r,10-r),\qquad
                2r-I=(r+\delta)/2\le j_0+p .
\tag{225}
$$

We give two tests for the remaining system. First, if missing entries occur in at most two families, at most once in each, integral solutions exist by taking all vertices constant within a family. The relation $X+S=Y$ allows any two of these constants to be prescribed as integers.

Second, index the $r$ edges by $a$ and take the abelian group with generators $e_a$, with the relation $\sum_{a\ni v} e_a=0$ at every unpinned vertex $v$ in the system. This is the quotient of $\mathbb Z^r$ by the integer span of the unpinned columns of the equations, since each column has constant sign. The group is finite. Indeed a nonsingular square minor exists by the row rank, and multiplying by its determinant takes every integer vector into the span by the integer cofactor formula. If $q$ kills this group, the same statement holds with $q$ in place of the determinant. Apply this to the integer right sides after prescribing the pins and divide by $q$ to solve with denominators dividing $q$.

A pair relation $e_a+e_b=0$ joins the generators by a link and makes their signs opposite. If only pair relations and equations $e_a=0$ remain, finiteness implies that 2 kills the group. For in each component of links propagation from one root gives all values up to sign. An odd cycle forces twice the root to be zero, a zero relation kills the root, and otherwise consistent signs give a free integer generator, impossible here. In a graph formed by links of just two families, each family consists of disjoint pairs. Every cycle alternates families and is even. Before any other relations such a graph gives one free integer generator per component. If the only further relation is a sum of three generators, finiteness forces a single component, since one linear relation on two or more free generators would leave positive real dimension. On one component the coefficient of the relation is $\pm1$ or $\pm3$. The latter requires that all three signs be equal.

**PROVED · Exhaustion of the cases.** We list them using (225), with the family order permuted freely. This relabeling is valid for the group test since a whole column sign does not affect its integer span.

* At $r=10$ there are only pairs. The case $r=9$ would need $\delta\ge3$ by parity, impossible. At $r=8$ at most one family has positive $\delta_i$, and it is at most 2. With at most one missing entry use constants. With two missing entries only pairs remain.
* At $r=7$ each $\delta_i=1$. If all three families have a missing entry only pairs remain, and otherwise use constants. At $r=6$ and $\delta\le2$ the argument at $r=8$ applies.
* At $r=6$ and $(\delta_i)=(4,0,0)$ the last two families give two perfect matchings on the edges. There is no repeated link because two different triples cannot share two vertices. Their union is therefore a single alternating cycle of length six, since any cycle has length at least four. The first family has one unpinned vertex with at most three incident edges, using distinct vertices in the second family. The group from the cycle has one free generator with alternating signs. The last relation has nonzero coefficient by finiteness. Only a coefficient of magnitude three requires more than denominator 2. This case uses exactly three edges of the same sign at the unpinned vertex. The other three edges have pins in the first family. We call this the hexagon case.
* At $r=6$ and $(\delta_i)=(2,2,0)$, use constants unless one of the first two families, say the first, has two missing entries. It then has two unpinned pairs. The third family has three pairs and implies $\sum_a e_a=0$. If the second family also has two missing entries we have only pairs. If it has one, its unpinned vertices have degrees three and two. Given the pair and the total sum relation, the triple relation is equivalent to killing the generator of the missing entry. This suffices by the pair test. With no missing entry its two vertices both have degree three since each can use at most three distinct third-family vertices. Their two relations reduce to one using the total sum. The five links of the first and third families must form a single component by the free generator test, hence a path on six edges viewed as generators. Indeed degrees in the link graph are at most two and the two missing first-family entries are its two ends. Only the case in which one triple uses all three alternating generators requires denominator 3. We call this the path case.
* At $r=5$ the possibilities are $(1,1,1)$ and $(3,1,1)$. For the former use the argument at $r=7$. For the latter at least one of the last two families has a missing entry, since otherwise those two families would have only $2\cdot2=4$ distinct pairs of vertices for five different triples. If one has no missing entry, then it has a pair and a triple, and the other has two pairs and one missing entry. The first family has a single unpinned vertex of degree at most two because it must use distinct vertices in the family having no missing entry. The triple relation, given the pair of its family, imposes the total sum zero. This is equivalent to killing the generator of the missing entry in the family with two pairs. The pair test suffices. If both of the last two families have one missing entry, each gives two pairs. The single unpinned vertex of the first family has degree at most three by the number of available vertices in either of the other families. A degree-three relation leaves at most denominator 3 by the free generator test. In this last possibility all three families include pins.
* For $r=4$, a vertex of degree at least three requires at least three different vertices in each other family. Each of those families must then have $\delta_i\ge2$, since $\delta_i=0$ would mean two pairs. The family of the high degree also has $\delta_i\ge2$, contradicting (225). For $r=3$ a vertex of degree three would require three missing entries in each other family, also impossible. Smaller cases have no degree above two.

Consequently $q=6$ works throughout, and the possible need for denominator 3 occurs only at equality $2r-I=5$ in (225). When only unmarked cuts are being used, the $r=5$ possibility with pins of all three families is excluded since there are no score box cuts. For the same reason the pinned family in either six-edge exception must be rows or columns.

**PROVED · Consequences for a Taylor coefficient.** In (222) we need only $\ell$ with $j_0\le5$, a finite set for fixed $R$. The omitted tail can be made $O(n^{-6})$ by expanding (220) past $5+m$ since the normalized sum is bounded. At orders through four, Section 35.3 applies with $D=4$. Through order five it always applies with $D=12$. It still applies with $D=4$ except possibly to the leading integrand of a normalized sum with an exceptional list of $5-j_0$ unmarked cuts. Indeed any additional power from the weight expansion reduces the number of required cuts by at least one. Apply (223) at equality. The exceptional part then consists of the six edges just identified, with no attachments or merges, and separate components with no pins. All six edges are random, since every score in them is repeated. None is counted in $h$, since in the unpinned coordinate family every vertex is repeated.

### 35.5. The six-cell sums and their multiplicities

**PROVED · Coordinates.** Orient the cells so the pinned family is first. Write its coordinate as $X=A i$, the other as $Y=B j$, and set $S=Y-X$. Here $A=1,B=2$ for row pins and $A=2,B=1$ for column pins, in which case the new score is the negative of the old one. Use $G=g_*$ or $G=g_*^\top$ accordingly, with $G(x,y)$ evaluated in unit board coordinates $(i/n,j/n)$. In this section $A,B$ denote integers.

In the hexagon, index the three alternating edges at the common first-coordinate vertex $c$ by $i=0,1,2$ cyclically. Write $j_i$ for their second-coordinate indices. Their scores are $B j_i-A c$. The other edge at $j_i$ has first index $h_i$ and the same score as the alternating edge at $j_{i+1}$, choosing the cyclic order accordingly. Thus
$$
 B(j_{i+1}-j_i)=A(c-h_i),\qquad c=(h_0+h_1+h_2)/3 .
\tag{226}
$$
Either all three $h_i$ are different variables, or two are identified. If all three were the same variable then $c=h_i$ would be forced and the vertices would have been merged. Write $H_3$ for the first case and $H_2$ for the second. In $H_2$ take $h_0=h_1$ by cyclic rotation. Equal numerical values of distinct variables are always allowed. The $p$ distinct variables among the $h_i$, together with $j_0$ as a column index in (226), are the $p+1$ free parameters, with $p=3,2$ respectively. Here the column notation $j_0$ is separate from the power in (222).

In the path, the links in the perfect matching give three pairs. If the two vertices of degree three are in the second coordinate, call the case $V$. The pairs of cells, indexed by $i=0,1,2$, are
$$
              (h_i,j),\quad(h_{i+1},j+t')
                   \quad\text{with equal scores in each pair}.
$$
If the two vertices of degree three are scores, call the case $W$. Now the pairs are
$$
             (h_i,j+i t'),\quad (h_{i+1},j+i t') .
$$
The first entries of the three pairs have a common score, and the second entries have a different score variable in common. In both cases
$$
       h_i=h_0+i(h_3-h_0)/3,\qquad B t'=A(h_3-h_0)/3.
\tag{227}
$$
To check the indexing, traverse the path starting at a missing first-family entry. A perfect-matching link and then a first-family link alternate, ending on a perfect-matching link. The two degree-three vertices alternate along all six positions. In $V$ the common score of each pair enforces the same first-index increment $B t'/A$. In $W$ subtracting the two common scores gives a constant first-index increment, so the second indices of successive pairs differ by this increment times $A/B$. This proves both forms. The two missing entries cannot be the same vertex since this would force all $h_i$ equal. There are $p=2$ free first-index parameters $h_0,h_3$ and one free second-index parameter $j$.

In all four cases every variable is required to be a legal index. The first-index box restrictions on $c$ or the inner path vertices are automatic by the convex averages in (226)–(227). For the $p$ free first indices, now denoted by $x_1,\ldots,x_p$ in **integer** units, the exact lattice condition is
$$
 \begin{aligned}
 x_i&=r'+B q_i,\qquad 0\le r'<B,\\
 \sum_{i=1}^p m_i q_i&\equiv0\pmod 3,\qquad
 (m_i)=
 \begin{cases}(1,1,1)&p=3,\\(2,1)&p=2.\end{cases}
 \end{aligned}
\tag{228}
$$
The repeated vertex is first in $H_2$. The free second index can be any integer subject to its box and those of its translates. Indeed in (226) every $h_i$ must agree with $c$ modulo $B$ by coprimality. Their weighted mean must have that same residue, giving (228) and its converse. In (227) the difference of the endpoints must be a multiple of $3B$, precisely the two-variable rule. This shows that each displayed parameterization counts every assignment once.

**PROVED · Counting the partitions.** For each of the four cases define the cell sum to be $n^{-6}$ times the sum of the product of its six $G$ values, over the indices just specified. Its dimension is $p+1$, hence its leading power is $n^{p-5}$. We need the coefficient $p$ orders further in its normalized sum. For one choice of pinned family the combination of the four sums, using their case names, is
$$
                   \tfrac23 H_3-2 H_2-2 V-2 W .
\tag{229}
$$
Here $V,W$ are names of sums only. To verify this, label the six positions in all orders and divide by $6!$. Two labelings give the same partitions just when they differ by a permutation of the positions preserving the colored block structure. Such permutations act freely on the labelings, so the remaining factor is the reciprocal of their number. In $H_3$ an alternating edge at the degree-three vertex can be sent to any of the three such edges. Once its image is fixed, following the second-coordinate and score links in their prescribed order forces all other images. These are the three cyclic rotations. In $H_2$ the single unrepeated outer position also has to be preserved, leaving only the identity. In each path case either endpoint can be chosen as starting point, and the image of the rest is forced. Reversal preserves the two alternating edge families of the link graph and interchanges the two triples, so the number is two. The block factors are $(-1)^6\cdot2=2$ for $H_3$, $-2$ for $H_2$, and $(-1)^5\cdot2^2=-4$ in each path. This gives (229).

**PROVED · Other components and the log.** In the next three paragraphs write $L(n)$ for the coefficient at $n^{-5}$ in (229) added over both orientations, considered up to addition of a function of period dividing 4. Section 35.3 ensures the expansions exist. The only possible exceptional lists on any one of these components use precisely the $p$ free first indices. In the hexagon the unpinned high-degree vertex is forced by its degree, and the other two families have no triple. In the paths the two singleton first indices must be pinned, since otherwise their equations would be removed by the private-coordinate step. The case with three pins cannot occur for a path since its dimension is three and the exception requires one further free variable. These facts also follow directly from the cases of Section 35.4.

For any degree $R$, the coefficient at order five in $[t^R]F_n(t)$, modulo period 4, is
$$
                        L(n)\,[t^{R-6}]F^{[0]}(t)
\tag{230}
$$
with negative Taylor degrees read as zero. Indeed at equality in (223), all components other than the indicated one have no pins and together give precisely a term of power zero. Its value at order zero is its leading lattice integral. A higher coefficient of that term would require fewer than $p$ orders from the exceptional component. Such products have period dividing 4 through the required order. More explicitly, each separate group of remaining components satisfies (222)–(225) on its own with the same $\ell,h$, hence has coefficients of period dividing 4 through order four. The exceptional component starts at order $5-p\ge2$. Its own subleading integrands cannot affect the exceptional contribution by the strict inequality in the power bound for those terms. Thus the only required integrand there is the product of the six $G$ values in (229).

Conversely every zero-power term on the remaining $R-6$ positions can be adjoined. The condition $h=2\ell$ follows for it from equality in (223) with no chosen edges and no pins. Its multiplier in (220) apart from the factorial is unchanged on adjoining the six positions by the forward-difference calculation. Choosing those positions gives $\binom R6/R!=1/(6!(R-6)!)$. No term is counted twice, because a second such component has positive order and cannot occur among the remaining zero-power terms. The leading coefficient from the remaining positions is exactly $[t^{R-6}]F^{[0]}(t)$ by Section 35.1. This proves (230).

Each periodic coefficient of the expansion of $F_n(t)$ has some finite period independent of $t$ by Section 35.1. Refine it by 12. The period-4 conclusions through order four and the period-12 conclusion through order five hold for every Taylor coefficient at zero, so they hold at $t=1$ by the analytic comparison of Sections 27.2 and 29.2. For the order-five coefficient take the difference between $n+4$ and $n$ in (230), which removes the unspecified period-4 part. Analytic continuation gives the same difference of $t^6 F^{[0]}(t)L(n)$ for every real $0\le t\le1$. Taking the log divides that order-five term by $F^{[0]}(t)$ and adds only products of lower-order coefficients divided by powers of $F^{[0]}(t)$, all of period dividing 4. Set $t=1$. Adding $nV_n$ introduces only period 2 by Section 26.2. This identifies the part of $c_5$ in (217) beyond period 4 with $L(n)$.

### 35.6. Reducing to corner values

**PROVED · A comparison of sums.** In a normalized sum with (228) and the free second index, scale all $p+1$ parameters by $1/n$. The common first-coordinate tests are membership in $[0,1)^p$. Write $F(x)$, $0\le x_i\le1$, for the integral of the limiting product in the remaining unit second coordinate $y$, subject to all its translated box tests. Here and in this subsection $x$ denotes the **scaled** parameters, and evaluation at a first-coordinate endpoint means the value on the board from inside. Define the multilinear polynomial
$$
 T(x)=\sum_{\epsilon\in\{0,1\}^p}
           F(\epsilon)\prod_{\epsilon_i=1}x_i
                        \prod_{\epsilon_i=0}(1-x_i).
$$
We claim that at order $p$ of the normalized sum, up to period 4, we may use $T(x)$ and just the independent interval $0\le y<1$. The second-index sum with its weight $1/n$ then equals one.

This claim needs a period argument. Replacing an inner lattice sum by an integral with error $O(1/n)$ alone would be insufficient. In the original sum all independent lists of at most $p$ cuts satisfy the translation test at $D=4$ except possibly lists of length $p$ containing a marked cut or using all $p$ first-coordinate box directions. This follows from the exhaustion and uniqueness of the exceptional lists above. The lattice in (228) with the free index is exactly the lattice of assignments satisfying (221) and the divisibility of the column coordinate by two in the original orientation, or of the first coordinate by two after transposition. It contains the image of $2\Lambda$, so each translation used above is available. The same test holds for the polynomial comparison sum. Its additional box in $y$ uses the original free second coordinate, which can be set independently of every first coordinate. There are no new marked tests.

We give the refinement of Section 35.3 that proves the claim. Take the difference of the two sums, distributing products of internal joins as in Section 28.1. This is a linear combination of sums with the same lattice and the same distinguished first-coordinate box tests. Its integrals on the simultaneous choices of the $p$ box endpoints, with signs of the combination included, add to zero. This is the identity $F(\epsilon)-T(\epsilon)=0$. In the original summands all other unmarked tests involve the free second coordinate with nonzero coefficient. Thus at a simultaneous endpoint these tests hold with equality only at finitely many second coordinates. A marked test may be identically tight there, in which case its multiplying smooth weight vanishes there. These conditions suffice for the order-$p$ coefficient of the difference to have period dividing 4.

For the proof apply the induction of Section 35.3 with step 4, putting the distinguished tests first in the order of failed tests. For the full old sums of Taylor corrections use the ordinary lower-order test, which has no exceptions. A changing layer from another test either has vanishing leading restriction if marked, or admits all translations needed for the ordinary induction on that layer, since a list through this test cannot be the exceptional list. In a changing layer of a distinguished test at $p>1$, use the same translation, offsets and lattice basis for every term of the combination. The remaining distinguished directions are independent on the layer. The leading restriction on its remaining simultaneous endpoints still has integral sum zero. Indeed they are precisely the original simultaneous endpoints with the newly fixed one specified, and any change of measure on the remaining line is the same constant in all terms, from the common linear change of variables. The other unmarked tests still involve that line coordinate, since the line of variation has not changed. Projected marked tests that become constant are evaluated separately. If their limiting plane contains the layer then their leading restrictions vanish. A change of set from the other distinguished tests in the first-failure rule gives the same endpoint offsets in every summand. This proves the induction hypotheses for the remaining $p-1$ directions. Taylor terms on the layer cost one additional power and need only the ordinary test.

At $p=1$ a changing distinguished layer might not admit a translation at step 4. There are boundedly many possible layers by the fixed lattice spacing. Each occurs for all terms of the combination or for none, since these tests were put first. On each occurring layer, after removing the outside factor $1/n$, the leading lattice sum is a common constant times the corresponding endpoint integral, with error $O(1/n)$. In detail, the surviving line has fixed lattice spacing before scaling and arbitrary offset within one spacing. All other unmarked test endpoints move by $O(1/n)$ in the scaled line coordinate. An independent marked cut has the same property. A marked cut identically tight at the limit has weight $O(1/n)$ there. Bounded first derivatives on the pieces give error $O(1/n)$ by summing oscillations on mesh intervals and counting the bounded number meeting endpoints. Thus the integral cancellation leaves $O(n^{-2})$ on such a layer. For offsets or an affine line obtained by earlier pivots the same estimates hold because all shifts in the scaled coordinates are $O(1/n)$. This closes the induction. The finite-cycle step of Section 35.3 applied to the combination proves the claim.

**PROVED · Root-of-unity calculation.** For $0\le r'<B$ write
$$
 N_{r'}=\#\{i:0\le i<n,\ i\equiv r'\pmod B\},\qquad
 \omega=e^{2\pi\mathrm i/3}.
$$
The polynomial comparison sum is
$$
 \frac1{3n^p}
 \sum_{r'=0}^{B-1}\ \sum_{\zeta=1,\omega,\omega^2}
 \ \sum_{0\le q_1,\ldots,q_p<N_{r'}}
   \zeta^{\sum m_iq_i}\,
    T\left(\frac{r'+B q_1}n,\ldots,\frac{r'+B q_p}n\right)
\tag{231}
$$
by (228) and the geometric sum. The term at $\zeta=1$ has period dividing $B$ in every coefficient, since $N_{r'}-n/B$ depends just on $n\bmod B$ and the polynomial sums are given by Section 35.2. For $\zeta=\omega,\omega^2$, $m_i=1$ or 2, and an affine function $l$,
$$
 \sum_{q=0}^{N_{r'}-1}\zeta^{m_i q}l((r'+Bq)/n)
       =\frac{l(0)-\zeta^{m_i N_{r'}}l(1)}{1-\zeta^{m_i}}+O(1/n).
$$
Multiply by $1-\zeta^{m_i}$ and subtract consecutive terms. The endpoint errors are $O(1/n)$, and every interior difference of $l$ is the same $O(1/n)$ times a phase, whose partial sums are bounded by $2/|1-\zeta^{m_i}|$. Apply this formula to every variable in a product of the affine factors of $T$.

All mixed corner integrals for each of the sums agree. For $V,W$ this follows by reflecting both board coordinates. For the hexagon the reflection interchanges the numbers of ones and zeros, and cyclic rotation permutes the three choices of the single 1. The change of free second coordinate under such a rotation is a translation, of derivative one. The mixed integrals in $H_2$ are the same as those in $H_3$ since they use the same triple with a repetition. These statements use the optimizer symmetry from Section 13.4.

For a mixed value $U'$ at $p=2$ the denominator product in (231) is $(1-\omega)(1-\omega^2)=3$. The two unmixed corner terms have phase one and so contribute only a constant. The two mixed terms have negative sign and phases $\zeta^{N_{r'}}$ and $\zeta^{2N_{r'}}$. Summing the two choices of $\zeta$ and dividing by $3\cdot3$, the coefficient at order two beyond period 4 is
$$
                  -\frac{4U'}9\sum_{r'}\cos(2\pi N_{r'}/3).
\tag{232}
$$
For $p=3$ write $U$ for the mixed value. The all-zero and all-one contributions again have constant phases. There are three negative mixed terms with phase $\zeta^{N_{r'}}$ and three positive ones with phase $\zeta^{2N_{r'}}$. Since $(1-\omega)^3=-3\sqrt3\,\mathrm i$, the contribution at order three is
$$
                   \frac{4U}{3\sqrt3}\sum_{r'}\sin(2\pi N_{r'}/3).
\tag{233}
$$
In both cases the error of the affine calculations after the outside factor in (231) is $O(n^{-p-1})$.

### 35.7. The four amplitudes

**PROVED.** For either orientation put $\lambda=A/(3B)$ and $(z_0,z_1,z_2)=(0,0,1)$. The three required integrals, with upper limits at most zero interpreted as empty, are
$$
 \begin{aligned}
 U&=\int_0^{1-2\lambda}\prod_{i=0}^2
           G(1/3,y+i\lambda)G(z_i,y+i\lambda)\,dy,\\
 V&=\int_0^{1-\lambda}\prod_{i=0}^2
           G(i/3,y)G((i+1)/3,y+\lambda)\,dy,\\
 W&=\int_0^{1-2\lambda}\prod_{i=0}^2
           G(i/3,y+i\lambda)G((i+1)/3,y+i\lambda)\,dy .
 \end{aligned}
\tag{234}
$$
For the hexagon choose the corner $(0,0,1)$ in (226) after scaling. The middle row is $1/3$, and the first two column increments are $\lambda$, proving the first formula including its interval. In (227) use the endpoints 0 and 1. The row step is $1/3$ and the column step is $\lambda$. The two representations of the pairs in Section 35.5 give the other two integrals.

Applying (232) to $H_2,V,W$ with the multipliers from (229), and (233) to $H_3$, gives for one orientation
$$
       \frac89(U+V+W)\sum_{r'}\cos(2\pi N_{r'}/3)
          +\frac{8U}{9\sqrt3}\sum_{r'}\sin(2\pi N_{r'}/3).
\tag{235}
$$
For the row orientation let $U,V,W$ denote (234) at $\lambda=1/6$. For the column orientation at $\lambda=2/3$ only the middle integral survives. Denote it by $V'$. For $B=1$ the sole size is $N_0=n$. For $B=2$ the sizes are $\lceil n/2\rceil,\lfloor n/2\rfloor$, so
$$
             \sum_{r'}e^{2\pi\mathrm i N_{r'}/3}
               =\left(\tfrac32+\tfrac12(-1)^n\right)e^{\pi\mathrm i n/3}.
$$
At even sizes this follows from equality of the two sizes. At odd sizes the two factors relative to $e^{\pi\mathrm i n/3}$ are $e^{\pm\pi\mathrm i/3}$, with sum 1. Since $(-1)^n e^{\pi\mathrm i n/3}=e^{-2\pi\mathrm i n/3}$, adding the orientations proves (217) with
$$
 \begin{aligned}
 A_6&=\tfrac43(U+V+W), & B_6&=\tfrac43 U,\\
 A_3&=\tfrac49(U+V+W+2V'), & B_3&=\tfrac49 U .
 \end{aligned}
\tag{236}
$$
Each is positive since every integrand on its nonempty interval is positive. In particular $c_5$ has a nonzero Fourier coefficient of order six. To see the frequency separation, average over twelve consecutive integers after multiplying by $e^{-\pi\mathrm i n/3}$. The coefficient of the matching exponential survives, while every different twelfth root gives a geometric sum zero. The period-4 terms vanish in this average by summing their three translates by 4. A period of $c_5$ must preserve the average, hence must be divisible by six. By Sections 20, 27 and 28 the joint periods up to the first three orders are $2,2,4$. Section 35.4 and (230) give the period bound 4 at order four. The least joint period through five is thus $\operatorname{lcm}(4,6)=12$. This proves (216).

### 35.8. Consequences for recurrences and the generating function

**PROVED.** Put $T_n=P_n/(C\rho^n)$. Exponentiating (129) through order five gives the same periodic coefficient at each order plus a polynomial in earlier coefficients, with error $O(n^{-6})$. This follows by the exponential Taylor series at an argument $O(1/n)$, with absolute tail bounded by a constant times its sixth power. A period-12 function $f(n)$ is a sum of multiples of $\lambda^n$, $\lambda^{12}=1$, with multipliers $\sum_{j=0}^{11}f(j)\lambda^{-j}/12$. Substitution and the geometric sum over the twelve roots verify the identity. We obtain the following first occurrences of nonzero coefficients in the expansion of $T_n$, with the leading 1 at order zero.

| $\lambda$ | First order |
|:--|--:|
| $1$ | 0 |
| $-1$ | 1 |
| $\mathrm i,-\mathrm i$ | 3 |
| $e^{\pm\pi\mathrm i/3},\,e^{\pm2\pi\mathrm i/3}$ | 5 |

At each listed order the products of earlier coefficients have no such frequency. The amplitudes are nonzero by (74), (153) and (236). For the last four, a nonzero real cosine coefficient already ensures both conjugate exponentials have nonzero coefficients.

Suppose $\sum_{j=0}^k q_j(n)P_{n+j}=0$ eventually with polynomials $q_j$ over $\mathbb C$, not all zero. Let $b$ be their maximum degree and $Q_j$ the coefficients of $n^b$. Divide by $C\rho^n n^b$ and take the expansions through order five. The coefficient functions must be zero at every order. Indeed restrict to one residue modulo 12, take the limit, then successively subtract and multiply by $n$. Expanding $(n+j)^{-l}$ by the geometric series to the required order at fixed $j$ does not change frequencies. At the first occurrence of $\lambda$ in the table, its coefficient in the recurrence is therefore its nonzero coefficient in $T_n$ times
$$
                            \sum_{j=0}^k Q_j(\rho\lambda)^j .
$$
The polynomial $\sum Q_j x^j$ must vanish at all eight distinct points. Dividing out one linear factor for each root proves $k\ge8$. A recurrence on $a(n)$ gives one on $P_n$ of the same order by dividing by $n!$ and multiplying each $q_j(n)$ by $(n+1)\cdots(n+j)$. This proves the asserted lower bound. It does not decide whether a recurrence of some larger order exists.

The power series
$$
                        \sum_{n\ge0} P_n z^n
\tag{237}
$$
has radius $1/\rho$ by (49), by comparison with a geometric series inside and failure of its terms to tend to zero outside. Each of the eight points $(\rho\lambda)^{-1}$ is a singular point. At the positive point take $z=r/\rho$ with $r\uparrow1$. By (49) the terms from any sufficiently late index on are at least $(C/2)r^n$, so the sum diverges. At a different point let $l\ge1$ be its order in the table, apply $(z\,d/dz)^{l-1}$ and take $z=r/(\rho\lambda)$. Termwise differentiation is valid on every smaller closed disk since even after a fixed power of $n$ the geometric majorant is summable there. Terms through order $l-1$ in the expansion give bounded functions of $r$. They are finite combinations of $\sum_{n\ge1} n^h (r\omega')^n$ at integers $h\ge0$ and roots $\omega'\ne1$, which are derivatives by $r\,d/dr$ of a geometric sum with denominator $1-r\omega'$ away from zero. At order $l$ the matching term is a nonzero constant times $-\log(1-r)$ by the integrated geometric series. The others at this order are bounded by integrating a geometric sum with denominator $1-r\omega'$ on the real segment. All remaining terms are bounded in absolute sum by comparison with $\sum n^{-2}$. Thus this derivative is unbounded along the radius, impossible for an analytic extension to a neighborhood of the point.

### 35.9. Checks of the signs and sizes

**NUMERICAL · Interval calculation.** Exact integration of the degree-26 trial in `code/thirds.py` gives the following outward bounds, including the density error. See `data/thirds.txt` for all the integrals and endpoints.

| Amplitude | Lower | Upper |
|:--|--:|--:|
| $A_6$ | $2.319421119558906159726$ | $2.319421119558906159985$ |
| $B_6$ | $0.709784636570813124944$ | $0.709784636570813125024$ |
| $A_3$ | $0.956958871622372518849$ | $0.956958871622372518962$ |
| $B_3$ | $0.236594878856937708314$ | $0.236594878856937708342$ |

**PROVED · Verification rule.** Split the integration variable into $y=(j+t)/6$ on the required consecutive intervals. In either orientation all panel arguments of the three factors in each $G$ are affine with integer coefficients divided by six. A join can occur only at a sixth since the listed fixed coordinates are multiples of $1/3$, the translates are multiples of $1/6$, and the score is $2y-x$ or $2x-y$ with the corresponding constants in (234). Explicitly for the rows the varying score has slope 2 and constant a multiple of $1/3$, and after transposition it has slope $-1$ and constant a multiple of $1/6$. For a panel polynomial $\sum p_i t^i$ divided by $Q$, substitution of $(a+bt)/6$ gives numerator at degree $k$
$$
              b^k\sum_{i\ge k}p_i\binom ik a^{i-k}6^{26-i}
$$
over $Q6^{26}$. The eighteen factors of the six densities are multiplied and the integral uses the exact moments $1/(k+1)$ and the additional multiplier $1/6$. The density error in Section C.2 is at most $2\cdot10^{-21}$ and both densities are below $1.3$ by that check and Section 21.3. Telescoping the six factors bounds the error in an integral of length $l$ by $6l(1.3)^5\,2\cdot10^{-21}$. Apply (236) with interval endpoints.

**NUMERICAL · Check before taking the limit.** The independent integer test `code/thirds_test.py` sets $G=1$ and counts assignments to each of $H_3,H_2,V,W$ before division by $n^6$, in both orientations. It used $1\le n\le84$. It solved for the second-coordinate offsets directly in (226) and (227), without the root-of-unity filter. For each set of offsets the number of translations is $(n-\max\text{ offset}+\min\text{ offset})_+$, obtained by intersecting the translated index intervals. In the hexagon the offsets are $0,A(c-h_0)/B,A(h_2-c)/B$, subject to integrality of all indices. In the paths they are $0,t'$ or $0,t',2t'$.

On each residue modulo 12 the program interpolated a polynomial of degree at most four on the first five sizes of that residue. It then compared the next two counts to that polynomial. All 192 count comparisons agreed. For the four linear coefficients use (229) and subtract the mean over the three residues equal modulo four. These 24 results agreed exactly with (235) at the uniform density. The full integer sums, coefficients and comparisons are in `data/thirds-test.txt`. This is a finite check on the predicted periodic part.

**PROVED · Stress test.** The most vulnerable step would be inferring a period from the denominator of a single intersection. Two cancellations could invalidate it. First, an unselected edge in (218) has the opposite sign from a selected one. The forward difference in (220) eliminates exactly the low powers where this matters and supplies the dimension bound (223). Second, assigning three independent outer row variables or identifying two of them changes the partition sign. Equations (232) and (233) show that they contribute to different sine and cosine components. The paths reinforce the cosine contribution of $H_2$. In passing to the true coefficient (230) cancels the common factor from the separate components before setting $t=1$. Thus the sign and nonvanishing in (236) apply to the permutation probability itself.

### 35.10. What can be seen in the actual permutation counts?

**PROVED · Isolating the new terms.** Set $e=(-1)^n$, $G_2=a_+-a_-$ as in Section 32, and let $L(n)$ be the four trigonometric terms in (217). Define the backward shift $E$ by $Ew(n)=w(n-1)$ and put
$$
 \begin{aligned}
 Y(n)&= n^5\left(\log\frac{P_n}{C\rho^n}
         -\frac{c_e}{n}-\frac{e G_2}{2n^2}
         -\frac{\Delta_4\cos(\pi n/2)}{2n^3}\right),\\
 \mathcal D&=(1-E)(1-E^2)(1-E^4)^2 .
 \end{aligned}
$$
Then
$$
                  \mathcal D Y(n)=\mathcal D L(n)+O(1/n).
\tag{238}
$$
Indeed (129), (152) and (217) give
$$
 Y(n)=n^3(a_++a_-)/2+n^2 b_e+n c_4(n)+b_4(n)+L(n)+O(1/n).
$$
A factor $1-E^h$ lowers the degree in $n$ of any polynomial with $h$-periodic coefficients by at least one, by expanding $(n-h)^j$. In particular it kills a periodic term of degree zero. The factors commute. All four factors work on the cubic, the three even shifts on the quadratic, and the two shifts by four on both remaining terms of period dividing four. The finite set of shifts changes the $O(1/n)$ remainder by at most a fixed factor for large $n$. None of these shifts is a multiple of three, so the multiplier $\prod_h(1-\lambda^{-h})$ on a mode $\lambda^n$ of order three or six is nonzero. This proves (238) without fitting any of the other coefficients.

**NUMERICAL · Finite differences.** For $n\ge12$ the code `code/thirds_counts.py` uses all positive sizes from $n-11$ to $n$. In decreasing order of the sizes its integer weights are
$$
                 1,-1,-1,1,-2,2,2,-2,1,-1,-1,1 .
$$
The logs and exponentials are enclosed by the rational rules of Section 32.2. For $\log C$ the argument already lies in $[4/5,8/5)$. All needed values of the cosine or the sine divided by $\sqrt3$ are rational at these angles. The input intervals are those from Sections 6, 15, 28, 31, 35.9 and Appendix C. The first run used counts through 34. Each comparison at $21\le n\le34$ had the sign of $\mathcal D L(n)$. At $n=34$ the observed enclosure of $\mathcal D Y(n)$ was $[-35.41324,-35.41290]$, while the prediction rounded to eight places was $-10.74198375$. The output in `data/thirds-counts34.txt` also shows failures of the sign comparison at smaller sizes.

**HEURISTIC · A second forecast.** One can set the error in (238) to zero to predict the next $Y$ because its coefficient is 1. For further terms reuse the forecast for each missing observation. This uses no fitted parameters, but the error $O(1/n)$ has no effective constant here. The width of a computed interval for such a forecast measures arithmetic uncertainty alone. The large difference at 34 cautions against reading the exact signs as evidence of convergence in magnitude.

**NUMERICAL · Comparison after the search.** The saved forecasts from 34 used the predicted value at 35 as input for 36. The resulting ratio forecasts are about $0.78074091497$ and $0.78888659596$. In `data/thirds-counts.txt` the signed relative errors in $P_n$ are enclosed in $[-9.977,-9.976]\cdot10^{-8}$ and $[-2.309,-2.307]\cdot10^{-7}$ respectively. Both absolute errors are smaller than in the 20–34 forecast of Section 12.7. The new $\mathcal D Y(n)$ intervals are $[19.98333,19.98371]$ and $[23.45944,23.45988]$. Both have the sign of the corresponding $\mathcal D L(n)$, which in these two classes rounds to $14.74370996$. Thus the sign agreement extends from 21 through 36, with appreciable discrepancies in magnitude still visible at the last two sizes.
