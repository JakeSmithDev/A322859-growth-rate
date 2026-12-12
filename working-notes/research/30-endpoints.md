## 30. Changing the sizes of the two parity groups

**PROVED · Theorem.** For A322859 the difference $a_+-a_-$ in (152) is strictly positive. Our proof combines (170), a mixed derivative identity proved here, and rational bounds on its integrals in Section 31.

**NUMERICAL · Enclosure.** The interval we obtain is
$$
 0.001269475313160230\le a_+-a_-\le0.001269475335061514 .
\tag{175}
$$
The finite estimates (174) are not used to bound the error.

### 30.1. The two endpoint perturbations

**PROVED.** Consider two sets of rows of sizes $n_\sigma=(n+\sigma k)/2$ with $\sigma=+1,-1$. Require $k\equiv n\bmod 2$, with both sizes positive. Use local row index $r=0,\ldots,n_\sigma-1$, common columns $j=0,\ldots,n-1$, and scores $(\sigma,j-r)$. A label in one group cannot conflict with a label in the other. The cases $k=0,1$ at even and odd sizes respectively reproduce the original incidences by Section 12.1. We can pad the score lists with $-n_\sigma\le j-r<n$ as ranges of allowed labels. This gives $3n$ labels altogether. Replacing one never-used label by another has no effect since its incidence entries vanish. Translating all row indices in one group translates its scores oppositely and is just a relabeling.

For **even** $n=2m$ start with both sizes $m$, with $m\ge2$. Write $i=(\sigma,r)$ for a row and use weights
$$
 \begin{aligned}
 d^0_i&=n\sigma{\bf1}_{r=0},\qquad
 d^1_i=n\sigma{\bf1}_{r=m-1},\\
 \mu_i&=1+\lambda_0 d^0_i+\lambda_1 d^1_i .
 \end{aligned}
\tag{176}
$$
In particular $\sum_i\mu_i=n$. For fixed $n$ work in a sufficiently small neighborhood of zero in the two real parameters. Continue the optimizer equations to
$$
 p_{ij}=A_i B_j H_s/n,\qquad
 \sum_j p_{ij}=1,\qquad \sum_i\mu_i p_{ij}=1,\qquad
 H_s+\sum_{a:\ s_a=s}\mu_i p_{ij}=1,
\tag{177}
$$
where $a=(i,j)$ has score $s=s_a$. We again use $H_s$ for the vacancy. Indices for different types of vertex live in separate blocks.

For a cell array $w$ write $Q(w)$ for the symmetric matrix with value $w_{ij}$ on each of the three off-diagonal pairs of its vertices and their reverses, zero elsewhere. Each such pair determines at most one cell. Write $U(w)$ for the same construction restricted to the column-score pair and its reverse. In this section $Q,U$ have only these meanings. Take the signed unit vector $z$ from (63), zero on scores. Extend the diagonal matrix of $\mu$ by identity on columns and scores, calling the result $D_\mu$. Use the matrix and scalar
$$
 \begin{aligned}
 K_\mu &= zz^\top+Q(p)+U((\mu-1)p),\qquad
 M_\mu=I+K_\mu D_\mu,\\
 \mathcal C_n(\lambda_0,\lambda_1)
 &=\tfrac12\log 2-\tfrac12\sum_{ij}\mu_i^2p_{ij}^2
                              -\tfrac12\log\det M_\mu .
 \end{aligned}
\tag{178}
$$
A vector on rows multiplying a cell array uses its row index. At zero (178) is precisely $\log C_n$. The particular square $\mu_i^2$ away from zero is important.

We will prove
$$
 \boxed{\displaystyle
 a_+-a_-=-\frac18\lim_{m\to\infty}
                  \partial_{\lambda_0}\partial_{\lambda_1}\mathcal C_{2m}(0,0).}
\tag{179}
$$
The different endpoints in (176) are essential. Varying the same endpoint twice would require estimating a derivative in its location in addition to a change in the two group sizes.

**PROVED · Local existence.** Use logs in (177), add the gauge term as in Section 29.3, and fix the unweighted equal log means. The residuals before the gauge term have weighted row sum equal to the unweighted column sum, since $\sum_i\mu_i=n$. Taking their difference in the modified equations forces the gauge condition because the corresponding functional has nonzero value on $z$. The derivative in the unknowns at $\lambda=0$ is the positive definite matrix (63). Consequently these equations have a solution with convergent power series in $\lambda$ near zero, for each fixed sufficiently large $n$. Indeed the iteration at the end of Section 29.3 works also for the two parameters, by continuity of the finite derivative. On a sufficiently small product of disks the iterates are uniformly bounded and converge uniformly. The product of the two circle integrals in Section 27.2 gives convergence of coefficients and the power series on smaller disks. This also justifies finite differentiations below.

### 30.2. Counting with two integer lengths

**PROVED · Lattice lemma.** Take finitely many pairwise distinct integer linear forms in $b$ integer variables, each tested for membership in one interval
$$
 [0,n),\qquad [0,(n+k)/2),\qquad [0,(n-k)/2).
$$
Assume their common tests give a bounded set after division by $n$ for each fixed $k$. Assume each form is primitive, distinct forms form onto pairs, and every three distinct forms are linearly independent. The last hypothesis is void for fewer than three forms. Multiply the count by $n^{-b}$ to obtain $F(n,k)$. Then, as $n\to\infty$ with any fixed integer $k$ and $n\equiv k\bmod2$,
$$
 \begin{aligned}
 F(n,k)&=A+\frac{B_0+B_1 k}{n}\\
   &\qquad+\frac{D_0+D_1 k+D_2 k^2}{n^2}+O_k(n^{-3}),
 \end{aligned}
\tag{180}
$$
with the same constants for all $k$.

For the proof first record a first-order variant. Allow tests by linear inequalities with bounds $\alpha n+\beta k+\gamma$, integral on the allowed pairs $(n,k)$, with fixed rational coefficients. Opposite faces for any one normal are permitted if they stay a positive distance apart after scaling. Require primitive normals with distinct directions apart from such opposite faces. Use strict or weak tests. In bounded domains we claim a leading constant and a first coefficient affine in $k$ with error $O_k(n^{-2})$. In all uses of this variant the linear part in $n$ of each bound is an integer or half-integer, and $\gamma$ is integral. The zero-dimensional case with no tests is constant.

The leading term is the volume of the limiting region, with error $O_k(1/n)$ by the boundary-box estimate, also if the volume is zero. For fixed $k=0$ and even $n$ there is an expansion through first order with some periodic coefficients. Indeed with all $\gamma=0$ this is Section 26.1. Changing the offsets adds or removes finitely many layers by the first-failed-test partition in Section 27.1. On each layer use the primitive pivot to solve for one integer coordinate. Other normals restrict to nonzero normals unless parallel to the chosen one, in which case the opposite face is inactive. The layer has leading term equal to $1/n$ times a fixed volume in the remaining integer coordinates, with error $O(n^{-2})$ by the same boundary-box estimate. There are no congruence restrictions since the pivot is primitive.

Compare $(n,0)$ to $(n+2,0)$. The same layer calculation applies since every bound changes by a fixed integer. The normalization also changes, giving the leading constant times $-2b/n$ in dimension $b$, up to $O(n^{-2})$. Hence the first coefficient has constant difference from one even size to the next. Summing round its finite cycle gives zero difference. Now compare $(n,k)$ to $(n+1,k+1)$. Again every bound changes by a fixed integer, and the leading layer volumes are independent of $k$ since the scaled limits are unchanged. The first coefficient therefore changes by a fixed number independent of $k$. Starting at $k=0$ and iterating this identity forward and backward proves the variant. No expansion at a new $k$ has to be assumed for this induction.

For (180), at $k=0$ we have the expansion through second order by Section 26.1. For the same two changes of $(n,k)$ as above, use layers again. On a layer, every remaining nonparallel normal restricts to a primitive row by the onto pair condition, as proved by the pivot argument in Section 28.1. No two distinct remaining directions become parallel by the triple hypothesis. Each pair of opposite faces for a given form still has its original positive scaled separation. Substitution of the layer gives bounds of the form in the first-order variant, since the pivot and its inverse use integer coefficients and the chosen layer has integer height on each allowed pair. Thus each changed layer has expansion $A'/n+(B'_0+B'_1 k)/n^2+O_k(n^{-3})$ in the original normalization. The constants here can depend on which layer of the fixed change is being used. The layer regions are uniformly bounded after scaling. For the original interval tests the normals span the variable space by boundedness, and their bounded values still bound the scaled variables after any of the finite changes. In transformed coordinates one may use a larger containing box not meeting the domains, so its faces never enter the layer comparison.

For either change by $(j,l)=(2,0)$ or $(1,1)$ the common normalization multiplies the old sum by $(1+j/n)^{-b}$. Its Taylor coefficients of orders one and two are $-bj$ and $b(b+1)j^2/2$. Changing the normalization of a layer of size $O(1/n)$ uses only the first correction. The old first coefficient is affine in $k$ by the variant. It follows that the change at order two has coefficient affine in $k$. At $k=0$ the step $(2,0)$ first eliminates any dependence of this coefficient on the even residue by the finite cycle argument. In the step $(1,1)$, changing the new denominator back to $n$ adds only an affine term at order two from the new first coefficient. Thus the second coefficient at $k+1$ minus the one at $k$ is affine in $k$. A sequence with this difference is quadratic, since $k$ has difference 1 and $k(k-1)/2$ has difference $k$. Again this proves existence for all fixed $k$ by induction in both directions, with the asserted errors. This proves (180).


### 30.3. Two distinct marked rows

**PROVED · Applying the lemma.** Insert a parameter $\zeta$ multiplying $K_\mu D_\mu$ and a factor $\zeta^2$ on the squared board norm in (178). First take a fixed Taylor coefficient at $\zeta=0$, so the determinant contributes just a fixed trace, as in (144). At degree two the term $+\operatorname{tr}((K_\mu D_\mu)^2)/4$ from this trace contains precisely
$$
 +\tfrac12\sum_{ij}\mu_i^2 p_{ij}^2
$$
from going between a column and a score and back, with two choices of starting type. This cancels the squared board norm. Do the cancellation before any further expansion.

Next use the parameter $t$ of Section 29.3 in (177), multiplying the weighted occupancy in the score equation by $t$. Take a fixed coefficient at zero in this parameter too. As in Section 29.4 each term is a constant times a normalized integer count. We spell out its forms, including which ones carry row weights. For now start with arbitrary allowed $(n,k)$ and $\mu=1$. Use $X$ for a row's local integer coordinate, $Y$ for a column and $s$ for a local score.

* In a trace, each row or column vertex supplies one free coordinate tested for the corresponding length. A score vertex supplies a free score coordinate. Every such vertex is incident to both its neighbors by score incidences, since the perturbation has zero score-score block. Thus its range is automatic and can be omitted. A row-score entry requires the same group and tests the column $s+X$. A column-score entry tests the row $Y-s$ with group given by the score vertex. If two labels for a group are incompatible the whole term is zero. A direct row-column entry and a gauge entry have no extra length test. Each trace vertex carries one $1/n$.
* Distinct vertices of the cycle have separate variables even if values happen to coincide. Two traversals of the same undirected edge occur only in a length-two trace. A repeated column test from a row-score pair is then retained just once. The repeated row test from a column-score pair was already canceled. The length-one terms only have single-vertex tests.
* In expanding the two marginal factors, a coordinate average adds a fresh row or column and its length test. A section average for score $s$ adds a fresh row $X$ and tests both $X$ and $Y=s+X$. The column is determined. In all cases exactly one new variable is added with its factor $1/n$. If a score needed here is a cell score, use its already specified difference. No additional range test is necessary. This describes the recursion for the Taylor coefficients even inside multiple products, since the indices of every new summation are fresh.

When $\mu$ is present, every row test carries exactly one factor $\mu$ at its row argument. In fact each row vertex of a trace gets its factor from the diagonal matrix on the right in (178). A reconstructed row between a column and score gets its factor from $K_\mu$. In the optimizer, every new row average, whether unconstrained or at a fixed score, has its weight in (177). In the Taylor recursion use equality of the **weighted** row log mean and ordinary column log mean as gauge. Since the row weights sum to $n$, the averaging formula of Section 29.4 still gives half the weighted mean on the right. This change of gauge has no effect on any cell weight. There are no other occurrences of $\mu$. In particular two different forms taking the same value really do supply two factors, and their product must be retained.

Here are the lattice checks for (180). For the original cycle forms, change the sign of all row variables. The tests then have signed normals that are edge differences in a bipartite graph. One side consists of the row and column variables, the other of the scores and a vertex fixed at zero. Single-coordinate tests join the fixed vertex. The directions have no repetitions after the length-two rule above. At most three distinct edges cannot contain a cycle because a cycle in a simple bipartite graph has at least four edges. The integer propagation proof in Section 28.1 gives the onto and independence conditions.

Now append the tests in order of creation of new variables. If a single coordinate is added it is independent of all preceding forms. In the other case the new tests are $X,s+X$, with $X$ fresh. Either one together with any earlier form gives an onto pair by the new pivot. Together they also give an onto pair, because $s$ is primitive in the old variables. In detail, shift all row coordinates of each group by an independent integer $a_\sigma$ and all columns by $b$. Every score of group $\sigma$ then changes by $b-a_\sigma$. This holds for the original cycle and is preserved by each extension, including when the score is already given by a cell. Thus $s$ takes the increment 1 on an integer vector. It is also independent of any one earlier row or column test, since its increment is not proportional to $a_{\sigma'}$ or $b$. This proves independence of the two new forms and any one earlier form. One new form and two earlier ones are independent by the fresh variable. Boundedness holds since all rows and columns are bounded and each free score is the difference of a tested column and row. All hypotheses of (180) follow.

**PROVED · The mixed difference.** Sum the counts at the two fixed Taylor degrees with their scalar multipliers. Exchanging the two groups takes $k$ to $-k$ without changing the sum. In (180) the linear terms in $k$ therefore vanish, by comparing at opposite nonzero values of $k$. The second coefficient on the actual even sequence minus the one on the actual odd sequence is $-D_2$, since these sequences use $k=0$ and $k=1$. At even $n$,
$$
 \lim_{n\to\infty}n^2\{F(n,4)-2F(n,2)+F(n,0)\}=8D_2
\tag{181}
$$
for the summed expression by (180).

Interpret the finite difference in (181) using two separate changes. At the lower ends, add the row $-1$ to the plus group and remove row 0 from the minus group. At the upper ends, add row $m$ to the plus group and remove row $m-1$ from the minus group. Either change alone gives $k=2$ and both give $k=4$ after translations. At the level of each count the same translation argument applies because a score coordinate shifts oppositely to the rows of its group and no free score range has to be imposed.

Each row indicator becomes its old value plus the signed new layers. Expand their product in the mixed difference. A term must use at least one lower change and one upper change, necessarily at different test positions. Terms with three or more changed positions are $O(n^{-3})$ by triple independence. Indeed, fixing all other coordinates leaves at most one solution for three pivot variables, and the surrounding box has $O(n)$ choices per free variable. For a chosen pair of changes, the two forms are onto, so the two prescribed levels can be used as integer coordinates. To justify this also without a unit minor, pivot on the first primitive row. By onto-ness the second row is primitive after restriction, so one more integer pivot suffices. Every remaining test has a nonzero normal in the free variables by triple independence. Thus the normalized count times $n^2$ tends to the volume given by the two limiting levels in these coordinates, by the boundary-box estimate. Each actual level can be moved by one without changing this limit. In particular use row 0 for the lower change and row $m-1$ for the upper change also in the plus group.

At these inside levels the two changes, including $n^2$, give just the two derivatives of the factors $\mu$ in (176). Expanding the mixed derivative selects ordered pairs of distinct positions with their signs $\sigma$ and their two factors $n$. Thus (179) holds at the two fixed Taylor degrees. The replacement of an exterior by an interior row here is a statement about a **two-layer limit**. With a dependent third boundary the limiting volume could instead depend on the side used.

### 30.4. Returning to the actual determinant

**PROVED.** We justify both analytic continuations. For the unweighted side, the required comparison concerns only the actual $k=0,1$ sequences. At fixed $\zeta$ degree the direct sums have the real expansions and uniform analytic bounds in $t$ of Section 29.3. Consequently their second coefficients commute with Taylor extraction in $t$ by Section 29.2. No uniform expansion in unbounded $k$ is being used.

For the weighted side we need just a limit. A bounded family of power series on disks of common radius about the points of $[0,1]$ whose individual Taylor coefficients at zero converge has limits continued along that interval. Indeed the coefficient estimate of Section 27.2 gives a uniform geometric bound on the tails on a smaller disk about zero. Thus the functions converge uniformly there. The circle integral at the next center in this disk gives convergence of its Taylor coefficients, and the bound from that center's original disk gives convergence on a disk of fixed smaller radius about it. Finitely many such steps suffice. The argument works also with locally uniform disks by a finite cover of the compact interval or by shrinking to a common radius.

At a fixed $\zeta$ degree, first and mixed derivatives of the log factors in (177) at $\lambda=0$ are uniformly bounded on the $t$ disks, shrinking them if necessary. Indeed the inverse in the derivative equations is uniformly bounded in sup norm by Section 29.3 and a small norm perturbation, including for complex $t$. In the right sides each insertion of $d_i^h$ in a marginal or section sum leaves at most two nonzero terms of size $n$ times $O(1/n)$, and unperturbed absolute marginal and section sums are bounded. The first differentiated equations therefore have bounded right sides. In the twice differentiated equations the remaining terms use products of bounded first derivatives, or a single weight derivative with a first derivative. The weight is affine so there is no term from differentiating one weight twice. This proves the bounds using the same inverse. All these derivatives have power series by the inverse geometric series and finite compositions. We use the fixed unweighted gauge for these estimates.

Each differentiated trace at a fixed degree is bounded as well. After pulling out $1/n$ per trace vertex the entries and their derivatives through their cell factors are bounded. A derivative falling directly on a row weight in the trace fixes a layer and introduces $n$, and two such derivatives fix an independent pair by the cycle calculation. Thus the remaining normalized sums are bounded. We use the length-two cancellation before this estimate. This proves convergence and the identity at $t=1$ for each fixed $\zeta$ degree by (181) and the power-series comparison.

For the unweighted second coefficients in $\zeta$, Section 27.2 now applies directly. The weighted mixed derivative also satisfies the required uniform disk bounds in $\zeta$, as we verify next. In the rest of Section 30 take $t=1$.

### 30.5. Differentiation and uniform trace bounds

**PROVED · Log responses.** Abbreviate $K=K_1$ where the subscript means unit weights, $N=(I+K)^{-1}$, and use $e_i,e_j,e_s$ for the coordinate vectors in the three blocks. Write $v_a=e_i+e_j+e_s$ and $u_a=e_j+e_s$. Let $x_h$ be the vector of first derivatives in $\lambda_h$ of the three sets of logs in (177), $x_{01}$ the vector of mixed derivatives, and put
$$
 t_{ha}=v_a^\top x_h,\qquad T_a=v_a^\top x_{01}.
$$
In particular $p_{a,h}=p_a t_{ha}$ and $p_{a,01}=p_a(t_{0a}t_{1a}+T_a)$ at unit weights. In the fixed gauge the derivative equations are
$$
 \begin{aligned}
 x_h &=-N\sum_a p_a d_i^h u_a,\\
 x_{01}&=-N\left[
 \sum_a p_a\{v_a t_{0a}t_{1a}+u_a(d_i^0 t_{1a}+d_i^1 t_{0a})\}
             +\sum_s e_s H_s x_0(s)x_1(s)\right].
 \end{aligned}
\tag{182}
$$
Indeed differentiating with respect to the logs gives the matrix $I+K$, using all three unit sums in (177) and the gauge derivative. Cell derivatives enter all three equations, explicit weight derivatives just the last two. The score exponential contributes an extra product when differentiated twice, giving exactly the last term. All unannotated evaluations in these derivative formulas are at zero.

Let $D_h$ be diagonal with $d_i^h$ in the row block and zero elsewhere. The derivatives of $K_\mu$ itself are
$$
 \begin{aligned}
 B_h&=Q(p t_h)+U(p d^h),\\
 R&=Q(p(t_0 t_1+T))+U(p(d^0 t_1+d^1 t_0)).
 \end{aligned}
$$
In the notation for arrays, products in parentheses are entrywise. Put $N_\zeta=(I+\zeta K)^{-1}$. The mixed derivative of (178) with the extra parameter is
$$
 \begin{aligned}
 &\zeta^2 W_n-\tfrac12\big\{\zeta\operatorname{tr}(N_\zeta R)
       +\zeta\sum_{h=0,1}\operatorname{tr}(N_\zeta B_h N_\zeta D_{1-h})\\
 &\hspace{43mm}-\zeta^2\operatorname{tr}(N_\zeta B_0 N_\zeta B_1)
                 -\operatorname{tr}(N_\zeta D_0 N_\zeta D_1)\big\},\\
 & W_n=-\sum_a p_a^2(2d_i^0 t_{1a}+2d_i^1 t_{0a}+2t_{0a}t_{1a}+T_a).
 \end{aligned}
\tag{183}
$$
For verification use the derivative of $\log\det$ in Section 15.2 and differentiate $N_\zeta(I+\zeta K)=I$ to get the negative inverse, derivative, inverse product for its change. The first matrix derivatives are $\zeta(B_h+K D_h)$ and the mixed one is $\zeta(R+B_0 D_1+B_1 D_0)$. In the terms with one $D$ the combination becomes
$$
 \operatorname{tr}(N_\zeta\zeta B_h (I-N_\zeta\zeta K)D_{1-h})
   =\operatorname{tr}(N_\zeta\zeta B_h N_\zeta D_{1-h}).
$$
In the terms with two $D$ use $N_\zeta\zeta K=I-N_\zeta$ twice. Only the term with two inverses remains since $D_0 D_1=0$ and trace is cyclic. Differentiating the square in (178) and again using disjoint supports gives $W_n$.

**PROVED · Bounding (183).** By the real lower bounds and the disk argument in Section 27.2, on fixed disks along $[0,1]$ we have $N_\zeta=I+L_\zeta/n$ with uniformly bounded entries of $L_\zeta$. In detail, the operator norm of the inverse is bounded by a small geometric perturbation of its real values. Use
$$
 N_\zeta-I=-\zeta K+\zeta^2 K N_\zeta K,
$$
and that every row and column of $K$ has Euclidean norm $O(n^{-1/2})$. Both $B_h$ and $R$ are sums of a matrix with entries $O(1/n)$ and a matrix on the column-score pairs with bounded entries, boundedly many per row or column. They have zero diagonal. This follows from (182), the bounds on the log derivatives and the fact that a fixed endpoint row matches at most one column per score and at most one score per column within its group.

* The trace with $R$ is bounded by using its zero diagonal and its $O(n)$ sum of absolute entries. The board term is bounded because the endpoint weights select at most $2n$ cells each with multiplier $n$.
* In the trace with $B_h,D_{1-h}$ one needs two row diagonal entries of $N_\zeta B_h N_\zeta$, each multiplied by $\pm n$. The entries of $B_h$ on the diagonal vanish. With one $L_\zeta/n$ the bound is $O(1/n)$ by the bounded absolute column and row sums. With two such factors use the $O(n)$ sum of all absolute entries.
* With $B_0,B_1$, the trace with no $L_\zeta/n$ has no contribution from a pair of sparse parts, since the reconstructed row cannot be at both ends. All remaining products are bounded after summation. One or two factors $L_\zeta/n$ give bounded traces since all other factors have bounded absolute row and column sums. With two $D$ only the two factors $L_\zeta/n$ contribute, and there are just four products of entries, each with multiplier $\pm n^2$.

This supplies bounded analytic functions of $\zeta$ for the weighted side. The continuation in Section 30.4 and (170) now prove (179).

**NUMERICAL · Direct differentiation check.** The file `data/marked.txt` from `code/marked.py` compares $-1/8$ times (183) at $\zeta=1$ with an independent four-value difference of (178). At $n=32$ reducing the step from $0.1/n$ to $0.02/n$ to $0.004/n$ changed the discrepancies from $2.86\cdot10^{-6}$ to $1.15\cdot10^{-7}$ to $4.55\cdot10^{-9}$ in absolute value. The finite mixed derivative with this factor is still negative at $n=128$, and at $n=512$ it is only $0.000943898811$. The actual length difference (181) with factor $-1/8$ is $0.001029680901$ at $512$. The limiting value in (175) requires control beyond this test.


### 30.6. The limiting response equations

**PROVED.** We give the integral formulas for (183), including the prescriptions on the faces where an endpoint row is fixed. Use the physical coordinates of Appendix C, Section C.2. Write $x=r/m$, $z'=j/m$, $s=z'-x$ on the even grids, and suppress the prime on $z'$ below. Here $z$ as a scalar denotes a column coordinate. Use $g(x,z)=g_*(x,z/2)$ on $[0,1]\times[0,2]$ in this calculation. Let the vertex labels be $i=(\sigma,x)$, $j=z$ and $l=(\sigma,s)$ in the row, column and score blocks respectively. Their measures are $dx/2$ per group, $dz/2$ and $ds/2$ per group. Denote the combined measure by $d\nu$, of mass 5. Use $da$ for cell measure, $dx\,dz/4$ per group. The integral matrix $I+\mathcal K$ is the version of (63) in these coordinates. In $\mathcal K$ the gauge term is the product kernel of the function with values $1,-1,0$ divided by 2. The remaining kernel is $Q(g)$ in the sense of (178), where a coordinate and a score reconstruct the other coordinate by the incidence rule, with zero for an illegal cell. The inverse is $I+\mathsf L$ with $\mathsf L$ from (C.1).

We justify passage to these variables including the marked traces. In the even grid the shift from the original row and score coordinates is at most a mesh width. The unweighted finite densities tend uniformly to $g$ by Section 7 and uniform continuity. At the local coordinates the exact incidence tests are $0\le s+x<2$ and $0\le z-s<1$ with the required groups. Thus $nK$ tends uniformly to the samples of $\mathcal K$ with these same half-open conventions. For the inverse, write
$$
 \mathsf L=-\mathcal K+\mathcal K(I+\mathcal K)^{-1}\mathcal K.
\tag{184}
$$
In each physical type the second term is continuous on the closed product of the coordinate intervals. The rows of $\mathcal K$ depend continuously in squared integral norm on their parameter, since only a set of length $O(|\delta|)$ can change incidence status on moving by $\delta$ and the smooth factors are uniformly continuous. Use this fact in each argument of the second term, with the inverse norm bound in Section 15.2. Hence the choice of sides of $\mathsf L$ matters only for the first term of (184).

Sample (184) with the same conventions. The product of $I+K$ with $I+\mathsf L_{\rm sample}/n$ differs from identity by $o(1/n)$ entrywise uniformly. Indeed in the normalized sum defining each integrated product there are only a bounded number of cut points in the integration variable. Off them the factors are uniformly continuous on their closed pieces. Splitting at these points bounds the mesh error by a common modulus of continuity at one mesh width plus $O(1/n)$ for the crossed intervals. The integral identity follows from (184), also on the boundary since the direct terms cancel. The finite inverse has bounded absolute row sums by the argument for $N_\zeta$ at $\zeta=1$. Multiplying by it proves
$$
 n(N-I)=\mathsf L_{\rm sample}+o(1)
$$
uniformly. In particular a column-score pair with reconstructed row equal to a marked row always uses the **inside** value of the direct part in the limit, at both endpoints.

The group exchange preserves the base system, negates each first perturbation and preserves their product. Hence the first log response on the three blocks has the form $(\sigma A_h(x),0,\sigma C_h(s))$ in the limit. The first line of (182) has zero column forcing because the endpoint contributions from the two groups cancel. Its score forcing is the negative of the density at the marked row times its group sign when the prescribed column exists. Thus
$$
 A_h+S C_h=0,\qquad C_h+S^*A_h=-L_h,\qquad
 L_0=L,\quad L_1=R
$$
with $S,L,R$ as in Section 16. In the notation there this gives
$$
 \begin{aligned}
 A_0&=(U_1+U_{-1})/2,& C_0&=-(Y_1+Y_{-1})/2,\\
 A_1&=(U_{-1}-U_1)/2,& C_1&=-(Y_{-1}-Y_1)/2.
 \end{aligned}
\tag{185}
$$
Indeed the two input functions $W_e=L-eR$ give $L,R$ by these two combinations, and $U_e=S Y_e$. Use $t_h(x,z)=A_h(x)+C_h(z-x)$ **without** the sign, so the cell derivative in (182) has limit $\sigma t_h$.

For the mixed log response use $X(x),Y(z),D(s)$, independent of group, and $T=X+Y+D$ at a cell. For any cell integrand $w=w(x,z)$ independent of group let
$$
 \begin{aligned}
 \Pi_x w&=\tfrac12\int_0^2 w(x,z)\,dz,\quad
 \Pi_z w=\int_0^1 w(x,z)\,dx,\\
 \Pi_s w&=\tfrac12\int_{0\le x\le1,\ 0\le s+x\le2} w(x,s+x)\,dx .
 \end{aligned}
$$
Then $(I+\mathcal K)(X,Y,D)^\top=(F_x,F_z,F_s)^\top$, where
$$
 \begin{aligned}
 b&=g t_0t_1,\qquad j_h(z)=g(h,z)t_{1-h}(h,z){\bf1}_{0<z<2},\\
 F_x&=-\Pi_x b,\qquad F_z=-\Pi_z b-2\sum_h j_h(z),\\
 F_s&=-\Pi_s b-\sum_h j_h(s+h)-H(s) C_0(s) C_1(s).
 \end{aligned}
\tag{186}
$$
Here $H$ is the continuum vacancy, $j_h$ is extended by zero, and both sums are over $h=0,1$. For each $h$ the column receives two endpoint contributions of equal sign because $d_i^h$ and the other first derivative both contain $\sigma$. A score receives only one since its group is fixed. The last product is the one from the vacancy in (182). These observations give (186).

For precision about convergence in (185)–(186), the right sides in the first line of (182) after the minus sign converge to the inputs just described, uniformly off the score sites within two mesh widths of an integer. At the excluded sites they stay bounded. Their applications of $N-I$ converge uniformly by the sample result and the mesh estimate above, since there are boundedly many exceptional sites and the limiting inputs have continuous extensions on each unit panel. Thus the first responses converge on the same sets, including at the marked rows. In the second line the single-cell integrals converge the same way. In an integration with varying score omit the boundedly many terms near integer scores. In a fixed-score integral stay away from the exceptional sites. The sums on fixed endpoint rows at a column or score have the indicated limits except within a fixed number of mesh widths of integral columns or scores, and are always bounded. The limiting right sides are piecewise continuous with one-sided extensions on the unit panels by splitting at the finitely many integer cuts. Applying the inverse again proves convergence outside these same exceptional strips for the mixed response, with uniform boundedness everywhere. This is sufficient in all the sums below, where the fixed endpoint alone imposes no integer score or column on a positive-measure set.


### 30.7. Limiting traces

**PROVED.** We spell out the contractions to be evaluated numerically. Use the symmetric ordinary kernels
$$
 \mathcal A_h=Q(\sigma g t_h),\qquad
 \mathcal B=Q(g(t_0 t_1+T)),
$$
on the vertex space, where the sign uses the group of the incident row. There is also a shift operator $\mathcal U_h$ between the column and score blocks with no row entries. With $j=z$, $l_h=(\sigma,z-h)$, a column receives from each $l_h$ the value of the input there times $\sigma g(h,z)$. A score receives from its column $z=s+h$ the value times the same weight when that column exists, and zero otherwise. This is a symmetric operator because the measures $dz/2,ds/2$ agree under the shift. Write
$$
 \mathcal D_h=\mathsf L(\mathcal A_h+\mathcal U_h).
$$
In the product $\mathsf L\mathcal A_h$ integrate the middle variable against $d\nu$. In $\mathsf L\mathcal U_h$ take just the indicated weighted shifts of the second argument. Both give ordinary bounded kernels. For kernels use $\langle F,G\rangle=\iint F(v,w)G(v,w)\,d\nu(v)d\nu(w)$ and $F^\top(v,w)=F(w,v)$. For functions use the corresponding one-variable integral. Write $\int_\partial$ for $\sum_{\sigma=\pm1}\int_0^2 dz/2$ with the displayed group used in the integrand.

In the order of (183), the limits of the board term and the trace with $R$ are
$$
 \begin{aligned}
 W&=-\int g^2(2 t_0t_1+T)\,da
           -2\sum_h\int_\partial g(h,z)^2 t_{1-h}(h,z),\\
 J&=\langle\mathsf L,\mathcal B\rangle
        +2\sum_h\int_\partial \mathsf L(j,l_h)g(h,z)t_{1-h}(h,z).
 \end{aligned}
\tag{187}
$$
Indeed in $W_n$ the factor $d_i^h$ fixes the row, pays for the missing normalization and cancels its group sign against that of $t_{1-h,a}$. In $\operatorname{tr}(NR)$ the identity gives zero. The ordinary entries of $R$ and of $N-I$ each have normalization $1/n$. The endpoint entries of $R$ have no normalization, with two directions contributing equally. These facts give (187).

For each $h$ take $k=(\sigma,1-h)$ in the row block and put $l_k=\mathsf L(\cdot,k)$, $a_{hk}=\mathcal A_h(\cdot,k)$. The two traces with one $D$ and the signed trace with two give
$$
 \begin{aligned}
 J_h&=\sum_{\sigma=\pm1}\sigma
     \left(2\langle l_k,a_{hk}\rangle+
             \langle l_k,(\mathcal A_h+\mathcal U_h)l_k\rangle\right),\\
 J_D&=-\sum_{\sigma,\tau=\pm1}\sigma\tau
                \mathsf L((\sigma,0),(\tau,1))^2 .
 \end{aligned}
\tag{188}
$$
The first follows by expanding the diagonal of $N B_h N$ at the marked row. A row of $B_h$ has no shift part. The identity on both sides gives zero and the two single identities give the first inner product twice. In the remaining term, the shift part has one less sum and no $1/n$ in its entries. For $J_D$ disjoint endpoints force both inverse entries to come from $N-I$, and symmetry gives the square. The row-row kernel is continuous, including at these corners, by (184).

Finally put
$$
 \begin{aligned}
 J_{00}&=\langle\mathcal A_0,\mathcal A_1\rangle+
           2\sum_h\int_\partial \sigma g(h,z)\mathcal A_{1-h}(j,l_h),\\
 J_{10}&=\langle\mathcal D_0,\mathcal A_1\rangle+
           \int_\partial \sigma g(1,z)
                  \{\mathcal D_0(j,l_1)+\mathcal D_0(l_1,j)\},\\
 J_B&=-J_{00}-2J_{10}-\langle\mathcal D_0,\mathcal D_1^\top\rangle .
 \end{aligned}
\tag{189}
$$
In $\operatorname{tr}(N B_0 N B_1)$ the term from two identities has zero shift-shift contribution, giving $J_{00}$. The two terms with one identity are equal by transposition and cyclicity. For one such term $(N-I)B_0$ has scaled kernel tending to $\mathcal D_0$. Pair with $B_1$ in the trace to get $J_{10}$, using both directions of its shift entries. With no identity, pair the two products with transposed arguments, giving the last contraction. This proves (189) with the sign of (183).

We detail the face prescriptions for these assertions. In every free kernel product with two independent arguments the possible jumps in a direct incidence have equations $s+x=0,2$ or $z-s=0,1$. The factors $t_h,T$ also have panel cuts at integer coordinates. These pieces are bounded with continuous one-sided extensions. Ordinary sums therefore converge by the boundary-box argument. With a fixed row at 0 or 1, the remaining column or score still varies, so all cuts in that variable meet it in only finitely many points. In (187) and $J_{00}$ the pair $(j,l_h)$ reconstructs the marked row. The entries of $\mathsf L$ and $\mathcal A_{1-h}$ there must use the inside value, as proved after (184). In $J_{10}$ the middle variable in $\mathsf L\mathcal A_0$ is free, and the cuts for either factor in it are still proper faces. For the other part $\mathsf L\mathcal U_0$, evaluation on a column-score pair uses only column-column or score-score values of $\mathsf L$. Both are continuous by (184). In the last contraction the two outer variables are free, and the two inner integrations, when present, have separate variables. A shift changes an argument by an integer and its type, and leaves the two outer variables independent. Hence no additional choice of side is needed. These checks also show why strips discarded in the convergence of (186) have vanishing weight. Equations (179) and (183) now give
$$
 \boxed{\displaystyle a_+-a_-=
    (-2W+J+J_0+J_1+J_B+J_D)/16 .}
\tag{190}
$$

**PROVED · Stress test.** The step most vulnerable to a missing term is identification of a length difference with endpoint derivatives. At a column-score edge traversed twice the same row interval test would occur twice. As indicators their product equals one such test, whereas differentiating their weights counts both. The cancellation at degree two before the lattice calculation removes exactly this case. The surviving twice-traversed row-score edge repeats a column test only, which carries no weight. For all the other terms the integer pair pivots and triple independence in Section 30.3 are what justify the replacement of the two added exterior layers. Using just separate first-order approximations for each layer would leave an uncontrolled error after multiplication by $n^2$.
