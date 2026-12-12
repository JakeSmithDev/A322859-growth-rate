## 28. The first new period

**PROVED · Theorem.** A smaller oscillation in A322859 has period four. It first occurs in the **third** coefficient. More precisely there exist constants $a_e,b_e$ for $e=1,-1$ such that
$$
 \log\frac{P_n}{C\rho^n}
   =\frac{c_e}{n}+\frac{a_e}{n^2}
       +\frac{b_e+\tfrac12\Delta_4\cos(\pi n/2)}{n^3}
       +O(n^{-4}),\qquad e=(-1)^n ,
\tag{152}
$$
where
$$
 \Delta_4=\frac12\int_0^{3/4}
    g_*(1/2,y)g_*(1/2,y+1/4)\,g_*(0,y)g_*(1,y+1/4)\,dy>0 .
\tag{153}
$$
Thus the coefficients at $n=0$ and $n=2$ modulo 4 differ by exactly $\Delta_4$ at this order, with no corresponding difference between the two odd classes. Here the residue notation for a coefficient refers to its periodic extension.

**NUMERICAL.** Rational bounds for (153) are
$$
 0.3114622629800190247953\ \le\ \Delta_4\
                  \le\ 0.3114622629800190248086 .
\tag{154}
$$
Section 28.6 gives the calculation and two tests. The proof of (152)–(153) is independent of those tests.

**PROVED · General statement.** For a density $g$ on the board and $0<r<1$ write
$$
 I(g,r)=\int_0^{1-r}
       g(1/2,y)g(1/2,y+r)g(0,y)g(1,y+r)\,dy ,
$$
and put $I(g,r)=0$ for $r\ge1$. Write $g^\top(x,y)=g(y,x)$ and let
$B_2(t)=t^2-t+1/6$ on $[0,1]$, extended periodically. For any fixed primitive slope $u\ge v\ge1$, use its maximizing $g$ and $d=uv$. There exists a function $b_{u,v}^{(3)}$ of period dividing $d$ such that in (129)
$$
 \begin{aligned}
 c_3(n)=b_{u,v}^{(3)}(n)&+u I(g,v/(2u)) B_2(n/(2u))\\
             &+v I(g^\top,u/(2v)) B_2(n/(2v)).
 \end{aligned}
\tag{155}
$$
For the original problem $u=2,v=1$ the last term vanishes and the difference of the other two even-class contributions is $2I(g,1/4)(B_2(0)-B_2(1/2))=I(g,1/4)/2$. At $1/4$ and $3/4$ the polynomial takes equal values. This proves (152) from (155) and (129). Positivity in (153) follows from the positive lower bound on $g_*$.

We prove (155) by isolating the only configuration capable of a new period. For a common row, it consists of two column-score incidences, each with the score of the other cell. They require two reconstructed rows to be in the board simultaneously. The second term of this kind is obtained by exchanging rows and columns.

### 28.1. When a boundary can matter

**PROVED · A strengthened lattice lemma.** We use (140) also with an integer offset $c_j$ in each right side $n b_j+c_j$. Say a list of $k$ independent rows is onto if the corresponding map $\mathbb Z^r\to\mathbb Z^k$ is onto. For a single row this is precisely primitivity by the integer elimination in Section 27.1. A unit minor suffices in any dimension by its integer inverse. Take $p=1,2$ or $3$. Mark some of the dividing planes $A_j w=b_j$ on which the leading smooth weight vanishes, where $w=z/n$. Suppose

* every independent list of fewer than $p$ rows is onto, and
* every independent list of $p$ **unmarked** rows is onto.

Then the scalar sum has coefficients fixed by $n\bmod d$ through order $p$, with error $O(n^{-p-1})$. Smooth extensions to the finite orders used below suffice. When $p=0$ we use just the leading comparison with error $O(1/n)$, by the boundary-box estimate and bounded first derivatives. Bounded boxes can always be imposed using the original coordinate cuts. In transformed coordinates containing boxes may be taken strictly larger than all domains under consideration, so they never give actual layers.

Here is an induction proving the assertion, including the offset issue. Remove identically constant tests after evaluating them for large $n$. First use zero offsets, so the periodic expansion is known by Section 26.1. Apply the difference proof of (141) to order $p$, with $L_j$ defined by the same formula. The common part can use the full old sum of each $L_j$ at cost of subtracting the old-only sites. These full sums are needed only through $p-j$, so the induction hypotheses without any marked cuts apply. The changed sites of the original functions have a factor $1/n$ from their layer. For $p=1$ a marked changing layer costs $O(n^{-2})$ without any pivot, because the function vanishes on its limiting plane, all these points are $O(1/n)$ away, and the sites have normalized mass $O(1/n)$. The same estimate works for an offset change.

In every other needed layer its row is primitive. Change integer coordinates as in Section 27.1 to make that row a single coordinate. Substituting the prescribed layer value leaves each other test with an integer normal and a right side of the permitted form. If the layer row and several further independent rows together were onto, the projected further rows are onto on the remaining variables. Indeed prescribe zero for the layer component and any integer list for the others. Independence also passes to this quotient exactly when the rows together with the layer row were independent, by pivot elimination.

For an unmarked layer the leading restriction of the weight to it still vanishes on the projected marked planes. Therefore the induction hypotheses hold at order $p-1$. If the first layer is marked, its leading restriction vanishes identically. All the terms then have an extra $1/n$. Terms coming from Taylor corrections in the weight or the change of scale, including subtractions for the overlap, also have this extra $1/n$ or more. For these terms order at most $p-2$ on the layer suffices, and every required independent list is onto even without markings. The restricted weights and Taylor corrections have the required smooth extensions by affine substitution. These arguments prove the required expansion of the difference through order $p$ with the stated error. Coefficients of lower orders of the original sum are already fixed on the class by induction. The order-$p$ difference of the unknown coefficients is therefore constant there. Summing round the finite cycle as in Section 27.1 proves it zero.

Finally compare fixed offsets with zero offsets by the first-failed-test partition of Section 27.1. There is no common-site change of function in this comparison. The same reasoning for the layers applies with the induction hypothesis at smaller orders, which already allows offsets. This proves the assertion for offsets too and closes the induction.

**PROVED · Use for piecewise formulas.** At a continuous join of two smooth univariate panels we can write the function as the extension from the left plus the indicator of the right side times the difference of the extensions. The latter difference vanishes at the join. For many joins start with the leftmost extension and add each consecutive difference on its indicated side, so the formula telescopes. The extensions to a fixed surrounding interval are obtained by finite Taylor polynomials as in Section 27.1. At a join either indicator convention gives the same value. After multiplication, a term carrying a particular indicator has a smooth factor vanishing on its plane, so it can mark that cut in the strengthened lemma. The needed finite numbers of derivatives suffice for the expansions invoked in (130)–(141), including on all faces. We will only mark cuts of the leading integrands. At lower accuracy we can afford the full set of cuts.

**PROVED · Determinant through third order.** Apply (143)–(145) again at order three. In a fixed trace all independent pairs of rows of the tests have a unit minor by Section 27.2. In the leading integrand mark the internal panel cuts of continuous factors $A,B,H$ as just explained. These are the only cuts of the row-column kernel other than the single-coordinate box restrictions. A coordinate-score incidence also tests whether the reconstructed coordinate is in the board. Keep these tests unmarked. With signs and box faces included, the possible unmarked directions are
$$
 X,\quad Y,\quad s,\quad s+X,\quad Y-s.
$$
Change the sign of every $X$. The resulting normals are signed coordinates or differences of coordinates. Every independent subset is onto. To see it, regard a coordinate as its difference from an added vertex of fixed value zero. Any cycle of the edges would give a linear dependence by summing the signed differences. A system without cycles can be solved with arbitrary integer right sides by choosing the fixed vertex as root of its component, assigning zero to one root in every other component and propagating along the unique paths in the components. Two different paths to a vertex would give a cycle. This proves the onto assertion.

The order-three lemma applies to the leading integrand. At the next order we need only the pair test already verified, then the single-row test and the leading limit. The same reasoning covers $\sum p_{ij}^2$. Consequently the order-three coefficient of $\log C_n$ has period dividing $d$. The corresponding assertion for $nV_n$ already holds at all orders by Section 26.2.

### 28.2. Reducing the angle average to its first-order terms

**PROVED · A translation argument.** In (136) take $b=4$ and use (146)–(150). We say a term is of power $j$ if the power after its homogeneous equality eliminations and Gaussian pairing is $n^j$, outside a sum with normalized variables and bounded kernels. We can discard powers below $-3$ for the present purpose. A term of power $-3$ has a leading limit after removing that power, independent of residues by Section 20.2. A term of power $-2$ needs one more order, and we now show that this order has period dividing $d$ for **any** rank of the homogeneous equalities. We include the details because using a separate common denominator for arbitrary pivot columns would give a weaker conclusion.

Expand distinctness tests by inclusion and exclusion. Tests on sites of the two coordinate blocks compare only sites of the same family, since sites in different blocks are already distinct. All imposed equalities are homogeneous equalities between two coordinates of one family, or between scores, which can include $Y-X$. Parameterize their integer solutions by a basis of the lattice of solutions. For an explicit procedure take any nonzero equation, divide out the gcd of its coefficients, and apply the integer column operations of Section 27.1 to put it in the form of one coordinate equal to zero. Substitute this zero and repeat on the other equations. Each step removes one independent equation. At the end the remaining free integers give each solution once. Solutions in the original bounded boxes have the free integers in a bounded multiple of $[-n,n]$ because the changes of basis have fixed integer inverses. The prescribed congruences give a union of fixed residue classes of the free integers modulo $d$.

Reduce to the Taylor coefficients (144). If there are new internal coordinates or scores, include them too in the variable list. The homogeneous system is preserved by translating every $X$ by the same integer $a$, every $Y$ by $b'$ and every free score by $b'-a$. In particular each pair of translations $(a,b')=(1,0),(0,1)$ gives a vector of integer solutions of the homogeneous equations. A nonconstant cut is the boundary of a coordinate, a score or one of (145), possibly with a score replaced by a cell form. Its change under the translations is $a,b'$ or $b'-a$, up to sign. Hence in the integer basis its normal takes value 1 or $-1$ on an integer vector. It is primitive. This argument is on the underlying lattice before splitting by residues, which is exactly where primitivity is required for (140). The residue split only sets the step $d$ of each free variable. The first assertion of Section 28.1 now proves the desired period for power $-2$ by Section 27.2. It also proves the first-order assertion about arbitrary normalized sums of this form whenever it is needed below.

**PROVED · Locating the power $-1$ terms.** These are the only terms that could contribute a new period at order three. Indeed the sole power-zero contribution is the constant 1 as in Section 27.3. In taking the log in (136), the products of its first and second coefficients again have period dividing $d$ by Section 27. Thus we examine the expression before this last log.

First suppose the permanent multiplier contributes a nonconstant term. For power $-1$, (149)–(150) require $h=H_1-1$, $m=2H_1$, $r_0=s_1=0$. Each exponent factor at this minimum leaf count would contribute at least one formally distinct raw position. Its variable list is disjoint from that of the permanent multiplier, so it cannot have an identical partner. This contradicts $s_1=0$ at $r_0=0$. There are therefore no exponent factors and $H_1=m=0$. In this case there is no identification of different raw score forms and no Gaussian pair. Indeed $q-p$ in (150) can be zero only when $q=p=0$. The angle factors give constants, since formal repetitions are within a position of the same score. After discarding exclusions imposing an extra independent equality, which have power at most $-2$, the remaining entries depend only on $P$ and $R_0$ and coordinate constants. The scaling fields would require leaves. The cuts after (144) are just the single coordinates and $Y-X$. Thus the normalized sum has period dividing $d$ through order two by Section 27.1.

If both the permanent multiplier and the exponent polynomial supply their constant terms, the correction from $\mathcal H$ in (94) uses only $J$ on free score variables, with no cell substitutions. Applying (144) gives only the pairwise cuts (145) without substitutions, so again Section 27.1 applies. In the remaining terms the multiplier contributes 1 and there is at least one factor from (147) or the determinant exponent.

When $r_0=0$ the raw positions are formally distinct by Section 27.3. Hence $s_1+m$ is the total polynomial degree in $\xi$. By (150) it is at most $2H_1+2$. Each factor from (147) has degree at least three, and every determinant-exponent factor has degree at least one. Thus each factor contributes at least one unit to the difference of degree and twice $H_1$, and there can be at most two factors. With one factor we need only degrees three and four of (147), or degrees one and two of the determinant exponent. With two factors we use only the lowest degree of each.

When $r_0=1$, (150) requires $m=2H_1$ and no singleton raw class. If raw positions in two different factors have an equality, no distinct equality is proportional to this one. A within-factor equality has zero coefficients on the other factor, and two cross equalities could be proportional only if the two score forms in each factor were proportional. Two forms $Y-X$ on the same list of formal variables can be proportional only when identical. Thus there is exactly one identified pair and there must be just two raw positions altogether. Every factor at the minimum leaf count contributes at least one. This again leaves at most two factors with degree at most $2H_1+2$.

Otherwise every equality is within one factor. The positive rank one and the lack of singletons force just one factor, since every factor needs a nonsingleton class. The raw forms in (147) are linearly independent. To see this, begin with the possible outer raw cell. Each further raw edge in (146) introduces its own complementary coordinate with nonzero coefficient, irrespective of the identity or regular part of $Q$ chosen. Order the added cells by the stage at which their indices are introduced. In a hypothetical linear dependence take the last raw cell with nonzero multiplier. Its new coordinate is absent from all earlier cells, a contradiction. The outer cell alone also has a nonzero coefficient. Grouping $k$ independent forms in classes of size at least two has equality rank at least $k/2$ because each class of size $h'$ supplies $h'-1$ independent differences. Thus there are at most two raw forms in this case.

A determinant trace with no leaves uses only raw edges and entries of $R_0-I$ after identity removal, or is the single term (148). Whenever there is an edge of $R_0-I$, the raw edges are paths and their forms are independent by removing an endpoint of a path and its one incident edge successively. If the entire cycle consists of raw edges, it has even length $k\ge4$, since the two-edge case was removed. Any $k-1$ of its forms are independent by the path argument. Therefore the rank of the imposed differences is at least $k/2-1$. Indeed before substituting the forms the differences have rank at least $k/2$, and the map from their formal coefficient space to linear forms has a kernel of dimension at most one. Only the four-cycle remains possible. This proves the claimed list of factors including the one exceptional fourth trace. Larger values of $r_0$ are excluded by (150).

**PROVED · Identifying this list with the earlier formula.** In (146) through degree two we have $w=w_1+w_2$, since on the second and all later iterations the quadratic correction is precisely $-Qb$ of Section 19.2. In (147) through degree four, the insertion of $w_2$ into the cubic expression contributes $b^\top w_2$, and the deterministic quadratic term contributes $w_2^\top H w_2/2$. They sum to $-b^\top Qb/2$. Thus the two degrees are exactly $u(x),h(x)$ of (108), where $u(x)$ denotes the polynomial there. The two degrees in the determinant exponent give $l(x),q(x)$ by (148) and the trace expansion of Section 23.2. The exceptional fourth trace has multiplier $1/8$. We have therefore recovered the right side of (109) for all possible power $-1$ terms in this case. This argument uses the full polynomial of Section 26, so it does not require that the error of a first-order approximation should automatically be free of a new period.

We verify that using the real Gaussian evaluation in Section 23.3 discards only powers at most $-2$ once matched terms have been subtracted. In the even degrees $k=2,4,6$, the summation power before imposing equalities and taking the bracket is $h=k/2-1$. At most two raw positions occur and all other positions are separate leaves. Distinct raw forms impose rank one when equated. Therefore a partition into $b'$ classes has rank $k-b'$. Each class of size at least three gives a strict increase beyond the minimum $k/2$ for rank plus half the singleton count, as verified in Section 23.3. All powers are integers, so the resulting power is at most $-2$. With just pairs and singletons, power $-1$ requires the constant for each pair and the linear term for each singleton in (94), with no factor from $\log\mathcal H$, by $2p\ge s_0+3q$ in (150). These are exactly the equality and $J$ parts of the pairing with $-M$ in Section 23.3. A Gaussian term on one of the larger classes obeys the same bound since every singleton needs a $J$ entry, which covers at most two singletons. At a partition into pairs and singletons, using $J$ in place of an available equality pair needs at least one extra covariance of size $O(1/n)$. This matches all terms of power $-1$.

For degrees one and three, there is at most one raw position and the others are leaves. At one position, the degree two in its argument or the product of degree one with the cubic log term are the only possibilities for $q-p=-1$. They give the two terms of $m=-M j$ in Section 23.3. At three distinct positions the only ways to have $q-p=-2$ are Gaussian degree four with no log factor, or degree six with one cubic log factor. They are exactly the terms computed in (111). At a coincident pair the rank has increased by one and the identity $\xi_s^2\equiv-1-2\xi_s$ leaves just the order-$1/n$ terms $-m_r+2J_{sr}$ there. At a triple only the constant 2 is needed. Every extra power of a $J$ entry without an extra sum reduces the power, including those from the expansion of $M=I+J$ in (111) at coincident indices. The fourth trace has the two single-equality contributions in Section 23.3 and the remaining cases have power at most $-2$. All these comparisons are finite algebra after the expansion in Section 26.5. A fixed extra equality, the choice of an additional Gaussian pair or the use of a higher Taylor degree leaves sums of precisely the form covered by the translation argument. This explains why merely replacing a remainder by $o(1/n)$ would not have sufficed here.

It follows that for the purpose of computing the dependence of $c_3(n)$ **beyond** period $d$, we can use
$$
 \frac1n\sum_{j=1}^8 I_j
\tag{156}
$$
with the **finite** arrays in (C.3). Indeed the preceding argument permits the expression inside the limit of (110) at the original finite size. Adding the two finite quantities in (112) divided by $n$ cannot introduce a new period here. Their normalized expressions use just coordinate kernels or just score kernels, with single variables or ordinary matrix entries as in (144)–(145). Section 27.1 applies through second order. The identities (C.1)–(C.3) are algebraic and hold for every fixed primitive slope, with $u+v$ in place of the total score measure 3. They give (156). Only the integral evaluation after those identities in Appendix C specializes to the original slope.

### 28.3. Two cuts that point in opposite directions

**PROVED · The cuts to check.** We need the order-two coefficient of the normalized sum in (156). In (C.3) each single equality with multiplier $n$ imposes exactly one relation. When the scores are equal, write the two cells in coordinates $(X,Y)$ and $(X',Y')$ and substitute $Y'=Y-X+X'$, retaining the range and congruence tests. When a row or column is common, identify the corresponding variables. In $I_5$, expand both conditional sums. The first term then gives a shared vertex with two cells and the other term two cells with one kernel between the designated vertices. There are no other identifications to impose. In particular the common cell in $I_8$ uses only one cell from the start. All these sums are normalized in the free variables, since an eliminated variable of weight $1/n$ and the equality factor $n$ cancel.

Use (143)–(144) for $S,G,U,J$. Specifically $S$ is obtained from the first inverse, $J,U$ from the second, and $G$ by subtracting the first kernel and adding the constant of (C.1) in the coordinate block of the second inverse. The first Taylor term for $U$ is $-n E$, so we can separate
$$
 U=-n E+U^{\rm rem}
\tag{157}
$$
at $\zeta=1$ by adding $\zeta n E$ to its family in (143) to form the remainder family. Every positive Taylor degree of $U^{\rm rem}$ that can occur is at least two. Hence in each chain for this remainder there is an internal variable between the two given endpoints. All internal variables of different chains are freely summed separately.

For the leading direct entries mark the continuous panel joins as in Section 28.1. For the order-one coefficient of the entries only single-row primitivity is needed, which follows from translation even with the cell identifications. For the leading entries the unmarked planes are precisely box tests on the variables and tests for reconstructed cells to lie in the board. Congruence tests merely select residue classes as before. A free score in $I_4$ is treated like an internal variable in the following argument. We check which two independent unmarked cuts might fail the onto condition.

Every normal has a type according to which of $a,b',b'-a$ it gives under the translations in Section 28.2, allowing a change of sign. If the types are different, the two translations act by a two-by-two integer matrix with determinant $1$ or $-1$, so the pair of normals is onto. This leaves pairs of the same type. For those involving internal variables use the following facts.

* An internal variable appearing in only one of the two normals has coefficient $1$ or $-1$, since it appears only in a single-coordinate test or in a two-coordinate reconstruction. The other normal is primitive. Prescribe its value first, then use the exclusive variable to set the first value. This proves the pair is onto.
* If the same two internal variables occur in both normals, the reconstruction is determined by their families, so the normals are dependent. If just one occurs in both, and there are no other internal variables, its sign can be taken equal in both by orienting the normals according to their type. A single-coordinate test of this variable cannot be paired with a reconstruction using it of the same output type, because a reconstruction uses two different input families and outputs the third. Thus two independent tests here would have to be reconstructions with different external arguments of the same family. After subtraction their difference is the difference of those two arguments up to sign.
* The nonzero differences of two external arguments in a single family are primitive. With no shared vertex they are differences of rows, columns or scores of two independent cells. With a shared row or column, the score difference is just a difference of the unshared coordinates up to sign. With a shared score $Y'-Y=X'-X$. In each nonzero case some coefficient is $1$ or $-1$. This proves the pair is onto by first prescribing the difference, then adjusting the common internal variable.

**PROVED · Pairs of external cuts.** Without internal variables, the possible unmarked box tests are on the cell coordinates and any independent score. A test for an incident coordinate and its own score merely reconstructs the other coordinate. For two cells with scores $s=Y-X$, $t=Y'-X'$, the additional tests from $U$ between different cells can only be
$$
 Y-t,\quad Y'-s\qquad\text{or}\qquad X+t,\quad X'+s .
\tag{158}
$$
The first two are of row type and the last two of column type. A direct row-column entry has no such test since both variables are already in their respective board intervals. Its possible internal score-panel cuts were marked. The extra free score and the separate vertices in $I_1,I_2$ have already been covered by the argument for internal variables or directly by (145).

For independent cells each pair among the row-type forms $X,X',Y-Y'+X',Y'-Y+X$ is onto. For two singletons this follows directly. For a singleton and a cross form adjust one of the $Y$ variables after setting the singleton. For two cross forms use $X,X'$ as pivots. The column-type forms have the same property by interchanging the families and negating the scores. With equal scores all four cross arguments already equal cell coordinates. We may prescribe the pair of row inputs $X,X'$ freely, setting $Y=0$ and $Y'=X'-X$. For prescribed column inputs $Y,Y'$, set $X=0$ and $X'=Y'-Y$. Both pairs are therefore onto.

If there is a shared row $X=X'$, both column reconstructions reduce to available columns. In the row-type list a singleton paired with a cross form still gives an onto pair. But the two remaining arguments
$$
 X+Y-Y',\qquad X+Y'-Y
\tag{159}
$$
have sum $2X$, so their two integer values cannot be prescribed independently. For a shared column there is exactly the transposed possibility. This exhausts the pairs. Only a product of both direct terms from (157) on the corresponding two cross incidences can require this exception. A longer chain supplies a separate internal argument at each of its endpoint edges.

**PROVED · Coefficient of the exceptional term.** In $I_5$ two cells sharing a vertex use the kernels in their respective $h_a,h_b$ only internally to each cell. The other part of $I_5$ has no equality and just one kernel between cells. The terms $I_1$–$I_4,I_6,I_8$ have no such shared pair of different cells. In $I_7$ with common row, $P_R$ of (C.2) has exactly one product of the required two $U$ entries, namely $U_{jt}U_{ls}$ from $uw'$. The terms involving $x$ are only linear in the $U$ entries. Likewise for a common column the exceptional term is $U_{it}U_{ks}$ in $P_C$. Remove from each product only its direct-direct part, using (157), including the signs. All remaining terms meet Section 28.1 with $p=2$, by the preceding checks. In particular when two cross score-panel cuts coincide with nontrivial lattice denominator but are continuous, these cuts can be marked. Section 27.2 gives the period conclusion at $\zeta=1$. Removing the direct-direct parts with their full arrays is legitimate since we have separated them in the parameter family, with the natural factor $\zeta^2$.

Write $g_n(i,j)=np_{ij}$ on the finite board. For the row exception the two columns $j,l$ give legal reconstructions only when $j-l$ is a multiple of $v$, by coprimality. Put $j-l=v k$. The other rows then have indices $i+u k$ at $j$ and $i-u k$ at $l$ by the score equations. Each of the two direct minus signs in (157) is used once. Thus the exceptional part of $\sum I_j$ from the shared row is exactly
$$
 -\frac1{2n^3}\sum_{i,l,k}
  g_n(i,l)g_n(i,l+vk)g_n(i+uk,l+vk)g_n(i-uk,l)
\tag{160}
$$
where all four cells must be on the board. The factor is $-1/2$ times $n^{-3}$ since one equality in the normalized two-cell sum is imposed. The transposed formula for the common column interchanges $u,v$ and uses the transposed density. Transposition preserves the optimizer equations after reflecting the score sign and exchanging the two coordinate factors. This is seen by the change of variables $(x,y)\mapsto(y,x)$, $s\mapsto-s$ and, on the finite board, by exactly the same permutation of incidences. Empty padded scores have vacancy one. Thus the transposed formula needs no new input.

**PROVED · A finite example.** At $n=16$, $u=2,v=1$ take $i=8$, $l=4$, $k=3$. The two cells in row 8 are summation indices in (160). The permutation condition would forbid selecting both. Their scores are $0$ and $6$. Using the other score at each column gives row $2$ at column $4$ and row $14$ at column $7$. In general the legal rows satisfy $2k\le i<16-2k$ for this board and $k\ge0$. There are four at $k=3$ and none at $k=4$. On a board of size $n$ the count becomes $(n-4k)_+$, exhibiting the endpoint $n/4$.

### 28.4. The two reconstructed rows

**PROVED · Inner sums.** We evaluate (160) allowing either order of $u,v$, always positive and coprime. The term at $k=0$ is $-1/(2n)$ times the normalized two-index sum of $g_n(i,l)^4$. Its next coefficient has period dividing $d$ by Section 27.1. The terms at $k$ and $-k$ coincide by exchanging the columns. For $k>0$ write $t=k/n$ and
$$
 b=\min(1/(2u),1/v),\qquad
 D(t)=[ut,1-ut]\times[0,1-vt].
$$
The inner points $(x,y)=(i/n,l/n)$ sample this rectangle including the lower ends and excluding the upper ends. Put
$$
 \begin{aligned}
 W(x,y,t)&=g(x,y)g(x,y+vt)g(x+ut,y+vt)g(x-ut,y),\\
 F(t)&=\int_{D(t)}W(x,y,t)\,dx\,dy .
 \end{aligned}
$$
Use $F_n(t)$ for the sum of the four-factor product of (160) at this $k$, weighted by $1/n^2$. The positive and negative parts together in (160) are
$$
 -\frac1n\sum_{0<k<nb} F_n(k/n).
\tag{161}
$$
On each fixed residue of $n\bmod d$ the inner sum has a uniform expansion
$$
 F_n(t)=F(t)+G(t)/n+H_2(t)/n^2+O(n^{-3}),
\tag{162}
$$
with piecewise smooth coefficients, using separate values at any isolated cuts. The functions on the right of (162) do not use the residue of $k$.

To verify this, use the full-panel expansions of the finite factors from Section 26.2. Split by the residues of $X=vi$ and $Y=ul$ modulo $d$. In the shifted cells their arguments and scores are $X,Y,Y-X$ translated by multiples of $dk$. Hence the only inner cuts are tests of
$$
 X,\quad Y,\quad Y-X \qquad\text{at integers }a n+c d k ,
$$
for fixed integers $a,c$, including the rectangle bounds. Sum first in $Y$. The endpoints in this sum are of the form $a n+c d k$ or $X+a n+c d k$. Their order can change only at a cut $X=a'n+c'd k$ or at a fixed rational value of $t$ comparing endpoints of the same slope. The offsets in (130) for $Y$ are determined by the fixed residues of $n,X,Y$ modulo $d$. The resulting $X$ cuts have the same property. The order of these last cuts changes only at finitely many fixed rational values of $t$. Applying (130) twice therefore proves (162) with its uniform errors. At coincident cuts combine the tests and treat equality explicitly. On each open interval of $t$ the coefficients have continuously extending derivatives of each finite requested order by affine substitution in the integrations. The leading integral uses unshifted samples of $g$, with density one in each of $x,y$ after residue averaging, hence is $F$ as stated.

**PROVED · Smoothness needed at the last summation.** We claim that $F$ has a continuous first derivative, using one-sided limits at $0,b$, and $G$ is continuous with $G(b)=0$. This needs attention because a jump in either $F'$ or $G$ at an interior rational point could give another period.

For $F$ rescale the two sides of $D(t)$ onto a fixed unit square by
$$
 x=ut+(1-2ut)r,\qquad y=(1-vt)w,\qquad 0\le r,w\le1 .
$$
The Jacobian is $(1-2ut)(1-vt)$. Each univariate input to $W$ is continuous and Lipschitz on its whole interval. At every fixed interior $t$, the exceptional lines of $(r,w)$ where one argument is at an integer panel break have area zero. In fact before the rescaling each argument has a nonzero coefficient of $x$ or $y$, and both side lengths are positive. Outside small neighborhoods of those lines the difference quotients in $t$ converge uniformly to the piecewise derivatives, and everywhere they are bounded by the common Lipschitz bounds and the bounded derivatives of the substitutions. Discarding arbitrarily small neighborhoods proves differentiability under the integral. The same neighborhoods and continuity off the lines give continuity of that derivative. At the two ends take the limits from the terminal pieces of (162). Thus $F$ has the claimed regularity. It vanishes at $b$ since at least one side has length zero.

For $G$, first sum the leading continuous integrand $W$ over the rectangle. Its $1/n$ coefficient is
$$
 \begin{aligned}
 \frac12\int_0^{1-vt}\{W(ut,y,t)-W(1-ut,y,t)\}\,dy\\
 {}+\frac12\int_{ut}^{1-ut}\{W(x,0,t)-W(x,1-vt,t)\}\,dx .
 \end{aligned}
\tag{163}
$$
Indeed apply (77) on the unshifted half-open grid to each horizontal slice, whose endpoints are grid boundaries for these $t$. All slices have a uniformly bounded number of breaks and uniformly bounded one-sided derivatives. On an identically coincident panel break use its continuous restriction. Apply (77) to the vertical slices by summing along them under the first integral, and integrate the first edge correction using its Lipschitz bound with $O(1/n)$ error before its extra $1/n$. This proves (163) with uniform $O(n^{-2})$ error. It is continuous in $t$ and vanishes when either side collapses. One pair of endpoints then coincides and the other integral has zero length.

The remaining part of $G$ is the integral of the first-order correction to the four-factor product, averaged over the residues of $i,l$ modulo $u,v$ respectively. In fact the summands of this correction are uniformly bounded and piecewise smooth in $x,y,t$ with the same moving cuts as before. Their normalized sums at fixed residues agree with the corresponding integrals times the residue densities up to uniform $O(1/n)$. For this, boxes meeting any cut have total area $O(1/n)$ uniformly because the normals in $x,y$ are fixed and nonzero. Elsewhere use the uniform derivative bound. This estimate includes any separately assigned values on the cuts. The resulting integral is continuous by the same small-neighborhood argument and bounded by a constant times the area of the rectangle. Thus it vanishes at $b$ as well. This gives a continuous representative for $G$ with the stated uniform first-order estimate. It agrees with the coefficient from (162) on each open piece by taking limits on dense grid samples. At an isolated rational value of $t$ sampled infinitely often along the fixed residue of $n$, the same comparison proves equality of the values. Any isolated point never sampled on the tail can simply use the continuous value. This proves the claim.

**PROVED · Upper endpoint derivative.** If $2u>v$, then $b=1/(2u)$ and only the row interval collapses. Divide $F(t)$ by $b-t$ and use the substitution of the preceding proof. The ratio of the shrinking length to $b-t$ is $2u$, and the rest of the integral converges by continuity. Thus
$$
 F'(b-)=-2u\, I(g,v/(2u)).
\tag{164}
$$
If $2u=v$, both sides collapse, so $F(t)=O((b-t)^2)$ and $F'(b-)=0$. If $2u<v$, the upper endpoint is $1/v$, and any period coming just from this endpoint already divides $d$.

### 28.5. Extracting the new periodic term

**PROVED.** On an interval $[a,b]$ let the first included grid point be $a+\alpha/n$ and the first excluded upper point be $b+\beta/n$ as in Section 26.1. For a smooth piece of $F$, (130) through degree two gives the sum minus integral
$$
 \frac{(\beta-1/2)F(b)-(\alpha-1/2)F(a)}{n}
   +\frac{B_2(\beta)F'(b)-B_2(\alpha)F'(a)}{2n^2}
   +O(n^{-3}).
\tag{165}
$$
In detail, on the interval from the first included to the first excluded point the two corrections are minus half the step times the difference of the endpoint values and $1/12$ of the squared step times the difference of the derivatives, since $1/4-1/6=1/12$ in the recursion. Moving those endpoints back adds the short-interval Taylor terms. Each derivative coefficient becomes $\beta^2/2-\beta/2+1/12$ at the right or its negative with $\alpha$ at the left, proving the formula. Use half-open subintervals at internal cuts. Since $F,F'$ are continuous there the two boundary contributions cancel. For $G$ only the first correction is needed and its continuity suffices for the analogous cancellation. The bounded piecewise smooth $H_2$ contributes only its integral at this accuracy, by the ordinary mesh bound including its finitely many cuts.

At zero the lower offset for (161) is 1. At the upper end the offset is $\lceil nb\rceil-nb$, so $B_2(\beta)=B_2(nb)$ by symmetry and the equal endpoint values of $B_2$. The terms in (165) involving $F(b)$ or the corresponding $G(b)$ vanish. Thus the only term at order $n^{-2}$ in (161) that can have period beyond $d$ is
$$
 -\tfrac12 B_2(nb) F'(b-).
$$
By (164) it contributes $u I(g,v/(2u)) B_2(n/(2u))$ when $2u>v$. When $2u\le v$ it is zero or has period dividing $d$ and $I(g,v/(2u))=0$. The common-column term is obtained by the exact transposition after (160). Restoring $1/n$ from (156) proves (155).

**PROVED · Least joint period.** The coefficients through order three have joint period dividing $2d$ by (103), Section 27 and (155). The first already requires period $d$. Comparing $0$ and $d$ in (155), the row contribution drops by $u I(g,v/(2u))/4$ if $v$ is odd, and otherwise remains unchanged. The column contribution drops by $v I(g^\top,u/(2v))/4$ if $u$ is odd, and otherwise remains unchanged. Both integrals are strictly positive when their second arguments are below 1. Hence the least joint period is $2d$ if $v$ is odd or if $u$ is odd and $u<2v$. In the other cases both nonzero terms themselves have period dividing $d$, which then suffices. To see that no intermediate period is possible, any common period must be a multiple of the least period of the first coefficient, by division with remainder and subtraction of periods. The same reasoning shows the least joint period divides $2d$.

**PROVED · Stress test.** The argument at the upper endpoint would fail if one kept a first-order endpoint term from a nonzero limiting slice, or discarded an interior corner of $F$. The zero area at $b$ removes the former term. Continuity of the derivative of $F$ removes all internal order-two boundary terms, even though the integrand itself has derivative jumps. In the classification of cuts, the pair (159) really fails the onto test. Retaining only single incidences in the pair terms of (C.3) would lose exactly the effect computed here.

### 28.6. Checking the size and the period

**PROVED · Rational integration.** For (153) use $z=2y$ and split $y=(j+t)/4$, $0\le t\le1$, $j=0,1,2$. For the degree-26 trial the four-factor integrand becomes
$$
 A(1/2)^2A(0)A(1)
     \big\{\beta(z)\beta(z+1/2)H(z)H(z-1/2)\big\}^2 ,
$$
using the two equal pairs of score arguments. In this display $\beta(z)=B(z/2)$ and the factors are in the same unnormalized gauge as the trial. Every argument stays on a single panel along each of the three intervals. After substituting affine arguments and multiplying, integrate $t^k$ by division by $k+1$. Include the Jacobian $1/4$ and the overall $1/2$ of (153). By the sharper comparison in Section C.2 the density error is less than $2\cdot10^{-21}$ and both densities are below 1.3. Telescoping the four factors bounds the error by
$$
 (3/8)\,4\,(1.3)^3\,2\cdot10^{-21}<7\cdot10^{-21}.
$$

**NUMERICAL.** The trial result from `code/four_check.py` starts $0.31146226298001902480192363$. With the preceding allowance this gives (154). The original floating-point calculation from the degree-20 Legendre fit was $0.31146226298005425$. The different last digits are outside the precision one can infer from that fit. The panel calculation for general slopes uses a different fit again, with degree 16 on each panel, and for $(2,1)$ gave $0.31146226297999$.

**PROVED · Two tests.** Let $\gamma_n$ denote the standalone finite expression of Section 23.5. Its normalized contractions have expansions by Section 26.1 with the matrix coefficients of Section 26.3. Their constant is the common limit $\gamma$, their first coefficient has period dividing $d$ by Section 28.2, and the part of the second coefficient beyond period $d$ is exactly (155) by Sections 28.3–28.5. Thus, putting $Y_n=n^2\gamma_n$, we have
$$
 \frac{Y_{n-2d}-4Y_{n-d}+6Y_n-4Y_{n+d}+Y_{n+2d}}8
 \ \longrightarrow\ c_3(0)-c_3(d)
       \qquad(n\equiv0\bmod 2d).
\tag{166}
$$
Indeed the weights annihilate constants, linear and quadratic polynomials by direct substitution. The constant contributions from the classes $0,d$ modulo $2d$ have total weights $1,-1$. For $(2,1)$ one can also compare the exact counts. Set $Z_n=n^3\log(P_n/(C\rho^n))$. For any fixed integer $k\ge3$ we have
$$
 \frac{(-1)^{\lfloor n/2\rfloor}}{2^{k-1}}
     \sum_{i=0}^k(-1)^i\binom ki Z_{n-2i}
 =
 \begin{cases}
  \Delta_4+O(1/n)&n\ {\rm even},\\
  O(1/n)&n\ {\rm odd}.
 \end{cases}
\tag{167}
$$
By (152) the first three terms after scaling, apart from the cosine, form a quadratic in $n$ along a fixed parity. Each backward difference lowers the degree by at least one by the binomial formula. Iterating $k$ times gives the displayed sum by expanding the commuting identity and shift operators. On even sizes the cosine changes sign each step and contributes $2^k$ times its current value before normalization. On odd sizes it vanishes. The fixed finite linear combination of remainders is $O(1/n)$.

**NUMERICAL · General-slope test.** The following values of (166) use the complete finite contractions. The last column is the independent boundary integral from (155). The runs use `code/four_slopes.py` and `code/correction.c`, with the full output in `data/four-slopes.txt`. For each slope the compiled pair sums were compared with dense direct multiplication at 12. For the right column the integral uses 32 Gaussian nodes per piece. For the row contribution split $y$ at multiples of $1/(2u)$ since $uy$ occurs translated by multiples of $v/2$. For each score split the section in the variable $X$ at integer values of $X$ and $X+s$ as in Section 22.3. Transpose for the column contribution.

| $(u,v)$ | At $120$ | At $240$ | Predicted limit |
|:--|--:|--:|--:|
| $(1,1)$ | $0.10578169$ | $0.10577059$ | $0.10576689$ |
| $(2,1)$ | $0.31146335$ | $0.31146254$ | $0.31146226$ |
| $(3,1)$ | $0.58475610$ | $0.58468548$ | $0.58466158$ |
| $(3,2)$ | $0.09051504$ | $0.09070210$ | $0.09076350$ |
| $(4,3)$ | $0.55376973$ | $0.55416280$ | $0.55428878$ |
| $(5,2)$ | $-0.00003591$ | $-0.00000914$ | $0$ |
| $(5,3)$ | $0.91500341$ | $0.91576445$ | $0.91600540$ |
| $(5,4)$ | $0.32558242$ | $0.32643555$ | $0.32669043$ |

**NUMERICAL · Permutation test.** For $k=3$, the expression (167) at the even sizes from 24 through 36 is $0.30323,0.35687,0.35528,0.33395,0.32652,0.33087,0.33670$. At the odd sizes from 25 through 35 it is $-0.00664,0.01480,0.02335,0.01591,0.00913,0.00769$. The rough agreement is much less precise than the matrix test. The finite sample shows substantial fluctuations. The complete differences for $k=3,4,5,6$ are in `data/four-check.txt` from `code/four_check.py`. The additional grids of all four classes are in `data/correction-four.txt`. They were evaluated with `code/correction.py`. In particular, the formula for the even-class difference uses no extrapolation of these counts.
