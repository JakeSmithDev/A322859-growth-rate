## 27. Second order and successive terms of one parity

**PROVED · Theorem.** For every fixed primitive pair $u\ge v\ge1$, the second coefficient $c_2(n)$ in (129) has period dividing $d=uv$. In particular there are two constants $a_+,a_-$ for A322859 such that, with $e=(-1)^n$,
$$
 \log\frac{P_n}{C\rho^n}=\frac{c_e}{n}+\frac{a_e}{n^2}+O(n^{-3}).
\tag{138}
$$
The coefficients $c_e$ here are the ones in Section 20.4. Consequently
$$
 \frac{P_{n+2}}{\rho^2P_n}=1-\frac{2c_e}{n^2}+O(n^{-3}).
\tag{139}
$$
In particular the sign of $c_e$, when nonzero, decides the eventual direction of change along that parity. Appendix C verifies both signs.

The argument uses the form of the very first lattice corrections. At those orders the periods introduced by general rational elimination in Section 26 can be greatly reduced. We will work in integer coordinates
$$
 X=vi,\qquad Y=uj,\qquad s=Y-X.
$$
In this section they have **not** been divided by $n$. We will write the division explicitly in function arguments. All three kinds of variable have progressions of step $d$ once their residues are fixed. In particular, requirements of divisibility by $u$ and $v$ are included in those residues.

### 27.1. Detecting short periods by a difference

**PROVED · Lattice lemma.** Take a fixed number $r$ of integer variables $z$ in fixed residues modulo $d$. Use bounded boxes with endpoints integer multiples of $n$, and a fixed list of linear tests
$$
 A_j z\ \lessgtr\ n b_j
$$
including the box tests. Here $\lessgtr$ denotes any of $<,\le,=,\ge,>$, and all coefficients are integers. Remove constant tests after evaluating them. Write $P$ for the resulting domain of $z/n$ and take the normalized sum
$$
 T_n(f)=n^{-r}\sum_{z/n\in P} f(z/n).
\tag{140}
$$
Suppose $f$ is smooth up to the edges of the piece being used. We only need $f$ that extend with any prescribed finite number of continuous derivatives to a larger compact box. In the applications they are products of smooth univariate panel functions of affine forms and constants. Taylor polynomials of the requested order beyond the two ends of each panel give these extensions. Allow separate functions on faces by splitting the tests, and fix the class of $n\bmod d$ when choosing tests, functions and residues.

The leading coefficient of (140) is fixed along this class by the Riemann comparison of Section 20.2. The following are sufficient conditions on the list of rows $A_j$.

1. If every nonzero row has an entry $1$ or $-1$, the coefficient of $1/n$ is also fixed along this class.
2. Under the first condition, if each linearly independent pair of rows has a two-column minor $1$ or $-1$, the coefficient of $1/n^2$ is fixed along this class as well.

For the second assertion we use only the case where all entries are $0,1,-1$ and each row has at most two nonzero entries.

**PROVED · First order.** We already have an expansion with some finite period by Section 26.1. Compare $T_{n+d}$ and $T_n$ on the same infinite lattice. On the common sites Taylor expansion gives
$$
 \left(\frac n{n+d}\right)^r f\!\left(\frac z{n+d}\right)
       - f(z/n)= n^{-1} L_1(z/n)+n^{-2}L_2(z/n)+O(n^{-3}).
\tag{141}
$$
Here $L_j(w)$ is the coefficient at power $t^j$ of $(1+dt)^{-r}f(w/(1+dt))$ at zero. The errors are uniform by bounded derivatives and the boxes. For the first order use only $L_1$. The new and old site sets can differ only if at least one test changes. For such a test the integer $A_j z-n b_j$ belongs to a fixed finite set between 0 and $d b_j$, endpoints included, reversing order if necessary. The changed sites are therefore a union of a bounded number of sets on layers
$$
 A_j z=n b_j+c .
\tag{142}
$$
More explicitly, distinguish old-only from new-only, partition each by the first failed test in the other list, and split its bounded integer offset into individual choices. This is disjoint and all further tests have right sides of the form $n b+c'$ for fixed integers $b,c'$. The same construction works with equality tests.

Eliminate a variable with coefficient $1$ or $-1$ in (142). Every remaining tuple gives a unique integer for it. Its residue is either automatically correct or impossible for the fixed class of $n$, since all other residues were specified. The layer now has one fewer summation so contributes a factor $1/n$. Its remaining tests have right sides $n b+c'$ with integer $b,c'$, and the input, including any change from $n$ to $n+d$, has a leading smooth function with uniform $O(1/n)$ error. Ignore the fixed offsets for the leading limit after removing the factor $1/n$. Indeed for every nonconstant test the changed sites lie within $O(1/n)$ of one hyperplane in scaled coordinates. Fixing all but one variable with nonzero coefficient leaves $O(1)$ possibilities per slice, hence total normalized weight $O(1/n)$. Constant tests are evaluated exactly and stabilize. When no variables remain this simply tests the unique assignment. Thus the normalized layer has a common leading limit.

The overlap in (141) can use the full old set at first order since the changed sites have weight $O(1/n)$. We conclude that $n(T_{n+d}-T_n)$ has a common limit along $n\bmod d$. For a periodic expansion this limit equals the difference of the first coefficients at $n+d$ and $n$ along each finer residue, since the leading term is common. A periodic function with constant increment under this shift on one such class has increment zero, by summing round its finite cycle. This proves the first assertion.

**PROVED · Second order.** On a layer (142) each additional row independent of $A_j$ leaves a primitive integer row after the unit pivot. Here primitive means the gcd of its coefficients is 1. In fact subtract the chosen pivot column multiple of $A_j$ from the additional row to clear that column. This leaves all two-row minors unchanged, so any divisor of the remaining entries divides the minor equal to $1$ or $-1$. Dependent rows give only constant tests. The first-order proof works with primitive rows too. For a primitive row $A$ one can complete the elimination after an integer change of variables with integer inverse and determinant $\pm1$ sending $A$ to $(1,0,\ldots,0)$. For detail, swap columns, change signs and subtract a multiple of one column from another, using division with remainder on pairs of nonzero entries until just their positive gcd remains. The process terminates since a nonzero remainder is smaller than the divisor. Repeating with each remaining entry leaves 1. Each operation has the indicated inverse and determinant, preserves a fixed residue class as another fixed residue class, and changes box bounds only to a bounded system of linear tests. A containing box of fixed integer multiples of $n$ may be added after the change. This proves the primitive-row extension of the first-order argument.

The normalized layer sum needs only its expansion through order $1/n$. Substitution of the pivot and the scaling in (141) yield a smooth leading function plus $1/n$ times another smooth function and uniform $O(n^{-2})$ error by Taylor expansion. To use the first assertion with shifted right sides $n b+c'$, first put all $c'$ equal to zero on nonconstant tests. Add back the differences by the same first-failed-test partition, now with layers at the finitely many offsets between 0 and $c'$. Their leading normalized limits are fixed by the primitive-row elimination just proved. Constant tests are again evaluated separately. This supplies the first-order assertion on every normalized layer with its offsets. All bounds are on a fixed containing box, so extension of the smooth factors used in this argument need only be to the finite order used.

In (141) use the full old sum for $L_1$ and subtract the old-only layers at their leading order. For $L_2$ just use the common leading integral. The old-only and new-only contributions of the original functions now use the layer expansions through their first orders. Therefore
$$
 T_{n+d}-T_n=A/n+B/n^2+o(n^{-2})
$$
with $A,B$ fixed on this residue class. As the leading and first coefficients of $T_n$ are fixed, $A=0$ and $B$ is the difference of the second coefficients minus $d$ times the first coefficient. The same finite-cycle argument proves the second assertion.

**PROVED · A useful case.** Suppose that every row is a signed coordinate or a signed sum or difference of two different coordinates, with only one of the sum and difference directions allowed for any given unordered pair. Two independent rows then have a unit minor. For two singletons use their coordinates. For a singleton and a pair use the singleton and a different coordinate in the pair. For two pairs with different supports choose one coordinate unique to each. Identical supports for two pairs give only dependent rows under the stated restriction. This verifies the hypotheses without referring to any vertices of the complete subdivision.

### 27.2. Passing the period test through inverses

**PROVED · Analytic parameter.** We use the two real positive definite matrices
$$
 I+K_0,\qquad
 M_n=\begin{pmatrix}H+zz^\top&E\\ E^\top&I\end{pmatrix}
$$
from Sections 18.2 and 26.2. Here $z$ again denotes the gauge vector and the row and column indices form the first block of $M_n$. Write $A_n$ temporarily for either matrix minus identity. Introduce a scalar parameter $\zeta$, using $I+\zeta A_n$. Keep the finite optimizer itself fixed at its true value, independent of $\zeta$. In addition to the direct kernels, consider
$$
 n\big((I+\zeta A_n)^{-1}-I\big),\qquad
                   \log\det(I+\zeta A_n).
\tag{143}
$$
For each real $\zeta_0\in[0,1]$ there is a complex disk of radius independent of $n$ about $\zeta_0$ on which the expansions of Section 26.3, including their uniform errors, hold. The log in (143) is continued from zero. Here and below we can take a common radius for all the centers.

Indeed the spectra of $I+\zeta_0 A_n$ lie in a common positive interval by Section 26.2 and convexity in $\zeta_0$. For complex $\zeta$ sufficiently close to $\zeta_0$, the norm of $I-(I+\zeta A_n)/b_0$ is still bounded by a fixed number below 1, by the real bound and the uniform norm bound for $A_n$. Use complex absolute values in (131)–(132) and the same norm estimate. Symmetry there uses transpose without conjugation and still holds. The same smoothness and uniform error estimates for the triangular kernels follow by (133), since the bounds used only the contraction, absolute values and bounded smooth coefficients. In (134) integrate along $t\zeta$, $0\le t\le1$, inserting the extra factor $\zeta$ in the derivative. This path stays within the chosen disks about $t\zeta_0$. It gives the continued log since each eigenvalue $1+t\zeta\lambda$ for $\lambda$ an eigenvalue of $A_n$ has positive real part, and integrating its logarithmic derivative starts at zero. This proves the uniform expansions.

For a normalized scalar lattice sum of a fixed product involving the first array in (143) at the specified affine indices, the coefficients in Section 26.1 are likewise obtained with uniform errors on the disks. The cuts and periods used there are independent of the parameter and all derivative bounds are uniform. The same holds for sums of such expressions. Thus along each of the finitely many final residues the coefficients of these expansions, and those of the second function in (143), have convergent power series about each $\zeta_0$. Moreover each Taylor coefficient in $\zeta$ may be extracted **before** taking the expansion in $1/n$.

Here is a proof of the last assertions. Each finite function has power series on the disks by diagonalization and the geometric series for a reciprocal, or its integral for the log. Shrink the common radius if needed so these series converge on the closed disks. For a power series on a disk, its coefficient of degree $j$ about the center is the average of its values on a circle of radius $r_0$ times $e^{-\mathrm i j t}/r_0^j$, with angle $t$ uniform. This follows by direct integration of the uniformly convergent series on the circle. For any uniformly converging sequence of such functions the coefficients therefore converge, bounded by a common constant times $r_0^{-j}$. On every smaller disk the resulting geometric tail proves that the limit has the resulting power series. Apply this first to the leading coefficient as a uniform limit, then subtract it, multiply by $n$ and repeat. The same coefficient integral bounds the error in extracting a fixed coefficient from any uniform expansion. These arguments hold on all smaller circles, so the number of successive orders does not force the radius to zero.

It follows that for any desired coefficient in $1/n$ we can prove equality between two residues by checking **each fixed Taylor coefficient at zero** of the finite functions. Indeed the expansions differ by zero on a disk about zero if those Taylor coefficients agree to the stated order. At any real center in that disk their difference then has all power-series coefficients zero, by dividing by the first hypothetical nonzero power and taking the limit. Repeating at centers separated by less than half the common radius proves equality through $\zeta=1$.

**PROVED · Determinant.** At zero the positive Taylor degrees $l$ of the two objects in (143) are respectively
$$
 (-1)^l n A_n^l,\qquad \frac{(-1)^{l+1}}{l}\operatorname{tr} A_n^l .
\tag{144}
$$
This follows again by geometric expansion and integration. Each matrix entry of $A_n$ is $1/n$ times a direct kernel. Thus each term of the first expression in (144) is a chain of such kernels with $l-1$ intermediate variables of weight $1/n$, and the trace in the second is a cycle with $l$ variables of that weight. The limiting kernels and all higher coefficients for a direct entry come from Section 26.2. Each is a product or sum of panel values at the given arguments and at the reconstructed third coordinate for a cell, with the associated residue and boundary tests. The tests, in addition to single coordinates, use just
$$
 Y-X,\qquad s+X,\qquad Y-s
\tag{145}
$$
at integer multiples of $n$. Each pair of families therefore permits only one direction of cut. Constant gauge entries and same-family entries add no further cuts. On a trace of length two the two directions traverse the same pair of arguments with the same cut. A length-one trace uses only same-family entries.

By the last case of Section 27.1 each fixed trace has its first two coefficients, as well as its leading limit, fixed by $n\bmod d$. Apply the second-order assertion to the leading integrand, the first-order one to the next, and just the leading comparison to the order-two integrand. The weights on every free variable are $1/n$ and the fixed products have uniform Taylor errors by Section 26.2. The same reasoning applies to $\sum p_{ij}^2$ directly. The determinant part of (52) equals $\det M_n$ by eliminating the identity block, so (143)–(144) show that the coefficient at $1/n^2$ in $\log C_n$ has period dividing $d$. This proof bypasses any assumption about whether a new period could arise by splitting the panels in half.

### 27.3. Which score equalities can affect the second order

**PROVED · Keeping the powers of $n$ explicit.** It remains to study (136) to order two, for which take $b=3$. We use the polynomial construction in Section 26.4 with a particular grouping of its terms. Take the approximations inside finite products to sufficiently high precision as there, with final error $O(n^{-3})$. Call a sum normalized when each free index has weight $1/n$. We keep the power $n^h$ outside normalized sums. As coefficients inside them we use constants, scaled direct kernels, and entries of the first array of (143) at $\zeta=1$. This includes $n(R_0-I)$, $n(Q-I)$ by the two rank-one subtractions, and $nJ$ by the lower-right block of (63) after inversion. Indeed the inverse of $H+zz^\top$ is $Q+zz^\top$ and $z^\top E=0$, so that block is $(I-D)^{-1}$. Products such as $nQE$ use the identity part of $Q$ directly and one additional normalized sum for the correction part. All these kernels are bounded. In this bookkeeping a field leaf is a new score variable with its own normalized sum and a factor $\xi_s$, as in $w_1=-QE\xi$. Let $m$ count these leaves. All other occurrences of $\xi$ are called raw and have score $Y-X$ for some cell using existing variables.

Here are details of how to obtain the following three kinds of term in the finite expression.

**PROVED · Scaling vector and scalar exponent.** In the polynomial iteration of Section 26.4 use $QH=I$ on the gauge subspace and explicitly cancel the linear part in each update. With $a$ indexing cells, $v_a$ their coordinate incidences and $t_a(w)=v_a^\top w$, the update is
$$
 w\ \longmapsto\
 w_1-Q\sum_a p_a v_a
       \left(\xi_{s_a}t_a(w)+(1+\xi_{s_a})\sum_{l=2}^{m_0}
                       \frac{t_a(w)^l}{l!}\right)
\tag{146}
$$
for a fixed large $m_0$. This follows by inserting the expansion of the exponential into $F$, using its constant and linear parts $\ell+Hw$ before the terms in parentheses. All iterates lie in the gauge subspace. At a specified coordinate, each term of this vector has $h=0$ and at least one field leaf. Indeed one step uses either the identity of $Q$ or one additional coordinate with normalized summation, and $p_a$ accounts for a normalized summation over the other coordinate of an incident cell. In every multiplied copy use fresh names for the added variables. Induction from $w_1$ proves the assertion. Every term of $w-w_1$ also has total degree at least two in $\xi$.

Use the scalar potential in (90) to expand $\epsilon_1$. At the exact solution this potential is the scalar on the left of (90), before adding the main quadratic term. The cancellation of the deterministic quadratic part about $w_1$ leaves the polynomial approximation
$$
 \tfrac12(w-w_1)^\top H(w-w_1)
   +\sum_a p_a\left\{\xi_{s_a}t_a(w)^2/2+
       (1+\xi_{s_a})\sum_{l=3}^{m_0}t_a(w)^l/l!\right\}.
\tag{147}
$$
Here $w$ is the polynomial iterate from (146). In fact $\ell^\top w+w^\top H w/2$ equals the first term of (147) minus $\xi^\top D\xi/2$ since $Hw_1=-\ell$. The Taylor tail before replacing the solution is $O_L(n^{1-(m_0+1)/2})$ by its sup bound and $\sum p_a=n$. The substitution costs arbitrarily small fixed inverse powers by (146) and the estimates for the iteration in Section 26.4, taking enough steps and a high enough $m_0$.

Each term of (147) has $h=1$ and $m\ge2$. For the first term the identity of $H$ gives one unnormalized outer sum and $P$ in an off-diagonal block gives the same power after two sums. In the second term the cell sum with $p_a$ gives $h=1$. The two or more copies of $w$ or $w-w_1$ give the leaves. In particular at $m=2$ there is at least one raw position in every such term, since the total degree is at least three.

**PROVED · Determinant exponent.** In $\epsilon_2$ use the truncation of the trace series of Section 26.4. Write $K-K_0$ in off-diagonal blocks with entries $p_a y_a$ where
$$
 1+y_a=(1+\xi_{s_a})\sum_{l=0}^{m_0}t_a(w)^l/l!.
$$
The truncation has arbitrary fixed power accuracy by the same estimates. Group the whole exponent before raising it to powers. Replace the combination of $\|P\|_F^2/2$ and the part of the second trace with both copies of $R_0$ replaced by identity by
$$
 \tfrac12\sum_a p_a^2(1+y_a^2)\ \equiv\ -\sum_a p_a^2 y_a .
\tag{148}
$$
The equivalence is inside the finite polynomial in the bracket. It follows from the square identity of Section 23.2 multiplied by the square of the truncated exponential. For $(1,1)$ the same operation is valid with exponentially small error. Indeed (94) with the local indicator has exponentially small error by Section 22.2 and $\psi_{(1+X)^2 h}$ vanishes identically for every polynomial $h$. This last fact follows directly by adding the three values at $X^j,2X^{j+1},X^{j+2}$ in the definition. There are only polynomially many terms of bounded degree with polynomially growing coefficients. We make (148) after truncating the outer exponential, so we require no estimate for the pointwise size of the replaced exponent.

Each term has $h=0$, since (148) uses $p_a^2$ and each other trace has a cyclic list of normalized entries after the identities of $R_0$ are removed. There is at least one raw position or field leaf. When the raw expressions in these traces and in (147) are written before any restrictions on index values, they are all formally distinct. In (146) every inner cell supplying a raw position uses a new complementary coordinate, absent from the earlier expressions. Each copy in a product uses its own such coordinates. In the traces the edges carrying raw factors outside (146) use distinct pairs of consecutive variable positions, with the sole possible repeated pair of two raw edges already removed by (148). A single off-diagonal edge cannot by itself close a cycle. For (147) the outer cell, if present, supplies at most one raw factor. Between separate factors we again use disjoint variable lists.

**PROVED · Permanent multiplier.** The remaining multiplier in (136) comes from $F_b$ of (135). It is 1 plus terms of $h\le-1$, each with $m\ge0$. To check this, expand the derivatives used to form (135) by the product rule, leaving the factor $D_B(1)$ outside. A retained pairing of total degree $2l>0$ uses $l$ entries of $\Gamma$ and at most $2l/3$ distinct sites. Each entry has the factor $1/n$ even after a fixed number of derivatives. In detail, start with $zK(I+zK)^{-1}$. Derivatives at 1 are sums of products with at least one $K$ and any fixed number of factors $(I+K)^{-1}$ by the rule in Section 26.4. Use the finite inverse expansion there, splitting $R_0$ into identity and $R_0-I$. Remove every identity by substitution. Each remaining matrix factor has a scaled kernel and a factor $1/n$, with one normalized internal index between each two consecutive factors. An entry retains a net factor $1/n$, whether its external indices are equal or different. Thus if there are $v$ sites the power is $v-l\le-1$. Their distinctness may be imposed by inequality tests, without increasing the power.

Derivatives of the determinant divided by that determinant add products of traces of the same kind, since the log derivative contains at least one $K$ in each trace. Each such trace has $h=0$ by closing its list of factors. Derivatives in the Taylor terms for factorial normalization at order $j$ already carry $n^{-j}$. The only $l=j=0$ contribution is 1. All scalar occurrences of the scaling vector in these formulas have $h=0$ by (146). This proves the claimed powers. We need no assertion of formal distinctness of the raw positions in this permanent multiplier.

**PROVED · Gaussian powers.** For a product of the preceding terms let $h$ be its total power. Let $H_1$ count the factors from (147). We have
$$
 h\le H_1,\qquad m\ge2H_1 ,
\tag{149}
$$
and $h\le H_1-1$ if a nonconstant permanent term occurs. Use the exact partitions and Gaussian expansion of Section 26.5. Each raw score partition has equality rank $r_0$. Call $s_1$ the number of singleton raw classes. Extend the partition to the $m$ leaves. Let $r$ be the total equality rank and $s_0$ the resulting singleton count. The inequality (98) remains valid even when raw positions are formally repeated, since the new variables are fresh.

After removing these equalities, a particular Gaussian term has power
$$
 h-r+q-p,
$$
where $q$ is the number of sums from powers of $\log\mathcal H$ and $p$ the number of Gaussian pairs. Each such sum contributes one index, and each pair contributes $J_{st}$ with one factor $1/n$. There are at least $s_0+3q$ positions in the pairing, since each singleton insertion has zero constant term in its $\psi$, and the log starts at the cube. Hence
$$
 h-r+q-p\le h-r-\lceil s_0/2\rceil
       \le h-r_0-\lceil(s_1+m)/2\rceil .
\tag{150}
$$
For a dependent equality system this bookkeeping means solving for $r$ variables as in Section 20.2, retaining the induced residue restrictions. The remaining normalized sum is bounded. Additional exclusions on the sites of permanent terms only restrict it further.

In particular all contributions with $r_0\ge2$ are of order at most $n^{-2}$. The only contribution of power zero is 1. In fact equality at zero in (149)–(150) requires $h=H_1$, $m=2H_1$, $r_0=s_1=0$ and no nonconstant permanent term. Now all raw positions are formally distinct, so there can be none. Every factor of (147) with just two leaves would have supplied a raw position, hence $H_1=0$. This leaves no field leaf, so no determinant-exponent term either. Finally $q-p=0$ implies $q=p=0$ when there are no insertions, since $2p\ge3q$. This proves the assertion.

### 27.4. The remaining first-order lattice errors

**PROVED.** Terms of power at most $-3$ need no analysis. For power $-2$ we need only a leading limit of the normalized sum. It is independent of residues by Section 20.2. In particular the equalities used in (150) are homogeneous, with no right sides involving $n$, and the leading kernels are obtained using the unshifted conventions of Section 18.2. This allows any rank in that case.

For power $-1$ we need one further order of the normalized sum. By (149)–(150), $r_0\le1$. All score equalities involving leaves can be removed first by substituting the common score, using one representative variable in a class containing only leaves and an actual cell form in any class containing a raw position. This substitution uses coefficient 1 and introduces no divisibility restriction. A remaining raw equality of rank one has the form
$$
 Y-X=Y'-X'.
\tag{151}
$$
It either identifies two variables of the same family, or has four different variables with coefficients $\pm1$. Multiple equations of rank one reduce to a single such equation. We remove it by a unit pivot. The exclusions of equalities that specify the partition and the distinctness tests among permanent sites can now be handled by inclusion and exclusion. If an excluded equality holds identically, the corresponding part is empty. A nonidentical homogeneous equality added after the substitutions has rank at least one, so needs just its leading limit if of rank one and costs $O(n^{-2})$ if of larger rank. These claims follow from Section 20.2 after imposing the additional equalities, or by solving one independent equation at a time. There is no extra period from this operation.

For the remaining normalized sums use (143) to reduce the first-order comparison to the Taylor coefficients at zero. By (144), all the resulting terms are products of direct entries with some new freely summed coordinate and score indices. Before eliminating (151), cuts test three types of inputs at integer multiples of $n$.

* A coordinate $X$ or $Y$, or a free score $s$.
* The three expressions (145) on arbitrary indices.
* A cell score $Y-X$ substituted for $s$ in any of the preceding tests.

These are all the cuts since the arguments of a matrix are coordinates, free scores or scores obtained by the substitutions. In particular the extra indices internal to a chain in (144) do not require any identification with a previously summed variable. Kernels on the two endpoints of a chain use their specified external indices. Congruence tests still depend only on residues modulo $d$. The nonzero rows in the list have at most three nonzero coefficients, all $1$ or $-1$. If two coordinates of one family occur they have opposite signs, since the possible triples are $X'+Y-X$ and $Y'-Y+X$.

If (151) just identifies two coordinates of the same family, this last sign property leaves the same type of rows or constant tests. If (151) uses four different variables, an affected row involves the pivot and at most two of the other three variables. Consequently at least one of those three, previously absent, acquires coefficient $1$ or $-1$ after substitution. Unaffected rows already meet the first condition of Section 27.1. The residue of the removed pivot is determined by those of the other variables. Thus every fixed Taylor coefficient of this normalized sum has its first-order coefficient fixed by $n\bmod d$, by (140) and the vector expansions of Section 26.2. Here if a test lies identically at a panel boundary, the prescribed endpoint coefficient is used on the entire piece. This argument requires no smoothness across the dividing planes. Section 27.2 transfers the assertion to the true inverses.

It follows that the order-two coefficient of (136) has period dividing $d$. Its first coefficient is already independent of $n$ by Section 22.2, so taking logs preserves this period at order two. By Sections 26.2 and 27.2 the same period holds at order two for $nV_n$ and $\log C_n$. Adding the expansions proves the theorem. For (139), subtract (138) at $n$ from that at $n+2$. The change of $1/n$ is $-2/n^2+O(n^{-3})$ and the change of $1/n^2$ is $O(n^{-3})$. The residue is unchanged, and exponentiation adds an error $O(n^{-4})$ beyond the log difference. The same proof for any fixed primitive slope gives the corresponding step-$d$ formula with main correction $-d c_1(n)/n^2$ after removing the exponential factor.

**PROVED · Stress test.** Two independent cuts such as $s+X=n$ and $s-X=0$ would have a determinant of magnitude two, forcing a half-integer intersection. Allowing both on the same pair too early would invalidate the second-order test. In the finite determinant every direct incidence has only one direction for each pair of families, and (144) restores this property before the test is applied. In the other calculation, repeated scores really can change the possible cut directions. The power estimate (150) leaves at most one independent raw equality when a first-order test is still required. The missing variable in the four-term equation is what gives a unit coefficient after that substitution. The proof makes no claim that a further new period at order three is impossible.
