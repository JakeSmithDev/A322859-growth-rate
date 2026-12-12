## 26. An expansion to arbitrary fixed order

**PROVED · Theorem.** Fix a positive primitive pair $u\ge v$, and put $d=uv$. For every fixed $a\ge1$ there are real periodic functions $c_j$ on the integers, $1\le j\le a$, such that
$$
 \log P_n(u,v)=n V_{u,v}+\log C_{u,v}
       +\sum_{j=1}^a\frac{c_j(n)}{n^j}+O_{a,u,v}(n^{-a-1}).
\tag{129}
$$
The coefficients are consistent as $a$ varies. The first is given by (103). In particular for A322859 the remainders in (72) and in the ratio expansion after (73) can be taken to be $O(n^{-2})$. This is an asymptotic expansion to each fixed order. It does not assert convergence as $a\to\infty$ or a common period for the entire expansion.

The proof has three parts. We expand the finite optimizer by correcting its equations, then expand the required matrix inverses and determinants. Finally we show that the angle and Gaussian averages to any fixed accuracy give just finitely many lattice sums with these inputs. We keep track of where a modulus may enter. In particular the finite exponent $V_n$ has coefficients of period dividing $d$, and those of $\log C_n$ have period dividing $2d$.

### 26.1. Sums with moving endpoints

**PROVED.** An expansion here means through $n^{-b}$ with remainder $O(n^{-b-1})$ for every fixed requested $b$, starting with degree zero unless a fixed power of $n$ has been factored out. For arrays it is uniform over the stated grid. A smooth function on a closed piece means smooth on its relative interior, with all derivatives there extending continuously to the closure. We allow separately specified values on faces, which must be smooth in the variables of the face. Only finitely many pieces are used at any given order.

We give the one-variable summation rule. Use an arithmetic progression of step $h=H_0/n$ for fixed $H_0>0$ on an interval $[A,B]$ of bounded length. Either endpoint may be excluded. Treat $A=B$ separately by testing the one possible point. For $A<B$ use $A'=A+\alpha h$ for the first progression point meeting the lower bound and $B'=B+\beta h$ for the first violating the upper bound. Here $0\le\alpha,\beta\le1$, and $A'=B'$ is allowed. Write $T(f)$ for $h$ times the sum from $A'$ up to but excluding $B'$. For a smooth integrand, Taylor integration on the consecutive forward intervals gives
$$
 T(f)=\int_{A'}^{B'} f
       -\sum_{r=1}^{b}\frac{h^r}{(r+1)!}T(f^{(r)})
       +O(h^{b+1}).
\tag{130}
$$
The termwise remainder is bounded by a constant times $h^{b+2}$ and there are $O(1/h)$ intervals. To use values past $B$ extend by the Taylor polynomial at $B$ to order $b+1$. The extended derivatives through this order are continuous and uniformly bounded when those of the original family are. This works even if $A'>B$.

Expand the integral as the integral from $A$ to $B$, plus the integral from $B$ to $B'$, minus that from $A$ to $A'$. Taylor integration on the two short intervals gives boundary derivatives with polynomial coefficients in $\alpha,\beta$ and powers of $h$. Use (130) recursively on the derivatives, to order $b-r$ in the $r$-th term. The recursion stops, since the order drops at each step. Integrals of derivatives of positive order reduce to differences of endpoint values of the preceding derivative. This supplies the expansion with a uniform remainder even for intervals of length less than $h$.

Here is a consequence for scalar sums. Consider finitely many integer indices $i_l$ in bounded multiples of $[-n,n]$ with weights $1/n$, allowing congruence tests on the integers and $n$ with fixed moduli. In the scaled variables $i_l/n$ use finitely many rational affine equalities or inequalities, strict or weak, and a smooth integrand on each resulting piece. Then the sum has an expansion with periodic coefficients. To see this, split first by residues and by all signs of the affine forms, including zero. Eliminate the last variable. Its lower and upper bounds are maxima and minima of finitely many rational affine functions of the others, or it is fixed by an equality. Split the remaining region by their order, keeping strict tests at ties. For a prescribed value, membership in the progression is a residue test after clearing denominators. For an interval, the offsets $\alpha,\beta$ are determined by residues of the other integers and $n$ modulo a fixed multiple of those denominators and the step in integer units. Apply (130) and divide by the fixed step in integer units. Coefficients of the resulting sums are smooth on each remaining piece. For integrals between affine bounds, change variables to $A+(B-A)x$, $0\le x\le1$, with multiplier $B-A$. Repeated derivatives of this expression are bounded and extend from that piece by the derivative assumptions on the integrand. Differentiation under the integral follows by integrating the difference quotients of these smooth functions on the fixed interval, where their derivative errors tend to zero uniformly by uniform continuity. Boundary values from inside the eliminated interval are taken from its own piece. An isolated face in the sum uses its separately prescribed value. The number of remaining choices times their weights is bounded, preserving uniform errors. Repeat until only residue tests on $n$ remain. This proves the assertion, also for products of arrays with expansions of this type by multiplying their finite truncations. A factor $n^m$ for a fixed integer $m>0$ just requires $m$ more orders and allows finitely many positive powers of $n$ in the answer.

### 26.2. Unit panels and the finite optimizer

**PROVED · Smoothness.** Use coordinates $X=vx$, $Y=uy$ and $s=Y-X$. Split the intervals $[0,v],[0,u],[-v,u]$ at every integer. The exact continuum factors in these coordinates are smooth on the resulting closed unit panels. Indeed, Sections 16.1 and 22.1 give at least one continuous derivative on each panel from its own side. The three reciprocal equations, with $\widetilde A(X)=A(X/v)$ and $\widetilde B(Y)=B(Y/u)$, are
$$
 \begin{aligned}
 \widetilde A(X)^{-1}&=u^{-1}\int\widetilde B(Y)H(Y-X)\,dY,\\
 \widetilde B(Y)^{-1}&=v^{-1}\int\widetilde A(X)H(Y-X)\,dX,\\
 H(s)^{-1}&=1+d^{-1}\int\widetilde A(X)\widetilde B(X+s)\,dX .
 \end{aligned}
$$
Integrate over the common domains. For an external variable in an open unit panel, all integration cuts are integers or integers plus or minus that variable. Their order is fixed throughout the panel in each of these three formulas, since the moving cuts in each have the same slope. Suppose the inputs have $r\ge1$ derivatives on their panels. Differentiate $r$ times on each subinterval. Moving endpoint terms use at most $r-1$ derivatives. The integral term uses $r$ derivatives on the translated factor. Change variables to the argument of that factor before the next differentiation. Then only one derivative of the other input is needed inside, and endpoint terms use at most $r$ derivatives. All terms extend to the ends of the external panel from within it, including for shrinking subintervals, by integration on a fixed interval as in Section 26.1. This gives one more derivative of each reciprocal and hence of each factor, proving the assertion by induction.

**PROVED · Mesh types.** From here on use the unshifted grid
$$
 X=vi/n,\qquad Y=uj/n,\qquad s=k/n,
 \qquad 0\le i,j<n,\quad -vn\le k<un .
$$
A type records the family, the unit panel and the residue of the numerator $nX,nY$ or $ns$ modulo $d$. Possible residues for the first two are multiples of $v,u$ respectively, and all are possible for scores. Store integer endpoints separately, with the overall ranges half-open. Fixing $n\bmod d$ determines which endpoints occur and which type each has. On the open intervals write the variable as an integer plus $t$ with $0<t<1$. Each type there uses a progression with step $d/n$ whose numerator residue in $t$ is now fixed. The limiting measure on each open type for the weights $1/n$ is $dt/d$. Endpoints have zero limiting mass.

We use one-variable arrays with smooth coefficients on each open type up to the ends, together with separate endpoint coefficients. Two properties ensure that the expansions retain a period dividing $d$.

* Sums, products and evaluation of exponentials of bounded arrays do so by the scalar Taylor formula with bounded derivatives on the ranges. The same holds for reciprocals or logs when the arguments stay uniformly positive.
* The row, column and score sums of products of these factors do so at **fixed external grid points**. For a row fix $X$ and sum over $Y$, using $s=Y-X$. For a column fix $Y$ and sum over $X$. For a score fix $s$ and sum over $X$, requiring $Y=s+X$ to be admissible. Membership of $nY$ among the multiples of $u$ and all three residues are then determined. In each case the inner cuts are integers or integers shifted by plus or minus the external coordinate, with just one direction of shift in each sum. Their order is fixed on its open panel and the offsets in (130) use only the chosen residues. Use separate values at the cuts if sampled. The resulting integrals and boundary derivatives are smooth up to the ends of the external panel by (130). At an external endpoint use the same summation with any coincident cuts combined.

We record a linear inversion fact to use both here and below. Consider real symmetric matrices of the form $I+K_n/n$ of dimension $O(n)$, with all eigenvalues in a fixed $[a_0,b_0]\subset(0,\infty)$, where $b_0\ge1$. Suppose $K_n$ samples a fixed bounded piecewise smooth kernel $K$ up to uniform $O(1/n)$ error. For each ordered pair of open types assume the pieces are either separated by $t=w$ or by $t+w=1$, or there is no internal cut. Use smooth separate values at ties and for endpoint types. We choose symmetric extensions by assigning transpose values for reversed pairs. This is consistent on all sampled points by symmetry. Write $\mathcal K$ for integration with kernel $K$ against the limiting measure, summing the open types. Values of the output are also defined at endpoint types.

For a bounded piecewise continuous function $f$ with finitely many jumps on each open type, Riemann comparison with the matrix action gives
$$
 \|T f\|_2\le(1-a_0/b_0)\|f\|_2,\qquad
      T=I-b_0^{-1}(I+\mathcal K).
\tag{131}
$$
Here the norm is for the stated limiting measure. Indeed the finite estimate follows in an orthonormal eigenbasis. The sums in each output differ uniformly from their corresponding integrals by $o(1)$, using uniform continuity on each side of the cuts and omitting the bounded number of cells meeting cuts in that slice. The output is piecewise continuous by the same comparison on intervals where the external coordinate varies. Taking limits of the squared norms with weights $1/n$ proves (131). The same reasoning applies when all open intervals are shortened to $(0,1/2)$ and the only cut is $t=w$, with the correspondingly restricted measure.

For such right sides $f$ define
$$
 \mathcal R f=b_0^{-1}\sum_{l\ge0} T^l f .
\tag{132}
$$
The convergence is uniform, including endpoint values. In fact
$\|T h\|_\infty\le (1-1/b_0)\|h\|_\infty+C\|h\|_2$
by boundedness of $K$ and the finite mass. Iterating this with (131) bounds the sup norm of $T^l f$ for $l\ge1$ by a constant times $(l+1)q^{l-1}\|f\|_\infty$ for any fixed $q<1$ greater than both contraction factors. Telescoping gives $(I+\mathcal K)\mathcal R f=f$, and the same series gives a left inverse by applying it to $(I+\mathcal K)f$. For $f$ smooth on full panels, the result is smooth there. First it is continuous on the open panels with continuous one-sided limits by uniform convergence of the iterates. Then use $\mathcal R f=f-\mathcal K\mathcal R f$. With a continuous input the integral on each open pair differentiates once, giving the integral of the differentiated kernel and a boundary value times the derivative of the single moving cut. If the input has $r$ derivatives, these terms have $r$ derivatives by the same formula. The limits at the ends are one-sided and continuous by the fixed-interval substitution. This proves the smoothness assertion by induction. Endpoints may still have separate assigned values.

**PROVED · Correcting the three sets of equations.** Collect all row, column and vacancy logs into a vector $x$. Let $x_0$ be the samples of the exact continuum logs on the unshifted grid. Write $\mathcal F_n(x)$ for the three arrays of residuals of the row and column equations and of the sum of vacancy plus occupancy, each with target one. Add the vector $zz^\top(x-x_0)$ to these residuals, with $z$ from Section 11 extended by zeros on scores. The unmodified residuals are orthogonal to $z$ by equality of the two total board masses, so at a zero the gauge condition is imposed exactly. By (26), its proof for the individual logs and the fixed-slope extensions, there is an exact zero $x_*$ with $\|x_*-x_0\|_\infty=O(1/n)$. The midpoint displacements cost only $O(1/n)$ by Lipschitz continuity, and a constant gauge shift of this size enforces the condition.

The derivative at $x_*$ is (63). Differentiating each cell product in its three logs gives its weight at all three pairs of incidences. The diagonal entries before the gauge correction are one because the residuals vanish. The matrix has a uniform positive lower eigenvalue bound. Indeed $H+zz^\top\ge(1-b)I$ with $b<1$ from (33), and
$$
 2|p^\top E q|\le\sqrt\alpha
       \{p^\top(H+zz^\top)p+\|q\|_2^2\}
$$
by Section 10.3, with fixed $\alpha<1$ including Section 14. The upper bound follows from the same estimates. Replace the weights in the off-diagonal blocks by the unshifted samples of the continuum density divided by $n$. Keep the diagonal ones and the gauge term. The resulting matrix $L_n$ differs by $O(1/n)$ in maximum absolute row sum, hence in Euclidean operator norm by symmetry. Its entries outside the identity are exactly of the form $K/n$ above. For the row-column block the only possible internal break is at integer $Y-X$, for the row-score block at integer $s+X$, and for the column-score block at integer $Y-s$. These give the indicated single cuts, with incidence tests decided by the residues. Thus (131)–(132) apply. Also $L_n^{-1}$ is uniformly bounded in sup norm. For $L_n h=f$, the equation gives $\|h\|_\infty\le\|f\|_\infty+C\|h\|_2/\sqrt n$ by the bounded kernel, while the Euclidean norm of $h$ is at most a fixed multiple of $\sqrt n\|f\|_\infty$ by the eigenvalue bound.

Construct an approximation $x^{(r-1)}$ to $x_*$ starting at $x^{(0)}=x_0$. Assume it is a sum of smooth panel arrays through order $r-1$, with error $O(n^{-r})$, $r\ge1$. Then $\mathcal F_n(x^{(r-1)})$ has an expansion by the mesh operations, beginning at order at least $r$. Indeed the derivative has bounded row sums on this neighborhood, so the residual is $O(n^{-r})$. Any earlier coefficient must vanish by successively taking limits on dense samples of each open type and at the fixed endpoints along the chosen residue of $n$. Write its degree-$r$ coefficient as $f$. Set
$$
 x^{(r)}=x^{(r-1)}-n^{-r}(\mathcal R f)_{\rm sampled}.
$$
The linear action of $L_n$ on the sampled function gives $f+O(1/n)$ at the samples by (130) with the single cuts. Throughout the neighborhood of sup radius $O(1/n)$ about $x_0$, the derivative of $\mathcal F_n$ differs from $L_n$ by $O(1/n)$ in maximum absolute row sum. This follows by comparing to $x_*$, since each exponential weight changes by relative $O(1/n)$ and the sums at $x_*$ are bounded. Integrating that derivative gives a new residual $O(n^{-r-1})$. Integrate it again between $x^{(r)}$ and $x_*$, apply the uniform sup bound for $L_n^{-1}$ and absorb the $O(1/n)$ multiple of the error. This proves $\|x^{(r)}-x_*\|_\infty=O(n^{-r-1})$ and completes the induction.

Formula (27) and (130) give the expansion of $V_n$ with period dividing $d$. The leading two terms are $V_{u,v}+0/n$ by Section 13.2. The argument used full unit panels in solving the vector equations. This matters because the translated argument $Y-X$ of a function with extra interior breaks would produce extra cuts in those equations.

### 26.3. The matrices

**PROVED · Products.** Split each unit panel in half, using the coordinate $t$ in its first half and $1-t$ in its second, $0<t<1/2$. Here $t$ is measured from the nearer integer endpoint. Store the midpoint itself as an additional separate endpoint if present. Everything about the grids in these coordinates is fixed by $n\bmod 2d$, including these exceptional points. Each open type still has step $d/n$ and limiting measure $dt/d$. Each kernel used in $L_n$ has cuts only on the two triangles separated by $t=w$ on a pair of open types. In fact equality of the two full panel fractions or a sum equal to one requires equal distances to the nearer integer. The same statement holds to every order for the exact blocks $P,E$ after the factor $1/n$ is removed. The log factors just obtained have smooth coefficients on **full** panels. Changes of their panels occur only at integers, and the residue of each reconstructed coordinate is determined by those of the other two. The blocks of the two rank-one matrices $zz^\top,ww^\top$ of Section 11 are constants divided by $n$.

Call an array on a pair of types a kernel here if it has a uniform expansion with smooth coefficients on the triangles, separate smooth ties, and corresponding one-variable or scalar values on endpoint types. Matrices of the form $K_n/n$ with these kernels are closed under compatible products and addition. In a product the internal sum with weight $1/n$ splits at the two external arguments, in their given order. Equalities are tested separately, and all offsets in (130) are fixed by residues. This proves the product assertion including all restrictions to ties and endpoints. The integral of a product over the internal variable has the same piecewise smoothness by the substitution used for (130). The trace of a square matrix of this form has an expansion by summing its prescribed diagonal values with weight $1/n$.

**PROVED · Inverses.** Consider a real symmetric matrix $I+K_n/n$ of this kind with the positive lower and finite upper eigenvalue bounds of (131), and write $K$ for the leading kernel of $K_n$. Its inverse is identity plus a matrix of the same kind. To prove this, write $R(t,w)$ for the result of (132) applied in the first variable to columns $K(\cdot,w)$, suppressing the type indices. Use symmetric versions of $K$ on all the pieces. On ties that cannot occur at these residues we are free to assign symmetric values. On ties that do occur, symmetry on the entire tie follows by taking limits on the dense common grid. Endpoint types are treated in the same way.

The series for $R$ converges uniformly in both variables by the bound after (132). It is symmetric, since each finite term is a linear combination of $K$ and its iterated integral products, which are symmetric by reversing the order of integration. All terms are continuous up to each triangle from inside it and continuous separately on the diagonal and endpoint pieces by the product rule above. Thus $R$ has this continuity too. It satisfies, with the sum over internal open types understood,
$$
 R(t,w)=K(t,w)-\sum_{\rm types}\int_0^{1/2}
                      K(t,z)R(z,w)\,\frac{dz}{d}.
\tag{133}
$$
It is smooth on these pieces. Suppose it has $r\ge0$ derivatives on them. Away from $t=w$, differentiate the integral in $t$ on an open type. This gives the integral with $K_t$, plus
$$
 \sum_{\rm types}(K(t,t-)-K(t,t+))R(t,w)/d
$$
with the first index of $R$ in each summand in the corresponding internal type. This follows by splitting at $t,w$, using one-sided limits at $t$. The terms have $r$ derivatives jointly on that triangle by the continuous product rule with the integral split at those two points. The opposite partial derivative follows by symmetry. This proves one more derivative with continuous one-sided limits on each triangle, also giving the one-variable assertion when $w$ is an endpoint. On the diagonal the integral in (133) has the same value as its limit from a triangle, since the possible discrepancy in $z$ is at just one point. Its restriction has all the derivatives just proved there, by taking the trace from that triangle. More explicitly, integrate the tangential derivative on parallel interior segments and take limits using uniform convergence up to the edge, then repeat for higher tangential derivatives. Subtract this restriction from the separately specified smooth diagonal of $K$. This proves the induction, starting with continuity. The proof works uniformly for kernels $\lambda K$, $0\le\lambda\le1$. Indeed the eigenvalue bounds for $I+\lambda K_n/n$ hold with $a_0$ replaced by $\min(a_0,1)$ and $b_0$ unchanged. The uniform series establishes continuity also in $\lambda$, and the derivative recursion preserves joint continuity and uniform bounds on the closed pieces.

Let $R_n$ be the samples of $R$. By (133) and (130),
$$
 B_n=(I+K_n/n)(I-R_n/n)-I
$$
has entries $O(n^{-2})$ and an expansion of the indicated kind. For every $l\ge1$, each entry of $B_n^l$ is at most $C^l n^{-l-1}$ in modulus by bounding every summand, since the dimension is $O(n)$. Hence the exact inverse is
$$
 (I-R_n/n)\sum_{l\ge0}(-B_n)^l .
$$
Multiplication telescopes to identity since the tail tends to zero. At any desired order only finitely many powers are needed, uniformly, so the product rule proves the inverse assertion. Finally,
$$
 \log\det(I+K_n/n)=\int_0^1
   \operatorname{tr}\big((I+\lambda K_n/n)^{-1}K_n/n\big)\,d\lambda .
\tag{134}
$$
Use the derivative proved in Section 15.2. The trace rule and uniform estimates in $\lambda$ justify integrating the coefficients and remainder individually.

Apply this to $I+K_0$ of Section 18.2. Its eigenvalue gap follows from $\|P-J_n\|<1$ with a fixed gap. We get expansions for $R_0$ and $Q=R_0-zz^\top-ww^\top/2$, each identity plus a matrix of the specified form. Products then give $D$, and the bound $\|D\|\le\alpha<1$ gives the inverse for $I-D$, hence $J$. The two log determinants in (48) use $I+K_0$ and $I-D$, by Section 11.2. Also $\|P\|_F^2=\operatorname{tr}(P P^\top)$ uses the product rule. This proves the expansion of $\log C_n$ with period dividing $2d$.

**PROVED · Why a scalar rule is still needed.** In (94) an inserted score could be $uj-vi$ and another could be $uj'-vi'$. After identifying equal scores, a matrix entry may be evaluated at linear combinations of the remaining indices. Its cuts then give rational affine conditions of more than two variables. Section 26.1 allows these general cuts after the matrix inverses have been taken. It imposes no claim that the resulting periods divide $2d$.

### 26.4. Polynomials for the typical complex matrices

**PROVED · Permanent to arbitrary order.** In this subsection all requested powers of accuracy are fixed independently of $n$. Under the hypotheses of (28), for every $b\ge1$ we can write
$$
 {\cal P}(W)=D_B(1)\big\{F_b(B)+O(n^{-b})\big\}.
\tag{135}
$$
Here $F_b$ is uniformly bounded on the stated matrices and is a finite expression in entries of $K=\mathcal B(B)$ and $(I+K)^{-1}$, ordinary matrix products, sums over a fixed number of indices and powers of $1/n$. The number of terms and summation indices depends on $b$. Entries of the identity matrix are allowed, with their equality constraints.

Indeed in (31) keep $0\le l<3b$. For $3b\le l\le\kappa n$ bound (32) by
$2l C^l(l/n)^b\kappa^{l/3-b}$,
whose sum is $O(n^{-b})$ by the choice of $\kappa$. The comparison on two circles in Section 8.2 gives an exponentially small error from all higher orders, so on $|z|\le R_1$ the retained expression approximates the rook polynomial $R(z)$ within $O(n^{-b})$. The same estimate holds for each fixed derivative at 1 by taking coefficients on a fixed small circle about 1. Each retained moment is a sum over finitely many choices of positive degrees and pairings, with at most $2l$ site indices and tests for their distinctness, using entries of $\Gamma(z)$.

For $k\le cn$ expand $\prod_{j=0}^{k-1}(1-jt)^{-1}$ through degree $b-1$ at $t=0$ and evaluate at $t=1/n$, as in Section 18.1. For $k\ge1$ its $b$-th derivative on that interval is bounded by
$$
 b!\,k^{2b}(1-c)^{-k-b}.
$$
The product rule distributes $b$ differentiations among the $k$ factors. The factorials from the differentiated factors cancel the multinomial denominators, there are at most $k^b$ such distributions, and the powers of $j$ contribute at most $k^b$. Thus the total error against $r_k$ is $O(n^{-b})$ by the bound on $R_1$ and $(1-c)R_1>1$. The Taylor coefficient at order $j$ is a polynomial in $k$. To see this write it as $p_j(k)$ with $p_0=1$. Comparing products with $k+1$ and $k$ factors gives $p_j(k+1)-p_j(k)=k p_{j-1}(k+1)$, with $p_j(0)=0$ for $j>0$. Finite sums of polynomials are polynomials since the polynomials $\binom{k}{m}$ form a basis by their degrees and the forward difference of $\binom{k}{m+1}$ is $\binom{k}{m}$. The omitted tails with $k>cn$ are exponentially small by (30) and the geometric coefficient bound on the Taylor terms.

Therefore the Taylor sums against $r_k$ are values at 1 of $p_j(z\,d/dz)R(z)$, with factors $n^{-j}$. Insert the retained approximation just proved. Dividing by $D_B(1)$ leaves the finite operations asserted in (135). In detail, the derivative of $(I+zK)^{-1}$ is $-(I+zK)^{-1}K(I+zK)^{-1}$ by differentiating its product with $I+zK$, and $(\log D_B(z))'=-\operatorname{tr}((I+zK)^{-1}K)/2$ by the trace series. Repeated product rules handle every derivative. Boundedness follows from (28) and the uniform bounds on $D_B(1)$ and its reciprocal.

**PROVED · Replacing the random inverse and scaling.** Use the good event $\mathcal A_n$ of Section 19.1 with the indicated slope changes of Section 22.2. All bounds there for dropping its complement are smaller than $n^{-b}$ for **any** fixed $b$, by the exponential or faster-than-polynomial probabilities and the fixed moment exponent greater than one. For $(1,1)$, as in Section 22.2, retain the larger-event indicator $\mathbf1_{d_{\rm loc}\le\delta}$ on the polynomial side, where $d_{\rm loc}=\|\Delta\|+\|\ell\|_\infty$ denotes the quantity called $d$ in (41). For other pairs set this indicator equal to one in what follows. We use $O_L$ in the sense of Section 19, allowing fixed powers of $\log n$.

On $\mathcal A_n$ there are polynomials in the $\xi_s$ approximating $w$ of Section 10.1 in Euclidean norm to error $O(n^{-b})$ for any fixed $b$. Here and below the coefficients use only **finite sums and products** with powers of $n$ and $1/n$, scalar constants, identities and the deterministic arrays $P,E,Q,R_0,D,J$ of Sections 18 and 26.3. Evaluation at an index $uj-vi$ is permitted. All numbers of factors and summation indices are bounded in terms of the requested order. In particular these expressions grow at most as a fixed power of $n$ on all angle outcomes.

To check the approximation, let $F$ be the row and column residual vector for scaling $Z$ in Section 10.1. Start at zero and apply
$$
 w'\ =\ w-QF(w)
$$
a fixed number of times, replacing each exponential in $F$ by a Taylor polynomial through degree $m$. For precision, in this update $w$ denotes the current iterate and let $w_*$ denote the exact scaling solution. Every iterate is in $\mathcal U$ since $Q$ maps there. At the first step one obtains $-Q\ell$ for $m\ge1$, at distance $O_L(n^{-1/2})$ from $w_*$ by (41). In the region with sup norm $O_L(n^{-1/2})$ the exact update has Euclidean derivative of norm $O_L(n^{-1/2})$ on $\mathcal U$, by $QH=I$ there, (88) and the derivative bounds of Section 10.1. The Taylor replacement costs $O_L(n^{-m/2})$ in Euclidean norm since each residual costs $O_L(n^{-(m+1)/2})$ by the bounded absolute row and column sums of $Z$. Thus for a fixed number of steps, step $j\ge1$ has error $O_L(n^{-\min(j,m)/2})$ by induction. Each new iterate stays in the indicated sup range since its distance from $w_*$ bounds the sup error too. Taking $j=m>2b$ proves the approximation.

Taylor substitution in $W_{ij}=Z_{ij}\exp(w_i+w_{n+j})$ now gives polynomial approximations to $K=\mathcal B(W-J_n)$ to any requested power in operator norm, by the uniform weights and the absolute row and column sum bound. Also $\|K-K_0\|=O_L(n^{-1/2})$ by (88) and (41). Hence
$$
 (I+K)^{-1}=\sum_{l=0}^m\big(-R_0(K-K_0)\big)^l R_0
                     +O_L(n^{-(m+1)/2})
$$
in operator norm by summing the geometric tail. Replacing $K$ by its polynomial approximation here is valid to any fixed order by telescoping the finitely many products. The same applies to (135). Indeed in a finite expression with at most $h$ free summed indices in any term and at most an explicit factor $O(n^p)$, an entry error $O(n^{-B})$ in bounded inputs costs at most $O(n^{h+p-B})$ by telescoping. Choose $B$ after fixing that expression.

**PROVED · Two small exponents.** By (42) and (88),
$$
 \epsilon_1=-\sum_a (w_*)_a-\mu+\xi^\top D\xi/2
                  = O_L(n^{-1/2}).
$$
The solution approximation gives this scalar to arbitrary power accuracy, paying at most $\sqrt{2n}$ times the Euclidean error in the sum. Write
$$
 \epsilon_2=\log D_B(1)-\log C_0(n)
   =\tfrac12\|P\|_F^2+
        \tfrac12\sum_{l\ge1}\frac{(-1)^l}{l}
              \operatorname{tr}\big((R_0(K-K_0))^l\big)
$$
with the branch of (92). The derivation there applies and gives $\epsilon_2=O_L(n^{-1/2})$. The trace series past degree $m$ costs $O_L(n^{1-(m+1)/2})$ even using only the dimension times the operator norm for each trace. Thus this exponent too has polynomial approximations to arbitrary fixed powers. Taylor expansion of $\exp(\epsilon_1+\epsilon_2)$ through degree $m>2b$ costs $O(n^{-b})$, and the approximations inside can be taken to that same accuracy by boundedness of the arguments. Combining with the bounded (135) gives a polynomial $G_b$ of the stated kind such that
$$
 \frac{P_n(u,v)e^{-nV_n}}{C_n}
  = Z_D^{-1}\mathbb E\left[
        \mathbf1_{\rm loc} e^{-\xi^\top D\xi/2}G_b(\xi)\right]
            + O(n^{-b}).
\tag{136}
$$
Here $\mathbf1_{\rm loc}$ is the indicator convention just specified. This follows from (34), scaling the permanent back by $\exp(-\sum (w_*)_a)$, and $C_n=C_0(n) Z_D$. On $\mathcal A_n$ the absolute mean of the remaining exponential is bounded by (45) or (60). Outside it the polynomial growth bound allows removal of its smaller-event restriction using the probability and moment bounds at the start of this argument.

### 26.5. Closing the expansion

**PROVED.** Expand the finite expression in (136) into sums of monomials, separating each possible partition of the inserted score positions by exact equality. The number of partitions is fixed after $b$ is chosen. On every such term apply (94). For the pair $(1,1)$ its error with the retained indicator is exponentially small by the bounded-insertion argument of Section 22.2, which applies to any fixed number and degrees of the insertions. This error stays negligible after any of the polynomially sized sums.

For clarity we can make the Gaussian calculation to arbitrary power accuracy **before** summing the coefficients of $G_b$. At a chosen order $B$,
$$
 \log\mathcal H(v)
  =\sum_{j=3}^{m}\frac{(-1)^{j+1}\mathrm i^j}{j}\sum_s v_s^j
        +O_{L^p}\big(n^{1-(m+1)/2}\big)
$$
for every fixed positive integer $p$ and $m\ge3$, by the geometric remainder and moment estimates of Section 20.1. Its exact value has nonpositive real part and $L^p$ norm $O(n^{-1/2})$ by the same estimates. Taylor expand its exponential through $m$ terms of positive degree, using the exact log in the remainder. The integral remainder costs at most the $(m+1)$-st absolute power of that log divided by $(m+1)!$. In the retained powers, substitution of the displayed polynomial costs $O_{L^p}(n^{1-(m+1)/2})$ by telescoping and Cauchy–Schwarz with higher moments. Each rational $\psi$ in (94) can also be expanded to degree $m$ with $L^p$ error $O(n^{-(m+1)/2})$ by the bounded derivatives in (97). The retained polynomials have bounded fixed moments. Taking $m>2B+2$ and expanding the fixed products thus costs $O(n^{-B})$ in expectation, uniformly in the specified scores. For a term of $G_b$ with $h$ summed indices and explicit growth $O(n^p)$ choose $B>b+h+p$. This justifies the substitution in the entire finite sum.

Gaussian pairing now expresses each surviving term purely in the entries of $J$ and the other deterministic arrays in (136). Odd moments vanish. There are no fractional powers contributed by the pairing formula, since each pair contributes one entry of $J$. Entries of the identity impose equalities of indices, and equality or inequality of inserted scores gives homogeneous linear tests. Every kernel type, cut, endpoint assignment and residue test in Section 26.3 gives a rational affine comparison of scaled integer variables or a fixed congruence, including after substitution of $uj-vi$. Factors involving no sums such as $\|P\|_F^2$ can equally be written as sums. Thus each scalar term has the expansion of Section 26.1 after supplying a compensating factor $n$ for each sum lacking the weight $1/n$. All powers of $n$ are integers. The finitely many periods at each requested order are replaced by their least common multiple.

The result on the left of (136) tends to 1 by (48) and its slope extensions. On each residue of the combined modulus this forces any positive-power coefficients to vanish, by dividing by the largest such power and taking the limit, then repeating. It forces the degree-zero coefficient to equal 1. The remaining coefficients are real and unique since differences of two such approximations on a common refinement, multiplied by the reciprocal of their first different power, must tend to zero on every residue. This argument also proves consistency across orders. Take $b\ge a+1$. The real log series at 1, with tail bounded by the geometric sum of the absolute higher powers, now gives the expansion of the log of (136) through order $a$. Add $\log C_n$ and $nV_n$, using one extra order for $V_n$. This proves (129).

By (103) and uniqueness the first coefficient is the one stated there. For the original pair take $a=1$, subtract the expression at $n-1$, use $1/(n-1)=1/n+O(n^{-2})$, and exponentiate with quadratic error. This gives the sharper form
$$
 \frac{P_n}{P_{n-1}}
   =\rho\left(1+\frac{(-1)^n\Delta_*}{n}
                         +O(n^{-2})\right).
\tag{137}
$$

**PROVED · Stress test.** The highest risk in iterating the argument is a false closure assertion for the grids. If the vacancy corrections were only smooth on half-panels, a breakpoint at $s=1/2$ would move to $Y=X+1/2$ in the row sum. Folding at $1/2$ alone would no longer give the simple product rule of Section 26.3. In Section 26.2 the vector inverse instead acts on full smooth unit panels using only one kind of cut in each block. The half-panel construction comes later, for matrices that are multiplied and inverted without putting their kernels back in the optimizer equations. Still later, the general rational summation rule permits arbitrary cuts but is used only for finite sums. The other possible obstruction is growth in the number of terms. For each fixed accuracy the permanent truncation, the polynomial scaling iteration and the Gaussian expansion each have fixed finite size in that order. The last accuracy is chosen after the number of outer summations is known. No uniform bound in the requested order is asserted.
