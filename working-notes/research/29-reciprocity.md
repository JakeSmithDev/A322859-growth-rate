## 29. A reciprocity law and the second parity gap

**PROVED · Theorem.** Certain parts of (129) have a reflection property of their own. For any fixed primitive pair, take the expansions of
$$
 V_n,\qquad \log C_n,\qquad \gamma_n=\sum_{j=1}^8 I_j ,
\tag{168}
$$
where $\gamma_n$ uses the finite expressions of (C.3), with $u+v$ replacing 3 for the total score measure. For each of these three expansions, if $r_j(n)$ is the coefficient of $n^{-j}$, then
$$
 r_j(-n)=(-1)^j r_j(n).
\tag{169}
$$
The negative argument is only in the periodic function. We make no such assertion for the expansion of $\log P_n$ as a whole.

For A322859 this implies, with $e=(-1)^n$,
$$
 \begin{aligned}
 V_n &=V+\frac{v_e}{n^2}+O(n^{-4}),\\
 \log C_n&=\log C+\frac{\ell_e}{n^2}+O(n^{-4}),\\
 \gamma_n&=\gamma+O(n^{-2}),\\
 a_+-a_-&=\ell_+-\ell_- .
 \end{aligned}
\tag{170}
$$
In fact every odd coefficient of $V_n$ is zero. In (170) the $a_e$ are the actual second coefficients of (152), so this isolates their difference using only finite real determinants and the real optimizers. The existence of the coefficients alone would not justify the last line.

### 29.1. Integer sections of a cube

**PROVED.** Let $\mathcal L$ be a linear subspace of $\mathbb R^N$ defined by homogeneous integer equations. Assume it contains the all-ones vector. Write $m=\dim\mathcal L$. Consider
$$
 Q(n)=\#\big(\mathcal L\cap\mathbb Z^N\cap[0,n)^N\big).
$$
On residue classes of some fixed modulus, $Q(n)$ is polynomial in $n$ of degree at most $m$. Extending those polynomials to negative integers gives
$$
 Q(-n)=(-1)^m Q(n).
\tag{171}
$$
In particular $Q(n)/n^m$ has (169). For $m=0$ the assertion is immediate. Otherwise take integer coordinates on the lattice of solutions by the elimination in Section 28.2. The intersection with the closed unit cube is full-dimensional there, since it contains half the all-ones vector with every inequality strict. Its vertices are rational by solving the independent tight equations.

Triangulate it as proved in Section C.3. In the subspace take a direction with all original coordinates positive and transverse to all the simplex faces. Such directions exist by a small perturbation of the all-ones vector, avoiding finitely many proper hyperplanes as in Section C.3. An infinitesimal shift in this direction selects $[0,n)^N$, while the opposite shift selects $(0,n]^N$. The two counts are equal by translation of integer points by the all-ones vector. The shift in either direction assigns each selected lattice point to exactly one simplex.

In the integer coordinates let a simplex have vertices $b_i$ for $0\le i\le m$. Choose $M$ clearing all vertex denominators, and put $g_i=(M b_i,M)$. These vectors form a basis over the reals. In the cone $\sum_i\lambda_i g_i$ the height is $M\sum_i\lambda_i$. At height $n$ the shift condition is $\lambda_i\ge0$ or $\lambda_i>0$ according as the corresponding coordinate of the shift with height zero is positive or negative. The shift coordinates are nonzero and sum to zero, so both conventions occur.

Uniquely split each $\lambda_i$ as a nonnegative integer plus a value in $[0,1)$ or $(0,1]$, respectively. The resulting bounded parallelepiped contains finitely many integer vectors $w$, whose heights $h$ satisfy $0<h<(m+1)M$. For a fixed $w$ the number at height $n$ is zero unless $n\equiv h\bmod M$. In that residue it is
$$
 \binom{(n-h)/M+m}{m}.
$$
Indeed for $(n-h)/M\ge0$ count nonnegative integers summing to that number by placing $m$ dividers among the units. For $n\ge1$ the negative values that arise are only $-1,\ldots,-m$, where the polynomial binomial coefficient vanishes. Reversing the shift interchanges the two interval conventions, pairing $w$ with $\sum_i g_i-w$ of height $(m+1)M-h$. At $-n$ in the original polynomial the congruence is exactly the reversed one at $n$, and
$$
 \binom{(-n-h)/M+m}{m}
   =(-1)^m\binom{(n+h)/M-1}{m}
$$
by the falling product formula. The right side is the reversed count times the sign. Adding over the parallelepipeds and simplices proves (171), hence (169) by comparing powers on each residue.

### 29.2. Moving an identity from power series to the exact factors

**PROVED · Analytic comparison lemma.** Suppose $F_n(t)$ have convergent power series on a complex disk about each $t_0\in[0,1]$, with a radius and bound independent of all large $n$ at that center. Assume that on the real interval they have uniform expansions as in Section 26.1 through every fixed order. For each order $j$, on a common refinement of the residues through that order, the coefficients are analytic in $t$ near the interval. On every residue the operation of taking a fixed Taylor coefficient at 0 commutes with taking the asymptotic coefficients through order $j$. We do not assume the expansions uniform on complex disks.

Here is a proof. Proceed by induction on $j$, and restrict to one residue. Subtract the terms through $j-1$ and multiply by $n^j$, calling the resulting functions $B_n$. For $j=0$ take $B_n=F_n$. On the real interval they equal the desired coefficient plus $O(1/n)$. On some disk of radius $R$ at the given center $t_0$ the $B_n$ are bounded by $C n^j$, by the induction hypothesis on the finitely many earlier coefficients. Shrink the radius so the same holds on the closed disk.

Compare $B_n$ and $B_{n'}$ for $n\le n'\le 3n$ on the chosen residue. Their difference is $O(1/n)$ on the real interval. Choose $r>0$ so that $r/R\le e^{-6(j+2)}$ and a segment from $t_0$ to $t_0+r$ or $t_0-r$ lies in that interval. Truncate the Taylor series of the difference at $k=\lceil(\log n)/6\rceil$. Throughout the complex disk of radius $r$ the remainder is $O(n^j(r/R)^{k+1})=O(n^{-2})$ by the circle coefficient bound in Section 27.2. The polynomial is therefore $O(1/n)$ on the real segment.

Interpolate this polynomial at $k+1$ equally spaced nodes on the segment. The basis polynomial at node $l$ is the product of the $k$ differences from the other nodes divided by its value there. These basis polynomials reproduce the polynomial since their combination agrees at all $k+1$ nodes. Throughout the smaller disk the numerators have modulus at most $(2r)^k$ and the absolute denominators are $(r/k)^k l!(k-l)!$. The sum of absolute basis values is at most $(4k)^k/k!\le(4e)^k$, using $\log(k!)\ge\int_1^k\log x\,dx$. Since $\log(4e)<3$, the difference of $B_n,B_{n'}$ is uniformly $O(n^{-1/2})$ on this disk.

Choose a subsequence by taking the next index to be the least in the residue at least double its predecessor. Eventually the ratio is at most three. Summing the geometric tail of these difference bounds proves uniform convergence on the disk along the subsequence, and comparison to the preceding subsequence index proves it along the full residue. The circle argument of Section 27.2 gives a power series for the limit on smaller disks and convergence of every fixed Taylor coefficient. Its real values are the desired coefficient. This proves the induction and the commutation, since the earlier terms in $B_n$ have already been subtracted. In particular equality, including an imposed sign, between two residues can be checked on **all** fixed Taylor coefficients at zero and passed along the interval as in Section 27.2.

### 29.3. A deformation of the finite equations

**PROVED · Uniform real estimates.** Use a parameter $0\le t\le1$. Keep the marginal equations and replace the third equation by $H+t T_{u,v}G=1$, where $G=A B H$ at the appropriate arguments. On the finite grid use $T_n(AB)_s=n^{-1}\sum_{uj-vi=s} A_i B_j$ and
$$
 H_s=(1+t T_n(AB)_s)^{-1},\qquad g_{ij}=A_i B_j H_{uj-vi}.
\tag{172}
$$
Here $A_i,B_j$ denote finite factors, unrelated to panel numbers in (56c). Choose the constant gauge so the two row and column log means agree. At $t=0$ the solution consists of ones. At $t=1$ these are the factors used in (168).

For $0<t\le1$ the continuum dual to use in the proof of Section 13.4 is
$$
 D_t=-1-\int\log A-\int\log B+\iint G
                         +t^{-1}\int(H-1-\log H).
$$
It has the same scalar updates for $A,B$ and the new update for $H$. Subtracting
$$
 -1-\iint\varphi(g_0)-t^{-1}\int\varphi(1-t T_{u,v}g_0)
$$
gives $\iint d(g_0,G)+t^{-1}\int d(1-t T_{u,v}g_0,H)$ by expansion. The subtracted expression is bounded below by $-1-\iint\varphi(g_0)$ and the initial dual at unit factors is zero. Since $1-t T_{u,v}g_0\ge h_0$ and $t^{-1}\ge1$, the uniform bounds on the factors in Section 13.4 hold with common constants. The Hessian in (23) has $t$ multiplying its subtracted term, so the positive lower bound still holds by $t T_{u,v}G=1-H$. The same iteration proof yields the solutions. Passing from zero row log mean to equal log means requires a uniformly bounded constant shift.

The factors have uniformly bounded derivatives up to each fixed order on the full unit panels of Section 26.2. Here are details for uniformity at $t=0$. The non-strict symmetry and monotonicity in Section 13.4 still hold, since the update for $1-H$ is $t c/(1+t c)$. For a bounded even nonincreasing factor extended by zero, the integral of the absolute difference from a translate by $\delta$ is at most $2|\delta|$ times the height. This holds for a centered interval indicator by its symmetric difference and extends by the positive sums and uniform approximation used there. Hence the convolution formulas (56b) and the lower bounds on the denominators give common Lipschitz bounds. In the first-derivative argument of Section 16.1 the piecewise linear approximations have these same slope bounds. The substitutions $s=uy-vx$ introduce only the fixed factors $u,v,1/u,1/v$ in that proof. Thus the first derivatives of $A,B$ are continuous and uniformly bounded. The clipped integral for $H$ now gives the same property on its panels. The induction in Section 26.2 uses only sums, products, bounded moving endpoints, integrations on bounded intervals and reciprocals bounded away from zero. It gives the asserted uniform bounds.

To obtain the finite solution and all its real expansions use the logarithmic equations of Section 26.2 on the unshifted grid. Add $zz^\top x$ to the residual vector at log vector $x$, with $z$ zero on the score block, enforcing equal log means. The continuum samples have residual $O(1/n)$ uniformly by the mesh rule there, including the gauge correction. With $H_b$ denoting the coordinate matrix denoted by $H$ in (63), write $L=H_b+zz^\top$ in the coordinate block. Using the sampled density divided by $n$ for board entries and identity for the base diagonal, the derivative up to $O(1/n)$ in maximum absolute row sum is
$$
 \begin{pmatrix} L&E\\ t E^\top&I\end{pmatrix}.
\tag{173}
$$
In particular only the lower incidence block is multiplied by $t$. This follows by differentiating (172) in its unsolved form $H_s+t T_n(G)_s=1$ and the two marginal equations.

For the symmetric version replace $E,tE^\top$ by $\sqrt t E,\sqrt t E^\top$. It has a common positive lower eigenvalue bound. In fact for a coordinate vector $p$ and score vector $q$, before the $O(1/n)$ diagonal replacement the form is
$$
 (z^\top p)^2+
 \sum_{ij}\frac{g_{ij}}n(p_i+p_{n+j}+\sqrt t\,q_{uj-vi})^2
                 +\sum_s H_s q_s^2
$$
using continuum samples. The weights $g_{ij},H_s$ are bounded below by a constant $c>0$. The cell sum of the squared linear form with weight $1/n$ and the squared score norm together control the squared coordinate norm off the gauge. Indeed
$$
 \|p\|_2^2-(z^\top p)^2
 \le \frac1n\sum_{ij}(p_i+p_{n+j})^2
 \le \frac2n\sum_{ij}(p_i+p_{n+j}+\sqrt t\,q_{uj-vi})^2+2\|q\|_2^2
$$
by expanding the first sum and using at most $n$ cells on each score. This proves the lower bound, stable under the diagonal replacement. The upper bound follows from the bounded absolute row sums.

The inverse of (173) on a right side $(b_1,b_2)$ gives
$$
 p=(L-t EE^\top)^{-1}(b_1-E b_2),\qquad q=b_2-t E^\top p .
$$
The inverse in the first formula is the upper block of the symmetric inverse by elimination. Hence both formulas have uniform sup norm bounds by Section 26.2, also at zero. In the limiting integral equations use the same two formulas with the symmetric inverse from (132) and integral actions in place of the matrix products. This solves the leading equations, since the same substitution and elimination use only linear operations and a score identity block. These operations take full smooth panels to full smooth panels with uniform bounds at each fixed order. Indeed (131)–(132) have common contraction bounds and each subsequent derivative in the smoothing proof there is bounded using the preceding derivatives and the direct kernel bounds just established.

For completeness, a finite zero within $O(1/n)$ of the samples follows by subtracting (173) inverted against the residual at each iteration. The derivative of the residual differs from (173) by $O(1/n+\delta)$ on a sup ball of radius $\delta$ at the samples, by the relative error bound for each exponential. Hence on a ball of radius twice the common inverse bound times an upper bound $C/n$ for the initial residual, the update contracts distances by at most $1/2$ for all large $n$, by integrating its derivative. It maps the ball to itself by that estimate at its center. The geometric sum of successive distances gives convergence to a zero. A real zero has gauge fixed and satisfies the original equations by the orthogonality in Section 26.2. There is at most one. For positive $t$ the finite full dual in the logs has positive second derivative off the gauge, since its form is the sum of positively weighted squares of the three-log increments on cells and the positive score squares with multiplier $1/t$. To vanish, the score increments must be zero and all row plus column increments must vanish. These leave only the gauge direction. Integration along a segment rules out two critical points in the chosen gauge. At zero uniqueness follows by the constant product equations. We can now induct in Section 26.2 using (173) and its limiting inverse. All constants in each order are uniform by the bounds above. The periods and cuts are unchanged.

**PROVED · Analyticity at finite size.** At each real $t_0$ use the same iteration with the derivative at its exact finite solution held fixed in the inverse. The inverse has a uniform sup bound, since the derivative differs from (173) by $O(1/n)$ and the geometric series for the inverse correction converges. On a complex sup ball of radius $\delta$ around the log vector, with $|t-t_0|\le\delta$, the derivative changes by $O(\delta)$ in maximum absolute row sum. This follows termwise from $|e^z-1|\le |z|e^{|z|}$ and bounded real row sums. Choose a fixed $\delta$ so the update has Lipschitz constant at most $1/2$. On a smaller parameter disk the movement of the center is at most $\delta/2$ since the residual there changes by $O(|t-t_0|)$. The ball is invariant and convergence is uniform by the geometric series. All iterates have power series by the exponential series and finite composition, so the same holds locally for the finite solution by Section 27.2. For real parameters this agrees with the solution already found by uniqueness. This proves the hypotheses of Section 29.2 for the normalized finite sums of products of direct factors used below. Their number of terms times the normalization is bounded, and the real expansions follow by Section 26.1 from the uniform panel expansions.

### 29.4. Applying reciprocity

**PROVED · Taylor coefficients of the direct weights.** Expand (172) at $t=0$ using the equal log means. Every coefficient of $\log H_s$ of positive order is obtained from
$$
 -\log(1+t T_n(AB)_s)
$$
using the series of the log, with only earlier coefficients of the row and column logs. In particular it has at least one cell sum with score $s$. At order $k>0$ write $a_i^{[k]},b_j^{[k]}$ for the other log coefficients and put bars for their discrete means. The row and column equations at this order read
$$
 a_i^{[k]}+\bar b^{[k]}=U_i,\qquad
 b_j^{[k]}+\bar a^{[k]}=W_j .
$$
The right sides are negatives of the remaining terms in the exponential expansion of the cell product averaged over one coordinate. They use the now known score log coefficients through degree $k$ and only earlier row and column coefficients. The common log mean at this order is $\bar U/2$ by averaging the first equation. This gives every new coefficient using only sums, products, constants and those averaging operations. The zero-order logs are zero.

For a normalized scalar sum in cell indices, expanding any fixed Taylor coefficient of these weights therefore introduces only the following operations.

* A coordinate average adds a fresh row or column with weight $1/n$.
* A section average at a given score adds a fresh cell with weight $1/n$ and its single equality $uj-vi=s$. This increases the dimension of the real solution space by exactly one, since there are two new coordinates with nonzero coefficients in one new equation.
* Averages over free scores whose nonzero terms use at least one incident cell can eliminate the score by such a cell. Its value automatically lies in $[-vn,un)$.

Use separate variables for every averaged copy. The equalities are homogeneous and are preserved by adding 1 to every row and column index and $u-v$ to every score. After eliminating free scores the remaining variables are in $[0,n)$, the all-ones vector belongs to the solution space, and each new dimension is paid for by a factor $1/n$. Thus if the original normalizations agree with the original dimensions, (171) applies to each summand of each Taylor coefficient. Section 29.2 then gives (169) at $t=1$. For clarity, the period for a Taylor coefficient at zero need not have been chosen in advance. Compare on a common multiple of its modulus from (171) and those through the requested order of the real expansion. The asymptotic coefficients on such a class are unique by successive subtraction, multiplication by $n$ and passage to a limit. Consequently (169) holds for the Taylor coefficients of the analytic functions on the corresponding opposite residues. This works separately for every Taylor degree.

**PROVED · Normalizations for the three applications.** For $V_n$ deform the expression $-1-n^{-1}\sum(a_i+b_j+\log H_s)$, where the notation means three separate sums. At $t=1$ this is (27). Its nonconstant Taylor terms on a free score have the required incident cell. Thus the preceding argument applies directly.

For the other two expressions first take each fixed Taylor coefficient in $\zeta$ at zero as in Section 27.2, keeping $t=1$. This replaces every inverse kernel and log determinant by finite chains and traces of direct entries as in (144). Apply the deformation in $t$ **only to the resulting direct weights**. In particular there is no need to assume invertibility of an artificial determinant throughout a second parameter range.

A scaled direct coordinate entry uses either a constant or the cell weight $g_{ij}$. A scaled incidence entry with one coordinate and a score tests whether there is a cell with those two indices, and uses its $g_{ij}$ if so. It can be written as a sum over the other coordinate with one equality and **no** $1/n$, since at most one choice is possible. Use a fresh coordinate for each such incidence. The new equality fixes that coordinate over the reals and leaves the dimension unchanged. The identity is exact also for missing lattice points. All internal variables of chains and cycles have weight $1/n$ by (144). A score used by an incidence can be eliminated as above, since any one of its cells ensures its range. The substitution for a score variable inside the solution space preserves dimension, since this variable is then determined by the remaining entries. A score with no incidence or other dependence would just sum to the constant $u+v$ under the normalization.

For $\log C_n$ this accounts for every trace and $\sum p_{ij}^2$ has two freely normalized coordinates. For $\gamma_n$ use (C.1)–(C.3). An external vertex or score sum has weight $1/n$, a cell sum has weight $1/n^2$. A conditional cell sum at a coordinate adds one free coordinate and at a score adds two coordinates with one equation. In $I_7$ exactly one independent equation identifies rows, columns or scores of two otherwise free cells. It reduces the dimension by one and the extra multiplier $n$ reduces the normalization exponent by one as well. The term $I_8$ starts with just one cell. These statements cover all the terms including $I_5$ after expanding both conditional sums. No inequality excluding coincident indices is required. Thus all Taylor terms have the normalization of (171), with the all-ones direction preserved. First using Section 29.2 in $t$ and then the analytic comparison of Section 27.2 in $\zeta$ proves (169) in all three cases.

### 29.5. What the second coefficient measures

**PROVED.** For A322859 the coefficients of $V_n$ have period dividing 2 by Section 26.2. Those of $\log C_n$ through order three have period dividing 2 by Sections 27.2 and 28.1. The first correction in $\gamma_n$ has period dividing 2 by the translation proof in Sections 28.2–28.3. On either parity the residue is unchanged by negation, so the odd coefficients in all these statements vanish by (169). This proves the first three lines of (170).

At order $1/n^2$ in the angle and permanent part of $\log P_n$, the coefficient has the form of a constant plus the $1/n$ coefficient of $\gamma_n$. Here is why the earlier power classification suffices. Before taking the last log in (136), a term of power $-2$ has a leading limit independent of residues by Section 20.2. The only power-zero term is 1. Every power $-1$ term from the exponent and its square is matched by the finite formula (110) up to sums of power at most $-2$, by Section 28.2. That comparison was termwise in powers, including all the extra equalities and higher Gaussian pairings. We verify explicitly the first permanent and pure angle terms as well.

Two further comparisons are needed, since (110) was originally used only for a limit. They require no approximation of individual random diagonal entries.

* Separate the power $-1$ terms with a nonconstant permanent multiplier, and those from the pure angle factor without other insertions. In the permanent case Section 28.2 shows that after taking out $1/n$ the sums use only free coordinate indices, coordinate kernels and constants. In particular raw repetitions at the same formal position have their exact constant moments, and exclusions that impose a new independent equation cost a further power. In the pure angle case the normalized terms use only $J$ on free score indices as noted there. Thus each normalized expression satisfies (169) by Section 29.4. Their first-order coefficients have period dividing 2 by Section 28.2, so they vanish. None of these terms can supply a parity difference of order $n^{-2}$.
* Conversely, to obtain the expression $\gamma_n$ used here from the finite contractions of (110), one includes the two terms in (112). Their first-order coefficients also vanish. To see the normalizations explicitly, use $n\Gamma^0,nJ,n d,n d'$ as bounded kernels or vectors in (112). Each sum over one or two free indices has weight $1/n$ per index, including the sums within $n d$ and $p_2$. All are of the coordinate-only or score-only forms just checked, including diagonal evaluations. The scalar lattice tests therefore give period dividing 2 at first order, and (169) gives zero.

This proves the stated form of the second coefficient before taking the last log. The coefficient of $1/n$ there is the common $\gamma$ by (75), so taking that log adds the same $-\gamma^2/2$ at second order to both classes. Since $nV_n$ contributes no second-order term and the two first-order coefficients of $\gamma_n$ vanish, only $\ell_e$ remains in the difference. This proves (170).

**PROVED · An estimator from determinants alone.** For $4\mid n$ put $T_n=n^2\log(C_n/C)$, defining $T_{n-1},T_{n+1}$ by the same formula at those sizes. Then for some real $b_0$,
$$
 \begin{aligned}
 D_n^*&=T_n-(T_{n-1}+T_{n+1})/2
       =a_+-a_-+b_0/n^2+O(n^{-4}),\\
 (4D_{2n}^*-D_n^*)/3&=a_+-a_-+O(n^{-4}).
 \end{aligned}
\tag{174}
$$
In fact the coefficients of $\log C_n$ in all orders have period dividing 4 by Section 26.3. At order four the values at $n-1$ and $n+1$ coincide by (169), and at order five they are negatives, with zero at $n$. In the first case the average of $(n\pm1)^{-2}$ equals $n^{-2}+O(n^{-4})$ by expansion. In the second case the difference of $(n\pm1)^{-3}$ is $O(n^{-4})$. Together with (170) and the matrix expansions of Section 26.3 this gives the first assertion. Doubling $n$ proves the second.


### 29.6. Testing the second difference

**NUMERICAL · Sensitivity.** The arrays in `data/second-gap.txt` use a floating-point Cholesky factorization and a cofactor check at the smaller sizes. At $256$ the estimate $(4D_{256}^*-D_{128}^*)/3$ was $0.001269474705$. At $2048$ it was $0.001269129637$. The subtraction after scaling by $n^2$ is sensitive to roundoff. We checked the finite values more accurately by integer determinants.

**PROVED · Certifying a finite determinant.** Take $2\le n\le512$. Suppose trial factors with denominator $10^{50}$ give a trial board $G$ in $[1/2,2]$, vacancies at least $9/20$, and absolute errors in all marginal and vacancy equations at most $\epsilon=10^{-43}$. The following bound applies whenever these rational checks pass, without any hypothesis on the generation of the factors.

Use natural logs and the full set of equations, with a constant gauge shift made for analysis only. On the Euclidean ball of radius $1/10$ at these logs the board and vacancy are at least $1/3$. Indeed each cell product changes in log by at most $3/10$ and each vacancy by at most $1/10$. The lower bounds are $(1-3/10)/2$ and $(1-1/10)9/20$ respectively by $e^{-t}\ge1-t$. At any point there the second derivative of the full unnormalized dual on coordinate increments $p\perp z$ and score increments $q$ is at least
$$
 \begin{aligned}
 \frac13\left(\frac1n\sum_{ij}(p_i+p_{n+j}+q_{2j-i})^2+\sum_s q_s^2\right)
 &\ge \frac19(\|p\|_2^2+\|q\|_2^2).
 \end{aligned}
$$
The form follows by differentiating cell and vacancy exponentials twice. Use $(a+b)^2\ge a^2/3-b^2/2$ by completing the square, at most $n$ cells at any score, and the coordinate inequality after (173). The gradient at the center has norm at most $\sqrt{5n}\epsilon$. On the sphere of radius $r=10\sqrt{5n}\epsilon$ the outward radial derivative is therefore positive by integrating the lower Hessian bound. The minimum in this closed ball exists by continuity and compactness, and lies inside since a small inward movement reduces the value at any boundary point. It gives the exact optimizer by the critical point and gauge argument of Section 29.3.

Round $G$ to multiples of $1/S$ for $S=10^{38}$. The rounded matrix differs entrywise from the exact density by at most $12r+1/(2S)<\delta=10^{-36}$, since $e^{3r}-1\le6r$. Divide by $n$ for the entries in the determinant (52). The exact matrix in that determinant is bounded below by $I/9$. Indeed the preceding Hessian inequality holds at the solution, adding the unit gauge form on the missing direction and minimizing the resulting form over the score increments. The absolute row sums of $E$ and $E^\top$ are bounded by 3 and 6, respectively, for both boards. Their changes are at most $\delta$ and $2\delta$. The change in the off-diagonal coordinate block has maximum row and column sums at most $\delta$. Thus by splitting the product difference, the change in the symmetric matrix in (52) has operator norm at most $13\delta$. Along the segment the inverse norm is at most 18, giving absolute log determinant error at most $2n\cdot18\cdot13\delta$ by the trace derivative in Section 15.2. The squared board norm changes by at most $6\delta$. Thus the log constant changes by at most $(234n+3)\delta$.

**PROVED · Integer construction.** With rounding to the nearest integer in units of $10^{-50}$ one can cycle through the three reciprocal equations as in Section 7.2. The code uses $A(0)=1$ as a normalization between updates and starts at unit factors. The stopping criterion is used only to choose a trial for the checks. For the rounded density in units $1/S$, multiply the matrix in (52) by $2(n S)^2$. Its entries are integers since the board and incidence entries have denominator $nS$ and the gauge term has denominator $2n$. Raise the scale to the power $2n$ to restore the determinant denominator.

Reverse each of the two coordinate blocks in its own order. After checking commutation of the integer matrix with this involution, the code computes the determinants on the two eigenspaces separately. Indeed any vector is the sum of its average and half-difference with its reversal. Take one index from each pair together with the fixed indices in the plus space, and just the pair representatives in the minus space. Contributions from a paired column and its reverse add or subtract in these coordinates. The product of the two determinants is therefore the full determinant. At $n\le20$ it was also computed without this reduction.

The only logarithms required are of positive rationals. Multiply the argument by a power of 2 to bring it into $[4/5,8/5]$, bracket the result by multiples of $10^{-46}$ and use the series of Section 6.4 through degree 98 with its geometric tail. Use $\log 2=\log(4/3)+\log(3/2)$ so every transformed argument has $|(w-1)/(w+1)|<1/4$. In $D_n^*$ the coefficient of $\log C$ is $-n^2+((n-1)^2+(n+1)^2)/2=1$. Use the interval in Section 15 just once.

**NUMERICAL · Finite checks.** The runs of `code/gap_exact.py` in `data/gap-exact.txt` give the following values. The third column uses $(4D_n^*-D_{n/2}^*)/3$. The endpoints for each entry agree to the shown rounding.

| $n$ | $D_n^*$ | After cancellation |
|--:|--:|--:|
| 8 | $-0.001644643306237$ | |
| 16 | $0.000594363610526$ | $0.001340699249446$ |
| 32 | $0.001103743806716$ | $0.001273537205446$ |
| 64 | $0.001228228929252$ | $0.001269723970098$ |
| 128 | $0.001259175321479$ | $0.001269490785554$ |
| 256 | $0.001266901047290$ | $0.001269476289228$ |

**HEURISTIC · Extrapolation.** The last two rows suggest a difference near $0.001269475$. The finite intervals alone do not bound the constant implicit in (174).

**PROVED · Stress test.** An informal substitution of negative $n$ into discrete sums with cuts at half-integers would not prove (169). The half-open cube argument requires the entire all-ones direction, and a direct change of signs would leave unresolved endpoint terms. The simultaneous translation by one supplies that direction after eliminating the scores. The parameter proof takes fixed Taylor coefficients before applying this translation. It avoids any interchange of a formal infinite sum with the large-$n$ limit.
