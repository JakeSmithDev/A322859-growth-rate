### 38.14. The limiting law of a summand

**PROVED · Theorem.** In (271) the likelihood ratio has a nonconstant limit in distribution. This gives, in particular, the limit of the total variation distances tested in Section 37.4. Use either $n=2k$ or $n=2k-1$, with the extra last sign set to $-1$ in the odd case. Use the same $S,L,\mathbb U,\mathbb V,U$ as in Section 37, so $S$ is the larger set at odd sizes. Let
$$
 R_k=\mathbb V(S)/\mathbb U(S),\qquad
 Z_k(y)=\sqrt{2k}\,\delta_j\quad
                 (j/(2k)\le y<(j+1)/(2k)).
$$
The linear statistic of a real square-integrable test $b$ is $\langle b,Z_k\rangle=\int b Z_k$. Constants in a test have no effect. We specify a positive summable sequence $\lambda_i$ and associated orthonormal functions $e_i$ on the unit interval below. Let $Z_i'$ be independent standard real normals, and put
$$
 Q=\sum_{i\ge1}\lambda_i (Z_i')^2,\qquad
 B_0=\prod_{i\ge1}(1+\lambda_i)^{1/2}.
\tag{324a}
$$
Here $B_0$ denotes a number local to this calculation. Under $\mathbb U$, jointly for any fixed finite list of tests,
$$
 \begin{aligned}
 R_k&\ \longrightarrow\ B_0 e^{-Q/2},\\
 \langle b,Z_k\rangle&\ \longrightarrow\
                      \sum_i\langle b,e_i\rangle Z_i',\\
 \log L(S)-kV+U&\ \longrightarrow\
              \tfrac12\log(CB_0)-Q/4
 \end{aligned}
\tag{324b}
$$
in distribution. At even sizes the same last limit holds **jointly with the same $Q$** for $\log L(S^c)-kV-U$. Under $\mathbb V$ the statements hold with $Z_i'$ everywhere on the right replaced by $Z_i'/\sqrt{1+\lambda_i}$.

In particular $1<B_0<C$. Choosing the set from a valid permutation strictly reduces the limiting variance of every nonconstant linear test, where nonconstant means up to sets of measure zero. The limit in (273) still holds under $\mathbb V$ with a different variance, given below. The two laws of sets satisfy
$$
 \lim_{k\to\infty}\frac12\sum_S|\mathbb V(S)-\mathbb U(S)|
               =\mathbb E (B_0 e^{-Q/2}-1)_+\ \in(0,1).
\tag{324c}
$$
Thus events of vanishing probability are shared, as in (271), but the two distributions stay separated even on very large boards.

**PROVED · The operator that determines the law.** Use real square-integrable functions on the row, column and score intervals with measures $dx,dy,ds$. Use $g=g_*$ and write $G$ for integration against $g$ from columns to rows. Keep $S_x,S_y$ from Section 22 at $(u,v)=(2,1)$ and form
$$
 \begin{aligned}
 R&=\binom{S_x}{S_y},\qquad z=({\bf1},-{\bf1})/\sqrt2,\\
 M&=\begin{pmatrix}I&G\\G^*&I\end{pmatrix}-RR^*+zz^* .
 \end{aligned}
\tag{324d}
$$
Stars denote adjoints in these measures. The integral kernels of $S_x,S_y$ are respectively $g(x,(s+x)/2)/2$ and $g(2y-s,y)$, with the usual zero extensions. The norm of $M$ and the norm of its inverse are finite. Indeed the first two terms annihilate $z$ since the two marginals are 1 and $S_x^*{\bf1}=S_y^*{\bf1}=Tg$. On the space perpendicular to $z$ the quadratic form is exactly that for $\mathcal A$ of Section B.2. Its bounds there hold for square-integrable functions by the same integral inequalities. The inverse on this space is obtained by the geometric iteration in that proof, which converges in squared-integral norm by summable consecutive differences as in Section 33.2. On the line spanned by $z$ the operator acts as identity.

Let $\mathcal H$ consist of the mean-zero column functions. Let $\Pi$ subtract the column mean. Write $E b=(0,b)$ for their inclusion, so $E^*$ takes the column component and subtracts its mean. Set
$$
      D=(M-I)E,\qquad
      K=E^*(M^{-1}-I)E
       = \Pi S_y S_y^*\big|_{\mathcal H}
                    \ +\ D^*M^{-1}D .
\tag{324e}
$$
The rightmost equality as quadratic forms follows by expanding $(M-I)M^{-1}(M-I)=M+M^{-1}-2I$ and using $E^*(I-M)E=E^*RR^*E$. Equality of the symmetric operators then follows by taking sums and differences of inputs. In particular $K\ge0$.

In fact $S_y^*$ is injective. Write $F(t)=\int_0^t B(y)b(y)\,dy$. For $s=2t-1$ and $0<t<1$ the equation $S_y^* b=0$, divided by $H(s)>0$, becomes
$$
             \int_{\max(0,t-1/2)}^t A(1-2t+2y) B(y)b(y)\,dy=0 .
$$
It holds everywhere on this interval if it holds almost everywhere, by continuity of the integral using boundedness and uniform continuity of $A$ and integrability of $Bb$. On $0\le t\le1/2$ integrate by parts. Equivalently replace $A(1-2t+2y)$ by $A(1)-2\int_y^t A'(1-2t+2r)\,dr$ and interchange the two integrals of the absolutely integrable product. Thus
$|F(t)|\le c\int_0^t |F(r)|\,dr$ with $c=2\|A'\|_\infty/A(1)$. The derivative of $e^{-ct}\int_0^t|F|$ is nonpositive and its initial value zero. This proves $F=0$ through $1/2$. On the second half the lower endpoint is still in the first half, so the same argument applies with the lower term zero and proves $F=0$ everywhere. It follows that $Bb=0$ almost everywhere, since its integral on every interval vanishes, by the separation argument of Section B.4. This proves injectivity and strict positivity of the quadratic form in (324e).

**PROVED · Spectral construction.** The $\lambda_i,e_i$ of (324a) are the eigenvalues and an orthonormal eigenbasis of $K$ on $\mathcal H$. Here are details of their existence and summability. Each of $G,S_x,S_y$ is the limit in operator norm of finite-rank grid approximations, since their bounded piecewise continuous kernels have squared-integral error tending to zero by the boundary count, and this norm of a kernel bounds its operator norm by Cauchy–Schwarz. Thus $D$ and $K$ also admit such approximations, by taking products with bounded operators and summing. In particular the images under $K$ of a bounded sequence have a convergent subsequence. Extract a diagonal subsequence on which each finite-rank approximation converges, by coordinatewise extraction on its bounded finite-dimensional range. The common error bound then makes the images under $K$ Cauchy.

On any nonzero closed invariant subspace let $\lambda$ be the supremum of $\langle b,K b\rangle$ on unit vectors. It is positive, and the norm there is at most $\lambda$ by the form Cauchy–Schwarz inequality as in Section B.2. For a maximizing sequence of unit vectors $b$,
$\|Kb-\lambda b\|^2\le2\lambda(\lambda-\langle b,Kb\rangle)\to0$.
The preceding subsequence argument gives convergence on a subsequence of the vectors themselves to a unit eigenvector. Its orthogonal complement in this subspace is invariant by symmetry. Repeat on successive complements. The space contains arbitrarily many orthogonal nonzero functions, by taking differences on disjoint pairs of intervals of equal length, so no finite number of steps exhausts it. The eigenvalues must tend to zero since otherwise the images of the orthonormal vectors would have a subsequence with pairwise distances bounded away from zero. The operator norm on the successive complements therefore tends to zero. A vector orthogonal to all chosen vectors lies in the kernel and hence vanishes. For any $b\in\mathcal H$ the partial orthogonal sums converge in norm by the sum of squares bound, and the difference from $b$ is orthogonal to all the vectors. This proves completeness.

Finally $\sum_i\|S_y^*e_i\|^2$ is at most the squared kernel integral of $S_y$, by the sum of squares bound applied at each score and integrated. The same holds for $G e_i$ with the kernel $g$. Since $Db=(G b,0)-R S_y^*b$, (324e) bounds $\sum_i\lambda_i$ by a finite constant. Thus the product in (324a) converges by $\log(1+t)\le t$, and the sum converges in mean and almost surely by monotonicity and its bounded expectation. The linear sums of independent normals in (324b) converge in mean square by orthogonality. If desired, the normals can all be constructed on the unit interval. Use disjoint infinite lists partitioning the binary digit positions, for example by the exponent of 2 dividing a positive position. Each finite specification of digits has probability $2^{-m}$ for $m$ specified positions by counting dyadic intervals. Thus the lists give independent uniform variables by dyadic approximation, and applying the inverse of the continuous strictly increasing normal distribution function gives the required normals. Null endpoint choices have no effect.

### 38.15. The discrete likelihood to order one

**PROVED · Random sign matrix.** In this subsection take $S$ under the even law $\mathbb U$, with $k$ of each sign among $2k$ entries. The odd law is conditioning on the last sign, an event of probability $1/2$, so all assertions of convergence to zero in probability still hold then. Write $o_{\Pr}(1)$ for errors tending to zero in probability, and $O_{\Pr}(1)$ for quantities bounded in probability, meaning the probability of their norm exceeding a fixed large bound can be made arbitrarily small uniformly for all large $k$. A product of the two kinds is $o_{\Pr}(1)$ by first enforcing this fixed bound. From (272) and its preceding argument, $W=O_{\Pr}(1)$ and $\sqrt k\max_l|v_l|=O_{\Pr}(1)$. In this subsection $D$ as an operator refers to (324e), while the prefix bound in (264) will always be written as $\max_l|v_l|$. Estimates holding along every deterministic sequence with $\max_l|v_l|\to0$ apply in probability. Indeed restrict first to $\max_l|v_l|\le k^{-1/4}$, whose probability tends to one. A nonuniform convergence on these sets would give a violating deterministic subsequence.

The signed incidence matrix $J$ of Section 38.1 now satisfies
$$
              \|J\|=o_{\Pr}(1).
\tag{324f}
$$
To prove this expand $\operatorname{tr}((JJ^\top)^2)$ over $i,i',s,s'$. Nonzero terms have the four signs at $i+s,i+s',i'+s,i'+s'$ and weight $O(k^{-4})$. Equality of any two of these positions imposes a nonzero linear equation with a coefficient $1$ or $-1$, giving at most $O(k^3)$ such terms. For four different positions the expectation of the sign product is $3/((2k-1)(2k-3))$ for $k\ge2$. Indeed multiply $\sum_j\delta_j=0$ first by one sign and then by three distinct signs and use symmetry. The first expectation gives pair mean $-1/(2k-1)$ and the second gives three such pair means plus $2k-3$ times the four-sign mean. Thus the expected nonnegative trace is $O(1/k)$. It dominates $\|J\|^4$ by the eigenvalue formula, proving (324f) by integration on the event that this norm exceeds any fixed positive number.

In (280) the traces involving $J$ therefore drop out at powers at least two by the bound $\|J\|^{2a-2}\|J\|_F^2$ and the uniform geometric tail. The traces with $T$ have limits given by the integrals of the corresponding cyclic products of $S_x$ and $S_x^*$. Indeed its entries use the row midpoints and the left score endpoints with weight $1/k$ and with exactly the inclusion condition $0\le i+s<2k$, apart from the notation $s$ there for an integer index. The boundary-box estimate gives convergence. Put
$$
 E_0=\sum_{a\ge2}\frac1a\lim_{k\to\infty}\operatorname{tr}((T^\top T)^a),
 \qquad C_0=C e^{-E_0/2}.
\tag{324g}
$$
The sum is finite by (279) and strictly positive because the four factors at $a=2$ are all positive on an open box, for instance near two rows and two scores all equal to $1/2$ in scaled coordinates. Consequently $\log C_S=\log C_0+o_{\Pr}(1)$.

**PROVED · The two quadratic costs.** We will prove
$$
 \log L(S)-kV+U
   =\log C_0-\tfrac14\langle Z_k,K Z_k\rangle+o_{\Pr}(1).
\tag{324h}
$$
For this formula the first cost occurs before minimizing the discrete trial of Section 37.2. Its computation there gives
$$
       \mathcal J_S(0)-kV+U=-\tfrac12\sum_s q_s^2+o_{\Pr}(1).
$$
Indeed the linear sum is $O(k^{-1})$, the quadratic sum is bounded in probability by (264), and the third-order remainder is bounded by a constant times the largest error times that quadratic sum, using the bounded third derivative near 1. Here $\max_s|q_s|=o_{\Pr}(1)$. On consecutive intervals of length $1/k$ in $[-1,2)$ put $q^\circ(s)=\sqrt{2k}\,q_a$ for $a\le ks<a+1$. Then
$$
         \|q^\circ-S_y^* Z_k\|_\infty=O(k^{-1/2}),\qquad
         \sum_s q_s^2=\tfrac12\|S_y^* Z_k\|_2^2+o_{\Pr}(1).
\tag{324i}
$$
For the first bound use the kernel $g(2y-s,y)$ and the definition of $q_a$ in Section 37.2. At $s=a/k$ and $y=y_j$ the argument $2y-s$ is exactly $x_{j-a}$, including the test for an allowed index. Moving across a score interval and a column interval changes the inside values by $O(1/k)$ by Lipschitz continuity. For each score the two ends of the allowed interval in $y$ affect only a bounded number of column intervals, all of length $1/(2k)$. Multiply the integrated error by $\sqrt{2k}$. For the second bound use $\|q^\circ\|_2^2=2\sum q_a^2=O_{\Pr}(1)$ and split the difference of squares.

For the second cost use the gradient $r$ and Hessian $M(0)$ from (267)–(268), and denote the latter with its gauge $zz^\top$ from (270) added by $M_k$. The gauge correction is zero on the equal-sum space. The estimates of Section 37.2 give
$$
 \mathcal J_S(w_*)-\mathcal J_S(0)
                 =-\tfrac12 r^\top M_k^{-1}r+o_{\Pr}(1).
\tag{324j}
$$
Indeed $\|r\|_2,\|w_*\|_2=O_{\Pr}(1)$ in Euclidean norm and $\|w_*\|_\infty=o_{\Pr}(1)$. The matrix change on this segment has operator norm at most a constant times $\|w_*\|_\infty$ by its absolute row and column sums. Integration of the gradient and then of the scalar function gives $w_*=-M_k^{-1}r+o_{\Pr}(1)$ in Euclidean norm and the value change $r^\top w_*+w_*^\top M_k w_*/2+o_{\Pr}(1)$. Here both the matrix and its inverse have bounded norms by (268), giving (324j).

Identify a vector on the rows or column ranks with a step function taking its entries on the $k$ intervals of length $1/k$ in the respective unit interval. Use the same convention as in (324i) for the indices of the scores, with this step length but without an automatic scaling of the entries. Thus squared-integral norms have a factor $1/k$ in their squares. A matrix between these grids acts by integration with step kernel $k$ times its entries. Identify $M_k$ with the operator acting as that matrix on step functions and as identity on their orthogonal complement. In operator norm
$$
              M_k=M+o_{\Pr}(1),\qquad M_k^{-1}=M^{-1}+o_{\Pr}(1).
\tag{324k}
$$
To see this, the matrix at $w_*$ with gauge differs by $o_{\Pr}(1)$ from $M_k$ by the same row and column sum bound. By (277) and (324f), its off-diagonal $p$ and the incidence matrix $R(w_*)$ can be replaced by $P^\circ,R^\circ$ with $o_{\Pr}(1)$ operator errors. Their step kernels tend in squared-integral norm to $g$ and the two kernels of $R$, again by the boundary estimate. The gauge acts exactly on constant vectors. Boundedness of all norms and the inverse difference identity prove (324k).

Finally, let $r^\circ$ be the step function with values $\sqrt{2k}\,r$ in these two blocks. Then
$$
    r^\circ=(G Z_k,0)-R S_y^* Z_k+o_{\Pr}(1)=D Z_k+o_{\Pr}(1)
\tag{324l}
$$
in squared-integral norm. Here the last equality uses $\int Z_k=0$. For the first, expand
$$
            p^0_{ij}=(g_{ij}/k)\{1-q_{j-i}+O(q_{j-i}^2+k^{-2})\}
                       \qquad(j\in S)
$$
in the calculation of (267). In either marginal the remainder after scaling by $\sqrt{2k}$ is at most a constant times $k^{-1/2}(\sum_a q_a^2+1/k)$, hence tends to zero in probability. Before the $-q$ term, the column errors are $O(k^{-2})$ before scaling, and the scaled row errors give $G Z_k$ with error $O(k^{-1/2})$ by (267) and Lipschitz midpoint comparison. The scaled $-q$ term is the negative incidence matrix for the entries $g_{ij}/k$ on the selected columns applied to $q^\circ$. Its row block is exactly $T+J_{\rm top}$. The column block differs in Frobenius norm from $N$ by $o_{\Pr}(1)$ by the rank comparison in (277). Thus it can be replaced by $R$ as above, since $\|q^\circ\|_2=O_{\Pr}(1)$. This proves (324l) by (324i).

The squared-integral norm of $r^\circ$ is bounded in probability by (267), since its square equals $2\|r\|_2^2$ with the unweighted Euclidean norm on the right. By (324k)–(324l),
$$
     r^\top M_k^{-1}r
        =\tfrac12\langle D Z_k,M^{-1}D Z_k\rangle+o_{\Pr}(1).
$$
Adding (324i) and (324j) with their multipliers gives the quadratic term in (324h) by (324e). Use (270) and (324g) for the rest of (324h), taking logs since the counting factor stays bounded away from zero.

**PROVED · Normalization and odd sizes.** For an even size, (324h) applies also to the complementary set with both $U$ and $Z_k$ negated. Use (49) to obtain
$$
   \log R_k=\log(C_0^2/C)-\tfrac12\langle Z_k,K Z_k\rangle+o_{\Pr}(1).
\tag{324m}
$$
For odd sizes use this comparison with the artificial last negative sign. The preceding estimates hold conditionally. The exact deletion identity in Section 37.3 gives the extra factor $L(T')/L(T)\to 1/\rho$ in probability because the prefix deviation tends to zero. The normalizing factor changes by $P_{2k}/P_{2k-1}\to\rho$ by (49). Thus (324m) holds on both sequences.

### 38.16. Taking the limit under both laws

**PROVED · Linear statistics under uniform sampling.** If $\bar b_j$ is the mean of $b$ on the $j$th interval of length $1/(2k)$, then
$$
   \langle b,Z_k\rangle=\frac1{\sqrt{2k}}\sum_j\delta_j\bar b_j,\qquad
   \mathbb E_{\mathbb U}|\langle b,Z_k\rangle|^2
                                      \le4\|\Pi b\|_2^2 ,
\tag{324n}
$$
where $\Pi b=b-\int b$. Indeed for even sizes the pair expectation in the proof of (324f) gives $2k/(2k-1)$ times the variance of the $\bar b_j$ under uniform $j$. This variance is at most $\|\Pi b\|_2^2$ by averaging the square on each interval. Conditioning for odd sizes costs at most a factor two. Moreover
$$
    \mathbb E_{\mathbb U}\exp(t\langle b,Z_k\rangle)
                    \le 2\exp(t^2\|\Pi b\|_2^2),\qquad t\in\mathbb R .
\tag{324o}
$$
For even sizes use the ordered pairs of Section 37.3 with the test centered. Each sign gives the factor $\cosh(t(\bar b_r-\bar b_s)/\sqrt{2k})$. By the series $\cosh x\le e^{x^2/2}$ since $(2j)!\ge2^j j!$. In the sum of squared differences use $(u-v)^2\le2u^2+2v^2$ and the bound on the grid variance, giving (324o) without the 2. Conditioning gives the stated bound.

For bounded continuous $b$ the proof of (273) applies to this statistic with $\bar b_j$ in place of $b_j$ and the multiplier changed by $\sqrt2$. Uniform continuity gives convergence of the grid variance. Thus the scalar limit for even sizes is centered normal with variance $\|\Pi b\|_2^2$. To pass to the odd law, keep every even-law sign list ending in $-1$. Otherwise exchange its last sign with a uniformly chosen negative sign. The new negative positions other than the last are uniform by symmetry under permutations of the first $2k-1$ entries. This coupling changes the displayed statistic by at most $4\|b\|_\infty/\sqrt{2k}$.

The scalar conclusion holds for all square-integrable tests by (324n). To justify the approximation, first truncate $b$ at large absolute values by integrability of $b^2$, then round the bounded values on a fine grid. For each indicator in the resulting simple function, cover its set by countably many intervals with sum of lengths arbitrarily close to its measure, then retain sufficiently many that the omitted total length is small. The finite union differs from the set by arbitrarily small measure. The indicator of the union is approximated in squared-integral norm by joining its two values linearly in arbitrarily short neighborhoods of its finitely many endpoints. This proves density of bounded continuous tests. The error in the characteristic function of the statistic at argument $t$ is at most $2|t|\|\Pi(b-b')\|_2$ by (324n) and the bounded derivative of the complex exponential on the imaginary axis. The proposed characteristic functions converge too by convergence of the norms.

Every finite list of linear statistics converges jointly to the linear limits in (324b). Indeed any real linear combination is another test, and its proposed limit has the required centered normal law since the sum of the squared coefficients is the squared norm of the centered combination. For a finite normal sum this follows by multiplying the individual characteristic functions, and the infinite sum follows by mean-square convergence. To verify the joint inference, at a vector of frequencies the characteristic function is just that of the corresponding linear combination at argument one. Add independent normal noise of variance $\epsilon^2$ in each of the finitely many coordinates as in Section B.2. The product of the Gaussian integral formulas there gives the density integral with multiplier $e^{-\epsilon^2\|t\|^2/2}$ and normalization $(2\pi)^{-d}$ in dimension $d$. The absolute integral of the difference of the frequency integrands tends to zero. On a fixed box use pointwise convergence and a finite fine mesh, since the characteristic functions have a common Lipschitz bound there by the bounded first absolute moments in (324n). Outside use the integrable Gaussian. Thus the densities converge uniformly at fixed $\epsilon$. The second moment bounds give uniform tail control, so bounded continuous tests of the noisy vectors converge in mean. Removing the noise changes these expectations arbitrarily little uniformly as $\epsilon\to0$, by uniform continuity on any fixed compact box, the tail control and the noise second moment $d\epsilon^2$. This proves the inference also when the limiting covariance is singular.

**PROVED · The quadratic term and its constant.** Write $Q_k=\langle Z_k,K Z_k\rangle$. By the spectral construction, it is the sum of $\lambda_i\langle Z_k,e_i\rangle^2$, whose expected tail after index $m$ is at most $4\sum_{i>m}\lambda_i$ by (324n). For each fixed $m$ the result just proved gives convergence of this partial sum, jointly with the given tests, to the corresponding partial sum of $Q$. The latter tail has mean $\sum_{i>m}\lambda_i$. First bound the probability of a tail exceeding any fixed tolerance by dividing its mean by that tolerance. Next use uniform continuity of a bounded continuous test on a large box, with errors outside controlled by the second moments of the linear statistics and the first moments of the quadratic sums. Letting $m$ increase proves joint convergence including $Q_k$. The same argument absorbs $o_{\Pr}(1)$ errors. This gives (324b) under $\mathbb U$ from (324h) and (324m), with $C_0^2/C$ initially in place of $B_0$.

Since $R_k$ is bounded above uniformly by (271), its expectation 1 passes to the limit by taking a bounded continuous test equal to the identity on the common bounded range. The normal density and the substitution $x\mapsto \sqrt{1+t}\,x$ give
$\mathbb E e^{-t(Z_i')^2/2}=(1+t)^{-1/2}$ for $t\ge0$. Multiply the formulas for finitely many indices and pass to the limit using the mean tail bound and the Lipschitz constant $1/2$ of $e^{-x/2}$ for $x\ge0$. Thus
$$
 \mathbb E e^{-Q/2}=1/B_0,\qquad
       B_0=C_0^2/C=C e^{-E_0}.
\tag{324p}
$$
In particular $B_0>1$ by positivity of the eigenvalues and $B_0<C$ by (324g). This proves the constants in (324b).

Under $\mathbb V$ multiply expectations under $\mathbb U$ by $R_k$ before passing to the limit. This is legitimate by the same uniform bound and joint convergence. The limiting weight $B_0 e^{-Q/2}$ changes the density of every finite list of the independent normals by the product of the factors $(1+\lambda_i)^{1/2}e^{-\lambda_i (Z_i')^2/2}$ for that list, since the integral of the other factors is one by the same calculation as in (324p). Those are exactly the density changes giving independent centered normals of variances $(1+\lambda_i)^{-1}$. The infinite sums still converge by the original tail bounds times the upper bound $B_0$ on the limiting weight. This proves the assertion for $\mathbb V$.

In particular (324c) follows by taking the expectation of $(R_k-1)_+$, since the mean of $R_k-1$ is zero. The limit variable $B_0e^{-Q/2}$ is positive, has mean one and is nonconstant since $Q$ is finite almost surely and dominates the unbounded variable $\lambda_1(Z_1')^2$. Thus the positive-part expectation is strictly positive and strictly less than one, the latter since the minimum of the variable and 1 has positive expectation. Its essential supremum as a likelihood ratio is $B_0$. Indeed $Q$ can be arbitrarily small with positive probability. Choose a finite prefix so that the expected remaining tail is less than one quarter of the target. The tail is below half the target with probability at least $1/2$, and independently the finite prefix can be below the other half by taking each of its normals near zero.

**PROVED · A variance formula for valid permutations.** By (324b) the covariance for two tests $b,d$ has limit under $\mathbb V$
$$
             \langle\Pi b,(I+K)^{-1}\Pi d\rangle .
\tag{324q}
$$
Indeed sum their normal covariances in the eigenbasis. The first and second moments converge since (324o) at the two arguments $\pm1$ and the bounded likelihood ratios control the tails of every fixed power. For example on $|x|>R$ the ratio $|x|^j/e^{|x|}$ tends uniformly to zero with increasing $R$. Use sums and differences for a covariance. This proves the strict variance reduction for all nonconstant tests since every $\lambda_i$ is positive. The limiting variance is still positive.

There is a second way to use (324q) with only the row inverse. Write
$$
  X=S_x S_x^*,\qquad Y=S_y S_y^*,\qquad A=G-S_x S_y^*,
  \qquad \Gamma=I-Y-A^*(I-X)^{-1}A .
\tag{324r}
$$
Then $\Gamma$ kills constants and its restriction to $\mathcal H$ is $(I+K)^{-1}$. In fact $M-zz^*$ has the diagonal blocks $I-X,I-Y$ and off-diagonal blocks $A,A^*$. The first is invertible since $\|X\|\le\max Tg<1/2$ by the row and score sums of $S_x$ and section Cauchy–Schwarz. Eliminate the row component of the equation with right side $(0,d)$ for centered $d$. The resulting column equation is $\Gamma v=d$. The null vector $z$ gives $\Gamma{\bf1}=0$, and conversely any column null vector lifts by the row equation to a multiple of $z$ by (324d). For centered $d$ the vector $M^{-1}E d$ is perpendicular to $z$ and solves the equation before adding the gauge. Its column part after centering is $(I+K)d$ by (324e), still solving $\Gamma v=d$. This proves the identity including uniqueness on $\mathcal H$.

For $b=\log B$ from Section 37 we have $U/\sqrt k=\langle b,Z_k\rangle/\sqrt2+o(1)$, since replacing midpoint values by averages costs $O(1/\sqrt k)$ in the scaled sum by Lipschitz continuity. Use (324b) at even sizes and the error bounds (262), (271)–(272). The bounded second moments of the log errors there also hold under $\mathbb V$ by its bounded likelihood ratio. Thus the two log deviations divided by $\sqrt k$ have the joint limit $(-Z,Z)$ as in (273), but now
$$
           0<\operatorname{Var}Z=\tfrac12\langle b,\Gamma b\rangle
                               <\sigma_b^2 .
\tag{324s}
$$
Their variance and covariance limits follow as in Section 37.3.

**PROVED · Stress test.** The signed matrix $J$ in (324f) has a squared Frobenius norm of order one even under the uniform law. Its operator norm tending to zero permits replacement in the inverse and in (324l), but dropping it from the determinant would change the constant. The trace of its square in the sense $\operatorname{tr}(J^\top J)$ cancels in the comparison with the alternating set, while the higher traces of $T^\top T$ survive in $E_0$. The expectation identity (324p) independently forces the same constant from the quadratic form. A second sensitive point is the growing norm $\|Z_k\|_2=\sqrt{2k}$. We used the direct interval estimates in (324i) and (324l) before applying any operator norm approximation to its image. An unspecified $o(1)$ error in the operator applied directly to $Z_k$ would give no such control.

### 38.17. Computing the limiting distribution

**PROVED · Formulas for the comparisons.** Let $\mu_i=\lambda_i/(1+\lambda_i)$. By (324q)–(324r) these are the eigenvalues of $I-\Gamma$ on $\mathcal H$. The distribution of $Q$ when weighted by $B_0 e^{-Q/2}$ is that of $\sum_i\mu_i(Z_i')^2$ by (324b). Write $a=\log B_0=-\tfrac12\sum_i\log(1-\mu_i)$. For a positive summable list $w$ let $F_w(t)=\Pr(\sum_i w_i(Z_i')^2<t)$. Then (324c) equals
$$
                         F_\mu(2a)-F_\lambda(2a).
\tag{324t}
$$
Indeed the event where the limiting likelihood is above one is $Q<2a$, and integrating the positive part gives the difference of its probabilities under the two laws. Equality at the endpoint has probability zero since after fixing all normals except the first it specifies at most two first-coordinate values.

Here are additional limits computed in the same run for even sizes. Let $X_k=\log L(S)-kV$ and $h=\log C_0$. Expectations use $\mathbb U$ unless indicated.
$$
 \begin{aligned}
 \lim \mathbb E X_k &=h-\tfrac14\sum_i\lambda_i,
 &\lim \operatorname{Var}(X_k+U)&=\tfrac18\sum_i\lambda_i^2,\\
 \lim \mathbb E_{\mathbb V} X_k&=h-\tfrac14\sum_i\mu_i,
 &\lim \mathbb E R_k^2&=\prod_i (1-\mu_i^2)^{-1/2},\\
 \lim \mathbb E_{\mathbb V}\log R_k&=a-\tfrac12\sum_i\mu_i,
 &\lim \mathbb E(-\log R_k)&=-a+\tfrac12\sum_i\lambda_i .
 \end{aligned}
\tag{324u}
$$
The first and second moments of the log terms after adding $U$ to $X_k$ pass to the limit by (262), (271) and (272), since their absolute values are bounded by a constant times $1+W$ with a uniform exponential tail. At even sizes $U$ has mean zero under either law by complementation. For a standard normal the second and fourth moments are 1 and 3 by integration by parts against the density. Thus the variance of the quadratic sum is $2\sum\lambda_i^2$ by independence, with convergence in mean square since the tail mean and variance vanish. The second moment of $R_k$ converges by boundedness and equals $B_0^2\prod(1+2\lambda_i)^{-1/2}$ by Gaussian integration, giving the stated expression.

With $b_t={\bf1}_{[0,t]}$, the remaining limit used is
$$
              \lim \mathbb E_{\mathbb V} W
                     =4\int_0^1\langle b_t,\Gamma b_t\rangle\,dt .
\tag{324v}
$$
At $t=l/(2k)$ we have $\langle b_t,Z_k\rangle=\sqrt{k/2}\,v_l$. By (324n) and the bounded likelihood ratios, the mean squares of these linear statistics under $\mathbb V$ are bounded for all $t$. Their differences in mean square norm are bounded by a constant times $\sqrt{|t-t'|}$. Factoring the difference of squares and using Cauchy–Schwarz gives the same modulus for their expected squares, so the grid average differs from the integral by $o(1)$. The pointwise limits from (324q) then give the integral in (324v) by a fixed fine partition and the common modulus. Under $\mathbb U$ use $\Pi$ in place of $\Gamma$, giving $4\int t(1-t)\,dt=2/3$.

**PROVED · Inverting the distribution.** For the lists above, or positive finite lists, the following integral gives the two probabilities in (324t).
$$
 F_w(t)=\tfrac12-\frac1\pi\int_0^\infty
           \frac{r(u)}u \sin(\psi(u)-tu)\,du ,
\qquad
 \begin{aligned}
 r(u)&=\prod_i(1+4u^2w_i^2)^{-1/4},\\
 \psi(u)&=\tfrac12\sum_i\arctan(2u w_i).
 \end{aligned}
\tag{324w}
$$
For one normal the characteristic function at $u$ of $w Z^2$ is $(1-2\mathrm iuw)^{-1/2}$ with the root chosen continuously from 1. Indeed differentiate the Gaussian integral and use integration by parts in the normal variable. The integral of the derivative of $x e^{-(1-2\mathrm iuw)x^2/2}$ is zero, giving the derivative of the characteristic function as $\mathrm iw/(1-2\mathrm iuw)$ times the function itself. The stated expression has this derivative and initial value, so their quotient is constant. These operations are justified by the integrable bound of a quadratic times a Gaussian. Multiplication, then mean convergence for the infinite sum, gives $r e^{\mathrm i\psi}$ by polar coordinates. The sums of the arguments and the logarithms of the moduli converge for fixed $u$ by summability of $w_i$.

To prove the inversion, for $d>0$ integrate $e^{-du}\sin(bu)/u$ on the positive axis. Differentiation in $b$ gives $d/(d^2+b^2)$ by the exponential integral, so the value is $\arctan(b/d)$ since it vanishes at zero. Now take $b=\sum_i w_i(Z_i')^2-t$ and average. The bound at zero is $\mathbb E |b|<\infty$ and at infinity the exponential allows the interchange. Let $d$ decrease to zero. On the arctangent side the limit is $\pi/2$ times the mean sign by boundedness and absence of an atom at zero. For the averaged integrand use the same bound at zero, and for $u\ge L>0$ use the first $j$ positive factors of $r$ to obtain an absolute tail after division by $\pi$ of at most
$$
               \frac2{\pi j}\prod_{i=1}^j (2 L w_i)^{-1/2}.
$$
This proves (324w) and the tail claim.

**NUMERICAL · Grid implementation.** The script `code/block_law.py` uses the first 45 shifted cosine coefficients of the degree-160 input and ordinary binary64 arithmetic. Its output is `data/block-law.txt`. Use $m$ rows, $2m$ columns and $3m$ scores as in Sections 37.2 and 38.1, with score points $(j-i)/m$. For a sampled cell the respective entries of $G,S_x,S_y$ in the square-root weighted matrices are $g_{ij}/(\sqrt2 m),g_{ij}/(2m),g_{ij}/(\sqrt2 m)$. Use (324r), symmetrize $I-\Gamma$ by averaging with its transpose, then project both sides off constants by subtracting row and column means and adding the overall mean. Use its nonzero eigenvalues for $\mu$. The script tests positivity and the upper bound one, records the first ten eigenvalues, and compares $B_0$ to the separate calculation from $S_x S_x^*$ in (324p).

**PROVED · Grid convention for (324v).** For a centered kernel matrix $K_m$ of dimension $N=2m$ representing $I-\Gamma$ on the centered subspace, use $\Pi-K_m$ as the approximate $\Gamma$, with $K_m$ acting on step functions and zero on their orthogonal complement. The integral in (324v) with $\Pi$ gives $2/3$ including the factor four. The part to subtract is the integral of the step kernel $N(K_m)_{ij}$ against $4(1-\max(y,y'))$ since $\int b_t(y)b_t(y')\,dt=1-\max(y,y')$. Use midpoint values on different bins. On identical bins the mean of $\max(y,y')$ is the midpoint plus $1/(6N)$ since the maximum of two independent unit uniforms has distribution function $t^2$ on $[0,1]$ and mean $2/3$ by integration. Thus the correction after subtraction is $4\operatorname{tr}K_m/(6N^2)$.

**NUMERICAL · Convergence.** Here TV denotes (324t) and the variance column estimates (324s). The last column is from (324u). The finite-list integral used Gauss–Legendre sums of order 16 on intervals of length 4 up to 512 and for the last row also order 20 at length 2 up to 1024.

| $m$ | $B_0$ from $\mu$ | $B_0$ from $S_x$ | Variance | TV | $\mathbb E R^2$ |
|--:|--:|--:|--:|--:|--:|
| 40 | 1.411957731 | 1.411937026 | 0.0043312282 | 0.098592965 | 1.05993563 |
| 80 | 1.411972123 | 1.411966946 | 0.0043339220 | 0.098561658 | 1.05989963 |
| 160 | 1.411975720 | 1.411974426 | 0.0043345955 | 0.098553832 | 1.05989063 |
| 320 | 1.411976619 | 1.411976295 | 0.0043347638 | 0.098551875 | 1.05988838 |
| 640 | 1.411976844 | 1.411976763 | 0.0043348059 | 0.098551386 | 1.05988781 |
| 1280 | 1.411976900 | 1.411976880 | 0.0043348164 | 0.098551263 | 1.05988767 |

**NUMERICAL · Comparison to individual counts.** For the last column here the script extrapolates from $m=640,1280$ by subtracting the smaller grid result from four times the larger one and dividing by three. The finite columns use the full sums of Section 37.4.

| Statistic | $k=8$ | $k=12$ | $k=18$ | Estimated limit |
|:--|--:|--:|--:|--:|
| $\mathbb E X_k$ | 0.204851 | 0.206217 | 0.207086 | 0.208906 |
| $\operatorname{Var}(X_k+U)$ | 0.022945 | 0.023540 | 0.024036 | 0.025063 |
| $\mathbb E_{\mathbb V} W$ | 0.582221 | 0.565983 | 0.555844 | 0.534715 |
| $\mathbb E_{\mathbb V} U^2/k$ | 0.004708 | 0.004595 | 0.004512 | 0.004335 |
| TV | 0.097605 | 0.097670 | 0.097914 | 0.098551 |
| $\mathbb E_{\mathbb V}\log R_k$ | 0.032471 | 0.032798 | 0.033131 | 0.033863 |
| $\mathbb E(-\log R_k)$ | 0.039417 | 0.039164 | 0.039772 | 0.041050 |
| $\mathbb E R_k^2$ | 1.058104 | 1.058422 | 1.058861 | 1.059888 |
| $\mathbb E_{\mathbb V} X_k$ | 0.240314 | 0.242198 | 0.243538 | 0.246363 |

**HEURISTIC · Scope of these estimates.** The agreement of the two-grid estimates suggests a limiting distance close to $0.09855122$. The absolute tail estimate from eight eigenvalues applies to the integral for the finite list. It does not cover discretization of the operator, quadrature error or floating-point error. None of the estimates in these two tables is used in proving (324a)–(324v).
