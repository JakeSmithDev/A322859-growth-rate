### 37.9. A leading constant for the one-parity event

**PROVED · Statement.** With $n=2k$ as in Section 37.5 there is a positive constant $C_E$ with
$$
 \Pr(E)\sim C_E\alpha^k,\qquad
 \Pr(O\mid E)\sim (C/C_E)(\rho^2/\alpha)^k .
\tag{274r}
$$
Here $C$ in the ratio is the constant of (49). In this proof we use the finite integer checks of Section 37.10 to place the one-parity solution strictly inside the range of the permanent estimate. This extra calculation is independent of the proof of (49).

**PROVED · The stationary equations.** Use the same rectangle as in (274h), with $G=A(x)B(y)H(y-x)$. We seek the following three equations, with integrals in the natural variables:
$$
             R_G=1,\qquad B+r_G=1,\qquad H+f_G=1.
\tag{274s}
$$
The first means row sum, the second uses column sum $r_G$, and the third uses score density as in (274h). They are the zero-gradient equations in the logs $a,b,c$ of $A,B,H$ for
$$
         \mathcal B=\iint G+\int B+\int H-\int a-\int b-\int c .
$$
The gradient is the three left sides of (274s) minus 1, by differentiating against any triple of continuous increments. At a solution $B=1/(1+C(y))$ with $C(y)$ from (274k). Then $r_G=\ell$ and $G=r_G A H/C(y)$, so (274l) gives equality. Also the three positive terms of $\mathcal B$ are $1,1,2$ in order. Thus
$$
 \log\alpha=\mathcal B-5-2\log 2
           =-1-2\log2-\int a-\int b-\int c .
\tag{274t}
$$
The column profile $r_{1,0}$ of Section 37.6 is $1-B$ by uniqueness there.

The finite version has indices $0\le i<k$, $0\le j<2k$, $-k\le s<2k$. Replace single integrals by sums divided by $k$ and the double integral by a sum divided by $k^2$, with $H_{j-i}$ in the product. Define gradients using sums with weight $1/k$ in each one-dimensional inner product. Thus in the third component $f_s=k^{-1}\sum_{j-i=s}G_{ij}$. This is also the version of every expression below for finite vectors.

**PROVED · Uniform local inversion.** At a triple of positive trial factors satisfying the range bounds on $A,B,H$ in (274m), suppose each gradient component has absolute value at most $\epsilon<10^{-10}$. There is an exact solution within $600\epsilon$ in maximum log norm. To prove this let $T$ be the derivative of the gradient in the log coordinates at the trial. It is a symmetric operator on the three $L^2$ spaces taken together, with quadratic form
$$
 \langle z,Tz\rangle
 =\iint G\{u(x)+v(y)+w(y-x)\}^2+\int B v^2+\int H w^2 ,
\qquad z=(u,v,w).
$$
This follows by a second differentiation and substitution in the score integral. For the finite version each score section has at most $k$ cells. Thus in either case $\iint w(y-x)^2\le\int w^2$. Writing $D=\iint(u+v+w)^2$ and bounding the square of a sum by three times the sum of squares gives
$$
  2\|u\|_2^2\le3(D+\|v\|_2^2+\|w\|_2^2),\qquad
  D\le6\|z\|_2^2 .
$$
Since $2/15<G<3/2$, this implies
$\|z\|_2^2/20\le\langle z,Tz\rangle\le12\|z\|_2^2$.
The norm of $T$ is at most 12 by Cauchy–Schwarz in its positive form, obtained by minimizing the quadratic form of $z+t z'$ in $t$. For $d=1/(20\cdot144)$,
$$
 \|(I-dT)z\|_2^2\le(1-d/10+144d^2)\|z\|_2^2
$$
with factor below 1. The geometric series thus inverts $T$, and the lower bound gives $\|T^{-1}\|\le20$. To see convergence directly in the function case, the sum of the norms of the series terms is finite. By the triangle inequality the increasing sums of their absolute values have bounded $L^2$ norms. Their limit has finite squared integral by increasing convergence, and each tail has norm at most the corresponding tail of the norm sum.

The diagonal multipliers of $T$ are the three left sides in (274s), at least $1-\epsilon$. Each of its two off-diagonal terms per component is an integral of one of the input functions on an interval of length at most two against a kernel bounded by $3/2$, or the corresponding sum. Thus their combined magnitude is at most $5\|z\|_2$. For continuous trial factors the off-diagonal terms map $L^2$ functions to continuous functions. Use the variable of the input function in the integral. The clipped endpoints depend continuously on the output variable and the kernel is uniformly continuous on the common domain. The integral over the changed intervals tends to zero by Cauchy–Schwarz. Consequently a continuous right side $h$ gives a continuous representative of $z=T^{-1}h$ through the diagonal equation, and
$$
  \|z\|_\infty\le(1-\epsilon)^{-1}(\|h\|_\infty+5\|z\|_2)
                           \le300\|h\|_\infty .
$$
The last step uses total length six. These constants also apply to the finite equations.

If all log increments have absolute value at most $r\le10^{-7}$, the sup operator norm of the derivative change is at most $100r$. Indeed each kernel and multiplier in the form before integration changes by a relative amount at most $e^{3r}-1\le4r$, and each component uses at most three terms with $G$ integrated over length at most two and one multiplier $B$ or $H$. Subtract $T^{-1}$ times the current gradient from the log triple. On the closed ball of radius $600\epsilon$ about the trial this map has derivative of sup norm below $1/2$ by the last two bounds. At the center it moves by at most $300\epsilon$, so it preserves the ball. Iterates from the center converge since successive changes are at most a geometric sequence, the limit is continuous by uniform convergence and its gradient vanishes by invertibility. This proves the assertion.

**PROVED · Passage to finite grids.** Apply the inversion to the degree-26 trial checked in Section 37.10 with $\epsilon=10^{-24}$. At $t=1$, $b$ of (274m) is precisely the second residual of (274s). The solution inherits the trial reflections since both the derivative and the equations commute with simultaneous reflection. The vacancy is above $0.52$ since the trial is above $0.53$. In particular $\sup f_G<0.48$.

The factors are Lipschitz. For the column equation,
$\omega_B(d)\le\|A\|_\infty\omega_H(d)$ by the reciprocal rule on denominators at least one. For $H$ use $H=1/(1+\int A(x)B(s+x)\,dx)$ with the interval clipped to the board. Replace $A$ by a piecewise linear function within $\delta$ uniformly. The integral with that approximant is Lipschitz in $s$ by changing to $y=s+x$, since only the approximant and the clipped endpoints move. For the remainder use $x$ as variable. The pair of changed endpoint regions costs $O(d)$ and the overlap costs at most $\delta\omega_B(d)$. Thus $\omega_H(d)\le K_\delta d+\delta\|A\|_\infty\omega_H(d)$, which gives Lipschitz continuity on choosing $\delta\|A\|_\infty<1/2$. Now use the column and row equations, whose denominators are bounded away from zero.

Sample at $x_i=(i+1/2)/k$, $y_j=(j+1/2)/k$, and at $s/k$ for integer scores $s$, so $y_j-x_i=(j-i)/k$. Each gradient error is $O(1/k)$ by Lipschitz continuity. For the score integral the clipped endpoints are multiples of $1/k$ and the cells are sampled at their midpoints. The factors have strict margins in the ranges for inversion, by the bounds on the trial in Section 37.10. Applying inversion again gives finite exact factors with log differences $O(1/k)$ from these samples. Their value of $\mathcal B$ differs from that at the samples by $O(k^{-2})$, by integrating the gradient along the segment. The gradient at the starting point is $O(1/k)$, the log increments are $O(1/k)$, and the derivative is uniformly bounded by the estimates just proved.

The sampled $\mathcal B$ differs from the continuum value by $o(1/k)$. Section 7.4 applies to the row and column midpoints and the product midpoint grid. In the product argument the substitutions are now $s=y-x$, still affine and monotone in each variable. For $H$ and $\log H$ the grid sum is the trapezoidal rule since $H(-1)=H(2)=1$ by the zero-length endpoint sections. The trapezoidal error is bounded by the mesh times the variation by bounding the error on each interval by its length times its oscillation. It is $O(k^{-2})$ for piecewise affine functions since only the cells containing a break contribute. Thus the same variation approximation as in Section 7.4 gives $o(1/k)$. Writing $\lambda_k$ for the finite analogue of the last expression in (274t), we have
$$
                  k(\lambda_k-\log\alpha)\longrightarrow0 .
\tag{274u}
$$

**PROVED · Completing the rectangle by dummy rows.** Take $k$ real rows and $k$ additional rows, all with the same $2k$ columns. Write $n=2k$. On a real cell use $p_{ij}=A_i B_j H_{j-i}/k$. On a dummy cell use $B_j/k$. The three equations (274s) ensure all row and column sums are one, including each dummy sum since $\sum B_j=2k-k=k$. The matrix $P$ satisfies (33) with a fixed entry lower bound and upper bound on the $1/n$ scale. Only real cells have scores, with $f_s=\sum_{j-i=s}p_{ij}=1-H_s<0.49$ for large $k$.

Use the independent $\eta_s$ of Section 9 on the real cells, with $Z_{ij}=p_{ij}\eta_{j-i}$ there, leaving every dummy entry fixed. Put $\mu=\sum_s f_s\xi_s$ as before. The identity in place of (34) is
$$
        \mathbb E[e^{-\mu}\mathcal P(Z)]=\Pr(E)e^{-k\lambda_k}.
\tag{274v}
$$
Each injection in the real rows has $k!$ extensions, so the fraction of valid permutations is $\Pr(E)$. For a valid one, multiplying its entries and taking the weighted expectation contributes the product of all $A_i,B_j,H_s$ times $k^{-2k}e^k$ since $\sum f_s=k$. Invalid ones vanish. The normalization $n^n/n!$ of the permanent in Section 8 gives the factor $2^{2k}$ after the permutation average and cancellation of $k^{-2k}$. This gives (274v) by the finite version of (274t).

**PROVED · Changes in the constant.** Use (52) with incidence matrix $E_0$ containing just the real entries, so its dummy rows are zero. To avoid conflict with the function $H$, put $H_0=\left(\begin{smallmatrix}I&P\\P^\top&I\end{smallmatrix}\right)$ and $z=({\bf1},-{\bf1})/\sqrt{2n}$. Denote by $P_R$ the first $k$ rows of $P$. Then
$$
 C_E=\lim_{k\to\infty}
      \exp(-\|P_R\|_F^2/2)
      \sqrt{\frac{2}{\det(H_0-E_0E_0^\top+zz^\top)}} .
\tag{274w}
$$
Here are the checks needed to apply Sections 8–11.

1. The permanent expansion of Section 8 is unchanged. For (37) restrict to the real rectangle and use the circulant of order $3k$ on residues $i$ and $j$, distinct within each list. The rectangle approximation uses the Lipschitz solution just proved. All perturbations vanish on the dummy block.
2. In Section 9.3 form $d_s$ only over real entries and $L$ over all cells. The inequality on $\sum_s|d_s|^2$ still holds since the missing contributions to $L$ are nonnegative. The net for $d$ is the same with order $3k$ and frequencies on $i,j$. Also record $L/n$ in bins of fixed width $\epsilon$ in $[0,2]$, a bounded factor in the size of the net. There is no longer an identity recovering $L$ from $d$. With the bins the objective at the chosen representative changes by at most $3\sqrt{3k}\epsilon\sqrt n+\epsilon n$ by Cauchy–Schwarz. The strict condition in (39) holds with $0.49$. Hence (40) still follows.
3. In Section 10.1 all small perturbation estimates hold for this $P$ since its row and column sums and entry bounds were checked. The trace comparison of Section 10.2 still applies for lengths at least four. In (44) the centered linear sum still has zero mean, but the quadratic sum of squared perturbations has mean $-\|P_R\|_F^2$. Only real entries have the variable with second moment $-1$. Grouping by their scores gives the same $O(1/n)$ variance. Thus only the real squared norm occurs in the exponential in (274w).
4. In Section 10.3 the row and column perturbations are $E_0\xi$. In the section Cauchy–Schwarz estimate, summing $p_{ij}|u_i+v_j|^2$ over real entries gives an upper bound by the full sum, so $\|E_0^\top Q E_0\|\le0.49$ and $\|E_0\|_F^2=2\|P_R\|_F^2$. Each column has at most $2k$ nonzero entries. All bounds for (45)–(48) thus apply with the changed trace term and the real incidence matrix. Eliminating blocks as for (52) gives (274w).
5. For the existence of the limit in (274w) use the trace rule of Section 11.1, with sums of step $1/k$ in the row, column and score coordinates. The two row types each have interval $[0,1]$. The kernels of $P$ at this scale are $G$ on real rows and $B(y)$ on dummy rows. The constant matrix $J_n$ has kernel $1/2$. The incidence kernels are $G(x,s+x)$ and $G(y-s,y)$ on the board, zero outside and zero for dummy rows. There are no congruences. Replacing true grid entries by these kernels divided by $k$ costs $O(k^{-2})$ per entry. Each cyclic product has a limit by the boundary-box estimate there, with the same summable geometric bounds since $0.49<1/2$ and the entry lower bound gives a fixed spectral gap. The squared norm tends to $\iint G^2$. This proves the finite positive limit.

Combining (274u), (274v) and (274w) proves the first asymptotic in (274r). Dividing (49) by it proves the second.
