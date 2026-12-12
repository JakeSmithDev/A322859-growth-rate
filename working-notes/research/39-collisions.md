## 39. Counting permutations with repeated scores

**PROVED · Question.** A direct way to probe the independence heuristic is to allow a few failures. Under a uniform unrestricted permutation let $N_s$ count occurrences of score $s=2p(i)-i$. Three ways of counting failures are
$$
 X=\sum_s\binom{N_s}{2},\qquad
 Y=\sum_s(N_s-1)_+,\qquad
 L=\sum_s {\bf1}_{N_s\ge2}.
\tag{325}
$$
They have the same zero event, of probability $P_n$. The first two also have the same event at 1. We find its probability relative to $P_n$, determine the range over which a factorial formula holds and locate the transition to triples and higher multiplicities. In particular a triple costs three units of $X$ and two of $Y$. This changes the scale of its first appearance.

### 39.1. An analytic formula close to zero

**PROVED · Theorem.** Let $\omega_0=\omega_1=1$ and let $\omega_j(w)$, $j\ge2$, be power series real on the real axis with $|\omega_j(w)|\le K|w|$ in a common complex disk about 0. Define
$$
 Z_n(w)=\mathbb E\prod_{s\in S_n}\omega_{N_s}(w),\qquad
 U(c,w)=\sum_{j\ge0}\omega_j(w)\frac{c^j}{j!},\qquad h=U_c/U .
\tag{326}
$$
For (325) take respectively $\omega_j=w^{\binom j2},w^{(j-1)_+},w^{{\bf1}_{j\ge2}}$ with $0^0=1$. For some $r>0$, uniformly on $|w|\le r$,
$$
 Z_n(w)=e^{nV(w)}(C(w)+o(1)),
 \qquad V(0)=V,\qquad C(0)=C,\qquad C(w)\ne0 .
\tag{327}
$$
Here $V(w), C(w)$ are analytic on a larger open disk and real on the real diameter. In particular the generating functions are free of zeros in a common neighborhood of zero. This follows for large $n$ by the positive minimum of $|C(w)|$ on the closed disk, and for the finitely many remaining sizes by $Z_n(0)=P_n>0$ (use the identity permutation). We will give $C(w)$ by a trace limit. The exponent is the stationary value
$$
 \begin{aligned}
 V(w)&=-1-\int a-\int b+\int_{-1}^2\log U(c(s),w)\,ds,\\
 \nu(x,y)&=e^{a(x)+b(y)},\qquad c=T\nu,\\
 G(x,y)&=\nu(x,y)h(c(2y-x),w),\qquad R_G=C_G=1 .
 \end{aligned}
\tag{328}
$$
Use the branch at the optimizer of Section 7, with $\int a=\int b$. All complex logarithms in these equations continue the real ones at zero by the series for $\log(1+z)$. Subscripts on $U$ denote differentiation. The functions $a,b,c,G$ vary with $w$.

**PROVED · Inverting the marginal derivative.** Use the sum of the sup norm and the Lipschitz constant on each function space and the maximum on pairs. These spaces are complete. Indeed a Cauchy sequence has a uniform limit, and the Lipschitz bound on each late difference passes to the limit of its second member by testing each pair of points. Products have norm at most the product of norms by the increment inequality of Section 7.4. The map $T$ is bounded in these norms by the length and shift estimates on the clipped interval in Section 7.2. Integration in one coordinate and composition with $2y-x$ on its range are bounded as well.

Write $F=(R_G-1,C_G-1)$ and use the subspace of pairs of equal mean in both domain and range. Its missing direction $(1,-1)$ just changes the normalization. At $w=0$ let $M$ be the derivative in the two logs at the solution. Equation (22) gives, for $z=u(x)+v(y)$,
$$
 \langle (u,v), M(u,v)\rangle
  =\int g_*|z|^2-\int|T(g_* z)|^2 .
\tag{329}
$$
We use a conjugate in the first slot for this bound. The right side is between $m\|(u,v)\|_2^2$ and $2\|(u,v)\|_2^2$ for $m=(\min H)(\min g_*)>0$. Indeed the cross term in $\int |z|^2$ is twice the squared modulus of the common mean, and $|z|^2\le2|u|^2+2|v|^2$. The lower estimate uses (23), and the upper uses the two unit marginals. With two different pairs the polarized right side is Hermitian by (22). Positivity gives Cauchy–Schwarz for this form by testing all complex multiples of one vector added to the other. In particular $\|M q\|_2^2\le2\langle q,Mq\rangle$, by applying that inequality to $q,Mq$ and dividing when $Mq\ne0$. Hence $\|(I-M/2)q\|_2^2\le(1-m/2)\|q\|_2^2$.

Put $J=M-I$. This maps the $L^2$ norm to the sup norm with fixed bound and the sup norm to the Lipschitz norm with fixed bound. In fact the row part left after removing $u$ is
$$
 \int g_*(x,y)v(y)\,dy-
 \int g_*(x,y)\,(T(g_*z))(2y-x)\,dy ,
$$
and the column part interchanges which coordinate is integrated. In $T(g_*z)$ use the $x$ variable for the term with $u$ and the $y$ variable for the term with $v$. Each integral is bounded by a constant times the corresponding $L^1$ norm and hence by the $L^2$ norm. For the increment estimate the rough factor stays fixed on the overlap, $g_*$ changes there by at most a constant times the score increment, and the changed interval lengths have this same bound. This proves both assertions, using the Lipschitz property of $g_*$ once more in the outer integral.

For Lipschitz data $y$ the series $\frac12\sum_{j\ge0}(I-M/2)^j y$ converges in $L^2$ by the contraction. It also converges in the Lipschitz norm. To see the latter directly, for $q_j=(I-M/2)^j y$ use $q_{j+1}=q_j/2-Jq_j/2$. Summing the sup bounds up to any finite cutoff gives $\sum\|q_j\|_\infty\le2\|y\|_\infty+O(\sum\|q_j\|_2)$ with the same cutoff. Next sum the Lipschitz norm bounds using this estimate. Multiplying the convergent series by $M$ telescopes to $y$, and uniqueness follows from (329). This proves bounded invertibility. At the exact finite solution of Section 7.3 the identical calculation with the weighted $L^2$ norm gives a bounded inverse in sup norm uniformly for large $n$. For $J$ use that each section visits distinct rows and columns. The sum of the absolute values of a one-coordinate function over a section with weights $1/n$ is at most its grid $L^1$ norm. This proves the $L^2$ to sup estimate used in the finite calculation.

**PROVED · Choosing the branch.** The equations for the logs, and their first two derivatives in the logs, have norm-convergent power series in small perturbations and $w$, uniformly also for finite grids in the sup norm. For the exponential and $U$ this follows from the factorial denominator, the product bound and the coefficient bound for $\omega_j$ obtained by integrating on a fixed interior circle. For reciprocals use the geometric series about the nonzero baseline. The inverse of each baseline function has finite Lipschitz norm since the denominator is bounded away from zero and its increments are Lipschitz. For the finite system the corresponding sup bounds are uniform by (26). These arguments give common bounds on all the indicated derivatives in smaller balls.

Let $q$ be the increment of the two logs from the solution at zero. With $M$ the corresponding derivative there, iterate $q\mapsto q-M^{-1}F$ using the new $w$ and the logs increased by $q$. Its derivative in $q$ is $O(\|q\|+|w|)$ and its value at $q=0$ is $O(|w|)$. First choose the ball small enough and then the disk small enough that the derivative norm is below $1/2$ and the value at zero is within half the radius. As in Section 10.1 the iterates from zero stay in the ball and converge uniformly by a geometric sum, giving a unique solution there with perturbation $O(|w|)$. It is analytic. Indeed each iterate has a power series locally, and on circles interior to the disk one may pass to the limit in the formula for the coefficients by uniform convergence. More explicitly the circle average of the function times $e^{-\mathrm i j\theta}$ divided by the circle radius to the $j$th power extracts coefficient $j$. The resulting norm bounds give a summable geometric majorant on strictly smaller circles. This argument also works directly with the series centered at zero, since every product, substitution and inverse just used is a uniform limit of polynomials on the chosen disk. Complex conjugation of the equations proves reality on the real interval by uniqueness.

### 39.2. Grid errors and a representation by independent variables

**PROVED · Finite exponent.** Use $c_s=T_n\nu(s)$ and $h_s=h(c_s,w)$ in the finite system, with the grid analogues of (328). Set $p_{ij}=\nu_{ij}h_{2j-i}/n$, $f_s=c_s h_s$ and use $V_n(w)$ for the finite stationary value. Its first derivative in the logs is the residual $F$ by the pushforward formula, since $\partial_c\log U=h$. The finite matrix $P=(p_{ij})$ has row and column sums 1. Uniformly on a sufficiently small disk,
$$
 p_{ij}=G(x_i,y_j)/n+O(n^{-2}),\quad
 c_s=c(s_s)+O(1/n),\quad n(V_n(w)-V(w))=o(1).
\tag{330}
$$
Here $s_s=(s+1/2)/n$ denotes the midpoint of a score cell.

Sample the continuous logs on the grid, adjusting the additive gauge to equalize the means. This last shift is $O(1/n)$ by midpoint integration. At these sampled logs $c_s$ differs from the sampled continuous value by $O(1/n)$ as in Section 7.3, and the marginal errors are $O(1/n)$ by the uniform Lipschitz bounds. At $w=0$ the two pairs, sampled and exact finite, are within $O(1/n)$ by Section 7.3. At $|w|\le r$ both therefore lie within $O(r+1/n)$ in sup norm of the exact finite solution at zero. The derivative averaged on their joining segment differs from the finite $M$ of Section 39.1 by $O(r+1/n)$ in that norm. Multiplying by $M^{-1}$ and summing a geometric series gives a uniformly bounded inverse for this average. Applying it to the marginal error proves that the two pairs are $O(1/n)$ apart. This proves the first two estimates.

For the last estimate start with the sampled logs. Replacing $c(s_s)$ by the grid section sum at those logs changes the score average of $\log U$ by the score average of $h$ times the change of argument, up to $O(n^{-2})$ by the bounded second derivative. The linear term is exactly the board midpoint sum of $\nu h=G$ minus the score midpoint sum of $c h$. Their integrals are both 1. By Section 7.4 each sum has error $o(1/n)$, as do the sums of the logs in (328) including the unperturbed integrand $\log U(c(s),w)$. These bounds are uniform on a closed disk within the disk of construction. Indeed the functions in each factor depend continuously in Lipschitz norm on a compact parameter set. Approximate by a finite net in that norm. An approximation within $\epsilon$ changes each integration error by $O(\epsilon/n)$ by the one-coordinate variation bound and the product inequality of Section 7.4. Apply the pointwise limit on the net and then let $\epsilon$ decrease. Finally the change from sampled to exact finite logs costs $O(n^{-2})$ by the initial $O(1/n)$ marginal error, the bounded Hessian and the $O(1/n)$ increment. This proves (330).

**PROVED · A moment construction.** Fix $\alpha<1/2$ for (26). Choose $\delta>0$ so that $2(1+\delta)\alpha<1$. The following independent variables can be chosen for each $n,w$ on a sufficiently small disk. For each score $s$ set
$$
 m_{s,j}=\frac{\partial_c^j U(c_s,w)}{U(c_s,w)h_s^j},\qquad
 \gamma_s=1-m_{s,2}.
\tag{331}
$$
We have $m_{s,0}=m_{s,1}=1$. By (25), (26) and the uniform bounds in Section 39.1, $|h_s|\ge h_0>1/2$ and $|U(c_s,w)|$ is bounded below, for large $n$ and small enough disk. For $j\ge2$, $|m_{s,j}|\le K'|w|h_0^{-j}$ by summing the differentiated series using $|c_s|=O(1)$.

Choose $R=2+\epsilon$ with $\epsilon>0$ small. On $[0,2\pi]$ use the real density
$$
 \frac{1}{2\pi}\left(1+2\operatorname{Re}\sum_{j\ge1}
           \frac{m_{s,j}}{R^j}e^{-\mathrm i j\theta}\right),
 \qquad \eta_s=R e^{\mathrm i\theta},\qquad \xi_s=\eta_s-1.
\tag{332}
$$
The terms through $j=1$ inside parentheses are at least $1-2/R$. The remaining terms are $O(|w|)$ by the geometric bound, uniformly also as $\epsilon\downarrow0$. Choose $r$ small enough after fixing $\epsilon$. Then the density is positive, integrates to 1, and $\mathbb E\eta_s^j=m_{s,j}$ by orthogonality. In particular $\mathbb E\xi_s=0$ and $\mathbb E\xi_s^2=-\gamma_s$. Expanding the exponential gives
$$
 \mathbb E e^{t\eta_s}=\frac{U(c_s+t/h_s,w)}{U(c_s,w)},\qquad
 \mathbb E(e^{-f_s\xi_s}\eta_s^l)
   =\frac{e^{f_s}\omega_l(w)}{U(c_s,w)h_s^l}.
$$
The last identity follows by $l$ differentiations and $t=-f_s$, since $c_s-f_s/h_s=0$. The angle density may use conjugates. The displayed moments themselves are analytic in $w$.

As in Section 9 put $Z_{ij}=p_{ij}\eta_{2j-i}$, $\Delta=Z-P$, $\mu=\sum f_s\xi_s$ and $\ell=(\Delta{\bf1},\Delta^\top{\bf1})$. For each permutation the powers of $h_s$ in the denominator above cancel the factors of $h_s$ in its weight. Since $\sum f_s=n$, and each row and column occurs once, we obtain
$$
 \mathbb E[e^{-\mu}{\cal P}(Z)]= Z_n(w)e^{-nV_n(w)} .
\tag{333}
$$

**PROVED · Tail bound.** Choosing $\epsilon$ sufficiently small before the final choice of $r$ gives, for every complex $d$,
$$
 \mathbb E e^{\operatorname{Re}(d\xi_s)}\le e^{(1+\delta)|d|^2}.
\tag{334}
$$
For $|d|\ge4$ take $\epsilon\le1$ and use $|\xi_s|\le4$. Otherwise subtract the constant and linear terms before comparing with (35). With $t=\operatorname{Re}(d\xi_s)$ the remainder $e^t-1-t$ is $O(|d|^2)$ and its derivative in $R$ is $O(|d|^2)$ since $|t|\le4|d|$ and $|\partial_R t|\le |d|$. The densities differ in sup norm by $O(\epsilon+r)$ from the density of Section 9, by (332). Both linear means vanish. The expectation is therefore at most $e^{|d|^2}+K''(\epsilon+r)|d|^2$, which gives (334) by $e^x\ge1+x$ when $K''(\epsilon+r)\le\delta$.
