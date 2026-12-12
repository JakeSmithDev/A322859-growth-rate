### 39.9. A computable second term for one equal pair

**PROVED · Integral formula.** The next term of (344) for $j=2$ is
$\delta_2=(\log C_X)'(0)$, since the two sets of weights agree through order one. Indeed the finite ratios agree exactly by the definition of the event and the coefficients of $n$ are both $\lambda$. We give a formula for $\delta_2$ that uses no counts. In this calculation use $g=g_*$, $c,f,q$ from Sections 39.5 and 39.6, and the limiting kernels of (C.1) with exactly the measures of Section C.2, including the parity bits. Denote the upper-left block of $\mathsf L$ by $\mathsf A$ (the kernel of the inverse minus identity in that block). Let $v_R,v_C$ be the two parts of $\mathsf U q$ and put $v_S=q+\mathsf Jq$. The functions are independent of the parity bit because $q$ is and the two parity types have equal weights. For a cell with vertices $i,j,s$, define
$$
 d_{ij}=g_{ij}\big(v_R(i)+v_C(j)+v_S(s)\big),\qquad b_s=1+c(s).
$$
Then with $\int_{\rm cell}$ denoting integration on the board and $\int_S$ integration over scores,
$$
 \begin{aligned}
 \langle\mathcal E q,M^{-1}\mathcal E q\rangle
     &=\langle q,\mathsf J q\rangle,\\
 \delta_2
   &=\tfrac12\int_{\rm cell} g_{ij}^2 b_s
       -\int_{\rm cell} d_{ij}
          (g_{ij}+\mathsf A_{ij}+\mathsf U_{is}+\mathsf U_{js})
       -\tfrac12\int_S \mathsf J_{ss} b_s .
 \end{aligned}
\tag{354}
$$

To prove this work first on the finite grid. Let $P,E,H$ without a subscript be the matrices at zero. Use $z$ of Section 11 and
$R=(H+zz^\top-EE^\top)^{-1}$. By eliminating the score block in (63), or directly multiplying the blocks in (C.1),
$$
 I+\mathsf A/n=R,\qquad \mathsf U/n=-RE,\qquad
 \mathsf J/n=E^\top R E .
$$
Define $q_s=(c_s+f_s)/2$ and $b_s=1+c_s$ on this grid. All derivatives below are taken at $w=0$ for $X$. The finite version of the mixed derivative in (346) is $E q$ using ordinary matrix multiplication. Thus the two log derivatives are the parts of $-RE q$. Here the gauge term acts by zero on their subspace. In particular the finite reaction term in (346) is $q^\top E^\top R E q/n$. Taking the limit gives the first identity in (354), since the left side converges by uniform analytic convergence in (330) and the convergence of the direct $\int D^2$ term. The right side converges by the kernel rule of Section C.2.

For a log increment $v$ at $w=0$ the change in $c_s$ to first order is $(1+c_s)(E^\top v)_s$. Also $h_c/h=-1/(1+c_s)$ and $h_w/h=q_s$ at fixed $c_s$ by differentiation of (326). Consequently
$$
 p'_{ij}=p_{ij}\big(v_i+v_{n+j}+q_s-(E^\top v)_s\big),
 \qquad v=-RE q .
$$
Thus $np'_{ij}$ has limit $d_{ij}$ in board integrations. Furthermore $\gamma_s'=-b_s$, since (331) gives $1-\gamma_s=U U_{cc}/U_c^2$, with $U_{cc}$ zero at zero for all $c$ and $U_{ccw}=1$ there.

The analytic log of the finite amplitude defined by (337), (341) is
$$
 -\frac12\sum_{ij}p_{ij}(w)^2\gamma_s(w)+
 \frac12\left(\log 2-
       \log\det(H_w+zz^\top-E_w\Gamma E_w^\top)\right).
$$
The determinant identity follows by eliminating the same blocks as in Section 11.2, now using $E_w\Gamma^{1/2}$. The log branch is fixed at zero. Its derivative for a matrix $B(w)$ is $\operatorname{tr}(B^{-1}B')$ because the linear term in $\det(I+tD)$ is $t\operatorname{tr}D$ by expanding the permutation formula. Apply this with the displayed matrix, using that its inverse at zero is $R$. The off-diagonal blocks of $H_w'$ give $-\sum R_{i,n+j}p'_{ij}$. The two differentiated $E_w$ factors give $\operatorname{tr}(E^\top R E')=-\sum p'_{ij}(\mathsf U_{is}+\mathsf U_{js})/n$. The derivative of $\Gamma$ gives $-\sum\mathsf J_{ss} b_s/(2n)$. The two remaining terms come from differentiating the first scalar sum. The convergence in Section 39.4 is uniform on a circle about zero so these derivatives converge to $\delta_2$. Each sum converges to its indicated integral by the kernel limits in Section C.2, including the diagonal of the score kernel and an incidence at its own cell. For the extra applications to $q$ insert a free score coordinate with its own parity, whose boundary hyperplanes have measure zero by the mesh argument of Section 11.1. This proves (354).

**PROVED · Evaluating the formulas.** The following check uses the rational input and the error bounds of Sections 21.1 and C.2. Use hats for trial quantities. Set $\widehat c=T(\widehat A\widehat B)$ by polynomial section integration and $\widehat f=1-\widehat H$ directly. Each differs from the exact function by less than $10^{-21}$. Indeed by Section C.2 the four factors in the common gauge differ from their degree-160 trials by less than $1.2\cdot10^{-22}$, and Section 21.1 with residual $2\cdot10^{-134}$ gives less than $10^{-125}$ additional error after the same constant gauge adjustment. Each of the unnormalized factors is at most 2. Thus the difference in products of two factors is below $5\cdot10^{-22}$, and $T$ has norm at most $1/2$. Both $c$ and $\widehat c$ have modulus at most 1 by the strict margins of Section 21.3 and (25), and both $q,\widehat q$ have modulus below 1.

Compute $\kappa_j$ successively via
$$
 j!\kappa_j=\int c^{j-1}-(j-1)!\kappa_{j-1},\qquad \kappa_1=1 ,
$$
which follows by adding the two integrands. Substituting $\widehat c$ gives error at most $3\cdot10^{-21}\sum_{i=1}^{j-1} i/j!$ in $\kappa_j$ by splitting differences of powers. Summed over all $j\ge2$ this is below $5\cdot10^{-21}$ by the exponential series. In the sum for $L$ stop at 24. The tail is at most $3\cdot26/(25\cdot25!)$ using the ratio $1/26$.

Apply the positive reflection block of the sum system of Section 15.3 to compute $(v_R,v_C,v_S)$. More precisely take the inverse there times the six-component vector $(0,0,0,q_{-1},q_0,q_1)$ on the half-panels, where $q_k(t)=q(k+t/2)$. There is no contribution from the negative reflection or parity difference blocks since $q(1-s)=q(s)$ and there is no bit dependence. The kernel of the inverse minus identity is the one called `full1` in Section C.2. For a monomial $t^k u^l$ above the diagonal multiply $t^k$ by the integral of $u^l q_j(u)$ from $t$ to 1. For the reflected triangle use the transposed coefficient times $a_j/a_i$ in output row $i$ and input column $j$, and multiply $t^l$ by the integral of $u^k q_j(u)$ from 0 to $t$. The identity term supplies $q$ in the score block. The score inner products use ordinary integration of these three components on $[0,1]$ since $2a_S=1$. For the diagonal in (354) take the physical $\mathsf J$ trial of Section C.2, with identical bits and orientations, and substitute equal arguments on the upper triangle.

For the three different off-diagonal kernels in (354), use one pair of physical variables at a time among $(x,z'),(x,s),(z',s)$, with $z'=2y=x+s$. In all three the area element is the product of the two differentials divided by 2. The row and score have the same bit. Both simultaneous bit choices give identical values. Use first halves of panels in the first coordinate and either half in the second by the simultaneous reflection of (66), multiplying the result by 2. The trial functions and kernels use this same reflection rule. In the folded coordinates $t,u$ the overall factor is now $1/4$. The only cuts needed are the two diagonals of the unit square. Indeed the inverse uses $t<u$ or $u<t$. The third physical variable is a signed sum of the given two, so its half-integer boundaries give $\pm t\pm u$ equal to an integer. These two diagonals cover all such cuts in the interior.

Split into four triangles with the center and any two consecutive corners as vertices. The affine change from $0<X<Y<1$ matching $(0,0),(0,1),(1,1)$ to the three vertices has absolute determinant $1/2$, leaving factor $1/8$. Test the barycenter to select the piece, discarding the triangle if the reconstructed cell lies off the board. Integrate each resulting monomial $X^iY^j$ with weight $1/((i+1)(i+j+2))$ before the factor $1/8$. The first two density terms of (354) use the same rule with $(x,z')$. This calculation uses only rational polynomial arithmetic. The three choices of pair give exactly the same integrated trial density, a separate test of the cuts and normalization.

**PROVED · Error budget.** Use the $\mathsf J,\mathsf U,\mathsf A$ entry error $7\cdot10^{-18}$ of (C.7) and the sharper density error $2\cdot10^{-21}$ of Section C.2. The latter section gives absolute bounds $1.7,2.2,2.7$ for the three kernels, including either trial or exact, and $1.3$ for the density. For $\mathsf A$ one can use $0.44+1.97+1/4$ for the trial by (C.1). The error in $\langle q,\mathsf Jq\rangle$ is at most
$9(7\cdot10^{-18}+2\cdot1.7\cdot10^{-21})$
by splitting the three factors and using total score measure 3. The integral of $D^2$ has error at most $6\cdot10^{-21}$ by $|D|,|\widehat D|\le1$. Including the error in $2\kappa_3$ leaves error below $9\cdot10^{-17}$ in either second derivative. With $\lambda,\widehat\lambda>0.35$ and both second derivatives of modulus below 1 as checked below, the errors after division by $2\lambda^2$ are less than $5\cdot10^{-16}$. Indeed the derivative of $1/(2x^2)$ on this interval has modulus at most $0.35^{-3}$.

Each component of $v$ and its trial has absolute value below 7 by the preceding bounds and score length 3. Its error is at most
$10^{-21}+3(7\cdot10^{-18}+2.2\cdot10^{-21})<2.2\cdot10^{-17}$.
Thus $|d_{ij}|,|\widehat d_{ij}|<28$ and the error in this derivative is at most
$21\cdot 2\cdot10^{-21}+1.3\cdot 3\cdot 2.2\cdot10^{-17}<9\cdot10^{-17}$.
The parenthesis in the second integral of (354) has size at most $8.4$ and error below $2.2\cdot10^{-17}$. The first and last terms combined have error at most
$$
 \tfrac12(2\cdot1.3\cdot2\cdot2+1.3^2)10^{-21}
 +\tfrac32(2\cdot7\cdot10^{-18}+1.7\cdot10^{-21}) .
$$
Adding $8.4\cdot9\cdot10^{-17}+28\cdot2.2\cdot10^{-17}$ gives total error below $2\cdot10^{-15}$.

**NUMERICAL · Results.** The outward intervals below are from `code/collision_constants.py`, with the full output in `data/collision-constants.txt`.

| Quantity | Lower endpoint | Upper endpoint |
|:--|--:|--:|
| $\lambda=\kappa_2$ | 0.3524987328490918724 | 0.3524987328490918726 |
| $\kappa_3$ | 0.0926942050341342285 | 0.0926942050341342286 |
| $\sum_{j\ge2}\kappa_j$ | 0.4682340306549406106 | 0.4682340306549406108 |
| $V_X''(0)$ | -0.613140015952161813 | -0.613140015952161632 |
| $V_Y''(0)$ | -0.427751605883893356 | -0.427751605883893175 |
| $\delta_2$ | -1.15958611045473018 | -1.15958611045472617 |

**NUMERICAL · Independent check.** The centered differences in `code/collision_grid.py` use the finite system with $U=1+c+wc^2/2$, initialized at constant log factors. They use no stored trial polynomials or inverse kernels. The two step sizes are $0.001$ and $0.002$, combined with weights $4/3,-1/3$. The log determinant comes from the full marginal derivative with its gauge term. For example the following lines are in `data/collision-grid.txt`.

| Size | $V_n'(0)$ | $V_n''(0)$ | $(\log C_n)'(0)$ |
|--:|--:|--:|--:|
| 31 | 0.3534818242 | -0.6177687167 | -1.1629736925 |
| 32 | 0.3529285288 | -0.6145768964 | -1.1615081552 |
| 127 | 0.3525572601 | -0.6134152509 | -1.1597876431 |
| 128 | 0.3525255730 | -0.6132296880 | -1.1597060976 |
| 511 | 0.3525023478 | -0.6131570146 | -1.1595985573 |
| 512 | 0.3525004103 | -0.6131456199 | -1.1595936087 |

**PROVED · Stress test.** There are two distinct differentiations in (354). The log factors move to restore row and column sums, and $1-\gamma_s$ changes even at fixed log factors. Freezing $\gamma_s$ would lose both terms with $b_s$. Also the inverse must include the change of the score equation in the marginal derivative. Holding the vacancy fixed there gives $H+zz^\top$ in place of $R^{-1}$ and changes the quadratic form in (346). The differentiated equations above retain both contributions.
