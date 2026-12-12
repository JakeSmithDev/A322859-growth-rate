### 38.12. The gap between the two largest products

**PROVED · Theorem.** Use $k=\lceil n/2\rceil$. If $M_1,M_2$ are the two largest **distinct** products in the decomposition of Section 12, then along both parities
$$
              k\log(M_1/M_2)\ \longrightarrow\ 2D(0).
\tag{315}
$$
Here $D$ is a function defined below, distinct from the discrepancy statistic of Section 37. This determines the size of the gap in (283) and (300).

**NUMERICAL.** A rational enclosure from `code/runner_up.py` and `data/runner-up.txt` is
$$
      0.6454724581867534 < 2D(0) < 0.6454724581867575 .
\tag{316}
$$
At $n=35,36$ the observed gaps in (315) are on opposite sides of this interval.

**PROVED · Characterization.** More generally, let $S$ be a sequence of nonmaximizing choices, exchanging $S$ and its complement if desired at even sizes. The same limit holds with $M_2$ replaced by $F(S)F(S^c)$ exactly for the following choices, up to that exchange. For all sufficiently large sizes, delete a single even value and insert a single odd value in the set of all even values. The two values must be within $o(k)$ of the **same** endpoint, which may depend on $n$.

We give the kernel formula. Let $T$ in this subsection be the row-score operator, from the score interval to the unit interval, with kernel
$$
       T(x,s)=\tfrac12 g_*(x,(x+s)/2)\,{\bf1}_{0\le x+s\le2}.
$$
Use Lebesgue measure on both intervals. Write $T^\top$ for its transpose and put
$$
 \mathcal W=\sum_{j\ge1}(TT^\top)^j,\qquad
 \mathcal J=\mathcal W T,\qquad
 D(t)=2\int_0^1 g_*(x,t)\mathcal J(x,2t-x)\,dx .
\tag{317}
$$
The row sums of $T$ are 1 and the column sums are $f_*(s)\le\alpha<1/2$. The nonnegative kernel $TT^\top$ is bounded above by $\|T\|_\infty$ (here the largest entry) and its row sums are at most $\alpha$. Thus its $j$th power has kernel bounded by $\alpha^{j-1}\|T\|_\infty$ by induction. All three definitions converge uniformly. The kernel of $TT^\top$ is continuous since its integral has bounded piecewise Lipschitz factors with interval cuts moving continuously. To see this explicitly, changing either row argument by $\epsilon$ changes each endpoint of the interval in $s$ by at most $|\epsilon|$, and on the common part the integrands change by $O(|\epsilon|)$. Higher powers are continuous by integration and this gives continuous $\mathcal W$ by the tail bound. The integral $\mathcal W T$ has the same property with the second interval cut depending on the score. Thus $D$ is continuous. All the kernels are invariant under simultaneous reflection of the row and score intervals, so $D(1-t)=D(t)$. Section 38.13 will prove
$$
 \begin{aligned}
   &0.322<D(0)<0.323,\qquad
     D(t)\ge D(0)+0.59\min(t,1-t),\\
   & |q|\le2,\qquad b'(0)\le1.252,\qquad
      x\mapsto g_*(x,0)\ \text{is increasing on }[0,1].
 \end{aligned}
\tag{318}
$$

**PROVED · The surviving trace terms.** Work first with bounded $m>0$ in Sections 38.3 or 38.8. For even sizes use $d_j=e_j$ and $t_j=(j+1)/(2k)$ in (284), and at odd sizes use (301) and (304). The differences $\Delta$ are always the sum on both perturbed boards minus that on their respective baselines. Then
$$
                  k\,\Delta\log C_{D'}
                  =-\sum_{j:d_j\ne0}D(t_j)+o(1).
\tag{319}
$$
Indeed, up to any fixed order in (297) the terms with at least two changes are $O(k^{-2})$, the single entry changes together are $o(1/k)$ by (293) or (303), and the selector changes in all non-pure products also total $o(1/k)$ by (298). In each pure product of order $r\ge2$ just the even terms survive. There is one deletion for each $d_j\ne0$ as in the proofs of (296) and (302), with the extra pair in case II canceling to $o(1/k)$. For a marked even selector of value $j'$ the other $2r-1$ vertices, after eliminating its score, have $2$ assignments of their parity bits. Indeed each of their parities must equal the chosen bit of the marked row and this suffices. The proportion is $2^{-(2r-2)}$. The remaining factors are the scaled $l p^0$ on the board of size $l$. The marked factor tends to $g_*(x,t_j)$ and its score coordinate to $2t_j-x$, with argument errors $O(1/k)$ uniformly in the mark, by (286) and the shifts of at most one index. Each other factor with its interval test contributes $2T$ in the limit. The same boundary-volume and midpoint argument as in (298) applies, with the proportion just computed. Thus the coefficient after multiplication by $k$ and before the deletion sign is
$$
          2\int_0^1 g_*(x,t_j)
                        ((TT^\top)^{r-1}T)(x,2t_j-x)\,dx .
$$
Here the factor 2 equals $2^{2r-1}2^{-(2r-2)}$ and $k/l\to1$. The open path remaining after the mark has $2r-1$ alternating incidence edges, giving exactly the kernel product displayed. All $2r$ choices of mark give the same integral by traversing that path from the marked row, canceling the $1/(2r)$ in (297). The uniform tail estimate of Section 38.6 after multiplication by $k$ is $O(m b_1^{r_0-2})$, and the corresponding integral tails are uniform by (317). First let $k$ tend to infinity with $r_0$ fixed and then let $r_0$ increase. This proves (319).

**PROVED · A single change in case II.** The smallest possible $m$ in this case is 1. Then $\mu=\delta_t-\delta_1$ for one $t$ and $W={\bf1}_{[t,1]}-1/2$ almost everywhere. We show
$$
                 Q_0(W)+\int qW>0.331 .
\tag{320}
$$
It suffices to take $t\le1/2$. Indeed reflection sends $G_t$ to $G_{1-t}$, interchanges $G_0,G_1$ and sends $W$ to the negative of the new $W$ almost everywhere. The linear term is invariant since $q$ is antisymmetric. Now $f_W=G_t-(G_0+G_1)/2$. The functions $G_t,G_0$ are each disjoint in support from $G_1$ up to endpoints, and $\|G_0\|_2=\|G_1\|_2$. Hence
$$
 Q_0(W)=\tfrac12\|G_t\|_2^2+\tfrac12\|G_t-G_0\|_2^2
                \ge \tfrac12+(1+0.68^2)t .
$$
Every $G_t$ has integral 1 over a unit interval by the marginal identity, so the integral of its square is at least one. On $[-1,2t-1)$ only $G_0$ occurs. Its integral of the square there is at least $2t$, since $G_0$ is nonincreasing on $[-1,0]$ by (318). The average on an initial segment is at least that on the whole interval by comparison with the average on its complement. On $(0,2t]$ only $G_t$ occurs and it is at least $0.68$ by Section 21.3. This proves the inequality.

We have $\int qW=\int_t^1 q(s)\,ds\ge-2t$ by (318) and the zero mean. Also the primitive $(s-1/2)b'(s)$ gives
$$
           \int qW=-b'(0)/2+(1/2-t)b'(t)\ge-0.626
$$
by monotonicity of $B$ on the first half from Section 13.4. Combining the bounds gives at least $1/2+(1+0.68^2)t-\min(2t,0.626)$, minimized at $t=0.313$ with value $0.3317312$. This proves (320).

**PROVED · Passing to the second place.** Any sequence with bounded $k\log(M_1/(F(S)F(S^c)))$ has product ratio tending to 1. By (276) and the reduction in Section 38.8 the relevant $m$ is $o(k)$, after orientation at even sizes and passage to subsequences to fix cases. The proofs of (283) and (300) give a loss of at least $c'm/k$ along each such sequence. Hence $m$ must be bounded. By (299) or (302), only (319) and the change in dual minima contribute at the scale $1/k$.

For even sizes, or for case I at odd sizes, we have $m\ge2$. The dual loss, after multiplication by $k$, is at least $\frac1{20}\int N^2+o(1)$ by (288)–(289) or (310)–(311). All the squared integrals in those estimates stay bounded since $m$ does. By (318)–(319) the loss from the counting factors is at least $m D(0)+o(1)$. In case II, $m$ is odd. If $m\ge3$ the counting factors alone give at least $3D(0)+o(1)$, with dual loss bounded below by $o(1)$. If $m=1$ then (310) and (320) give a combined lower bound $D(0)+0.331+o(1)>2D(0)$ for large $k$.

Thus the limiting lower bound for the scaled gap is $2D(0)$ and approaching it requires $m=2$ in the even case or case I. Both changes must approach the endpoints by (318). They must approach the same endpoint since $\int N^2$ is exactly the distance between the two atom locations when one enters and the other leaves. These requirements hold along the whole sequence whenever the scaled loss tends to $2D(0)$, since otherwise a violating subsequence could be used above.

Conversely suppose the two changes are within $o(k)$ of the same endpoint. Then $\int N^2=o(1)$, so the scaled change of the zero-increment trials in (288) or (305)–(306) is $o(1)$, by the upper bound after (312). To check minimization, let $a=o(k)$ be the distance in indices between the two changes on a board. At the old factors the row perturbation $T_i^\pm$ is $O((a+1)/k^2)$ by (286). Also $\sum_s|\lambda_s^\pm|=O((a+1)/k)$ by comparing columns at the same score as in (294), with $O(a)$ single endpoints and $O((a+1)/k^2)$ differences on the overlap. Restoring the denominators $1+\lambda_s^\pm$ thus changes each row and column sum by $O((a+1)/k^2)$ by label injectivity and bounded scaled entries. The column equations held before this last change. The squared Euclidean norm of the gradient is consequently $O((a+1)^2/k^3)=o(1/k)$. By the Hessian and tangent estimates of (269) this bounds the further decrease up to a fixed factor. Formula (319) now gives exactly the claimed limit. Such choices exist for every large $k$, for example the exchange of 0 and 1. This proves (315) and its characterization subject to (318).

### 38.13. Certifying the endpoint comparison

**PROVED · Recovering the kernel.** The last assertion of (318) already follows from the positive $x$ derivative for $z\le x$ in Section 21.3. The bound for $q$ uses (291) and the same interval operations as (314), now with 512 pieces per half. In this proof a hat denotes the rational trial in `data/refined.json` or `data/green.json`.

The difference subspace of (65) has operator
$$
             I+K=\begin{pmatrix}I&T\\T^\top&I\end{pmatrix}.
$$
If $R=(I+K)^{-1}-I$, block elimination gives
$$
             R_{RR}=\mathcal W,\qquad
             R_{RS}=-T-\mathcal J .
$$
Indeed subtracting $T$ times the second equation from the first leaves $I-TT^\top$ on the row unknowns and its inverse is $I+\mathcal W$ by the geometric sum. With $g=g_*$ write
$$
 \widehat{\mathcal W}=\widehat R_{RR},\qquad
 \widehat{\mathcal J}=-\widehat R_{RS}-\widehat T,\qquad
 \widehat D(t)=2\int_0^1\widehat g(x,t)\widehat{\mathcal J}(x,2t-x)\,dx .
\tag{321}
$$
Use one-sided limits from inside the physical board at boundary incidences. Appendix C.2 gives the sup errors $\|\widehat g-g\|_\infty<2\cdot10^{-21}$ and $\|\widehat R-R\|_\infty<10^{-17}$ on the smooth pieces, with the same errors on their one-sided limits. To see the latter specifically for this subspace, take half the difference of the physical kernels at matching and opposite parity, each within $3.1\cdot10^{-18}$ by the calculation before (C.7). The kernel estimate from (317) gives $\|\mathcal W\|_\infty<1.3$ using $\sup T\le0.64$ and $\alpha<1/2$, then $\|\mathcal J\|_\infty<0.65$ by the column sums of $T$. In particular
$$
                  \|\widehat D-D\|_\infty<10^{-15}.
\tag{322}
$$
This follows by subtracting the two products in the integrals and using $\sup g<1.28$. The endpoint choices for $\widehat D$ can be taken as the limits from a neighboring panel.

**PROVED · Computing the polynomials.** Compute $\widehat D$ on the two quarters of $0\le t\le1/2$. Write $z=2t$ and $s=z-x$. For the direct row-score entry in (321), fold $x$ to $x'=x$ or $1-x$ in the first half and $s$ to $s'=s$ or $1-s$ in a first half $[j,j+1/2]$, $j\in\{-1,0,1\}$. The two polynomial arguments are $2x',2(s'-j)$. The kernel is the sum of the two `diff` reflection blocks with the negative-sign block multiplied by $-1$ when just one argument was reflected. This is inversion of (66) with $2a_j=1$. Swap the types and the two arguments if the first argument is larger, by transposition symmetry. These are the entries in `degree_bound.loaded`. The integrand on each piece is
$$
                -2\widehat g\,\widehat R_{RS}-\widehat g^2 .
$$
With the indicated choice of $s$, the trial density is $A_0(x)\beta_0(z)H_0(z-x)$ of total degree at most 78 in $x,z$. The trial inverse has total degree at most 26. Thus the integrand has degree at most 156.

The folding boundaries are $x=1/2$, $s\in\frac12\mathbb Z$ and $x\pm s\in\mathbb Z$ for the ordering of the two arguments. In fact the last equality comes from $x'=s'-j$ after one or both reflections. For $0<z<1$ the line $x+s=z$ never has integer value. The only additional cut of the factor $H_0$ is already among the score cuts. The lists of $x$ endpoints are, in order,
$$
 \begin{array}{c|l}
    0<z<1/2 & 0,\ z/2,\ z,\ 1/2,\ (1+z)/2,\ 1/2+z,\ 1\\
    1/2<z<1 & 0,\ z-1/2,\ z/2,\ 1/2,\ z,\ (1+z)/2,\ 1 .
 \end{array}
$$
Each interval therefore uses a fixed polynomial on a given panel. Integration between consecutive affine endpoints gives degree at most 157 in the panel parameter $v=4t-p$, $p=0$ or 1.

For exact arithmetic use $X=4x$, $Z=4z=2(p+v)$. For each of the six polynomial pieces fix the branch by using $v=1/2$ and the midpoint of its $X$ interval. Compute its extended integral for every integer $v=0,\ldots,157$, without retesting the branches or sorting the affine endpoints outside the physical panel. A monomial $X^i$ integrates from $a$ to $c$ with weight $(c^{i+1}-a^{i+1})/(4(i+1))$, using $dx=dX/4$. The trial polynomials use common denominators from their input lists times $4^{26}$ for affine arguments divided by 4. The integration denominators are cleared with $4\operatorname{lcm}(1,\ldots,157)$. For the resulting values $y_j$, form the polynomial
$$
           \sum_{i=0}^{157} (\Delta^i y)_0\,
                  \frac{v(v-1)\cdots(v-i+1)}{i!}
$$
where $\Delta y_j=y_{j+1}-y_j$. The $i$th basis polynomial has forward difference equal to the preceding one for $i>0$ by cancellation, and only the constant one is nonzero at zero. Thus every required difference at zero agrees. If two polynomials of this degree have all those differences equal, their values agree at $0,\ldots,157$ by induction and their difference is zero. The code also tests two more points on each polynomial extension.

**NUMERICAL · Polynomial tests.** The two extensions agree at $t=1/4$. The lower Bernstein coefficients at the polynomial's own degree give the following bounds, using Section 6.4 on the panel parameter. On the first quarter cancel the zero constant exactly before division by $t=v/4$.
$$
 \begin{aligned}
 0.322736229093377710575006
   &<\widehat D(0)<0.322736229093377710575007,\\
 (\widehat D(t)-\widehat D(0))/t&>1.029
                          &&(0<t\le1/4),\\
 \widehat D(t)-\widehat D(0)-0.6t&>0.0148
                          &&(1/4\le t\le1/2).
 \end{aligned}
\tag{323}
$$
The remaining tests in `data/runner-up.txt` give $|q|\le1.981057782$, $b'(0)\le1.250425660$ and the lower bound $0.260940954$ for $(A(x)L(1-x))'$.

**PROVED · Transfer near zero.** From (322)–(323) we get (316) and the desired separation on the second quarter. The first quarter needs control of a difference divided by $t$. An arbitrarily accurate fixed sup error alone would leave a gap here.

For this purpose replace $\widehat{\mathcal J}$ in (321) by $\widehat{\mathcal W}\widehat T$ and call the resulting integral $D_1$. The difference of these two kernels is, up to sign, the row-score block of the residual
$\widehat R+\widehat K+\widehat R\widehat K$. This is the transpose of the checked residual (C.6), since both trial kernels are symmetric in physical coordinates. Its entries on the difference subspace have magnitude at most $1.4\cdot10^{-20}$ by the two signs of (66) and Appendix C.2. They are polynomials of degree at most 105 on the very same triangles by the calculation there. Thus
$$
                   \|D_1-\widehat D\|_\infty<6\cdot10^{-20}
$$
and the difference has degree at most $78+105+1=184$ on the first quarter. For a polynomial of degree $d$ with sup bound $b$ on an interval of length $1/4$, its derivative is bounded by $16b\sum_{j=1}^d j^2$. Indeed map the interval linearly to $[-1,1]$, put the argument equal to $\cos\theta$ and expand the resulting polynomial in cosines. Orthogonality, obtained by integrating the cosine product formula on $[0,\pi]$, bounds the nonconstant coefficients by $2b$. The derivative of the $j$th Chebyshev polynomial has magnitude $j|\sin(j\theta)/\sin\theta|\le j^2$, by the sine addition formula and induction, with the endpoints by continuity. Scaling the derivative back gives another factor 8. Hence $(D_1-\widehat D)'$ has magnitude below $10^{-10}$ on the first quarter.

Finally use (317) in the form
$$
 D(t)=\iint_{\substack{0\le x,u\le1\\x-u\le2t}}
       \mathcal W(x,u) A(x)A(u)H(2t-x)^2 B(t)B(t+(u-x)/2)\,du\,dx
               \qquad(0\le t\le1/2).
\tag{324}
$$
Indeed $T(u,2t-x)$ imposes just this restriction since $2t+u-x\le2$. The same identity gives $D_1$ using the trial for each of the seven factors. All are bounded by 2. Their errors are at most $10^{-15}$ before multiplication, using Section 21.3 and the error for $\widehat{\mathcal W}$. Thus the product difference has size at most $7\cdot 2^6\cdot10^{-15}$. On each smooth piece in $t$, the four moving factors have derivatives bounded by 3 and derivative errors at most $2\cdot10^{-12}$ by Section 21.3. Splitting each differentiated product gives derivative error at most
$$
            4(2^6\cdot2\cdot10^{-12}
                        +6\cdot3\cdot2^5\cdot10^{-15})<10^{-9}.
$$
When comparing $t$ with zero the change of domain has area at most $2t$. In the common domain crossings of a panel endpoint during the change are contained, up to null sets, in $x\le2t$ or $u-x\ge1-2t$, of combined area at most $4t$. This covers even discontinuities between trial panels. On these regions use the sup bound on the product difference at both ends. Elsewhere integrate the derivative bound. We obtain
$$
       |(D-D_1)(t)-(D-D_1)(0)|<10^{-8}t\qquad (0<t\le1/4).
$$
Together the two transfers prove the remaining part of (318) by (323) and reflection. This completes (315).

**NUMERICAL · Independent grid test.** In `code/gap_grid.py` the inverse comes from solving for $(I-TT^\top)^{-1}TT^\top$ directly on midpoint grids, with half weights where the row-score arguments land on the two slanted board boundaries. This check uses the leading 35 cosine coefficients of the degree-160 trial. No inverse polynomial is used. The output is in `data/gap-grid.txt`.

| Rows | $2D(0)$ | $2D(1/4)$ | $2D(1/2)$ |
|--:|--:|--:|--:|
| 40 | 0.645448850326 | 1.159923441867 | 1.275133211119 |
| 80 | 0.645466554314 | 1.159987499472 | 1.275154795145 |
| 160 | 0.645470982099 | 1.160003517494 | 1.275160194653 |
| 320 | 0.645472089157 | 1.160007522225 | 1.275161544749 |
| 640 | 0.645472365929 | 1.160008523423 | 1.275161882286 |

**PROVED · Stress test.** Identifying the least loss from the trace alone would give a spurious candidate with just one change for odd sizes. The centered quadratic and the explicit margin in (320) rule this out. Also the lower bound on the loss from the dual is only one side of a comparison. The gradient estimate for two nearby changes ensures the minimization itself costs $o(1/k)$ in the reverse direction. The argument determines the leading gap and the asymptotic location of its two changes. It does not distinguish all separations of order one in the original integer coordinates.
