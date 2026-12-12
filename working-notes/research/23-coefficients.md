## 23. Computing both first-order coefficients

**PROVED · Purpose.** For $2p(i)-i$ we can also evaluate the common term $\gamma$ in (75) by a limit of real matrix operations. This gives a prediction for each parity independently of the permutation counts. We give the formula and its derivation because the individual terms in it largely cancel. This section uses the proofs of Sections 18–20 and the response notation of Section 21.

### 23.1. Reducing the endpoint calculation

**PROVED.** In (76) the terms involving the score and the board cancel. In fact
$$
 d_0=-\tfrac1{12}\{(\log A)'(0)+(\log B)'(0)\}.
\tag{107}
$$
Write $[H']_r=H'(r+)-H'(r-)$ for $r=0,1$ and $\nu=AB$. Since $H(-1)=H(2)=1$, integrating the ordinary second derivatives on the pieces gives
$$
 \int((\log H)''-H'')=-\sum_{r=0,1}(1/H(r)-1)[H']_r.
$$
For almost every fixed $y$, integrate $g_{xx}$ in the pieces in $x$. The endpoints give $g_x(1,y)-g_x(0,y)$. Their integral in $y$ vanishes by the constant row marginal. Indeed the difference quotients at either endpoint are uniformly bounded by the Lipschitz constant, and converge uniformly away from arbitrarily short intervals around the finitely many corners. At an interior crossing $2y-x=r$ the jump of $g_x$ in increasing $x$ is $\nu(2y-r,y)[H']_r$. After subtracting these jumps and integrating in $y$ we get
$\iint g_{xx}=-\sum_r (T\nu)(r)[H']_r$.
This is the same expression since $1/H-1=T\nu$. Reflection gives $A(1-x)=A(x), B(1-y)=B(y)$ by the symmetric cyclic iteration of Section 7, which starts with constant factors and preserves the reflection by substitution. Integrating the other two terms of (76) now gives (107). Thus $c_e=d_0-U_e(0)/8+\gamma$ by (102).

### 23.2. Which polynomials contribute

**PROVED.** Use the finite matrices of Sections 18 and 19. For the rest of this section let $S=R_0-I$, $M=I+J=(I-D)^{-1}$ and $F=-QE$. A cell $a=(i,j)$ has block indices $i$ and $n+j$, incidence vector $v_a$ with ones in those two positions, weight $p_a=p_{ij}$, score $s_a=2j-i$ and score unit vector $e_a$ at $s_a$. Thus $e_a$ and $e_b$ can agree for different cells. Put
$$
 f_a=F^\top v_a,\quad
 \alpha_a=-p_a(S_{i,n+j}+p_a),\quad
 x_a=e_a^\top x,\quad t_a=f_a^\top x,\quad
 b(x)=\sum_a p_a v_a (x_a t_a+t_a^2/2).
$$
Here $x$ is a vector indexed by scores. In particular $t_a$ is the field $t_{ij}$ of Section 19 when $x=\xi$. Use $X(x)=\mathcal B([p_a x_a])$ and $Y(x)=\mathcal B([p_a(x_a+t_a)])$, with the cell arrays written in board order. Define four homogeneous polynomials
$$
\begin{aligned}
 l(x)&=\sum_a\alpha_a(x_a+t_a),\\
 u(x)&=\sum_a p_a(x_a t_a^2/2+t_a^3/6),\\
 q(x)&=\sum_a\alpha_a(x_a t_a+t_a^2/2-v_a^\top Qb(x))\\
     &\qquad+\tfrac12\operatorname{tr}(S Y(x)^2)
                +\tfrac14\operatorname{tr}(S Y(x) S Y(x)),\\
 h(x)&=-\tfrac12 b(x)^\top Q b(x)
             +\sum_a p_a(x_a t_a^3/6+t_a^4/24).
\end{aligned}
\tag{108}
$$
Then with the bracket of (94) applied to polynomials at $\xi$,
$$
 \left[A_n'+\tfrac12(A_n')^2\right]_D
 =\left[l+u+q+h+\tfrac18\operatorname{tr}(X^4)
                      +\tfrac12(l+u)^2\right]_D+o(1/n).
\tag{109}
$$

Here is the reduction. Inside a bracket, even when multiplied by any polynomial, $(1+\xi_s)^2$ can be set to zero. Indeed at fixed other scores the absolutely convergent exponential series in $\xi_s$ is entire, and expanding it about $\eta_s=0$ leaves only powers $\eta_s^j$ with $j\ge2$ after multiplication by this square. The angle expectation kills them all. Denote this operation by $\equiv$. For the cell entry $p_a y_a$ of $X'$ in Section 19 we have $1+y_a=(1+\xi_s)(1+t_a-v_a^\top Qb+t_a^2/2)$. Consequently $1+y_a^2\equiv-2y_a$. The constant $\|P\|_F^2/2$, the first trace, and the identity-identity part of the second trace in (92) combine to give exactly $\sum_a\alpha_a y_a$. The rest of the second trace is $\operatorname{tr}(S(X')^2)/2+\operatorname{tr}(S X' S X')/4$. Keeping degrees one and two so far gives $l,q$. Also $U_3=u$ and $U_4=h$ exactly.

We justify the truncation and the single fourth trace in (109). In (98) let the cost be $2r_0+s_1+m$ for a raw partition. For the traces and the terms with $\alpha_a$ we have the exponent $h$ of the summation rule equal to zero, since $\alpha_a=O(n^{-2})$ with a bounded scaled kernel. Cost at least three gives $O(n^{-2})$ by (99). All raw score forms in an individual monomial after the square reduction are formally distinct. In a trace the cycle either contains an $S$ edge or has at least three positions. Its raw edges thus use different consecutive pairs, and any raw factor in $b(x)$ uses an additional fresh index. In the term with $\alpha_a$ the only possible extra raw factor also comes from $b(x)$.

For degree at least three with at least one linear field, cost is at least three. This follows from the field count plus all raw singletons at rank zero, or from $2r_0+m$ at positive rank. For degree at least three with no linear field all raw factors are $X$ edges of the third or fourth trace. If an $S$ edge is present, the raw edges form paths in the cycle. Their score forms are linearly independent by eliminating one leaf variable at a time, since each endpoint coefficient is nonzero. Grouping $j$ independent forms in $v$ classes costs rank $j-v$, so the cost is at least $j$ by counting singleton and nonsingleton classes. If no $S$ edge is present, the third trace vanishes because $X$ is off-diagonal in blocks. The fourth gives the term displayed. In its four-cycle the four distinct formal expressions have cost at least two since either the rank is positive or all four are singletons.

For products in (109), take the two summation lists disjoint and write $h_0$ for the sum of the two summation exponents. The field counts of the two factors are each at least twice their respective summation exponents, as in Section 20.3. Furthermore degree minus twice the summation exponent is at least one in each factor, with equality only for terms in $l$ and $u$. These facts follow from (108) and from the degree of the discarded terms. At equality of field count and twice the summation exponent there must be at least one raw form in that factor. All raw forms are formally distinct also for products.

Suppose one factor lies outside $l+u$. If $r_0=0$, the raw singleton count plus $m$ is the total degree, at least $2h_0+3$. If $r_0\ge2$ or if $r_0=1$ and $m>2h_0$, the cost is again at least $2h_0+3$. In the remaining case $r_0=1$ and $m=2h_0$, both factors supply raw forms, at least three in total. A rank-one equality confined to one factor leaves the other factor's singletons. If there is a cross equality, every equality must be proportional to it. No second different cross equality is possible since distinct forms $2j-i$ in either factor are never proportional, and a within-factor equality cannot be proportional to a cross equality. At least one singleton therefore remains. This gives the same cost in every case and proves (109) by (99).

### 23.3. Real Gaussian formula

**PROVED.** Let $N$ be a centered real Gaussian vector of covariance $M$, constructed from independent standard normals by applying $M^{1/2}$. Define
$$
 j=\operatorname{diag} J,\qquad m=-M j,\qquad
 d_i=\sum_{a:\,(v_a)_i=1}p_a^2,\qquad
 \beta=\nabla l-\mathbb E\nabla u(N).
$$
Here $\operatorname{diag}$ extracts a vector, and $d$ includes both row and column blocks. Write $M_{\cdot s}$ for a column of $M$. The formula is
$$
\begin{aligned}
 \gamma={}&\mu_0+\gamma_1+\lim_{n\to\infty} n\bigg\{
   \beta^\top m+2\sum_s u(M_{\cdot s})-\mathbb E q(N)
   +\tfrac14\sum_i d_i^2\\
   &\hspace{32mm}+\mathbb E h(N)
           -\tfrac12\mathbb E (l(N)-u(N))^2\bigg\}.
\end{aligned}
\tag{110}
$$
The constants $\mu_0,\gamma_1$ are those of (93), (96). We verify each part using the bracket estimates.

First consider the terms of even degree in (109), other than $\operatorname{tr}(X^4)$. For degrees $2,4,6$ their summation exponents are $0,1,2$, respectively. Each occurrence of $t_a$ supplies a fresh score variable with bounded kernel and weight $1/n$. At most two other factors are raw. If there are two their forms are distinct, so identifying them costs rank one. Thus any partition of the $k$ positions into $b$ classes imposes rank $k-b$, since all other identifications are of fresh variables. With $s_0$ singleton classes, (97) and (99) cost $k-b+\lceil s_0/2\rceil$ powers of $1/n$ before the summation exponent. This is at least $k/2$ and strictly larger if any class has size greater than two, by summing the contributions $1/2$ for a singleton and $r-1$ for a class of size $r\ge2$ before rounding.

At equality there are only pairs and singletons. The leading bracket for a pair is the constant $-1$ from $\psi_{X^2}(0)$. For the singletons, even in number, the operation in (97) uses the linear coefficient $-\mathrm i$ of $\psi_X$, followed by all Gaussian pairings, hence a factor $-J_{st}$ for each paired pair of singletons. This is exactly the leading expectation obtained by substituting $\mathrm i N$ in each polynomial. Indeed in the Gaussian pairing formula $-M_{st}=-{\bf1}_{s=t}-J_{st}$, one uses the equality part for each coincident pair and the other part for each pair of singletons. At a fixed partition with only pairs and singletons, missing an equality part costs at least one extra $1/n$. On a partition with larger classes each singleton still requires an $O(1/n)$ covariance, shared by at most two singletons. The same rank bound thus makes the omitted Gaussian contributions negligible too. Uniform errors in (97) sum to $o(1/n)$ by the rank counts. This proves the even-degree substitution. In particular $q$ changes sign, $h$ keeps its sign and $(l+u)^2$ becomes $-(l-u)^2$.

For the fourth trace write $s_{ij}=2j-i$. The two choices of starting block give the same sum over rectangles with corners $(i,j),(i',j),(i',j'),(i,j')$. The $p$ product has exponent zero with four normalized index sums. Unless a rank-one equality leaves no singletons, the cost is at least three in (98). Having all four equal requires $i=i',j=j'$, of rank two. Pairing opposite corners also requires both equalities since the two score equations give $i-i'=2(j-j')$ and $i-i'=-2(j-j')$. Pairing adjacent corners requires exactly $i=i'$ or exactly $j=j'$. With just one such equality, the leading bracket is $(-1)^2=1$ by (97). Including the intersection of the two cases changes the result by $O(n^{-2})$. Each pairing therefore gives the sum of squared row or column sums of $p_a^2$. The factor two for the starting block and $1/8$ in (109) give $\sum d_i^2/4$.

For one position (94)–(95) give $[\xi_s]_D=m_s+o(1/n)$ uniformly. In detail, $\psi_X(v)=-\mathrm i v-v^2+O(|v|^3)$, so the quadratic part gives $-J_{ss}$ and the product of the linear part with $A_3$ gives $-\sum_k J_{sk}J_{kk}$. For the cubic $u$ we need the bracket on positions with scores $s,t,r$. Its leading rule is
$$
 -m_s M_{tr}-m_t M_{sr}-m_r M_{st}
                  +2\sum_k M_{sk}M_{tk}M_{rk}.
\tag{111}
$$
For distinct scores the error is $o(n^{-2})$. To verify it, the term with the quadratic part at $s$ and the other two linear parts gives $J_{ss}J_{tr}+2J_{st}J_{sr}$, and similarly at $t,r$. The product of all three linear parts with $A_3$ gives the sum over $k$ of
$$
 (J_{sk}J_{tr}+J_{tk}J_{sr}+J_{rk}J_{st})J_{kk}
                       +2J_{sk}J_{tk}J_{rk}.
$$
The coefficient two counts the six ways to match all three positions to the copies at $k$, divided by three. Expanding $M=I+J$ in (111) gives exactly these terms. The error bound is the odd case of (97).

When $s=t\ne r$ the exact reduction $\xi_s^2\equiv-1-2\xi_s$ gives $-m_r+2J_{sr}+o(1/n)$, also the leading terms in (111), using $M_{ss}=1+O(1/n)$ and $M_{sr}=O(1/n)$. When all three agree, $\xi_s^3\equiv2+3\xi_s$ gives $2+o(1)$, again as in (111). Each extra identification costs one power of $1/n$ because $u$ contains at most one raw form. Thus all errors are $o(1/n)$ after summation even with its exponent one. The first three terms of (111) sum to $-m^\top\mathbb E\nabla u(N)$, by differentiating one position and pairing the other two. The last gives $2\sum_k u(M_{\cdot k})$. Combining this with the linear term, the even terms, (93) and (96) proves (110). The existence of the stated limit follows from these equalities and the existence of $\gamma$ proved in Section 20.

### 23.4. Evaluating the contractions

**PROVED.** Here are explicit formulas for using (110) without sampling Gaussians. Write $\Gamma^0=-S$, $p_2=\sum_a p_a^2$, $d'=\operatorname{diag}\Gamma^0+d$. The two contributions from (93) and (96) are the limits of
$$
\begin{aligned}
 \mu_{0,n}={}&n\left\{-\tfrac34\|d'\|^2+\tfrac12(d')^\top\Gamma^0d'
     +\tfrac13\sum_{i,j}(\Gamma^0_{ij})^3
     +\tfrac23\sum_{a=(i,j)}(2p_a^3-3\Gamma^0_{i,n+j}p_a^2)\right\}\\
     &+\tfrac12\left\{(-\tfrac12\operatorname{tr}\Gamma^0-p_2)^2
              +\tfrac12\operatorname{tr}((\Gamma^0)^2)-p_2\right\},\\
 \gamma_{1,n}={}&n\left\{-\tfrac34\|j\|^2-\tfrac12 j^\top Jj
                                    -\tfrac13\sum_{s,t}J_{st}^3\right\}.
\end{aligned}
\tag{112}
$$
In the first cube sum $i,j$ range over both blocks. The expression in the first line is the replacement in Section 18.3 using $\mathbb E\xi=0$, $\mathbb E\xi^2=-1$, $\mathbb E\xi^3=2$, including both block orientations. In the double sums inserting a diagonal of size $O(1/n)$ costs $O(1/n)$ after scaling and so has no effect on the limit. For the second line the limiting log determinant and its derivatives use the finite expression
$-\operatorname{tr}\log(I+z K_0)/2-z^2 p_2/2$
at $z=1$, by the exceptional trace of Section 10.2. Differentiation gives the squared first derivative and the second derivative displayed, using $K_0(I+K_0)^{-1}=\Gamma^0$. The last line is (96) with its Gaussian pairings.

For a pair of cells $a,b$ abbreviate
$$
 X=e_a^\top M e_b,\quad Y=f_a^\top M f_b,\quad
 U=f_a^\top M e_b,\quad W=e_a^\top M f_b .
$$
In this paragraph these four letters are scalars. Denote their diagonal values at $a=b$ by subscripts $a$ and set
$$
 m_a=U_a+Y_a/2,\quad \bar b=\sum_a p_a v_a m_a.
$$
The two formulas $m_a=\mathbb E(x_a t_a+t_a^2/2)$ and $\bar b=\mathbb E b(N)$ use $x=N$. Therefore
$$
 \beta=\sum_a\{\alpha_a(e_a+f_a)-p_a(Y_a e_a/2+m_a f_a)\}.
$$
This follows by differentiating $u$ in (108) and taking pair means. The expected cell part in $h$ is $\sum_a p_a(U_aY_a/2+Y_a^2/8)$ since the four positions have three possible pairings. The first sum in $q$ has mean $\sum_a\alpha_a(m_a-v_a^\top Q\bar b)$.

Put $Z_a$ equal to the symmetric $2n$ by $2n$ matrix with ones at the two off-block positions of cell $a$ and zeros elsewhere. The three pair calculations in the code are
$$
\begin{aligned}
 B_1 &= \sum_{a,b}p_a p_b Y\{UW+Y(X+U+W)/2+Y^2/6\},\\
 B_2 &= \sum_{a,b}p_a p_b(v_a^\top Q v_b)
                         \{UW+Y(X+U+W)+Y^2/2\},\\
 B_3 &= \sum_{a,b}p_a p_b (X+Y+U+W)
   \left\{\tfrac12\operatorname{tr}(S Z_a Z_b)
       +\tfrac14\operatorname{tr}(S Z_a S Z_b)\right\}.
\end{aligned}
\tag{113}
$$
Thus $\mathbb E(l-u)^2=\beta^\top M\beta+B_1$, $\mathbb E(b^\top Qb)=\bar b^\top Q\bar b+B_2$, and $B_3$ gives the remaining mean in $q$.

For the first identity, pairing just one position from the first cubic with one from the other cubic leaves two internal pairs. The choices of the two positions give $\mathbb E\nabla u$ on each side, so all one-cross-pair terms including the linear polynomial give $\beta^\top M\beta$. Pairing all three across gives, for two $x t^2/2$ terms, $(2XY^2+4UWY)/4$, according as the two $x$ positions meet or do not. The two mixed terms with $t^3/6$ give $(U+W)Y^2/2$ and the two pure cubes give $Y^3/6$, by counting all six bijections. For the second identity the internal pairings give $\bar b^\top Q\bar b$. Pairing across in the two $x t$ terms gives $XY+UW$, in the mixed terms $(U+W)Y$, and in the two $t^2/2$ terms $Y^2/2$. For the third identity expand the two traces of (108) in the matrices $Z_a$ and pair the two scalar linear factors. If $a,b$ have block indices $i,j'$ and $k,l'$, respectively, the two traces are
$$
 {\bf1}_{j'=l'}S_{ik}+{\bf1}_{i=k}S_{j'l'},
 \qquad 2(S_{ik}S_{j'l'}+S_{il'}S_{j'k}).
$$
These follow by the two possible orientations of each nonzero entry. This gives (113) with only a fixed number of operations per cell pair after forming $FM$ and $FMF^\top$.

### 23.5. Numerical size and checks

**NUMERICAL.** `code/correction.py` and the optional `code/correction.c` use (107)–(113), with the inputs of Section 21 and a fresh finite solve for each size. The C pair sums and the explicit NumPy cell-incidence calculation agree on the smaller grids to tolerance $5\cdot10^{-14}$ plus $10^{-10}$ times the magnitude. The complete output including every component is `data/correction.txt`. Selected rows below use $\gamma_n$ for the finite expression obtained with (112) in (110).

| Grid size | $n^2(V_n-V)$ | $\gamma_n$ | $d_0-U_1(0)/8+\gamma_n$ | $d_0-U_{-1}(0)/8+\gamma_n$ |
|---:|---:|---:|---:|---:|
| 31 | $-0.40707694$ | $0.04292743$ | $-0.18231994$ | $-0.36403789$ |
| 32 | $-0.22534394$ | $0.04310492$ | $-0.18214245$ | $-0.36386040$ |
| 127 | $-0.40697197$ | $0.04277511$ | $-0.18247226$ | $-0.36419021$ |
| 128 | $-0.22525340$ | $0.04278645$ | $-0.18246092$ | $-0.36417887$ |
| 511 | $-0.40696573$ | $0.04276582$ | $-0.18248156$ | $-0.36419951$ |
| 512 | $-0.22524775$ | $0.04276653$ | $-0.18248084$ | $-0.36419879$ |

**NUMERICAL.** Extrapolating the two grids separately using powers of $1/n^2$ through degree three, for the consecutive pairs starting with $255,256$, gives $0.042765199674$ and $0.042765199575$. The calculation in `code/correction_check.py` takes their average. Its results in `data/correction-predictions.txt` include variations with degree and starting point. The calculation uses no permutation counts.

**HEURISTIC · Interpretation.** The extrapolation suggests
$$
 \gamma\simeq0.04276520,\qquad
 c_+\simeq-0.18248217,\qquad c_-\simeq-0.36420012.
$$
The small spread between the two grids is a sensitivity check. Equation (110) alone gives no error bound for this extrapolation. The enclosure for $c_+-c_-$ in Section 21 uses a separate calculation. Appendix C gives an independent error bound for the integrals and quantifies the small bias in this extrapolation.

**PROVED · Stress test.** Two possible errors in simplifying (93) deserve emphasis. First, setting the centered square to its mean before multiplying by a polynomial loses the identity $\xi_s^2+1\equiv-2\xi_s$, which changes both $l$ and $q$. The reduction is valid inside the entire analytic expectation before taking products. Second, four formally distinct scores on a rectangle can collapse into two pairs of adjacent corners under one equality of row indices or one equality of column indices. This gives the $\sum d_i^2/4$ term in (110). The rank check and the separate fourth-trace calculation retain it. Neither issue affects the earlier proof of the nonzero difference in (74).
