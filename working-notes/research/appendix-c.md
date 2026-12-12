## Appendix C. Certifying the individual corrections

**PROVED · Strategy.** The limit in (110) can be enclosed without assuming any extrapolation model. We first simplify its contractions, then evaluate their limiting integrals. The three separate errors we will bound are those of the two integral inverses, of replacing integrals by finite sums, and of the fixed-point integer arithmetic. The calculation uses only the optimizer, the inverse kernels and the response polynomials. It does not use any permutation counts.

### C.1. Reducing the number of kernels

**PROVED.** Work first in the finite expression obtained by using (112) in (110), before taking its limit. Use the notation of Section 23. The arrays in this appendix are rescaled by $n$, as follows. Let $g_a=np_a$ for a cell $a=(i,j)$. Write $j$ also for its second block index when used in a matrix, and $s$ for its score. The two unit vectors $w,z$ are from Section 11. Use the four kernels
$$
 \mathsf S=n(R_0-I),\quad
 \mathsf G=n FMF^\top,\quad
 \mathsf U=n FM,\quad
 \mathsf J=n(M-I).
$$
They can all be found by inverting $I+K_0$ and the matrix (63). The first inverse is $I+\mathsf S/n$. The second is $I+\mathsf L/n$ with
$$
 \mathsf L=\begin{pmatrix}
 \mathsf S+\mathsf G-\mathbf1\mathbf1^\top/4&\mathsf U\\
 \mathsf U^\top&\mathsf J
 \end{pmatrix}.
\tag{C.1}
$$
Indeed $(H+zz^\top)^{-1}=Q+zz^\top=R_0-ww^\top/2$ and $z^\top E=0$. Eliminate the first block, giving the score block $I-D$. Back substitution gives $M$ in the lower right, $FM$ in the upper right, and $R_0-ww^\top/2+FMF^\top$ in the upper left. This proves (C.1). In particular the factor $1/4$ here comes from $nww^\top/2$.

In what follows write $S,G,U,J$ for the four rescaled kernels, using $G$ in this appendix for a matrix. An integral over a vertex gives weight $1/n$ to each index of the specified kind. Let $R$ denote the union of row and column blocks, of total measure 2, and $T$ the scores, of total measure 3. Write $\int_a$ for $n^{-2}$ times the cell sum. For a vertex $i$ the notation $\int_{a\ni i}$ means the sum over its incident cells with weight $1/n$ each, including the analogous convention for a score. Thus integrating this conditional sum over vertices of one kind counts every cell exactly once with weight $1/n^2$. For a cell with the three vertices $i,j,s$ put
$$
 \begin{aligned}
 D_i&=S_{ii},\qquad j_s=J_{ss},\qquad
 u_{at}=U_{it}+U_{jt},\qquad u_a=u_{as},\\
 y_a&=G_{ii}+2G_{ij}+G_{jj},\qquad m_a=u_a+y_a/2,\\
 h_a&=S_{ij}+g_a+m_a,\qquad
 \tau_v=\int_{a\ni v}g_a h_a\quad(v\in R\cup T).
 \end{aligned}
$$
The array $D_i$ in this appendix is the diagonal of $S$, unrelated to the score matrix $D$.

For cells $a=(i,j,s), b=(k,l,t)$ use the following scalar abbreviations. In $q,y$ the sums are over the four coordinate pairs.
$$
\begin{aligned}
 u&=u_{at},\quad w'=u_{bs},\quad x=J_{st}+u+w',\\
 y&=\sum_{\substack{p=i,j\\r=k,l}}G_{pr},\qquad
 q=-1+\sum_{\substack{p=i,j\\r=k,l}}S_{pr},\qquad
 d=S_{ik}S_{jl}+S_{il}S_{jk},\\
 B&=uw'+yx+y^2/2,\\
 P_0&= y(uw'+yx/2+y^2/6)+q B+d(x+y),\\
 P_R&=B+S_{jl}(x+y),\quad P_C=B+S_{ik}(x+y),\\
 P_T&=y^2/2+qy+d,\qquad P_2=2y+S_{ik}+S_{jl}.
\end{aligned}
\tag{C.2}
$$

**PROVED · Identity.** The finite expression for $\gamma$ is the sum of eight quantities
$$
\begin{aligned}
 I_1&=-\tfrac14(\int_R D_i^2+\int_T j_s^2),\\
 I_2&=\tfrac14\int_{R^2}S_{ij}^2
              -\tfrac13\int_{R^2}S_{ij}^3-\tfrac13\int_{T^2}J_{st}^3,\\
 I_3&=\int_a g_a\big\{
       g_a((D_i+D_j-1)/2+4g_a/3+2S_{ij})\\
     &\hspace{31mm}{}+u_a^2+(S_{ij}+g_a)m_a+u_a y_a/2+y_a^2/8\big\},\\
 I_4&=\int_a\int_{t\in T}g_a u_{at}^2 (J_{st}+u_{at}/3),\\
 I_5&=-\tfrac12\left(\int_{R\cup T}\tau_v^2+
       \int_{(R\cup T)^2}\tau_v\mathsf L_{vz}\tau_z\right),\\
 I_6&=-\tfrac12\int_{a,b}g_a g_b P_0,\\
 I_7&=-\tfrac12\int_{a,b}g_a g_b
       n\big({\bf1}_{i=k}P_R+{\bf1}_{j=l}P_C+{\bf1}_{s=t}P_T\big),\\
 I_8&=-\tfrac12\int_a g_a^2 P_2(a,a).
\end{aligned}
\tag{C.3}
$$
In $I_2$ the indices $i,j$ both range over all of $R$. In cell sums they denote one row and one column. The index $z$ in $I_5$ is an integration variable.

Here are details of the identity. Within this derivation alone use the original unscaled notation of Section 23, writing $S^0=R_0-I$. Define vectors on the two coordinate blocks by
$$
 a'=\sum_a\alpha_a v_a,\qquad r=a'-\bar b,\qquad
 t'=\sum_a (\alpha_a-p_a Y_a/2)e_a .
$$
Here $Y_a$ and $\bar b$ are the unscaled ones from Section 23.4. Thus $\beta=t'+F^\top r$. Also $a'=-d'$ of (112). Indeed $S^0+K_0+S^0 K_0=0$ and $S^0$ kills constants in each block separately, so $S^0_{ii}$ is minus the sum of $S^0_{ij}p_{ij}$ over incident cells. Substituting $\alpha_a$ proves the assertion. Since $E^\top F M=-D M=-J$ in these unscaled variables, the entries of $\operatorname{diag}J$ are minus the sums over incident cells of $p_a f_a^\top M e_a$. Hence the combined vector $(r,t'+\operatorname{diag}J)$ is precisely $-\tau/n$ in the notation of (C.3).

In (110) combine the mean term $\beta^\top m$, the contribution $-\beta^\top M\beta/2$, and $-\frac34\|j\|^2-\frac12 j^\top Jj$ from (112), all before multiplication by $n$. With $j=\operatorname{diag}J$ this gives
$$
 -\tfrac12(\beta+j)^\top M(\beta+j)-\tfrac14\|j\|^2.
$$
In the means of $-q+h$ combine $(a')^\top Q\bar b-\bar b^\top Q\bar b/2$ into $(a')^\top Q a'/2-r^\top Qr/2$. Substituting $\beta$ and using $r\perp z$ gives $I_5$ by (C.1) after multiplication by $n$. The last diagonal term gives the score part of $I_1$.

In $\mu_{0,n}$ combine the two quadratic terms in $d'$ with $(a')^\top Q a'/2$. Since $d'\perp z$ and $Q=I+S^0-zz^\top-ww^\top/2$, their sum before multiplication by $n$ is
$-\|d'\|^2/4-((d')^\top w)^2/4$.
The second term cancels the square in the second line of (112) because
$\sqrt{2n}(d')^\top w=2p_2-\operatorname{tr} S^0$.
Expanding the first term with $d'=d-\operatorname{diag}S^0$ cancels $n\sum d_i^2/4$ of (110) and gives the coordinate part of $I_1$ and the $D_i+D_j$ term of $I_3$. The remaining square trace and entry cubes in (112) give $I_2$ and the terms with $4g_a/3+2S_{ij}$ in $I_3$. The term $-p_2/2$ supplies $-1/2$ inside the first parenthesis there.

For the third-degree term $2\sum_s u(M_{\cdot s})$ in (110), write $M=I+J$ in the factor from $x_a$ and $f_a^\top M$ in the factors from $t_a$. The identity term gives the $u_a^2$ part of $I_3$, and the rest gives $I_4$. The remaining single-cell expectations in Section 23.4 give the three remaining terms in $I_3$ by their displayed formulas.

Finally the pair part is $-n(B_1+B_2+2B_3)/2$. Returning to the scaled notation, substituting (113) gives $P_0$ of (C.2) with the replacements
$$
\begin{aligned}
 x&\mapsto x+n{\bf1}_{s=t},\\
 q&\mapsto q+n({\bf1}_{i=k}+{\bf1}_{j=l}),\\
 d&\mapsto d+n({\bf1}_{j=l} S_{ik}+{\bf1}_{i=k} S_{jl}).
\end{aligned}
$$
Indeed $q$ uses the scaled regular part of $v_a^\top Qv_b$, where the gauge term vanishes and $-n v_a^\top ww^\top v_b/2=-1$. The two traces in (113) give exactly the displayed $d$ replacement. Each cell pair has the weight $g_a g_b/n^4$ after its three factors of $1/n$ and the outside $n$ are included. Expanding gives $I_6,I_7$ and two terms with two equalities. In the latter, equality of scores and either common coordinate forces the cells equal, so the resulting $n^2$ removes the second cell's weight $1/n^2$. This gives $I_8$ and proves (C.3).

### C.2. Integral kernels and polynomial errors

**PROVED · The limiting rule.** In (C.3) replace each sum with its continuum version. Rows have coordinate $x\in[0,1]$ with two parity types of measure $dx/2$ each. Columns have coordinate $z'=2y\in[0,2]$ with measure $dz'/2$. Scores have coordinate $s\in[-1,2]$ with two parity types of measure $ds/2$ each. A cell has the product measure of row and column, with score $z'-x$ of the row's parity. Use $g_a=g_*(x,z'/2)$ and use the integral kernels of the two inverses just described. In the conditional score integral fix its parity and integrate $dx/2$ over $0\le x\le1$, $0\le s+x\le2$. For fixed row or column integrate the other coordinate with its stated measure. These replacements give $\gamma$ as the sum of the eight integrals.

Indeed the two inverses have uniformly convergent scaled kernels by Sections 18.2 and 26.3. The continuum kernels come from (133), or equivalently from the first term of the matrix inverse expansion there. The leading integral operator for $I+K_0$ has off-diagonal kernel $g_*-1$. For (63) it has the blocks of Section 11.1 with the $zz^\top$ term and with $g_*$ in the row-column block before that term. The congruence in a row-score entry is equality of parities. This follows by taking the limits of the stated samples. In each prescription with a common row or column there is one fewer integration. With a common score, fix the first cell. For the second use the same row parity, with the column reconstructed by $z''=s+x'$ from the new row $x'$. On the original grid the row spacing is $2/n$ and the remaining weight is $1/n$, giving the stated $dx'/2$. This proves the rule for $I_7$ and for the conditional sums in $I_5$. The remaining convergences follow by the Riemann argument of Section 20.2. There is no free choice of representative at coincident indices for diagonal terms. In the limiting inverses the only possible jumps away from panel endpoints are inherited from the direct kernel in (133). Its integrated term is continuous across moving cuts since the swept intervals shrink and the integrands are bounded. In the physical coordinates the only jumps are in coordinate-score incidences across the board boundary. In particular $S,G,J$ are continuous within fixed physical types, including on their diagonals. In (C.3) evaluating $U$ at a coordinate and its own score reconstructs an interior point almost everywhere in the cell integral. For another cell, after a shared row, column or score has been imposed, the remaining incidence tests are still interior or exterior except on finitely many proper affine faces. This follows from the formulas $z'=s+x$, $x=z'-s$ with the free coordinates of the two cells. Thus the indicated limits use the interior values almost everywhere. This also justifies taking limits along the full sequence when the finite matrices are grouped by parity.

**PROVED · Triangle norm estimate.** For a polynomial $p$ of total degree at most $b$ on a triangle $T_0$ of positive area, we use
$$
 \max_{T_0}|p|\le \binom{b+2}{2}
                \left(\frac1{|T_0|}\int_{T_0}|p|^2\right)^{1/2}.
\tag{C.4}
$$
Here is an elementary proof, including the polynomial identities used in the computation. For nonnegative integers $l,q$ set
$$
 J_l^{(q)}(w)=\frac{w^{-q}}{l!}
          \frac{d^l}{dw^l} \big(w^{q+l}(w-1)^l\big).
$$
Expansion gives coefficients $(-1)^{l-i}\binom li\binom{l+q+i}l$ at $w^i$, $0\le i\le l$. Integrating $w^{q+k}J_l^{(q)}$ on $[0,1]$ by parts $l$ times gives zero for $k<l$ and otherwise
$$
 \frac{k!(k+q)!}{(k-l)!(k+q+l+1)!}.
\tag{C.5}
$$
At both ends the original differentiated polynomial has at least $l$ zeros counting multiplicity, so all boundary terms vanish, and the last integral uses the factorial identity of Appendix A. Multiplication by the leading coefficient at $k=l$ shows that the squared norm of $J_l^{(q)}$ with weight $w^q$ is $1/(2l+q+1)$. The polynomials of indices $0,\ldots,b$ form an orthogonal basis by their distinct degrees.

For a polynomial on $[0,1]$ with weight $2w$, Cauchy–Schwarz in this basis bounds the squared value at zero by the squared norm times $\sum_{l=0}^b(l+1)^3=\binom{b+2}2^2$. The equality follows by subtracting consecutive squares of triangular numbers. We used $J_l^{(1)}(0)=(-1)^l(l+1)$. From any point of a triangle split it into triangles joining that point to the three sides, ignoring zero areas. Interpolate from the point at $w=0$ to a point on the opposite edge at $w=1$. In normalized area the parameter $w$ has density $2w$, with the point on the edge uniform, by the affine Jacobian on each ray. Integrating the one-variable inequality over the edge and then averaging the triangles by area proves (C.4).

**PROVED · Trial conventions.** Use the same reduction by parities and reflection as (65)–(66), now for inverse kernels. For (63) the sum block has types
$R,C_0,C_1,S_{-1},S_0,S_1$
and the difference block has just $R,S_{-1},S_0,S_1$. To invert $I+K_0$ use the three types $R,C_0,C_1$ of the sum block. Here its perturbation has only the row-column kernel $g_*-1$ and its transpose. This follows by removing $ww^\top$ from $H+zz^\top$, giving $I+K_0$. The difference block for this inverse has zero perturbation. Each of these three systems has two reflection signs.

In these coordinates the measure per type is absorbed into the kernel by (66), so integration is simply over $0<t<1$. For each of the six blocks put $K$ equal to the trial kernel from (66), using the degree-26 rational density in place of $g_*$. Write $K(t,w)=W(t,w)+{\bf1}_{w<t}V(t,w)$ exactly as in Section 15.4. The input `data/green.json` gives the proposed kernel $R$ of the inverse minus identity on $t<w$. The labels `base`, `full`, `diff` in the file denote the three-coordinate system, the sum system of (63) and its difference system respectively, followed by the sign. Each row of the coefficient list gives an entire matrix in row-major order divided by `scale`, for the monomial $t^i w^{k-i}$ in increasing $k=0,\ldots,26$ then $i=0,\ldots,k$. For the other triangle use
$$
 R_{ji}(w,t)=\frac{a_i}{a_j}R_{ij}(t,w),
$$
with $a_i$ from Section 15.3. This is the correct symmetry after absorbing the measure of the second type. The verifier also tests this relation for $K$.

To restore an ordinary unweighted kernel from its two signed versions, reflect each argument into the first half-panel if necessary. Divide the sum of the positive-sign kernel and $\delta$ times the negative-sign kernel by $2a_j$, where $\delta$ is $+1$ for an even number of reflections and $-1$ otherwise. This inverts (66). To the result for the sum system add the result for the difference system times the product of the parity signs when both arguments have parity, as follows by reversing the sum and difference in (65). The two parity types have equal weights, so an ordinary row-score kernel recovers full weight on equal parities and zero on opposite ones. Write $\widehat S,\widehat G,\widehat U,\widehat J$ for the trial kernels in the original variables using these rules and (C.1).

**PROVED · Checking the inverse residuals.** The test in each transformed block is an ordinary polynomial product and integral
$$
 E=R+K+\int_0^1 K(t,z)R(z,w)\,dz.
\tag{C.6}
$$
Write $R=B+{\bf1}_{w<t}C$ in its two polynomials. The integral in (C.6) on $t<w$ is
$$
 \int_0^1 W(B+C)+\int_0^t VB-\int_0^w WC ,
$$
and on $t>w$ it is
$$
 \int_0^1 W(B+C)+\int_0^t V(B+C)-\int_0^w (W+V)C .
$$
These follow by expanding the indicators and integrating over their intersection. Multiply matrices in the order indicated, with arguments $(t,z),(z,w)$. A product term $t^a z^b z^p w^q$ integrated to $c$ becomes $t^a w^q c^{b+p+1}/(b+p+1)$. The residual has degree at most $78+26+1=105$. The program clears all these divisors using the least common multiple through 105. On $t<w$ the integral of $t^i w^j$ is $1/((i+1)(i+j+2))$. Thus the integral of a squared residual is computed exactly by using this rule on the pairwise sums of exponents. Equivalently use $t=xw$, making the two exponent indices $i,i+j$, and apply the two moment matrices with denominators $i+i'+1$ and $(i+j)+(i'+j')+2$. On the other triangle interchange the arguments. Apply (C.4), taking an upper square root by rounding the floor integer square root upwards by one unit at the chosen scale as in Section 15.5.

**NUMERICAL.** Running `code/green_check.py` gave absolute entry bounds below $7\cdot10^{-21}$ on both triangles in all six blocks. Both one-sided values are covered. The exact logs are in `data/green-check.txt`. The trial generation with `code/green.py` gave `data/green.txt`. The generator computes a polynomial approximation by the triangular integral solve of (68)–(70) and a small matrix inverse. Only its final rational arrays enter the checks.

**PROVED · Bounds by degree.** To control the integration error it helps to know how much of a trial comes from each degree. On $0<t<w<1$ a convenient orthogonal basis consists of
$$
 w^a J_a^{(0)}(t/w) J_b^{(2a+1)}(w),\qquad a,b\ge0 .
$$
These are polynomials of total degree $a+b$. Substitute $t=x w$ with area element $w\,dx\,dw$. Integrating in $x$ gives orthogonality for unequal $a$, then in $w$ gives it for equal $a$ and unequal $b$. Their squared norms for ordinary area are $1/((2a+1)(2a+2b+2))$. Those with $a+b\le k$ number $(k+1)(k+2)/2$, the dimension of the polynomials of total degree at most $k$ by counting monomials. Thus they form a basis there. To project a monomial $t^i w^j$ take its two inner product factors from (C.5), with $(l,q,k)=(a,0,i)$ and $(b,2a+1,i+j-a)$, giving zero when $i<a$. For each total degree sum the squared inner products against the trial divided by the respective squared norms. This is the squared area norm of that component by orthogonality. Applying (C.4) gives a sup bound for it. Take the maximum separately at each degree over all types and signs of the restored kernels. Transposition covers the other triangle.

For the degree-26 trial density $\widehat g$, restrict each of $A,B_0,L,M$ to each half of its panel. Use the variable measured from the closer integer endpoint, doubled to range over $[0,1]$. Compute absolute cosine coefficients by the formula of Section 6.6 and take degreewise maxima over the two halves, and also over $L,M$ for the vacancy. Multiply the three nonnegative coefficient lists as polynomials. At total degree $k$ this bounds the sum of absolute products of that degree in $\widehat g$, since each shifted cosine polynomial has modulus at most 1. Only half-integer cuts of $x,z',s$ are needed in this calculation.

**NUMERICAL.** The bounds with 46 decimal places rounded up are in `data/degree.json`, computed by `code/degree_bound.py` with output `data/degree.txt`. Their sums are below $2.18,0.44,1.97,2.12,1.65$ for $\widehat g,\widehat S,\widehat G,\widehat U,\widehat J$ respectively. For the density itself the separate sharper bound $1.28$ follows from `data/range-check.txt`. The absolute coefficient distances of the four degree-26 factors to the degree-160 factors, in the same cosine basis and gauge, are all below $1.2\cdot10^{-22}$. This last comparison uses the two supplied coefficient vectors, padding with zeros and summing the absolute rational differences.

**PROVED · Converting residual to kernel error.** We use the sharper density comparison
$\|\widehat g-g_*\|_\infty<2\cdot10^{-21}$.
To see it, the degree-160 residual is below $2\cdot10^{-134}$ by Section 6.6. The argument of Section 21.1 bounds the density error there by $10^6$ times this residual. The same factor ranges used in that proof hold by the coefficient distances just computed and the strict margins in `data/certify-deep.txt`. Even using 2 as a bound on each unnormalized trial factor, the difference of the two trial densities is at most $12\cdot1.2\cdot10^{-22}$ by splitting the product. This proves the sharper comparison.

Restoring (C.6) in the original variables gives a bound $5.6\cdot10^{-20}$ on each entry of the residual kernel. Indeed we add at most four terms each divided by $2a_j\ge1/2$. Restoring products is valid since (65)–(66) are changes of basis and coordinates, as is also verified by splitting each integral at the half-panels and summing the two parity types when present. The trial inverse kernels in (C.1) and in the first system have entries of magnitude below 2.7 by the bounds just given. Changing $K$ to its true kernel changes (C.6) by at most
$2\cdot10^{-21}(1+5\cdot2.7)$
since the total measure is at most 5. This leaves the residual below $9\cdot10^{-20}$.

In the true equations the inverse has $L^2$ operator bound 5 by Section 15.2 and passage to the limit as in (131)–(132). For $I+K_0$ this follows directly from the norm gap there. The inverse sup bound is at most $1+5\cdot5\cdot1.3$ on the bounded piecewise continuous inputs. To verify this, in $f=h-Kf$ bound the integral by $1.3\sqrt5\|f\|_2$ and use $\|f\|_2\le5\sqrt5\|h\|_\infty$. Here 1.3 bounds the true kernels by (65) before folding, using Section 21.3. Apply this to each column of the residual to obtain an error below $3.1\cdot10^{-18}$ for either inverse kernel. In (C.1) the recovery of $G$ uses both. Thus the conservative entry error
$$
 \kappa=7\cdot10^{-18}
\tag{C.7}
$$
works for all five inputs of (C.3), including one-sided limits on their pieces.

### C.3. A finite integration rule for the contractions

**PROVED · Polynomial summation on a rational subdivision.** Let $F$ be supported on a bounded region of $\mathbb R^r$ and polynomial of total degree at most $b$ on the interiors of finitely many polytopes cut out by affine inequalities. Extend it by zero elsewhere. Suppose multiplying all vertices by an integer $M$ gives integer points. Use the lattice of step $1/m$ with $m=Mk$ for positive integer $k$. For an oriented sum, give every lattice point weight $m^{-r}$ and the **limiting** value obtained from an infinitesimal shift in the same generic direction $v$. Limits are from inside the piece reached, including zero outside the support. We will use the mean of the sums with shifts $v,-v$. It is a polynomial in $k^{-2}$ of degree at most $\lfloor(r+b)/2\rfloor$, with constant term $\int F$.

We prove the assertion. We may divide each full-dimensional polytope into simplices with vertices from its own list. For detail, choose a vertex and take the cones from it to the facets not containing it, recursively doing the same in each facet until reaching segments. A vertex exists in each nonempty bounded polytope. In its affine span, if the active constraints do not have full rank, move in a nonzero direction preserving them until a further independent inequality becomes tight. Boundedness and the finite number of constraints give such an endpoint. Repeat until full rank. A vertex of a facet is a vertex of the whole polytope by adjoining its supporting equality. For the cone construction, a ray from the chosen vertex through an interior point has a unique last point in the polytope and exits by a supporting inequality not tight at the chosen vertex. Except on cones to lower-dimensional intersections, it exits in the relative interior of a single facet. Indeed intersections where two independent inequalities are tight have codimension at least two and coning adds at most one dimension. Coincident supporting planes can be listed just once. This proves coverage up to the lower-dimensional boundaries and disjointness of the interiors, also at each recursive step. Choose $v$ transverse to all dividing and simplex face planes. Such directions exist in every open set since a finite set of proper hyperplanes cannot contain a ball, as can be seen by successively choosing smaller balls disjoint from each. Taking limiting values after shifting lets us ignore all lower-dimensional pieces as separate domains of integration.

Scale a simplex by $M$ to integer vertices $b_0,\ldots,b_r$, and put $g_i=(b_i,1)$. For fixed $k$ the original lattice sum on the simplex uses the points $p/(Mk)$ with $(p,k)=\sum_i\lambda_i g_i$ an integer vector. The $g_i$ form a basis by affine independence. The shift selects a strict lower bound $\lambda_i>0$ when the coefficient of $(v,0)$ in direction $g_i$ is negative, and $\lambda_i\ge0$ when positive. There are signs of both kinds since these coefficients are nonzero and sum to zero. Write $\lambda_i=l_i+\theta_i$ with integer $l_i\ge0$, taking $0<\theta_i\le1$ in the strict case and $0\le\theta_i<1$ otherwise. This represents every selected lattice point uniquely as
$$
 c+\sum_i l_i g_i,\quad
 c=\sum_i\theta_i g_i\in\mathbb Z^{r+1}.
$$
There are finitely many such $c$, and their last coordinate $h$ lies in $\{1,\ldots,r\}$ by the two sign conditions. Denote the other coordinates of $c$ by $c'$.

For a monomial of multi-index $\alpha$, put $p^\alpha=\prod p_i^{\alpha_i}$ and $|\alpha|=\sum\alpha_i$. Before the factors $(Mk)^{-r-|\alpha|}$, the orientation's sum is the coefficient of $z^k$ in
$$
 \left.
 \partial_t^\alpha
 \frac{\sum_c z^h e^{t\cdot c'}}
      {\prod_{i=0}^r(1-z e^{t\cdot b_i})}
 \right|_{t=0}.
$$
This is the product of the geometric series just obtained, with the derivatives giving $p^\alpha$. Put $a=r+|\alpha|$. Differentiating the fraction leaves the form $N(z)/(1-z)^{a+1}$, with $N$ having powers from 1 to at most $a$. Each derivative on a denominator factor puts at most one additional power of $z$ into the numerator and increases the total denominator degree by one. Clearing any remaining factors of $1-z$ respects the same degree bound. Thus a power $z^h$ in $N$ supplies the polynomial $\binom{k-h+a}{a}$ in $k$. This follows by counting the weak compositions of $k-h$ into $a+1$ parts using $a$ separators. For $0\le k<h$ the binomial polynomial itself is zero since $h\le a$.

Reversing the direction replaces $c$ by $\sum g_i-c$ since $\theta_i$ is replaced by $1-\theta_i$. Before differentiation the reversed fraction is $(-1)^{r+1}$ times the original at $(1/z,-t)$, by factoring the denominators. After differentiation its numerator is $z^{a+1}N(1/z)$. Thus $\binom{k-h+a}a$ is replaced by $\binom{k+h-1}a=(-1)^a\binom{-k-h+a}a$, by the products of descending factors. After normalization by $(Mk)^a$ the reversed expression is exactly the polynomial in $1/k$ evaluated at $-1/k$. The mean therefore has only even powers. Its constant term is the integral by convergence of the Riemann sums, since the finitely many faces meet a volume $O(1/m)$ of mesh boxes. This proves the summation assertion. For zero free variables the rule just uses the constant value and needs no shift.

**PROVED · Lattice for (C.3).** In the numerical integration set $N=2m$, using $N$ in place of $n$ in the weights and equality factors of (C.3). Use two row layers of $m$ points $x=i/m$, $0\le i<m$, one layer of $2m$ columns $z'=j/m$, $0\le j<2m$, and two score layers $s=k/m$, $-m\le k<2m$. The score of the cell is $k=j-i$ with the row layer. This choice lets us evaluate all the contractions on one mesh in the physical coordinates. It is an auxiliary integration lattice. In particular the two row layers have the same abscissae. On each prescribed score, the conditional lattice sum has weight $1/N$ per allowed row in just one layer. The total conditional weight is at most $1/2$. Row and column conditional weights each total one.

When an equality is imposed by a factor $N{\bf1}$, eliminate the corresponding variable, leaving the other normalized sums. For equality of scores impose equal layers and eliminate $z''$ of the second cell by $z''=z'-x+x'$. The Jacobian for the eliminated coordinate is 1 since its coefficient is 1. Its grid is preserved by this substitution. In the two-equality case the cells agree. In $I_5$ expanding each $\tau$ uses these same rules, either giving two cells with one shared vertex, or giving two freely summed cells with one kernel between them. The unscaled integration weights $1/m$ in the summation assertion occur here with extra fixed factors $1/2$ per remaining coordinate and sums over layers. The same factors are present in the integrals, so the assertion applies term by term.

All vertices of the subdivisions we need have denominator dividing 12 for $I_1$–$I_4$ and $I_6$–$I_8$, and dividing 8 for $I_5$. We give the full finite check. For a cell the three coordinate forms in $(x,z')$ have coefficient rows
$$
 \mathcal A=\{(1,0),(0,1),(-1,1)\}.
$$
Cuts for half-integer values use $2\mathcal A$ with integer right sides. A cut of a kernel between two arguments uses equality of their folded coordinates, hence a sum or difference of the two original arguments equal to an integer. Within one cell the additional possible rows up to sign are
$\mathcal B=\{(1,1),(2,-1),(-1,2)\}$.
In the following lists only the directions of the normals matter.

* For one cell take all rows of $2\mathcal A$ and $\mathcal B$. For a pair of separate coordinate or score vertices the rows are just twice the individual variables and their sums and differences, a subset up to scaling and signs of these cuts. For $I_4$, in the extra free score coordinate use the base rows $(2p,0)$, $(0,0,2)$ and the other rows $(p,\pm1)$, $p\in\mathcal A$.
* For two cells use the base rows $(2p,0)$ and $(0,2p)$ on the two pairs of variables, and cross rows $(p,\pm q)$ for $p,q\in\mathcal A$. In each expanded monomial of $I_6$–$I_8$ at most three cross rows can be active, counting imposed equalities. There are at most three cross-kernel factors in $P_0$, two after one equality and one after two equalities. Each individual factor uses only one orientation on fixed half-panels. The density factors use only the base rows, by the separate univariate construction for $\widehat g$.
* For $I_5$ use the same base rows, at most one additional row from $\mathcal B$ in each cell, and at most one cross row counting any imposed equality. Indeed each term of $h_a$ uses at most one kernel within that cell and the same holds for $h_b$. The remaining factor is either a shared vertex or a single entry of $\mathsf L$.

In these tests assume that imposed equalities are among the active rows before eliminating them. Restricting the system to the remaining variables therefore cannot increase the vertex denominators, since the free coordinates are a subset of the original ones. For every nonsingular square choice $A$ of as many allowed rows as there are variables, take the integer
$$
 |\det A|/\gcd\big(|\det A|,\ \text{all cofactors of }A\big).
$$
It clears $A^{-1}$ by the adjugate formula, obtained by expanding along rows and using zero for a determinant with two equal rows. Full rank at vertices is necessary because otherwise a short segment preserving the active equalities would be feasible in both directions. This proves the denominator bounds by the following finite lists.

**NUMERICAL.** The exact lists of possible clearing integers in `code/quadrature_check.py` are $\{2,3,4\}$ for one cell, $\{1,2,3,4\}$ for a cell and free score, $\{2,4,6\}$ for the cross terms, and $\{2,4,8\}$ for $I_5$. The code tries every permitted selection and computes minors by expansion in the first row.

**PROVED · Choosing sides.** Use infinitesimal positive shifts in the proportions $1,3,2$ for $x,z',s$. Thus $s=z'-x$ is preserved and the same holds when one equality eliminates a variable in a two-cell sum. All three half-open coordinate ranges in the code agree with these positive shifts. In particular a reconstructed coordinate at its lower boundary is included and at its upper boundary excluded. The only true kernel jumps are in $U$ at $s+x$ or $z'-s$ on the boundary. Their shifts are 3 and 1 in these units. Hence in the reduced free variables all actual jump and support tests have nonzero shifts. Every term may be perturbed slightly to a generic direction preserving these signs for application of the simplex argument. In $S,G,J$ an unresolved equality between arguments may leave two possible trial values, each within $\kappa$ of the same true value by (C.7). If the equality is imposed identically on a face, use the same trial restriction throughout that piece. Ties of the other cuts are handled by their shifted one-sided values or by this same error allowance.

Simultaneous reflection $x\mapsto1-x$, $z'\mapsto2-z'$, $s\mapsto1-s$ preserves all true kernels with the layers unchanged. This follows from the optimizer reflection and the invariance of the two integral systems under that change of variables, using uniqueness of their inverses. Consequently the lattice sum for the true inputs with the indicated positive shifts is the same as for their negatives, by reflecting the integer numerators. For a monomial after the cell equalities are imposed, reflection still maps the support, each equality and the free lattice bijectively onto themselves. Thus the computed trial sum can be compared to **both** orientations via the true values at the sites. We allow $2\kappa$ in each input for this comparison, before integer rounding. This avoids assuming that a polynomial assigned on one side of an artificial cut has the same boundary value as the polynomial on its other side.

### C.4. Certified integration and arithmetic

**PROVED · Weights and degree cutoff.** Set
$$
 \mathcal K=\{1,2,\dots,12,14,17,21,27,35,46,60\},\qquad
 \ell_k=\prod_{j\in\mathcal K\setminus\{k\}}\frac{k^2}{k^2-j^2}.
$$
In each product in (C.3) replace each input by its degree components from Section C.2. Retain terms of **total** degree through 33, counting each component by its assigned degree. Affine substitutions, including those used to impose common vertices, cannot increase total degree. Expand before choosing the subdivisions of Section C.3, so a monomial needs only its own cuts. On these retained terms the mean of the two orientations of each grid sum is a polynomial in $k^{-2}$ of degree at most $\lfloor(4+33)/2\rfloor=18$. Take $m=8k$ for $I_5$ and $m=12k$ for the rest. Multiplication by $\ell_k$ and summation extracts the constant term exactly. Indeed for any polynomial $p$ of degree at most 18, the difference
$$
 p(t)-\sum_{k\in\mathcal K} p(k^{-2})
        \prod_{j\in\mathcal K\setminus\{k\}}\frac{t-j^{-2}}{k^{-2}-j^{-2}}
$$
vanishes at 19 distinct arguments, and each zero gives a linear factor by division. Hence this difference vanishes identically. Evaluation at zero gives the weights above.

**PROVED · Integer forms of the sums.** Use $R_*=2^{56}$ as the unit of the integer representation. A real input is represented by an integer divided by $R_*$. Evaluate the polynomials on the grid by integer powers and division with rounding to the nearest such number, choosing the larger one on a tie. In `code/quadrature_grid.py` an entry on a folded triangle with arguments $i/h,j/h$, $h=m/2$, uses the two vectors $(i^a h^{b-a})_{0\le a\le b}$ and $(j^a h^{b-a})_{0\le a\le b}$ with $b=26$, and the integer coefficient matrix between them. Divide the result by the coefficient denominator times $h^{2b}$. This is the two-variable polynomial evaluation term by term. The three density factors use the same rule in one variable with denominator $m$ for the argument. There is only one rounding on their product.

Let $\epsilon_*=1/(2R_*)$. In `code/quadrature_int.c` the multiplication of two represented numbers with rounding is
$$
 (a,b)\ \longmapsto\ \left\lfloor (ab+R_*/2)/R_*\right\rfloor
$$
on their integer numerators. Thus each such step introduces an additive error of at most $\epsilon_*$ in real units. The same applies if several products are added before rounding. The signed right shift here is arithmetic, as used by the compiler for the run. Only the division in the conditional sum defining $2\tau$ needs a different denominator. For its integer sum $a$ the code computes $\lfloor(a+N/2)/N\rfloor$, subtracting one after division towards zero exactly for a negative argument with nonzero remainder. All linear combinations with integer coefficients are exact.

The eight raw integers at a mesh size in `data/quadrature-lp.txt` and `data/quadrature-t.txt` are divided, in order, by
$$
 24 R_* N^{b_i},\qquad (b_1,\ldots,b_8)=(1,2,2,3,2,4,3,2).
\tag{C.8}
$$
The first file uses zero for the fifth entry and the second file uses zeros elsewhere. Here are direct checks on the factors, ignoring rounding for this comparison.

* Multiplying $I_1,I_2$ by 24 gives $-6$ on the diagonal squares, $6$ on the full square of $S$ and $-8$ on cubes. In $I_3$ the inner expression with factor 24 has coefficients $12,32,48$ on $g_a$ times $D_i+D_j-1,g_a,S_{ij}$, then $24,12,12,3$ on $u_a^2,(S_{ij}+g_a)(2u_a+y_a),u_a y_a,y_a^2$. In $I_4$ the coefficient is $8$ with the factor $3J_{st}+u_{at}$.
* For $I_5$ the first pass forms $2\tau$. The second takes its squared sum with an extra factor $N$ and the double sum with $\mathsf L$, using twice the coordinate-score block. The overall factor $-3$ after division by 24 then accounts for the two doubled inputs and $-1/2$.
* In the pair calculation form $b_0=6uw'+3yx+y^2$ and $b_1=6(uw'+yx)+3y^2$. Then $6P_0=b_0y+b_1q+6d(x+y)$ and $6B=b_1$. The single equalities use $6P_R,6P_C,6P_T$ restricted by their indicators. For the common cell use $6P_2$. The last multiplier $-2$ gives $-1/2$ after division by 24. The equalities remove one or two factors $N$ from the respective normalization.
* For the pair calculation one may fix the first row's layer and restrict the second row abscissa to be no larger than the first, assigning multiplicity 2 for equal abscissae and 4 otherwise. Flipping both row and hence both score layers leaves the true kernels unchanged since only parity products occur. Interchanging cells preserves all the products and the indicated sums of single equalities by (C.2), using symmetry of $S,G,J$. Both operations preserve the chosen physical shifts. This proves the multiplicity for the true integrands. When using the trial arrays, regard the values of the representative as the chosen approximations at all sites it represents. Their errors are bounded relative to the corresponding true values by the same estimate (C.7). In particular we do not require identical polynomial tie choices under a layer flip.

**PROVED · Arithmetic range.** On the rounded arrays one can use the strict bounds
$$
 {\bf b}=(1.30,\ 0.45,\ 2,\ 2.2,\ 1.7)
$$
in order $g,S,G,U,J$, by the margins of Section C.2. These bounds hold also for the true and unrounded trial arrays. The sample program checks the ranges separately. Hence $|u|,|w'|\le4.4$, $|y|\le8$, $|x|\le10.5$, $|q|\le2.8$ and rounded $|d|<0.41$. The rounded products $y^2,yx,uw'$ have magnitudes below $65,85,20$, and the sum of the last two has magnitude below 104. The bound on $|2h_a|$ is 20.3 and on rounded $|2\tau|$ it is 27. Every variable stored or combined in signed 64-bit arithmetic is within 128 real units, with strict margin, by these bounds. In particular the larger combinations such as $6uw'+3yx+y^2$ widen before multiplying by their coefficients.

For the signed 128-bit products before rescaling, the limit in real product units is $2^{127}/R_*^2=32768$. With the above bounds before rounding and errors at most $\epsilon_*$, $|b_0|<433$, $|b_1|<814$ and $|6P_0|<6000$ since $433\cdot8+814\cdot2.8+6\cdot0.41\cdot18.5+1<6000$. Its last multiplier is bounded by 1.70. The three single-equality terms before this multiplier total less in magnitude than
$2(814+6(0.45\cdot18.5+1))+3\cdot65+6(2.8\cdot8+1+0.41)<2200$.
For the other products, the inner quantity at $I_3$ with factor 24 is bounded by
$$
 1.3(12\cdot1.9+32\cdot1.3+48\cdot0.45)
 +24\cdot4.4^2+12\cdot1.75\cdot16.8+12\cdot4.4\cdot8+3\cdot64+1<1600 .
$$
It is multiplied by at most 1.3. The inner products at $I_4$ use at most $4.4^2+\epsilon_*$ times $3\cdot1.7+4.4$ before the last multiplication by $g$. At $I_5$ even $(27^2+1)\cdot2.7<2000$. The remaining squares and cubes use inputs at most 2. Thus the intermediate products and sums of products, including a half-unit for rounding, are within range. For the accumulated integers even $200000(5N)^4R_*<2^{127}$ at $N\le1440$. Indeed the pair terms have fewer than $(5N)^4$ summands each and even $11000\cdot4\cdot2$ covers the largest with its multiplicity. Each of the other sums has at most $(5N)^4$ terms counting factors of $N$ as repetitions, with coefficients and products bounded as above. Index calculations within the arrays use at most $(5N)^2<2^{31}$.

**PROVED · A common error bound.** Define the polynomial $\mathcal E({\bf b},e)$ by summing the following positive majorants, one per integral. Its implementation is `envelope` in `code/quadrature_check.py`. For inputs $g,S,G,U,J$ now interpreted as nonnegative bounds, write
$$
 \begin{aligned}
 M(a,b)&=ab+e,\qquad u=2U,\quad y=4G,\quad a=M(S,S),\quad b=M(J,J),\\
 x&=J+2u,\quad q=4S+1,\quad D=2S^2+e,\quad g_2=M(g,g),\\
 t&=M(g,2(g+S+u)+y)+e,\qquad t_2=M(t,t),\\
 Y&=M(y,y),\quad Z=M(y,x),\quad W=M(u,u),\\
 B_0&=6W+3Z+Y,\quad B_1=6(W+Z)+3Y,\quad
 P=B_0 y+B_1 q+6D(x+y)+e .
 \end{aligned}
$$
The eight majorants are
$$
 \begin{aligned}
 E_1&=(2a+3b)/4,\qquad
 E_2=a+(4M(a,S)+9M(b,J))/3,\\
 E_3&=M\big(g,M(g,12(2S+1)+32g+48S)+24W\\
     &\hspace{31mm}{}+12M(S+g,2u+y)+12M(u,y)+3Y\big)/24,\\
 E_4&=M(g,M(W,3J+u)),\\
 E_5&=(5t_2+4M(t_2,S+G+1/4)+12M(t_2,U)+9M(t_2,J))/8,\\
 E_6&=M(g_2,P)/12,\\
 E_7&=\{2M(g_2,B_1+6M(S,x+y))+M(g_2,3Y+6(M(q,y)+D))\}/12,\\
 E_8&=M(g_2,2y+2S)/2.
 \end{aligned}
\tag{C.9}
$$
To verify the estimates, replace all signs in the integer forms by addition and charge $e$ per rounded product or combined sum of products. The conditional mass is at most one for every vertex, so the two contributions of $e$ in $t$ cover the product and the division. The masses in $E_1,E_2,E_4,E_5$ use $\int_R1=2$, $\int_T1=3$ and $\int_a1=1$. For example the factor 3 from the free score in $E_4$ cancels the 3 in $24/8$. The three equalities in $E_7$ each have mass at most 1 after including the equality factor. Merging multiple single-equality contributions for the last product can only reduce the required number of rounding allowances. The same estimates with $e=0$ work for integrals. This proves the majorants by the triangle inequality at every operation.

There are two uses of (C.9).

* Substitute the five degree-bound polynomials of Section C.2 and set $e=0$. Every coefficient bounds the sum of the absolute contributions of that degree, by expansion of products, since the absolute integral or normalized sum of each product is bounded by the indicated masses times its uniform bound. The sum $T_{34}$ of the coefficients from 34 on thus bounds the discarded terms, both in the integrals and on every oriented lattice.
* Set $E(\delta,e)=\mathcal E({\bf b}+\delta\mathbf1,e)-\mathcal E({\bf b},0)$. If each input changes by at most $\delta$ and every rounded step adds an error of at most $e$, the total error in all eight terms is bounded by $E(\delta,e)$. Indeed distribute the products over the old values and the additive errors. Exactly the terms without errors give the old result. Taking absolute values on all terms with at least one error is dominated by the positive expansion just specified with its constant term removed. This argument also works for repeated inputs or correlated errors.

In the integrals we need $\delta=\kappa$ and $e=0$. In the lattice calculation compare the represented values to the trial polynomials for each generic orientation as in Section C.3, with $\delta=2\kappa+\epsilon_*$ and $e=\epsilon_*$. The comparison is for the full trial expressions before discarding their high-degree parts. One may choose a common generic perturbation for all monomials on the same domain of free variables by avoiding the union of their finitely many forbidden hyperplanes. Thus the exact inputs at each site can first be compared in the unexpanded arithmetic and then expanded for the degree cutoff. The two mesh multipliers affect disjoint groups of terms, with identical weights $\ell_k$. By the triangle inequality, an absolute bound on the final error in $\gamma$ is
$$
 E(\kappa,0)+T_{34}
 +\left(\sum_{k\in\mathcal K}|\ell_k|\right)
       \big(E(2\kappa+\epsilon_*,\epsilon_*)+T_{34}\big).
\tag{C.10}
$$

### C.5. Intervals and consequences

**NUMERICAL.** The rational evaluation of (C.10) in `code/quadrature_check.py` gives
$$
 \begin{aligned}
 T_{34}&\le 3.8833286\cdot10^{-17},&
 \sum |\ell_k|&\le30.252978095284,\\
 E(\kappa,0)&\le1.429946242\cdot10^{-13},&
 E(2\kappa+\epsilon_*,\epsilon_*)&\le4.381545451\cdot10^{-13}.
 \end{aligned}
$$
The result before adding the error bound, rounded down to 18 places, is $0.042765199524322740$. The total absolute allowance in (C.10) is at most $1.33996882\cdot10^{-11}$. The eight separate terms and all 19 weight checks can be reproduced from the raw integers by running the verifier with ordinary Python. See `data/quadrature-check.txt`. The raw integers themselves were obtained by `code/quadrature_run.py` with the matrix and integer routines of Section C.4.

**PROVED · Endpoint terms.** Use (107) with $(\log B)'(0)=2\beta'(0)/\beta(0)$ for the panel coordinate of Section 21.3. For a factor $P$ with trial $P_0$, common lower bound $c$, and trial derivative bounded by 1,
$$
 \left|\frac{P'}P-\frac{P_0'}{P_0}\right|
 \le\frac{10^{-12}}{c}+\frac{10^{-15}}{c^2}
$$
at zero, by splitting the difference and using the transfer in that section. Take $c=0.95,1.33$ respectively for $A,\beta$, multiply the second error by two, add and divide by 12. The total is below $3\cdot10^{-13}$. By Section 21.2 the error for $U_e(0)/8$ is at most $2(2\cdot10^{-17}+14\cdot4\cdot10^{-16})/8<2\cdot10^{-15}$. Thus $10^{-12}$ suffices on top of (C.10) to bound either $c_e$.

**NUMERICAL · Enclosures.** Applying these allowances with outward rounding gives
$$
 \begin{aligned}
  0.04276519951092&\le\gamma\le 0.04276519953773,\\
 -0.18248217142938&\le c_+\le -0.18248217140057,\\
 -0.36420012306480&\le c_-\le -0.36420012303599 .
 \end{aligned}
\tag{C.11}
$$
The initial extrapolation in Section 23.5 overestimates $\gamma$ by about $10^{-10}$ and its value lies outside this interval. The more precise interval for $c_+-c_-$ in (100) cancels the common term algebraically.

**PROVED · Consequence of the finite inequalities.** Both first coefficients are strictly negative. By (138), for each $e=1,-1$,
$$
 n\left(C-\frac{P_n}{\rho^n}\right)\longrightarrow -C c_e>0
                       \quad\text{along }(-1)^n=e .
$$
Indeed the exponential of the right hand side of (138) is $1+c_e/n+O(n^{-2})$ by its convergent series. In particular $P_n/\rho^n<C$ for every sufficiently large $n$. By (139) its ratio at $n+2$ to its value at $n$ exceeds one for all sufficiently large $n$, since $-2c_e>0$ and the remainder after multiplication by $n^2$ tends to zero. This proves eventual strict increase on each parity subsequence. No explicit threshold is obtained.

**PROVED · Stress test.** The most consequential potential failure is an invalid prescription on a face. The equality factors in (C.3) give some faces positive weight, so one cannot simply discard all ties in a high-dimensional Riemann sum. We eliminated the exact equalities first, on the corresponding lattice, with a unit pivot. The remaining true jumps are transverse to the physical shift used for that term. All other ambiguous trial values cost at most two input errors. This is why (C.10) has $2\kappa$ at the lattice sites. The use of both orientations in the polynomial rule is justified by symmetry of the true inputs, without assuming exact symmetry across every polynomial join.

**NUMERICAL · Cross-checks.** At $n=8,11,14,16,24$ the two finite formulas (110) with (112) and (C.3) agree to within $4\cdot10^{-15}$ in a direct floating-point comparison in `data/quadrature-grid.txt`. On the auxiliary grids $m=4,8,12,16,24$ the eight individual values from the integer routine agree within $10^{-11}$ with direct summation in the reference code. The sample output is `data/quadrature-sample.txt`. These tests cover the changes of coordinates, the signs of the inverse kernels and the weights of the equality terms.
