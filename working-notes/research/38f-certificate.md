### 38.18. Certifying the small eigenvalues collectively

**PROVED · Method.** We give a second computation of (324c) and (324u) with error bounds. The main difficulty is that the likelihood sees infinitely many modes. We can lose a significant part of their sum even when the leading eigenvalues are very accurate. We use three exact polynomial integrals and a finite orthogonal compression. To bound the error in a nonlinear spectral sum, we will use how much of the **third** integral the diagonal of this compression fails to capture.

Extend $K$ from (324e) by zero on constant columns. Use $\|\cdot\|_F$ for the square root of the integral of the squared kernel or the sum of squares of matrix entries. Both bound operator norm by Cauchy–Schwarz. For a kernel this is also the square root of the sum of squared norms of the images of any complete orthonormal basis. Apply the orthogonal expansion to the second variable for almost every first variable and integrate its increasing sum of squares. Consequently orthogonal projection on either side is a contraction for this norm, by applying the sum to the operator or to its transpose.

Before subtracting column means on both sides, the kernel for $K$ is the column block of the inverse minus identity in the sum system of (63). Indeed, in that system the equations for right side $(0,b,0)$ have score block $I$ with coupling $R$ from (324d) or its negative according to the sign convention. Solving the score equation and substituting removes $RR^*$ from the other two blocks. The remaining system is exactly $M$, including its gauge. Column inputs have no component in the parity difference. Thus we may use the trial from Section C.2 with error $\kappa$ of (C.7) in each unweighted kernel entry. Projecting off constants on both sides keeps the error at most $\kappa$ in $\|\cdot\|_F$, and at most $4\kappa$ pointwise by subtracting the two means and adding the overall mean.

For clarity, the signed column coordinates have indices $i=0,1$ and $0<t<1$. At $y_i=(i+t/2)/2$ they take a function $b$ to
$$
            \frac{b(y_i)\pm b(1-y_i)}{2\sqrt2}.
$$
This is an orthogonal change of variables by $dy_i=dt/4$ and the identity for the sum of squared sum and difference. It is onto by taking sums and differences back. Simultaneous reflection preserves the kernels, so the positive and negative signs act separately. Multiplying by the weights gives exactly the entries in (66), as both column weights there are $1/4$. Take the entries with indices 1 and 2 counting from 0 in `full1` and `full-1` of `data/green.json`. For $t>w$ use the transpose at $w,t$. For the positive sign only, project off $(1,1)/\sqrt2$. If $P$ is the block before this step and $r_i(t)=\sum_j\int P_{ij}(t,w)\,dw$, the centered entry is
$$
 P_{ij}(t,w)-\tfrac12(r_i(t)+r_j(w))
                         +\tfrac14\sum_l\int r_l .
$$
This follows by multiplication by the orthogonal projection on both sides. Write $\widehat K$ for the combined trial including this step. Its entries are polynomials of degree at most 27 on each triangle, since forming the row integrals of the degree-26 entries raises the degree by at most one.

**PROVED · Three traces.** Let $T_r=\sum_i\lambda_i^r$ for $1\le r\le3$. Use the diagonal integral for $T_1$, the squared kernel integral for $T_2$ and the cyclic triple integral for $T_3$. For the first, the physical kernel is continuous by Section C.2 and centering. The sum of the diagonal entries on normalized indicators of a uniform partition tends to the diagonal integral. Indeed each term integrates a row average on the same bin as its first argument and the error vanishes by uniform continuity. By expansion in the eigenbasis this sum equals $\sum_i\lambda_i\|P_m e_i\|_2^2$, with $P_m$ bin averaging on $m$ intervals. For each $i$ the norm tends to 1, by continuous approximation as in (324n) and contraction. The summable tail proves the trace formula. The second trace follows directly from the norm identity above. The third is the kernel inner product of $K$ and $K^2$, by using the same orthogonal expansions and integrating products. Composition gives the stated triple integral by boundedness. These formulas carry over to the signed coordinates. In particular the signed diagonal sum integrates to the physical one because the two signs cancel the two cross terms in each pair of reflected arguments. Either one-sided value may be used for the trial diagonal, since the entry error covers the corresponding limits.

Write $\widehat T_r$ for the same integrals using $\widehat K$. The computation checks $\|\widehat K\|_F<1/2-\kappa$, so $\|K\|_F<1/2$. The respective absolute errors are at most
$$
                     4\kappa,\qquad\kappa,\qquad 3\kappa/4 .
$$
For the last two, change one factor at a time and bound a cyclic product integral by the product of the norms. For two factors this is Cauchy–Schwarz. For three, the integrated product of two kernels has norm bounded by the product of their norms, by applying Cauchy–Schwarz in the intermediate variable before integrating the square.

Here are details of the exact integrals in `code/law_projection.py`. The diagonal uses $1/(a+b+1)$ for $t^a w^b$. For the square use twice the integral on $t<w$ with divisor $(a+1)(a+b+2)$ for a product monomial of exponents $a,b$. For the cube take six times the integral on $t<w<z$ and sum over types $i,j,l$ in each sign. The integrand is
$\widehat K_{ij}(t,w)\widehat K_{jl}(w,z)\widehat K_{il}(t,z)$.
The factor six follows from renaming the three integration variables and types, using transpose symmetry for reversed ordered pairs. In the product of the first two entries replace $w^d$ by $(z^{d+1}-t^{d+1})/(d+1)$, multiply by the third entry and integrate over $t<z$ by the preceding divisor rule. All divisions are rational.

**PROVED · Constructing the matrix.** Within each sign split $[0,1]$ into $m=64$ equal bins for each of its two types. On bin $a$ counting from 0 use the four normalized functions
$$
          \sqrt{m(2l+1)}\,J_l^{(0)}(mt-a),\qquad l=0,1,2,3 ,
$$
zero elsewhere. These are orthonormal by (C.5). For a monomial $t^p w^q$ on bins $a<b$ its entry at degrees $l,j$ is
$$
 \frac{\sqrt{(2l+1)(2j+1)}}{m^{1+p+q}}\,
       I_l(p,a) I_j(q,b),\qquad
 I_l(p,a)=\sum_{k=l}^p\binom pk a^{p-k}
                         \frac{k!^2}{(k-l)!(k+l+1)!}.
$$
Substitute $t=(a+x)/m$ and $w=(b+y)/m$, expand the powers and use (C.5). On a common bin the same substitution gives the triangle $x<y$. Multiply both shifted powers by the corresponding Legendre polynomials and use the same triangle divisor rule as for the squared norm, adding the transposed term for $x>y$. Entries on bins $a>b$ follow by transposition. This constructs a compression of dimension $N=512$ per sign.

Put $S=2^{60}$. The rational integrals excluding the square-root factor are checked to have magnitude below 4. Truncate the root at scale $2^{96}$ by integer square root, multiply and round to the nearest multiple of $1/S$. Thus each entry of the symmetric matrix $A$ so obtained has error at most $4/2^{96}+1/(2S)<1/S$. The matrix error in $\|\cdot\|_F$ is at most $N/S$.

**PROVED · Checking the diagonal.** Per sign take a trial orthogonal matrix $V$ and a diagonal $\Lambda$ of trial eigenvalues $\nu_i\in[0,1/2]$, all at scale $S$. The eigenvalue routine need have no accuracy guarantee. Compute upper bounds by integer products, sums of squares and upward square roots,
$$
          \delta\ge\|V^\top V-I\|_F,\qquad
          r\ge\|AV-V\Lambda\|_F .
$$
Check $\delta<10^{-9}$. Set $B=(V^\top V)^{1/2}$ using positive roots of its eigenvalues, and $W=VB^{-1}$, which is orthogonal. This use of diagonalization for real symmetric matrices follows by maximizing and minimizing their quadratic forms on the unit sphere, obtaining an eigenvector by differentiating in perpendicular directions and inducting on the orthogonal complement. The scalar inequality $|\sqrt x-1|\le|x-1|$ gives $\|B-I\|_F\le\delta$ and $\|B^{-1}-I\|\le\delta/(1-\delta)$. We have
$$
 W^\top A W-\Lambda=
 \big[ W^\top(AV-V\Lambda)+B\Lambda-\Lambda B\big]B^{-1}.
$$
Here $\|B\Lambda-\Lambda B\|_F\le\delta$ by replacing $B$ by $B-I$ and using $\|\Lambda\|\le1/2$. Its diagonal is zero. Thus for the diagonal contribution from this commutator replace the last $B^{-1}$ by $B^{-1}-I$. The Euclidean diagonal error is at most $(r+\delta^2)/(1-\delta)$, and the full matrix error in the larger norm $\|\cdot\|_F$ is at most $(r+\delta)/(1-\delta)$. The product inequalities used here follow by summing the squared norms on basis vectors, transposing first when appropriate.

Let $w_i$ be the resulting orthonormal functions from the columns of $W$ for both signs, and $\alpha_i=\langle w_i,K w_i\rangle$. Consequently
$$
 \begin{aligned}
 \|(\alpha_i-\nu_i)_i\|_2
     &\le\varepsilon
        =\kappa+\sum_{\pm}\left(\frac{r+\delta^2}{1-\delta}
                                                  +\frac NS\right),\\
 D_3&=\widehat T_3+\kappa-\sum_i\nu_i^3+3\varepsilon .
 \end{aligned}
\tag{324x}
$$
The second line defines the bound we will use. With the checked $\varepsilon<10^{-12}$ and $\delta<10^{-9}$, the corresponding full matrix bound using $r+\delta$ is less than $10^{-6}$. In descending order, therefore, $\lambda_j\ge\nu_j-10^{-6}$ for $1\le j\le1024$. Indeed the span of the first $j$ trial columns in this order contains a unit vector perpendicular to the first $j-1$ true eigenvectors by dimension. Its true quadratic form is at most $\lambda_j$ and at least $\nu_j-10^{-6}$ by the matrix bound. The extra constant eigenvector of eigenvalue zero causes no problem in the upper bound.

**NUMERICAL · Results of the rational checks.** The lists at scale $S$ are `data/law.json`. The generator and a second check against these lists gave `data/law-projection.txt` and `data/law-projection-check.txt`. The rounded inputs in `data/law.bounds.json` are checked by the latter run. In particular $\varepsilon\le5\cdot10^{-15}$ and $D_3\le1.6\cdot10^{-14}$. Here are the three stored trial integrals, each within $10^{-24}$ of its exact polynomial integral.
$$
 \begin{aligned}
 Q_1&=0.7720809287796853607275487,\\
 Q_2&=0.2005005167858876714549011,\\
 Q_3&=0.0691181269475602261968307 .
 \end{aligned}
$$
The largest trial eigenvalues are approximately $0.39187834,0.20584325,0.05812721$. The loss $Q_2-\sum\nu_i^2$ exceeds $2\cdot10^{-10}$. It is much larger than the allowance from the cubes.

### 38.19. A comparison using the cubic trace

**PROVED · The error of a spectral sum.** Suppose $h$ is a twice continuously differentiable complex-valued function on $[0,1/2]$ with $h(0)=h'(0)=0$ and $|h''(x)|\le L x$. Then
$$
        \left|\sum_i h(\lambda_i)-\sum_j h(\nu_j)\right|
                                     \le L D_3/6 .
\tag{324y}
$$
In using this formula we may replace $D_3$ by its stored upper bound. To prove it, include the normalized constant with eigenvalue 0 in the true eigenbasis. For a fixed trial column $w_j$ let the weights $p_{ij}$ be its squared inner products with that basis. They sum to one over $i$ and $\sum_i p_{ij}\lambda_i=\alpha_j$. For each $i$ the sum over $j$ is at most one by orthogonality. The integral form of the Taylor remainder gives, for $u,v\ge0$ in this interval,
$$
 |h(u)-h(v)-h'(v)(u-v)|
 \le L\left|\int_v^u (u-t)t\,dt\right|
 =\frac L6\big[u^3-v^3-3v^2(u-v)\big].
$$
Take $u=\lambda_i,v=\alpha_j$, weight and sum first over $i$, so the linear terms vanish. For each remaining weight $1-\sum_j p_{ij}$ take $v=0$. Summing over everything yields the bound $L(T_3-\sum\alpha_j^3)/6$ when comparing the true list to $\alpha$. All sums converge absolutely by the cubic bound at zero and summability.

Moreover $|h'(t)|\le L t^2/2$, so the second comparison costs at most $(L/6)\sum_j|\alpha_j^3-\nu_j^3|$. By (324x),
$$
 \sum_j|\alpha_j^3-\nu_j^3|
    \le 3\varepsilon \sum_j(\alpha_j^2+\nu_j^2)
    \le 3\varepsilon/2 .
$$
Indeed the first sum of squares is at most $T_2<1/4$ by Cauchy–Schwarz with the weights just used. The second is checked below $1/4$. Allow the same error again when replacing $\sum\alpha_j^3$ in the first bound by $\sum\nu_j^3$. This proves (324y).

**PROVED · Correcting the linear and quadratic terms.** In the following calculation let $d_r=Q_r-\sum_j\nu_j^r$. We have $|Q_1-T_1|<4\cdot10^{-17}$ and $|Q_2-T_2|<10^{-17}$ by Section 38.18. In the sums for $2a$ and $\sum_i\mu_i$ apply (324y) respectively to
$$
 \log(1+x)-x+x^2/2,\qquad x/(1+x)-x+x^2 .
$$
They permit $L=2,6$ since $1-(1+x)^{-l}\le lx$ for $x\ge0$ by integration of the derivative bound. Thus the trial sums for $a,\sum_i\mu_i$ are
$$
 \frac12\left(\sum_j\log(1+\nu_j)+d_1-d_2/2\right),
 \qquad \sum_j\frac{\nu_j}{1+\nu_j}+d_1-d_2 .
$$
Use errors $D_3/6+10^{-16}$ and $D_3+10^{-16}$ respectively, which leave more than $10^{-18}$ for arithmetic in each. Use (324p) and the enclosure for $C$ of Section 15 for $h=\log C_0=(\log C+a)/2$. The other quantities in (324u) now follow except the second moment, which will use the next comparison.

**PROVED · Complex powers of the likelihood.** Write $\mathcal R=B_0e^{-Q/2}$. For $s=3+\mathrm i j/3$ with $j$ an integer, and also for $s=2$, use
$$
 \begin{aligned}
 f_s(x)&=s\log(1+x)-\log(1+sx),\\
 M_s&=\mathbb E\mathcal R^s=\exp\left(\tfrac12\sum_i f_s(\lambda_i)\right),\\
 L_s&=\tfrac12\sum_j f_s(\nu_j)+\tfrac14s(s-1)d_2 .
 \end{aligned}
$$
The index in the last sum ranges over the trial list. Use the logarithm with argument in $(-\pi/2,\pi/2)$ for the right half-plane. The Gaussian formula follows as in (324w), by first absorbing the real part in the Gaussian variance, then applying the characteristic function. Finite products pass to the limit by summability on the right and the integrable constant bound $B_0^{\Re s}$ on the left. Denote the exponent defining $M_s$ by $\ell_s$, without reducing its imaginary part modulo $2\pi$. We claim
$$
 |\ell_s-L_s|\le u_s
    = |s(s-1)|\left(\frac{10^{-17}}4+\frac{(2+3|s|)D_3}{12}\right).
\tag{324z}
$$
Indeed direct differentiation gives
$$
 \frac{f_s''(x)}{s(s-1)}
               =\frac{1-sx^2}{(1+x)^2(1+sx)^2}.
$$
Each reciprocal square has modulus at most one, and differs from one by at most $2x$ and $2|s|x$ respectively by integration of its derivative. The additional term has magnitude at most $|s|x^2\le |s|x$. Subtracting $s(s-1)x^2/2$ from $f_s$ therefore permits $L=|s(s-1)|(2+3|s|)$ in (324y). This and the bound for $Q_2$ prove (324z). At $s=2$ use the trial exponent
$\sum\log(1+\nu_j)-\tfrac12\sum\log(1+2\nu_j)+d_2/2$
with error $4D_3/3+10^{-16}$, again leaving room for arithmetic.

### 38.20. A finite sum for the limiting total variation

**PROVED · Periodizing the positive part.** Put $P=6\pi$, $H(y)=e^{-3y}(e^y-1)_+$ and $s_j=3+\mathrm i j/3$. The sum $\sum_{l\in\mathbb Z} H(y+Pl)$ is continuous and periodic, since on every bounded interval its positive tail is bounded by a geometric series and its negative tail is zero. Its coefficient of $e^{\mathrm i j y/3}$ is
$$
 \frac1P\int_0^\infty(e^{-2t}-e^{-3t})e^{-\mathrm i jt/3}\,dt
                          =\frac1{P s_j(s_j-1)} .
$$
The integral follows by translating the intervals in the coefficient integral and using $e^{\mathrm i jP/3}=1$. These coefficients are absolutely summable. To verify equality to their series, the difference is continuous periodic with every coefficient zero by termwise integration. Convolve with the nonnegative kernel $m^{-1}|\sum_{h=0}^{m-1}e^{\mathrm i ht/3}|^2$ in normalized period measure. The convolution is zero by expansion, and the kernel has integral one by orthogonality. On $\delta\le|t|\le P/2$ for fixed $\delta>0$ the geometric sum bounds it by $4/(m|1-e^{\mathrm i t/3}|^2)$ which tends uniformly to zero there. On the complementary interval uniform continuity bounds the error from translating the difference by at most $\delta$, in the sense of its modulus of continuity. Taking $m$ large and then $\delta$ small gives convergence to the difference itself, proving equality.

Use $y=\log\mathcal R$, which is bounded above by $\log C<1/2<P$, multiply by $e^{3y}$ and take expectations. Absolute summability and boundedness of $\mathcal R$ justify the interchange. All negative translates vanish. Each positive translate contributes between zero and $\mathcal R e^{-2Pl}$ before expectation. By $\mathbb E\mathcal R=1$, the sum
$$
                \frac1P\sum_{j\in\mathbb Z}
                       \frac{M_{s_j}}{s_j(s_j-1)}
$$
exceeds the target (324c) by an amount between zero and
$$
             \frac1{e^{2P}-1}
              \le\left(\sum_{h=0}^{120}\frac{36^h}{h!}-1\right)^{-1}.
$$
This error is one-sided.

**PROVED · Two truncation errors.** Use $J=5400$ and the first $m=24$ trial values in descending order. Put $b_i=\nu_i-10^{-6}$ for $1\le i\le m$. The script checks these are positive and Section 38.18 gives $\lambda_i\ge b_i$. For $j>0$ compare the products for $s_j$ and 3 to obtain
$$
 |M_{s_j}|= M_3\prod_i
   \left(1+\left(\frac{j\lambda_i}{3(1+3\lambda_i)}\right)^2\right)^{-1/4}
 \le (8/5)^2(3/j)^{m/2}\left(\prod_{i\le m}(1/b_i+3)\right)^{1/2}.
$$
Indeed $M_3\le C^2\mathbb E\mathcal R<(8/5)^2$. Bound $1/|s_j(s_j-1)|\le9/j^2$ and $1/P\le1/18$. By conjugacy the negative tail costs the same. Comparison of a decreasing positive power with its integral gives an absolute tail bound
$$
        \frac{2(8/5)^2\,3^{2+m/2}}{18(1+m/2)J^{1+m/2}}
                          \left(\prod_{i\le m}(1/b_i+3)\right)^{1/2}.
$$

For $|j|\le J$, bound $|s_j|,|s_j-1|<1801$ and $2+3|s_j|\le11+|j|$. The script checks $u_{s_j}<1/100$ by these bounds. Integrating the derivative of the exponential along the segment from $L_s$ to $\ell_s$ gives
$|M_s-e^{L_s}|\le e^{\Re L_s}(100/99)u_s$,
using $e^t\le1/(1-t)$ for $0\le t<1$ from the series. Consequently the cost of replacing the retained moments by their trial values is at most
$$
    \frac{100}{99\cdot18}\sum_{|j|\le J} e^{\Re L_{s_j}}
                     \left(\frac{10^{-17}}4+\frac{(11+|j|)D_3}{12}\right).
$$
Here the large factor $|s(s-1)|$ in (324z) has canceled.

**PROVED · Arithmetic of the finite sum.** The following bounds detail the integer calculation in `code/law_distance.py`. Use scale $V=2^{144}$ and unit $u=1/V<5\cdot10^{-44}$ here. A floor at this scale has absolute error at most $u$, also for a negative argument. Except where a floor is specified, products, sums and ratios of integers are exact.

1. For $\arctan x$ and $\tfrac12\log((1+x)/(1-x))$ use the odd series through degree 121, alternating for the first, positive coefficients for the second. These follow by integrating the geometric series for $1/(1\pm x^2)$. For $|x|\le1/2$ the absolute tail is bounded by $2(1/2)^{123}/123$. Floor $x$, floor its square and apply the appropriate sign to the square. The square error is at most $3u$. Form powers successively by multiplying by this signed square and flooring. At step $j$ the error of the signed power of degree $2j+1$ is at most $(1+4j)u$, by induction using magnitude at most one for the multiplier and the exact power. Flooring the division by $2j+1$ adds at most $u$. The total error is below $10^{-37}$ including the tail. In the calls both the exact and floored inputs have modulus at most $1/2$.
2. Use $\pi=16\arctan(1/5)-4\arctan(1/239)$ and $\log2$ twice the second series at $1/3$. To verify the first identity, doubling the angle of tangent $1/5$ twice gives tangents $5/12$ and $120/119$. Both doubled angles lie in the first quadrant since the preceding tangents lie between zero and one. Subtracting the angle of tangent $1/239$ gives a positive acute angle of tangent one by the subtraction formula. The error in $\pi$ is at most $2\cdot10^{-36}$. For $\log z$ divide $z\ge1$ by a power of two into $[1,2)$, checking that the exponent is at most 24. Apply twice the second series to $(z'-1)/(z'+1)$ for the reduced $z'$ and add back the exponent times $\log 2$. For the argument of $x+\mathrm i y$ with $x>0,y\ge0$ use the reciprocal and subtraction from $\pi/2$ if $y>x$. At ratio $t\in(1/2,1]$ use $\pi/4+\arctan((t-1)/(t+1))$ by the addition formula, and otherwise use the first series directly. Each logarithm and argument has absolute error below $10^{-34}$, allowing also the floors of the angle constants.
3. Compute the real and imaginary parts of $\log(1+s\nu)$ as half the log of the squared modulus and the argument. For $\nu\le2^{-14}$ and $|s|<1801$ use instead the complex series through degree 36, since $|s\nu|<1/8$. Integrating the finite geometric expansion of $(1+z)^{-1}$ along the segment from zero gives the same series with absolute remainder at most $(1/8)^{37}/(37(1-1/8))$. Sum the powers of the small $\nu$ exactly before multiplying by $(-1)^{d-1}s^d/d$ at degree $d$ and flooring each component. For $s=3+\mathrm i j/3$ use integer powers of $9+\mathrm i j$ with denominator $3^d$. The log of the positive real $1+\nu$ always uses the preceding real formula. For $L_s$ the error in either component is below $10^{-26}$. In detail there are at most 1024 terms with individual logarithm errors below $10^{-34}$ and multiplier at most 1801, at most 1024 of the small-factor tails, and fewer than 200 final component floors including the powers and the $d_2$ correction. The same bound applies to the three real trial sums of Section 38.19, where the rational fraction for each $\nu/(1+\nu)$ is simply floored.
4. For the real exponential the script checks the scaled input is in $[-128,4]$. Divide by 256, floor, evaluate the Taylor polynomial of degree 40 and square eight times. For the reduced argument of magnitude at most $1/2$, the tail is at most $2(1/2)^{41}/41!$. Flooring each successive term obtained from the preceding one by multiplying by the reduced argument and dividing by the new index costs at most $2u$ in each term by induction. The initial reduction contributes at most $2u$ by the derivative bound. The error before squaring is therefore below $100u$. Including the eight floors after squaring, the final error is below $10^{-34}$. To see this, propagate each error separately to any subsequent stage by a power $p\le256$. The exact intermediate whose $p$th power is needed is at most $e^{4/p}$. While errors stay below $10^{-30}$ the derivative bound for raising to this power is at most $256 e^5$, since $(e^{4/p}+10^{-30})^p\le e^{4+p10^{-30}}$. The total bound $108u\cdot256\cdot3^5<10^{-34}$ precludes a first violation. For the real outputs obtained by exponentiating a center of absolute value below 1 with radius below $1/1000$, allow three times the radius and $10^{-28}$ for calculation. The derivative is below 3 there since $e<11/4$ by summing through degree four and bounding the remaining series by $(1/120)/(1-1/6)$, and $e^{1/1000}\le1000/999$.
5. For the sine and cosine check the input has magnitude at most 2000, reduce by multiples of the computed $2\pi$ into the symmetric interval and use the powers through degree 80. At most 334 periods are removed since the computed $\pi$ exceeds 3. The reduction error is below $10^{-31}$. At the reduced magnitude below 4 each floor in the successive terms contributes at most $u\sum_{h\ge0}4^h/h!<81u$ to the sum, because the product of the next $h$ divisors is at least $h!$. The tail is below $2\cdot4^{81}/81!$. The total error in either function at the input is below $10^{-30}$.
6. For the frequency $j$ form $g=54-j^2$ and $h=15j$. Then $s_j(s_j-1)=(g+\mathrm i h)/9$. For $L=x+\mathrm i y$ the retained real term before division by $P$ is
   $9e^x(g\cos y+h\sin y)/(g^2+h^2)$.
   Use the floor at scale $V$ and double for $j>0$. The real and imaginary errors from step 3 and the derivative bounds in steps 4 and 5 give an absolute error below $10^{-22}$ per term before doubling. Indeed the exponential derivative is below $3^5$ even after the $10^{-26}$ perturbation, the trigonometric derivatives are at most one, and $|1/(s_j(s_j-1))|\le1/6$. The same $10^{-22}$ suffices for an amplitude used in the projection allowance, whose coefficient is below one. For the final normalization, replacing $\pi$ by its scaled value in $1/(6\pi)$ costs less than $10^{-35}$ in the multiplier, on a sum bounded by $10801\cdot3^5$. Thus $10^{-18}$ covers both the whole sum and computation of the projection allowance together. The frequency tail uses an integer square root rounded upwards and the bound for the translates uses an exact positive rational sum.

**NUMERICAL · Enclosures.** The run `data/law-distance.txt` gave a partial sum $0.09855122267589639920$ truncated to 20 places. The projection, frequency tail and positive translates cost respectively less than $5.485\cdot10^{-13}$, $1.273\cdot10^{-15}$ and $2.320\cdot10^{-16}$. Applying the proved error allowances, the enclosures from this run include the following.

| Limit | Lower | Upper |
|:--|--:|--:|
| Total variation | 0.098551222675346418 | 0.098551222676446148 |
| $B_0$ | 1.41197691862013491 | 1.41197691862015152 |
| $C_0$ | 1.49470167242291498 | 1.49470167242292390 |
| $\mathbb E R_k^2$ | 1.05988762654055229 | 1.05988762654068090 |
| $\mathbb E_{\mathbb V}\log R_k$ | 0.03386329248881497 | 0.03386329248883661 |
| $\mathbb E(-\log R_k)$ | 0.04104967203869721 | 0.04104967203870296 |
| $\operatorname{Var}(X_k+U)$ | 0.02506256459823595 | 0.02506256459823597 |

**PROVED · Stress test.** An error bound on the diagonal of a compression need not bound its eigenvalue errors. Formula (324y) only uses diagonal entries, with their exact weights in the true eigenbasis. For the large frequencies we use the separate full matrix bound before inferring any lower bound on individual eigenvalues. Also the trace of a kernel need not be controlled by its squared integral. Here the diagonal integral has its own pointwise error from Section C.2. In particular, allowing the small eigenvalues to vanish without replacing the first two Taylor terms would omit contributions that our error bound does not cover.
