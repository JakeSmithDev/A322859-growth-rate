## 8. An estimate for complex permanents

**CITED · Background.** [Divoux and Wang, Proposition 3.1](https://arxiv.org/pdf/2610.23755#page=8) give a determinant approximation for real doubly stochastic matrices with bounded scaled entries and an operator norm gap. Their proof in Section 3 motivates the polynomial estimate below. We need complex entries. We prove the needed version here.

**PROVED · Notation.** From now on use ordinary Euclidean norms on vectors. Write $\|W\|$ for the induced operator norm, $\|W\|_F^2=\sum |W_{ij}|^2$ for the squared Frobenius norm, $W^\top$ for transpose without conjugation, and $W^*$ for conjugate transpose. Let $J_n$ have every entry $1/n$. Put
$$
 {\cal P}(W)=\frac{n^n}{n!}\operatorname{per}(W),\qquad
 \operatorname{per}(W)=\sum_{\pi}\prod_i W_{i,\pi(i)} .
$$
We use $|\operatorname{tr}(AC)|\le\|A\|_F\|C\|_F$ by entrywise Cauchy–Schwarz, and $\|AC\|_F\le\|A\|\|C\|_F$ by summing squared column norms, also with the two norms interchanged by transposition.

**PROVED · Complex permanent lemma.** Let the complex matrix $W$ have every row and column sum 1, and let $B=W-J_n$ satisfy $|B_{ij}|\le M/n$ and $\|B\|\le b<1$. With $M,b$ fixed,
$$
 {\cal P}(W)=
 \exp\left(\frac12\sum_{m\ge1}
           \frac{\operatorname{tr}((B^\top B)^m)}{m}\right)+o(1)
\tag{28}
$$
uniformly. The series is bounded in modulus by a constant since $|\operatorname{tr}((B^\top B)^m)|\le M^2 b^{2m-2}$. The exponential fixes the branch of $\det(I-B^\top B)^{-1/2}$. To check this for a complex matrix $T=B^\top B$, take $0\le t\le1$. The geometric inverse series converges since $\|T\|\le b^2<1$. Factoring $I-tT$ out of $I-(t+h)T$ and using $\det(I+hL)=1+h\operatorname{tr}L+O(h^2)$ from the permutation expansion gives $(\det(I-tT))'/\det(I-tT)=-\sum_{j\ge0}t^j\operatorname{tr}T^{j+1}$. The product of this determinant and $\exp(\sum_{m\ge1}t^m\operatorname{tr}(T^m)/m)$ has zero derivative and value 1 at zero, proving the branch assertion.

### 8.1. A polynomial and its tails

**PROVED.** Let $r_k$ be the sum of the permanents of all $k$ by $k$ submatrices of $B$, with $r_0=1$. In expanding $\operatorname{per}(J_n+B)$, a choice of $k$ entries from $B$ leaves $(n-k)!$ bijections with weight $n^{-(n-k)}$. Thus, writing $(n)_k=n!/(n-k)!$,
$$
 {\cal P}(W)=\sum_{k=0}^n\frac{n^k}{(n)_k}r_k,\qquad
 R(z)=\sum_{k=0}^n r_k z^k .
$$

Take a singular value decomposition $B=U\Sigma V^*$ retaining positive singular values $\sigma_j$. Such a decomposition is obtained by diagonalizing $B^*B$ in an orthonormal basis, taking $\sigma_j$ to be the positive square roots of its positive eigenvalues and setting $U_j=BV_j/\sigma_j$. For clarity, an orthonormal eigenbasis for a Hermitian matrix follows by maximizing its real quadratic form on the unit sphere. Varying a maximizing vector in each orthogonal direction and its multiple by the imaginary unit forces the image to be parallel to that vector. Its orthogonal complement is invariant and induction finishes the construction. Zero row and column sums of $B$ imply the nonzero singular vectors on either side are orthogonal to the all-ones vector.

Let $w_j$ be independent complex variables with density $e^{-|w|^2}/\pi$ on the plane. Polar integration gives $\mathbb E w_j^a\overline{w_j}^{\,b}=0$ for $a\ne b$ by the angular integral, and $a!$ for $a=b$ by integrating $t^ae^{-t}$ on $[0,\infty)$ by parts. Define
$$
 X=U\Sigma^{1/2}w,\qquad Y=\overline V\Sigma^{1/2}\overline w,
 \qquad S=\sum_j\sigma_j|w_j|^2.
$$
Then $\sum_iX_i=\sum_iY_i=0$ and $\|X\|_2^2=\|Y\|_2^2=S$. By the moment formula, in formal variables $a,b'$ the expectation of $\exp(a^\top X+(b')^\top Y)$ is $\exp(a^\top B b')$. Indeed, expanding the exponential for a single $w_j$ gives $\mathbb E\exp(u w_j+v\overline w_j)=\sum_l (uv)^l/l!$. Comparing coefficients of products of distinct variables shows that selecting equal numbers of $X$ and $Y$ coordinates gives the corresponding permanent in expectation, while unequal numbers give zero. Consequently
$$
 R(z)=\mathbb E\prod_i(1+\sqrt z\,X_i)\prod_j(1+\sqrt z\,Y_j).
$$
The choice of square root is immaterial. The arithmetic–geometric mean inequality applied to $|1+\sqrt z X_i|^2$ and then to the $Y$ factors bounds the product in modulus by $(1+|z|S/n)^n$. Here the linear terms cancel in each sum. Hence for any fixed $R_0>1$ with $R_0 b<1$,
$$
 \sup_{|z|\le R_0}|R(z)|\le \mathbb E e^{R_0 S}
   =\prod_j(1-R_0\sigma_j)^{-1}\le \exp(C\sqrt n).
\tag{29}
$$
Indeed $|w_j|^2$ has exponential density and $\sum\sigma_j\le\sqrt n\,\|B\|_F\le M\sqrt n$. We used $-\log(1-t)\le t/(1-t)$.

For a bound on large $k$ let $e_k(X)$ be the coefficient of $t^k$ in $\prod(1+tX_i)$. Bounding a coefficient by the maximum on $|t|=s$ times $s^{-k}$ follows by integrating against $e^{-ik\theta}$ there. As above,
$$
 |e_k(X)e_k(Y)|\le s^{-2k}(1+s^2 S/n)^n .
$$
Set $s^2 S/n=k/(n-k)$ when $0<k<n$ and $S>0$. The limiting cases $k=n$ or $S=0$ follow by letting $s$ tend to infinity. This bounds the right side, after optimizing, by $(S/n)^k e^{n\mathcal H(k/n)}$, where $\mathcal H(t)=-t\log t-(1-t)\log(1-t)$. The binomial probability at $k$ with success probability $k/n$ is a maximum since the consecutive probability ratio from $j$ to $j+1$ is $(n-j)k/((j+1)(n-k))$. It is at least $1/(n+1)$, so $e^{n\mathcal H(k/n)}\le(n+1)\binom nk$.

Let $h_k(\sigma)=\sum_{\sum j_i=k}\prod_i\sigma_i^{j_i}$, summing over nonnegative exponents. The multinomial expansion gives $\mathbb E S^k=k!h_k(\sigma)$. Since $r_k=\mathbb E e_k(X)e_k(Y)$, it follows that for any $b<b'<1$,
$$
 \frac{n^k}{(n)_k}|r_k|
 \le(n+1)h_k(\sigma)
 \le(n+1)(b')^k\prod_i(1-\sigma_i/b')^{-1}
 \le(n+1)(b')^k e^{C_{b'}\sqrt n}.
\tag{30}
$$
This tail estimate includes the factorial normalization, which a bound on $R$ alone would miss.

### 8.2. Uniform approximation near $z=1$

**PROVED.** We give the details of the cancellation in $R$. For a complex symmetric matrix $M_0$ define the formal moment operation $\mathcal G_{M_0}$ on polynomials by
$$
 \mathcal G_{M_0}e^{u^\top x}=\exp(u^\top M_0u/2).
$$
Comparison of coefficients shows that a moment of odd degree is zero and a moment of degree $2l$ is the sum over pairings of the $2l$ positions of the products of the corresponding $l$ entries of $M_0$. In fact each unordered pairing occurs $2^l l!$ times in the ordered expansion, canceling the denominator. For matrices of order $O(z)$ entrywise this rule applies coefficient by coefficient to formal series in $x$, because only degrees at most $2j$ affect $z^j$.

Let
$$
 K=\begin{pmatrix}0&B\\ B^\top&0\end{pmatrix},\qquad
 \Gamma(z)=zK(I+zK)^{-1},\qquad
 r(x)=(1+x)e^{-x+x^2/2}.
$$
The complex Gaussian identity shows $R(z)=\mathcal G_{zK}\prod_{a=1}^{2n}(1+x_a)$. Inserting $e^{-\sum x_a}$ in this moment leaves it unchanged because $K{\bf1}=0$ and replacing $u$ by $u-{\bf1}$ leaves $u^\top K u$ unchanged. Completing the quadratic term gives
$$
 R(z)=D(z)\,\mathcal G_{\Gamma(z)}\prod_{a=1}^{2n}r(x_a),
 \qquad
 D(z)=\exp\left(\tfrac12\sum_{m\ge1}
      \frac{z^{2m}\operatorname{tr}((B^\top B)^m)}m\right).
\tag{31}
$$

To verify the quadratic identity formally, apply $\mathcal G_{zK}$ to $\exp(u^\top x-t x^\top x/2)$. The result solves $\partial_t F=-\tfrac12\sum_a\partial_{u_a}^2F$ with value $\exp(z u^\top Ku/2)$ at zero, hence is determined recursively in powers of $t$. Put $C_t=zK(I+tzK)^{-1}$. The expression
$$
 \exp\left(-\tfrac12\operatorname{tr}\log(I+tzK)+\tfrac12 u^\top C_t u\right)
$$
has the same initial value and derivative $-\tfrac12(\operatorname{tr} C_t+u^\top C_t^2u)$ times itself, exactly the required equation. Here the log denotes its power series and $C_t'=-C_t^2$. At each order of $z$ the dependence on $t$ is polynomial, so set $t=1$ and compare coefficients in $u$. The odd traces of $K$ vanish and $\operatorname{tr}K^{2m}=2\operatorname{tr}((B^\top B)^m)$. Applying the resulting identity with $\prod r(x_a)$ proves (31).

We next justify using this formal identity at the required scale. Fix $1<R_1<R_0$ as in (29). On $|z|\le R_0$, $D(z)$ and its reciprocal are uniformly bounded by the trace estimate in (28). Each entry of $\Gamma(z)$ is bounded by $C/n$ there. Indeed $K$ has entries at most $M/n$ and for $l\ge2$, entries of $K^l$ are bounded by $(M^2/n)b^{l-2}$ by taking a row and column in Euclidean norm and the middle factors in operator norm. Now sum the inverse series.

The constant term of $r$ is 1 and its next two coefficients vanish. Let $F_l(z)$ be the moment in (31) of the part of the product of total degree $2l$. It vanishes to order at least $l$ at zero. For $l\ge1$ at most $2l/3$ coordinates can occur. On $|z|\le R_0$,
$$
 |F_l(z)|\le C^l\sum_{1\le v\le 2l/3}(l/n)^{l-v}.
\tag{32}
$$
Indeed choose $v$ coordinates in at most $(2en/v)^v$ ways by the factorial bound, and their positive degrees in at most $2^{2l}$ ways by placing separators. The coefficients of $r$ are bounded by an absolute constant since the absolute sum at 1 is bounded by $2e^{3/2}$. There are at most $(2l)^l$ pairings and each contributes at most $(C/n)^l$. Absorb the factor $(l/v)^v\le e^{l/e}$ into the constant, using the maximum of $x\log(1/x)$ on $[0,1]$. This proves (32).

Choose $\kappa>0$ so small that the right side of (32) is summably bounded by $2l\,2^{-l}$ for $l\le\kappa n$ (it suffices that $C\kappa^{1/3}\le1/2$ and $\kappa<1$). For fixed $l\ge1$ it tends to zero. Splitting at a fixed large $l$ and then using the summable tail shows $\sum_{l=1}^{\lfloor\kappa n\rfloor}|F_l(z)|=o(1)$ uniformly. By (31),
$$
 R(z)/D(z)-1-\sum_{l=1}^{\lfloor\kappa n\rfloor}F_l(z)
$$
has a zero of order greater than $\lfloor\kappa n\rfloor$ at zero and is bounded on the outer circle by $\exp(C\sqrt n)$ by (29). Its coefficients are bounded by this number times $R_0^{-j}$ by circle integration. Summing on $|z|\le R_1$ gives $o(1)$ since $(R_1/R_0)^{\kappa n}$ dominates $\exp(C\sqrt n)$. This proves $R(z)=D(z)+o(1)$ uniformly on that disk.

It remains to replace $R(1)$ by the normalized permanent. From the uniform bound on $|z|=R_1$ we have $|r_k|\le C R_1^{-k}$. For $k\le c n$ and fixed small $c>0$ with $(1-c)R_1>1$, $n^k/(n)_k\le(1-c)^{-k}$. Thus the corresponding series tails beyond any fixed large index are uniformly small. For each fixed $k$ the multiplier tends to 1, and for $k>cn$ the normalized tail tends to zero by (30). This proves (28).

**PROVED · Stress test.** The transpose in (28) cannot be replaced by conjugate transpose. The expectation pairs $X$ with $Y$, producing $B$ without conjugating its entries a second time. Absolute values and singular values enter only in the bounds.
