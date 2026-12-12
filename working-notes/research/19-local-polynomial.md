## 19. A finite polynomial for the correction

### 19.1. A high-probability range with small operator norm

**PROVED.** Write $L=\log n$ in this section. Use $O_L(n^{-a})$ for a bound by $C L^C n^{-a}$ for fixed constants, without any dependence of these powers on $n$. In particular $O_L(n^{-3/2})=o(1/n)$. We work on a range $\mathcal A_n$ whose complement has probability smaller than $n^{-k}$ for every fixed $k$ and all sufficiently large $n$ depending on $k$. On it
$$
 d=\|\Delta\|+\|\ell\|_\infty=O_L(n^{-1/2}),\qquad
 \|\ell\|_2=O_L(1).
\tag{88}
$$
The assertion about $\ell$ follows by (36) with threshold $L/\sqrt n$ for each of its entries. To strengthen the operator estimate of (37), sample the continuous vacancy $H(s_k)$ periodically on the $3n$ scores. The endpoint values of the function agree, so adjacent differences including the wrap are $O(1/n)$ by Lipschitz continuity. With the normalized Fourier coefficients of Section 9.3 denoted by $\widehat H(j)$ and $m=3n$, orthogonality gives
$$
 \sum_{j=0}^{m-1}|e^{2\pi\mathrm i j/m}-1|^2|\widehat H(j)|^2=O(n^{-2}).
$$
The absolute factor before squaring is at least $4\min(j,m-j)/m$ by the sine chord on $[0,\pi/2]$. Thus $\sum_j|\widehat H(j)|=O(1)$ by Cauchy–Schwarz with reciprocal nonzero distances from zero, whose squares sum to a bounded quantity by integral comparison. The zero coefficient is bounded by 1.

By (26) replace $\Delta_{ij}$ by $A(x_i)B(y_j)H(s_{2j-i})\xi_{2j-i}/n$ at Frobenius cost $O(1/n)$. Each Fourier mode of $H$ inserts two diagonal matrices of unit phases into the circulant restriction of Section 9.2. The other two diagonal multipliers $A,B$ are bounded and there is a factor $1/n$. Hence the Fourier absolute-sum bound and (36) applied to each circulant eigenvalue with threshold $\sqrt n L$ prove (88). In each case the failure probability is at most $O(n)e^{-cL^2}$.

We will also impose
$$
 \left|\sum_{ij}p_{ij}^2(\xi_{2j-i}^2+1)\right|
 +\left|\operatorname{tr}((R_0-I)\mathcal B(\Delta))\right|
        \le 2 L/\sqrt n .
\tag{89}
$$
Both sums group into $3n$ independent centered terms with coefficients of size $O(1/n)$ by Section 18.2. Use (13) on their real and imaginary parts with bounds $O(1/n)$ to get the same type of failure estimate. Take $\mathcal A_n$ to impose all these restrictions.

In expectations of $e^{-\mu}\mathcal P(Z)$, the complement of $\mathcal A_n$ contributes $o(1/n)$. On $d>\delta$ use (39) and the exponential probability from (37) as in (40), which give exponential decay. On $d\le\delta$ use the uniform moment of order $p>1$ established after (45) and Hölder's inequality. We may likewise omit or restore $\mathcal A_n$ with this error for $e^{-\xi^\top D\xi/2}$ times any expression bounded globally by a fixed power of $n$, using (45) and the faster-than-polynomial failure probability.

### 19.2. Fourth order at the stationary point

**PROVED.** Use $w$ for the scaling vector of Section 10.1 and set
$$
 t_{ij}(v)=v_i+v_{n+j},\qquad w_1=-Q\ell,\qquad
 t_{ij}=t_{ij}(w_1).
$$
Use row and column indices in separate blocks, both starting at zero. For a cell write $s=2j-i$, and write $a\sim(i,j)$ if $a$ is one of its two block indices. Define
$$
 b_a=\sum_{(i,j):\,a\sim(i,j)}p_{ij}
             (\xi_s t_{ij}+t_{ij}^2/2),\qquad
 w_2=-Q b,\qquad t'_{ij}=t_{ij}(w_2).
$$
The vector $b$ belongs to $\mathcal U$ because each cell contributes the same amount to both blocks. Define the two polynomials
$$
\begin{aligned}
 U_3&=\sum_{ij}p_{ij}(\xi_s t_{ij}^2/2+t_{ij}^3/6),\\
 U_4&=-b^\top Q b/2+
       \sum_{ij}p_{ij}(\xi_s t_{ij}^3/6+t_{ij}^4/24).
\end{aligned}
$$
On $\mathcal A_n$,
$$
 -\sum_a w_a-\mu
  =-\xi^\top D\xi/2+U_3+U_4+O_L(n^{-3/2}).
\tag{90}
$$

Here are the norm and remainder details. We have $\|w_1\|_\infty,\|w\|_\infty=O_L(n^{-1/2})$ by the sup inverse bounds and (41), and both Euclidean norms are $O_L(1)$. Write $J_1=J_0-H=\operatorname{diag}(\ell)+\mathcal B(\Delta)$, of norm $O_L(n^{-1/2})$. The part of $b$ linear in $t$ is $J_1 w_1$. The remaining part has each coordinate $O_L(1/n)$ by the unit sums of $P$, so $\|b\|_2,\|w_2\|_2=O_L(n^{-1/2})$.

For vectors $v=(u,z')$ of these same sup and Euclidean bounds, the vector with coordinates $\sum_{a\sim(i,j)}\Delta_{ij}t_{ij}(v)^2$ has Euclidean norm $O_L(1/n)$. In the row block it is
$$
 \operatorname{diag}(u)^2\Delta\mathbf1+
 2\operatorname{diag}(u)\Delta z'+\Delta((z')^2),
$$
where the square of a vector is componentwise. Bound the first term by $\|u\|_\infty^2\|\ell\|_2$, the next by $2\|u\|_\infty\|\Delta\|\|z'\|_2$, and the last by $\|\Delta\|\|z'\|_\infty\|z'\|_2$. Interchanging the blocks and transposing $\Delta$ proves the column estimate. The analogous cubic vector with $\Delta$ has norm $O_L(n^{-3/2})$ by expanding the cube and using one more sup norm factor. In detail its row terms have the form $\binom3j\operatorname{diag}(u)^{3-j}\Delta((z')^j)$ for $j=0,\ldots,3$, with the all-ones vector at $j=0$. For the corresponding vectors with $P$ in place of $\Delta$, powers $k\ge1$ have norm $O_L(n^{(1-k)/2})$ from the coordinate bound and $2n$ coordinates. The absolute exponential Taylor remainder from degree $k$ onward with $Z$ has the same bound, by $|Z_{ij}|=2p_{ij}$ and $|t_{ij}(v)|=O_L(n^{-1/2})$.

Let $\mathcal L$ be the scalar function of Section 10.1 with gradient $F$. The preceding estimates give $\|F(w_1)-b\|_2=O_L(1/n)$, since $\ell+Hw_1=0$. Along the segment joining $w_1$ to $w$, the derivative of $F$ differs from $H$ in norm by $O_L(n^{-1/2})$ using Section 10.1. Also $\|w-w_1\|_2=O_L(n^{-1/2})$ by (41). Integrating this derivative and using $F(w)=0$ gives
$$
 \|w-w_1-w_2\|_2=O_L(1/n).
\tag{91}
$$

Evaluate $\mathcal L(w_1)-\mathcal L(0)$ by expanding the exponential. The linear and deterministic quadratic terms give $-\xi^\top D\xi/2$ by $Hw_1=-\ell$. The next terms are exactly $U_3$ and the cell sum in $U_4$. The omitted fourth-power sum with $\Delta$ is $O_L(n^{-3/2})$ by taking the bilinear product of $w_1$ with the cubic vector for $\Delta$ just bounded. In fact, summing $w_{1,a}$ over the two indices incident to a cell gives exactly $t_{ij}$. Powers at least five cost $O_L(n^{-3/2})$ by the bound on each entry and $\sum p_{ij}=n$. The increment from $w_1$ to $w$ is
$$
 b^\top w_2+w_2^\top H w_2/2+O_L(n^{-3/2})
       =-b^\top Qb/2+O_L(n^{-3/2}).
$$
For this use (91), the gradient estimate at $w_1$, the Hessian estimate on the segment and $\|b\|_2,\|w_2\|_2=O_L(n^{-1/2})$. Finally $\mathcal L(w)-\mathcal L(0)=-\sum w_a-\mu$. This proves (90), with $U_3=O_L(n^{-1/2})$ and $U_4=O_L(n^{-1})$. In the first bound use $w_1^\top J_1 w_1$ for the quadratic sum with $\Delta$. In the second, use the product of $w_1$ with the quadratic vector for $\Delta$ for the cubic sum.

### 19.3. Expanding the determinant of the scaled complex matrix

**PROVED.** Set
$$
\begin{aligned}
 X&=\mathcal B(\Delta),\\
 X'&=\mathcal B\left(\left[
       p_{ij}\{\xi_s+(1+\xi_s)(t_{ij}+t'_{ij}+t_{ij}^2/2)\}
                       \right]_{ij}\right),\\
 T&=\|P\|_F^2/2+
        \frac12\sum_{j=1}^4\frac{(-1)^j}j
                     \operatorname{tr}((R_0 X')^j).
\end{aligned}
$$
Here $T$ denotes just this polynomial. On $\mathcal A_n$ we have
$$
 D_B(1)= C_0(n)\exp\{T+O_L(n^{-3/2})\},
 \qquad T=O_L(n^{-1/2}).
\tag{92}
$$

Indeed $K=\mathcal B(B)$ satisfies
$$
 \|K-K_0-X'\|_F=O_L(n^{-3/2}),\quad
 \|X'-X\|_F=O_L(n^{-1/2}),\quad \|X'\|=O_L(n^{-1/2}).
$$
For the first bound use $W_{ij}=Z_{ij}e^{t_{ij}(w)}$ and (91). The matrix with entries $Z_{ij}t_{ij}(v)$ has Frobenius norm at most $C\|v\|_2/\sqrt n$, by squaring, using $|Z_{ij}|\le C/n$ and summing. Thus the remaining linear term has norm $O_L(n^{-3/2})$. In the quadratic term the difference of squares similarly uses $\|w-w_1\|_2=O_L(n^{-1/2})$ and one sup norm factor $O_L(n^{-1/2})$. The absolute cubic remainder has size $O_L(n^{-3/2})$ times $|Z_{ij}|$ entrywise. The other two bounds follow from the same estimates and (88).

The exponent of $D_B(1)$ in (31) is $-\operatorname{tr}\log(I+K)/2$ by the trace powers of $K$. Along the segment from $K_0$ to $K$ the power series converges uniformly with a fixed norm gap for large $n$. Differentiating the trace series gives the trace of the inverse times the increment by cyclicity. Expanding the inverse about $I+K_0$ and integrating along this segment gives the sum in $T$ with $K-K_0$ in place of $X'$ and all $j\ge1$. This also fixes the complex logarithm continuously. The tail $j\ge5$ is $O_L(n^{-3/2})$ by bounding two factors in Frobenius norm and at least three in operator norm, then summing a geometric series. In the terms $2\le j\le4$ telescope to replace the increment by $X'$ using its Frobenius error and one other bounded Frobenius norm. In the first trace subtract $I$ from $R_0$ because both increments are off-diagonal in blocks. Now $R_0-I$ has bounded Frobenius norm by Section 18.2 and the same error estimate applies. The extra term $\|P\|_F^2/2$ in $T$ accounts for the exponential factor in (44). This proves the first assertion of (92).

For the size of $T$, the first trace with $X$ is controlled by (89). In the second trace replacing $X'$ by $X$ costs $O_L(n^{-1/2})$ in the same two-norm bound. Any occurrence of $R_0-I$ after expanding this trace costs $O_L(n^{-1/2})$, using that occurrence and one $X$ in Frobenius norm and the other $X$ in operator norm. The remaining term is $\operatorname{tr}(X^2)/4=\sum p_{ij}^2\xi_s^2/2$, which combines with $\|P\|_F^2/2$ to give the centered sum in (89) divided by 2. The third and fourth traces have at least one small operator factor and two bounded Frobenius factors. This proves (92).

Put $A_n'=U_3+U_4+T$ and $Z_D=\det(I-D)^{-1/2}$. This $A_n'$ is a scalar polynomial in the $\xi_s$ of bounded degree, with deterministic coefficients. Combining (34), (85), (90) and (92) gives, with $\mu_0=\lim M_B$ in probability from Section 18.3,
$$
 \frac{P_n e^{-nV_n}}{C_n}=
 \frac{\mathbb E\left[e^{-\xi^\top D\xi/2}
            (1+A_n'+(A_n')^2/2)\right]}{Z_D}
        +\frac{\mu_0}{n}+o(1/n).
\tag{93}
$$
To justify this formula, $C_n=C_0(n) Z_D$ and both factors are bounded above and below by positive constants. On $\mathcal A_n$ the exponential of $A_n'$ has third-order remainder $O_L(n^{-3/2})$, and products of its nonconstant terms with $M_B/n$ have the same bound. These errors are multiplied by the main exponential, whose absolute mean is bounded by (45). The contribution from $(M_B-\mu_0)/n$ is $o(1/n)$ by the bounded convergence-in-probability and moment argument after (46). The mean of the main exponential divided by $Z_D$ tends to 1 by (47). Outside $\mathcal A_n$ apply Section 19.1. Indeed the finite polynomials in this formula grow at most polynomially everywhere because their degrees and the numbers of summation indices in each expression are fixed and their entries and $\xi_s$ are bounded. This proves (93).

**PROVED · Stress test.** The small matrix increment has bounded Frobenius norm even when its operator norm is small. For that reason both the fourth trace and the centered second trace were retained. Truncating at the quadratic trace with just an operator-norm remainder would not justify (93).
