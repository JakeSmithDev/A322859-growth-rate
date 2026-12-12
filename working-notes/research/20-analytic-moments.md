## 20. Averaging and the sign of the parity effect

### 20.1. Insertions in the Gaussian integral

**PROVED.** For a polynomial $P'$ use the notation
$$
 [P']_D=Z_D^{-1}\mathbb E[e^{-\xi^\top D\xi/2}P'(\xi)] .
$$
For each distinct score in a fixed finite product let $h_s$ be the polynomial inserted at that score. In this section $h_s$ has only this meaning. The polynomials have bounded degree and belong to a fixed finite list. Define a linear operation on one-variable polynomials by
$$
 \psi_{X^j}(t)=(-1)^j\left(1-\frac{j}{1+\mathrm i t}\right).
$$
Let $v$ be a real centered Gaussian vector with covariance $J=D(I-D)^{-1}$ of Section 18.2. Then
$$
 \left[\prod_s h_s(\xi_s)\right]_D
 =\mathbb E_v\left[\mathcal H(v)\prod_s\psi_{h_s}(v_s)\right],
 \quad
 \mathcal H(v)=\prod_{l\in S_n}
       e^{-\mathrm i v_l}(1+\mathrm i v_l)e^{-v_l^2/2}.
\tag{94}
$$
Products over $s$ here involve just the inserted scores. To verify this repeat the Gaussian integral (47). Absolute integrability still holds since the insertions are bounded on $|\xi|\le3$. Expanding $(\eta-1)^j$ shows that the angle expectation with $\xi^j$ inserted is $e^{-\mathrm i t}(-1)^j(1+\mathrm i t-j)$, since the mean of $\eta$ is 1 and its higher analytic moments vanish. Divide by the original factor. Absorb $e^{\sum v_l^2/2}$ into the original Gaussian law of covariance $D$. In an orthogonal eigenbasis each variance $\lambda$ becomes $\lambda/(1-\lambda)$ and the total mass multiplier is $Z_D$, by completing the scalar Gaussian integrals. Zero eigenvalues give zero coordinates throughout. This proves (94).

The entries of $J$ are $O(1/n)$. For every fixed positive integer $p$ and fixed $k$, the $L^p$ norm of $\sum_l|v_l|^k$ is $O(n^{1-k/2})$. For example, expand the $p$-th power and bound each term by the mean of the $p$-th powers of its $p$ factors by arithmetic–geometric means. Each individual moment uses a Gaussian of variance $O(1/n)$. Products of a fixed number of such estimates follow by repeated Cauchy–Schwarz, raising the fixed moment orders as needed.

Let $A_3=-\mathrm i\sum_l v_l^3/3$ and $A_4=-\sum_l v_l^4/4$. Then
$$
 \mathcal H(v)=1+A_3+A_4+A_3^2/2+O_{L^p}(n^{-3/2}).
\tag{95}
$$
Here $O_{L^p}$ bounds the $p$-th mean norm, distinct from the log powers used in Section 19. The log of each factor, taken by continuity along real $t$ from zero, is $\log(1+\mathrm i t)-\mathrm i t-t^2/2$. Its real part is nonpositive since $\log(1+t^2)\le t^2$. Expanding its derivative by the finite geometric identity with denominator $1+\mathrm i t$ gives the cubic and quartic terms above with absolute remainder at most $|t|^5/5$ after integration, since $|1+\mathrm i t|\ge1$. Thus the log sum is $A_3+A_4+O_{L^p}(n^{-3/2})$, of size $O_{L^p}(n^{-1/2})$. For complex $z$ with nonpositive real part the exponential remainder past degree two is bounded by $|z|^3/6$ by integrating its third derivative along the segment from zero. Apply this to the log sum and use the moment estimates for the products to get (95).

All centered Gaussian product moments used below are zero at odd total degree, and at even degree are sums of products of covariances over pairings. For completeness, diagonalizing $J$ and using the one-variable exponential moment gives $\mathbb E e^{u^\top v}=e^{u^\top J u/2}$. Comparing coefficients as in Section 8.2 proves the assertion, including repeated indices. Taking no insertions in (94) now gives
$$
 [1]_D=1+\gamma_1/n+o(1/n)
\tag{96}
$$
for a single constant $\gamma_1$. Indeed $\mathbb E A_3=0$, $\mathbb E A_4=-\sum_l 3J_{ll}^2/4$ and
$$
 \mathbb E A_3^2=-\frac19\sum_{l,k}
               (9 J_{ll}J_{kk}J_{lk}+6J_{lk}^3).
$$
After multiplication by $n$ these are normalized sums of limiting kernels from Section 18.2, with a parity bit per index. Hence they have common limits by the Riemann sums of Section 11.

**PROVED · Insertion estimate.** Suppose $s_0$ of the inserted polynomials satisfy $\psi_{h_s}(0)=0$. One may count any subset of those with zero value. Put $b_0=\lceil s_0/2\rceil$. Then
$$
 \left[\prod_s h_s(\xi_s)\right]_D=O(n^{-b_0}).
\tag{97}
$$
After multiplication by $n^{b_0}$ the expression has uniformly convergent bounded kernels in the sense of Section 18.2 on the specified distinct indices, including the parity dependence. To prove this, expand the product of the $\psi$ factors through total degree $s_0+1$ in all the inserted coordinates $v_s$, including any whose zeros are not counted. Its lower terms vanish before degree $s_0$. Every fixed derivative of $1/(1+\mathrm i t)$ on the real axis is bounded by the factorial of its order. Taylor expansion on the segment from zero to the selected arguments thus has remainder bounded by a constant times the sum of their absolute values raised to $s_0+2$. Its $L^p$ norm is $O(n^{-(s_0+2)/2})$ by the Gaussian coordinate estimates, since the number selected is fixed.

If $s_0$ is even the degree-$s_0$ term alone contributes to the leading order, by (95) and Cauchy–Schwarz. Its scaled expectation is a polynomial in entries of $nJ$ by pairings. If $s_0$ is odd the degree-$s_0$ expectation is zero. Use the degree-$s_0+1$ term and the product of the degree-$s_0$ term with $A_3$. All other contributions have order $O(n^{-(s_0+2)/2})$ by (95). The second of the retained terms, after scaling, is a polynomial in entries of $nJ$ summed with weight $1/n$ over the extra score of $A_3$. This follows since the total Gaussian degree is $s_0+3$, giving one extra covariance beyond $b_0$. The uniform internal sum rule of Section 18.2 therefore proves the claim in this case too.

### 20.2. Counting the free indices

**PROVED · Summation rule.** Consider a fixed finite list of integer variables, each a row, column or score with range $[0,n)$ or $[-n,2n)$ as appropriate. Each summation carries weight $1/n$. Suppose homogeneous integer linear equalities of rank $r$ are imposed, along with inequalities excluding further equalities, and the summand has a bounded limiting kernel as in Section 18.2. Kernel arguments may include fixed integer linear forms in the variables. The sum is $O(n^{-r})$ and after multiplication by $n^r$ it converges along the full sequence.

Choose $r$ linearly independent pivot columns and solve for those variables by elimination using rational operations. The remaining variables determine the pivots uniquely. Integrality of the pivots and all parity tests depend only on residues of the remaining variables modulo twice a common denominator. This modulus is fixed. Box membership and conditions on the linear forms use half-open intervals or fixed linear comparisons after division by $n$. A condition that becomes an identity on the solution space is applied there with its specified equality convention. Other dividing planes have negligible boundary boxes by Section 11. For each fixed assignment of admissible residues the remaining sums are Riemann sums with fixed multiples of $1/n$ as mesh, and the normalization after multiplication by $n^r$ is exactly one factor $1/n$ per remaining variable. Their limits are the integrals times the reciprocal of the residue modulus per remaining variable. There is no $n$ in the homogeneous equations or residue tests. If no variable remains, check the unique solution zero directly. Uniform limits of the piecewise kernels are allowed since the absolute normalized counts are bounded by the number of choices of the free variables divided by the corresponding power of $n$. This proves the rule.

Apply it to terms of (93). The following precise accounting will be useful. A term is written as $n^h$ times normalized sums of bounded deterministic kernels multiplied by factors of two kinds.

* A raw factor, either $\xi_{2j-i}$ or $\xi_{2j-i}^2+1$ for a cell in the sum.
* A linear factor $(w_1)_a=-\sum_s (T_0)_{as}\xi_s$.

Every linear factor introduces its own fresh score variable with weight $1/n$ and bounded kernel $-n(T_0)_{as}$ by Section 18.2. Let $m$ be the number of these factors. Partition the raw score forms according to exact equality. If the equalities have rank $r_0$ and $s_1$ classes consist of a single raw factor, each such class has zero unweighted analytic mean because $\mathbb E\xi=0$ and $\mathbb E\xi^2=-1$. This means exactly $\psi(0)=0$ in (94).

Extend the partition to the $m$ fresh score variables, calling the new equality rank $r$ and the number of remaining singleton classes $s_0$. A fresh score not equated to a previous one adds one singleton without adding rank. A fresh score equated to a previous one adds rank one, since it is a new independent variable, and removes at most one singleton. Thus
$$
 2r+s_0\ \ge\ 2r_0+s_1+m .
\tag{98}
$$
For each fixed final partition group all factors at equal scores into a single polynomial. Count only singleton classes in (97). Its estimate and the summation rule give an order bound
$$
 O(n^{\,h-r-\lceil s_0/2\rceil})
\tag{99}
$$
with a common limit after division by the displayed power. The coefficients in (97) are applied only on the indicated distinct-score set. In particular, if $2r_0+s_1+m\ge 2h+1$, this term times $n$ has a finite limit independent of parity. All partitions are finite in number, bounded independently of $n$.

### 20.3. Verifying the order condition for every term

**PROVED.** We check that each summand of $A_n'$ is a sum of expressions of the stated kind with $m\ge2h$. In the borderline case $m=2h$ there is at least one singleton raw factor before imposing any nonidentical score equality. This is sufficient both for the expressions and for products of two of them.

1. In $U_3$, each cell sum with one $p_{ij}$ has $h=1$, because $\sum_{ij}p_{ij}=n$ and $np_{ij}$ is a bounded kernel. Expanding $t_{ij}$ gives either two linear factors and one raw factor or three linear factors. In the cell sum of $U_4$ there are three or four linear factors, still with $h=1$.

2. For $b^\top Qb$ write $Q=I+(Q-I)$. A single unweighted index sum in the identity term, or the two sums with kernel $n(Q-I)$ and one factor $1/n$ already present, gives $h=1$. Each $b_a$ introduces a fresh row or column index with normalized weight through $p_{ij}$. It contributes either one linear and one raw factor or two linear factors. At exactly two linear factors the two raw score forms are distinct as formal linear expressions, because the two inner cell sums have different fresh variables with nonzero coefficients. Even in the identity term they only share the outer index. Likewise, a component of $w_2=-Q b$ has $h=0$ when inserted at an existing index, and contributes at least one linear factor. Indeed the identity part adds no outer sum and the remaining part adds a normalized sum with kernel $n(Q-I)$.

3. For the traces in $T$ expand each $R_0=I+(R_0-I)$ and eliminate the identities by equating their adjacent indices. Each remaining matrix entry, either $X'$ or $R_0-I$, has a factor $1/n$ times a bounded kernel with its indicated insertions. There are as many summation indices on the resulting cycle as entries, so $h=0$. The indices belong to row or column blocks, and we sum separately over each of the finitely many block choices. Any $t_{ij}$ or $t'_{ij}$ supplies at least one linear factor, sufficient here.

   With no linear factors, the $X'$ entries are entries of $X$, each supplying a raw $\xi_s$. A cycle of length one vanishes since $X$ has zero diagonal. On a cycle of length at least three, different edges of $X$ have distinct formal score expressions. They use distinct pairs of consecutive variable positions, even though some of the index values can later coincide. On a cycle of length two with just one $X$ there is a single raw score. In the only remaining case there are two copies of $X$ on a cycle of length two. Combine $\operatorname{tr}(X^2)/4$ with $\|P\|_F^2/2$ before expanding products. This gives $\sum_{ij}p_{ij}^2(\xi_{2j-i}^2+1)/2$ with $h=0$, one centered raw factor. This cancellation is exact.

The above checks prove the claimed description. In a product, take disjoint summation variables for the two terms. Then $h,m$ add and any formally distinct scores from different terms remain distinct, since their cell forms depend nontrivially on disjoint variables. If $m>2h$, the order condition follows immediately. If $m=2h$ and $r_0\ge1$, it holds because the rank contributes at least two units in (98). Finally if $m=2h$ and $r_0=0$, every group of raw scores is formed only by identical expressions. The singleton just established therefore survives, and $s_1\ge1$. This proves the order condition in all cases. In particular no arithmetic correction of order $1/n$ has been suppressed by treating repeated scores as independent.

By (96)–(99) the limit of $n([1+A_n'+(A_n')^2/2]_D-1)$ exists and is independent of parity. Equation (93) proves the third line of (75). The resulting coefficient is real since the left side of (93) is real. This finishes the last of the three estimates.

### 20.4. Conclusion

**PROVED.** Take logs of (75) using $\log(1+x)=x+O(x^2)$ at zero. Then (72) holds with
$$
 c_e=d_0+\gamma-\tfrac1{32}\langle W_e,(I-S^*S)^{-1} W_e\rangle .
$$
Subtract the coefficient at $e=-1$ from the one at $e=1$, using $W_e=L-eR$ and the symmetry proved in Section 16. The two square terms cancel, leaving exactly (74). Subtract the expansion of $\log P_{n-1}$ from that of $\log P_n$ and use $1/(n-1)=1/n+O(n^{-2})$ to get
$$
 \log\frac{P_n}{\rho P_{n-1}}
                 =(-1)^n\Delta_*/n+o(1/n).
$$
Exponentiating with the quadratic remainder proves (73). Hence the observed higher ratios on even steps and lower ones on odd steps persist for all sufficiently large indices, while their difference tends to zero.

**PROVED · Stress test.** The most fragile order estimate is the cubic term with a raw score and two linear factors. Its apparent order before taking the analytic expectation is too large. For a score left single, the Gaussian odd moment vanishes and (97) gains the missing half power. If it coincides with another score, the new equality removes a free summation or joins a fresh field variable as counted in (98). The repeated score in the second trace is the unique structurally identical pair without a linear factor, and it was centered explicitly. These checks are why the common coefficient in the third line of (75) cannot hide another alternating term.
