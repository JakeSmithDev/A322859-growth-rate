### 35.26. Large trials and how to check them

**PROVED · Two ways to check one trial.** A certificate for (242ad) needs a narrow interval for the rate. One can use the reciprocal of the corner product with the linear error in (21b), or the same reciprocal times $1+\Delta$ with the quadratic error in (21d). The latter uses integral moments of polynomial products, with no integration of logarithms. These tests need only the four integer coefficient lists and their common denominator. They are independent of the iteration that selects the lists.

Here are details that matter for large degrees. The verifier `code/high_check.py` converts the shifted cosine lists by the three-term recurrence in Section 6.4, computes the correlations by the factorial identity of Section 6.6 and checks all the derivative, positivity, reflection and join tests there. For an integer residual numerator $p$ of degree $m$, form the integer polynomial
$$
               R(z)=(4z)^m p\left(\frac{(1+z)^2}{4z}\right).
\tag{242af}
$$
On the unit circle $z=e^{\mathrm i\theta}$ the argument of $p$ is $(1+\cos\theta)/2$. Hence the sum of absolute coefficients of $R$ divided by $4^m$ bounds $\sup_{0\le u\le1}|p(u)|$. This sum gives exactly the cosine bound of Section 6.6. The coefficients at $m\pm j$ agree by reversal of $(1+z)^{2i}z^{m-i}$, so combining the two terms for $j>0$ doubles each without cancellation. A zero polynomial has bound zero.

To evaluate (242af) split $p=p_0+x^k p_1$, with $p_0$ represented at degree $k-1$ and $p_1$ at degree $m-k$, allowing leading zeros. Apply (242af) to each at its designated degree. The recombination is $(4z)^{m+1-k}R_0+(1+z)^{2k}R_1$ by substitution. Recursion with $k=\lfloor(m+1)/2\rfloor$ stops at constants. The final symmetry and $R(1)=4^m p(1)$ are checked exactly.

For (21c) the verifier also checks equality of the two mass integrals. To integrate any integer polynomial $\sum h_j x^j$, divide $h_j$ by $j+1$ with remainder, sum the integer quotients and add the remainder fractions by recursively combining equal-sized halves, rounding a half-length down if necessary. Each combination $a/b+c/d=(ad+bc)/(bd)$ is exact. All denominators for the polynomial inputs are then restored as in Section 6.7.

**PROVED · The logarithm.** For $p$ requested decimal places put $T=10^{p+24}$ and take $K$ equal to the ceiling of the binary length of $T$ divided by 6. Check $0<u=(1-w)/(1+w)<1/8$. Use
$$
 v_0=\lfloor Tu\rfloor,\quad v_{j+1}=\lfloor v_j u^2\rfloor,\qquad
 N=\sum_{j=0}^{K-1}\left\lfloor\frac{2v_j}{2j+1}\right\rfloor .
$$
Then
$$
              \frac{-N-6K-1}T\le\log w\le-\frac NT .
\tag{242ag}
$$
Indeed $0\le Tu^{2j+1}-v_j<2$ by induction since each new error is less than 1 plus $1/64$ times the previous error. Each summand of the scaled positive series for $-\log w$ loses less than 5 by the two roundings. The omitted scaled tail is at most $2Tu^{2K+1}/(1-u^2)<1$ by $2^{6K}>T$. This proves (242ag) with slack. Add either the error interval of (21b) or the correction and the interval of (21d). The final log and rate endpoints are rounded to the requested decimal places separately and equality of each pair of roundings is checked.

**NUMERICAL · Trial generation.** The generator `code/polish.py` reads an earlier trial and extends it by zeros. It represents each coefficient as an integer divided by $10^p$, with the working precision $p$ in the table below. It sweeps through the row, column and vacancy updates of Section 6.6, keeping the coefficients through degree $d$. A factor $P$ with current equation $P Y_P=1$ changes to $P(2-PY_P)$. The row and middle panel use even cosine indices only. After the column update a reciprocal rescaling of the two marginal factors makes the constant cosine coefficient of $A$ equal to 1. At output the vacancy factor $L$ receives an affine correction to make $L(0)=1$, $L(1)=M(0)$ exact, doubling the common denominator.

For converting a cosine list to ordinary powers, abbreviate $T_j(2x-1)$ by $t_j$. Split a list of length $l>2$ at $k=\lfloor(l+1)/2\rfloor$. Use $t_{k+j}=2t_k t_j-t_{k-j}$ for $1\le j<l-k$ by cosine addition. The $j=0$ term is $t_k$ itself and has multiplier 1. The two resulting shorter lists are processed recursively. To go back, (242af) gives the cosine coefficients after centering, pairing and scaling, with rounding to integer units. The optional `--laurent` update does the product for $P^2Y_P$ on symmetric coefficient lists. In fact the list for $\sum_{j=0}^d v_j t_j$ with central entry $2v_0$ and paired entries $v_j$ at offsets $\pm j$ represents twice the cosine polynomial times $z^d$ on the circle. Thus multiplying the three lists gives the product with the factors of two and powers of $z$ known. Only the central coefficients through distance $d$ of this rounded product are used in the iteration.

**NUMERICAL · A shorter representation of the factorials.** The optional `--scaled` variant estimates the convolution in Section 6.6 without carrying all the digits of every factorial into the polynomial multiplication. Let $S=10^p$ and $l_i$ be the bit length of $i!$. Set
$$
 h=\left\lfloor\frac{l_d+\lfloor d/2\rfloor}{d}\right\rfloor,\quad
 g=160+\max_{0\le i\le d}(hi-l_i),\quad
 b=160+\text{bit length of }S .
$$
For an integer input coefficient $z_i$, use $\lfloor z_i\lfloor 2^{b+g-hi} i!\rfloor/2^b\rfloor$ in the product. The two ideal multipliers $2^{g-hi}i!$ and $2^{g-hj}j!$ introduce an extra factor $2^{2g-h(i+j)}$ that depends only on the output index. Thus at index $q=i+j$ the ideal compensating multiplier is
$$
       \frac{2^{hq-2g}}{(q+1)!\,S}.
$$
Round it down to a multiple of $2^{-M}$ with $M=2(b+g+\max_{i\le d}(l_i-hi))+192$ and round the resulting product to the nearest integer, putting it at index $q+1$. These rounding choices affect the proposed trial. All residual checks, including on trials generated this way, use the exact unscaled factorial identity.


**NUMERICAL · Extrapolation.** After a batch of sweeps store the changes in the four lists as rows. For a first change of maximum binary length $b$, shift all entries right by $\max(0,b-400)$ to get a smaller integer matrix $D$ with $n=4(d+1)$ columns. Solve
$$
 (DD^{\mathsf T}+nI)v=\mathbf 1,\qquad c=v/(\mathbf 1^{\mathsf T}v).
$$
The matrix is positive definite since its quadratic form is $\|D^{\mathsf T}x\|^2+n\|x\|^2$. Thus the normalization is positive by taking the scalar product of the equation with $v$. Round $c$ to denominator $2^{480}$, adjusting the first numerator so the sum stays 1. Restart at the rounded linear combination with these weights of the successive outputs of the batch. The stopping criterion is a largest change of binary length at most 25. No convergence implication is used.

**NUMERICAL · Tests.** At 48 lengths from 1 through 161, `code/polish_test.py` compared the conversion to powers with the direct implementations, tested inversion and compared the residual norms. Starting with the degree-26 list it ran the two update methods and the scaled Laurent variant at degree 160. Their certified intervals and the ones from the original trial had a common interior point for each value. See `data/polish-test.txt`.

### 35.27. Precision and exclusion tables

**NUMERICAL · Trials.** Each residual bound here comes from the untruncated polynomials. The last two columns give verified rounded places for both $\rho$ and $\log \rho$, with the linear and quadratic error estimates respectively.

| Degree $d$ | Scale $p$ | Batch | Sweeps | Upper bound on $\epsilon$ | Linear | Quadratic |
|--:|--:|--:|--:|--:|--:|--:|
| 160 | 150 | — | — | $1.066\cdot10^{-134}$ | 120 | 256 |
| 640 | 560 | 20 | 170 | $7.052\cdot10^{-535}$ | 512 | 1,024 |
| 1,280 | 1,100 | 32 | 193 | $1.790\cdot10^{-1068}$ | 1,024 | 2,048 |
| 2,560 | 2,160 | 40 | 361 | $1.053\cdot10^{-2135}$ | 2,048 | 4,096 |

The first row uses the original trial of Section 6.6. The remaining rows use `code/polish.py`. For degree $d$ the raw trials, sweep logs and verification outputs use `edge` followed by $d$ and the suffixes `.json`, `-proposal.txt` and `-check.txt` in `data`. The quadratic checks use `double` followed by $d$ and `-check.txt`. For the first row the files are `edge.json`, `precision.txt`, `high160-check.txt` and `double160-check.txt`.

**NUMERICAL · Extending the test.** Using 1,024 places and $S=2^{3401}$ in (242ad), `data/height1024-check.txt` checks 18 matrices. The log base two of the height in Section 35.24 must be at least 133 for order at most 511, or at least 118 for order at most 575. The log base two of the coefficient height of any integer polynomial vanishing at $\rho$ is at least 43 for degree at most 64, or at least 32 for degree at most 80.

**NUMERICAL.** Using the 2,048-place quadratic interval and $S=2^{6803}$, `data/height2048-check.txt` verifies nine more matrices. The recurrence height for order at most 1,023 is at least $2^{54}$. The coefficient height for a polynomial vanishing at $\rho$ of degree at most 96 is at least $2^{55}$. In the recurrence test, case $b=2$ gives the weakest bound at this precision.

**NUMERICAL · 4,096 places.** The degree-2,560 run used the Laurent update on four threads. At $S=2^{13606}$ the program verified 76 matrices including the following lower bounds $H\ge2^h$ for recurrences. See `data/height4096-check.txt` for each case separately and the full integer floors.

| Maximum order | $h$ | Maximum order | $h$ |
|--:|--:|--:|--:|
| 15 | 40,808 | 383 | 834 |
| 23 | 27,205 | 511 | 596 |
| 47 | 6,799 | 767 | 394 |
| 95 | 3,395 | 1,023 | 277 |
| 191 | 1,691 | 1,151 | 240 |

For a nonzero integer polynomial having $\rho$ as a root, the same run gives coefficient height at least $2^{6801}$ at degree 1, $2^{201}$ up to degree 64 and $2^{90}$ up to degree 128. These finite conclusions have the limitations given at the end of Section 35.25.
