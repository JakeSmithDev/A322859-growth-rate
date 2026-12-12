### 37.11. A change in the length of one group

**PROVED · Rectangular perturbation.** For $n\ge k$ let $U(k,n)$ be the probability that $x_i-i$ are distinct for a uniform injection of the $k$ slots $0,\ldots,k-1$ into $0,\ldots,n-1$. Write $A,B,H$ for the exact solution of (274s) and put
$$
                          \eta=\frac1{2B(2)}.
$$
For integer $h$ of either sign with $|h|=o(\sqrt k)$,
$$
                 U(k,2k+h)=(C_E+o(1))\alpha^k\eta^h .
\tag{274x}
$$
This perturbation explains how to use (274r) at odd sizes. At $n=2k+1$ the longer and shorter blocks have probabilities asymptotic to $C_E\alpha^{k+1}/\eta$ and $C_E\alpha^k\eta$, respectively. Their product has no additional factor of $\eta$. Consequently on **both** parities
$$
           \frac{\Pr(E\cap O)}{\Pr(E)\Pr(O)}
            \sim\frac{C}{C_E^2}\left(\frac{\rho}{\alpha}\right)^n .
\tag{274y}
$$
The limiting ratio of the longer to the shorter probability on odd boards is
$$
                          \frac{\alpha}{\eta^2}=\frac1{A(1)} .
\tag{274z}
$$

**PROVED · Shift of the exponent.** Put $\delta=h/k$. Keep the normalization by $k$ of Section 37.9. There are now $2k+h$ columns, $k+h$ dummy rows, and score indices $-k,\ldots,2k+h-1$. In the finite functional $\mathcal B$ change only the index ranges and replace the positive $\int B$ by $(1+\delta)\int B$. Here and in the next calculation an integral on a grid denotes a sum with step $1/k$ per coordinate. The new gradient conditions are exactly (274s) with $(1+\delta)B+r_G=1$ in place of the column equation. At stationarity the real mass is 1, the dummy factor has $\int B=1$ by summing the column equation, and $\int H=2+\delta$. The three positive terms in the modified functional thus total $4+2\delta$.

Sample the unperturbed factors, extending $B,H$ constantly to the right if $h>0$. The gradient is $O((1+|h|)/k)$ uniformly. In a row or a score section, changing the column range changes the sum by $O(|h|/k)$ because each column contributes at most a bounded multiple of $1/k$. A new score has section length at most $(|h|+1)/k$ so its equation has this error with $H=1$. For a new column the clipped or extended score argument differs by at most $(|h|+1)/k$ from the one in the continuum equation at $y=2$, and $H$ is Lipschitz. In an old column only the coefficient of $B$ changes. These facts give the claim with the original mesh errors of Section 37.9.

The inversion estimates there hold uniformly with slightly enlarged constants. In detail for $|\delta|\le1/10$, replace $2\|u\|_2^2$ in the lower bound calculation by $(2+\delta)\|u\|_2^2$ and use $1+\delta\ge9/10$ in the column square. This gives lower bound $1/25$ on the quadratic form for unit vectors since
$$
 \|z\|_2^2\le(3/1.9)D+(1+3/1.9)(\|v\|_2^2+\|w\|_2^2).
$$
The upper bound is 13 by $D\le6.3\|z\|_2^2$. Each off-diagonal component is bounded by $6\|z\|_2$ since lengths are at most $2.1$ in the kernels. The inverse in sup norm is bounded by 500 using total length at most $6.2$ and minimum diagonal at least $0.99$ for large $k$. The derivative change estimate with constant 100 still holds by the lengths and factor bounds. Thus the same contraction at radius 1,000 times the gradient error applies for all large $k$. Correcting the samples changes the functional by $O((1+|h|)^2/k^2)$ by integration of the gradient, which is $o(1/k)$ in this range.

In comparing the two sampled functionals, each added or removed column has real mass $r_G(2)+O((1+|h|)/k)$ in the column sum. In $B$ and $b$ terms the values are $B(2),b(2)$ to the same accuracy. In the added or removed score terms use $H(2)=1,c(2)=0$. There is also the increase of the coefficient of $\int B$ by $\delta$, multiplying a sum $1+O((1+|h|)/k)$. Therefore the value of the functional shifts by
$$
 \begin{aligned}
 &\delta\{r_G(2)+B(2)+1+1-b(2)\}
       +O((1+|h|)^2/k^2)\\
 &\hspace{15mm}=\delta(3-\log B(2))+o(1/k).
 \end{aligned}
$$
For a removal the sums of the boundary terms are subtracted, giving the same signed expression.

The proof of (274v) now uses $n=2k+h$ and the normalizing factor $(n/k)^n$. Thus the exponent per real slot is minus 1 minus $(2+\delta)\log(2+\delta)$ minus the three log integrals. This equals the value of the modified functional minus $5+2\delta+(2+\delta)\log(2+\delta)$. Subtract the unperturbed version and use the bounded second derivative of $x\log x$ around 2. By (274u) the new exponent is
$$
     \log\alpha+\delta\{3-\log B(2)-2-1-\log2\}+o(1/k)
        =\log\alpha+\delta\log\eta+o(1/k).
$$

**PROVED · The prefactor.** In the five checks after (274w) the entries retain their uniform bounds, the same limiting strict slack holds and the circulant can use order $3k+h$. Indeed the corrected logs differ from the extended samples by $o(1)$, and $k$ row and $2k+h$ column residues are distinct within their respective lists. The number of types in the rectangular approximations stays fixed at a given accuracy by constant extension. In the trace calculation the strips added or removed in any index have length $o(1)$ on the normalized scale. For a fixed cyclic product their contribution is $o(1)$ by the bounded scaled entries, since each index still has $O(k)$ choices. Replacing the kernel of $J_n$ by $1/2$ costs $o(1)$ since the actual scaled value is $k/n$. The geometric tail bounds remain uniform by the fixed positive entry lower bound and the score bound. This proves convergence to the same $C_E$, and hence (274x). Applying it with the two choices $(k,h)=(k,1)$ and $(k+1,-1)$ at size $2k+1$ proves (274y) using (49).

For (274z) we give the needed endpoint identity at the exact solution. The factors are Lipschitz, and $A,B$ are continuously differentiable. Indeed apply the piecewise linear approximation of $H$ in Section 16.1 to the row and column integrals. Here the slope multipliers are $-1$ and $1$ and the denominators are $\int BH$ and $1+\int AH$. As there, the integral of the absolute slope difference controls the derivative change uniformly, and the positive lower bounds allow reciprocals. The score integral $\int A(x)B(s+x)\,dx$ then has continuous one-sided derivatives on its three pieces by the affine clipped endpoints and differentiation of $B$. Consequently (274p) applies with all residuals zero. By (274k) and (274l) this gives $\alpha=(1+C(2))^2/(4A(1))$, where $C(2)$ denotes the column integral in (274k). Since $B(2)=1/(1+C(2))$, the ratio is $1/A(1)$.

**PROVED · Stress test.** When a value is added at fixed $k$, the real row count stays fixed while the dummy row count increases by one. Omitting their changed weight would drop $\delta$ from the shift of the functional. Even for addition of a single value that would give a fixed error in the multiplier after exponentiation.

**PROVED · Counting by width.** For $k\ge2$ let $y_{k,n},z_{k,n}$ be the sums of $F$ and $F^2$ over the $k$-subsets of the $n$ columns. Then
$$
                        U(k,n)=\frac{(n-k)!}{n!}y_{k,n}
$$
since each injection is equally likely. The width of a nonempty subset is one plus the difference of its largest and smallest columns. Translating so the smallest column is zero changes every score by the same amount, hence preserves $F$. At width $w$ there are $\binom{w-2}{k-2}$ such translates starting at zero since both endpoints must be present. Each contributes to the totals for $n\ge w$ with multiplicity $n-w+1$.

The programs `code/group_sums.py` and `code/group_sums.c` run through these sets once at the largest available $n$ for each $k$. For each mask of columns $k$ through $n-1$ of weight $h<k$, pair it with every odd mask of the first $k$ columns of weight $k-h$. These are exactly the sets with minimum zero. The width is $k$ for the empty high mask, and otherwise is $k$ plus the bit length of the high mask, since that locates the last column. Use Section 12's translation and reflection lookup for $F$. Each high mask contributes fewer than $2^k$ terms, with both sums at most $2^k(k!)^2<2^{128}$ for $k\le18$ by substitution at 18. They are accumulated in unsigned 128-bit arithmetic. Concatenate the low and high halves and sum across masks with Python integers. A zero lookup fails the check since decreasing order is always valid.

**NUMERICAL · Rectangular checks.** The 194 width totals and translated sums for $4\le k\le18$, $k\le n\le\min(2k+1,36)$ are in `data/group-sums.txt`. The program `code/group_width.py` checked the translation and binomial sums, bounded $z$ by $k!y$ and below by $y^2/\binom nk$ by Cauchy–Schwarz, and matched the 15 even-board and 15 whole-alphabet cases with Sections 37 and 13. Direct enumeration matched both sums through $k=5$. For instance
$$
 \begin{aligned}
 y_{17,35}&=37577125762605812731247,\\
 y_{18,35}&=432131020832501850641740,\\
 y_{18,36}&=961601304514411574211737.
 \end{aligned}
$$
Here are comparisons from `data/group-width.txt`. Write $a=\lceil n/2\rceil,b=\lfloor n/2\rfloor$, $X=U(a,n)$ and $Y=U(b,n)$.

| $n$ | $X/Y$ | $P_n/(XY)$ | $X\eta^{a-b}/\alpha^a$ | $Y\eta^{b-a}/\alpha^b$ |
|--:|--:|--:|--:|--:|
| 15 | 0.64907920 | 0.97716311 | 1.25317185 | 1.21829831 |
| 16 | 1 | 0.97453450 | 1.24377930 | 1.24377930 |
| 25 | 0.64196625 | 0.95482351 | 1.25182807 | 1.23047613 |
| 26 | 1 | 0.95234449 | 1.24593590 | 1.24593590 |
| 35 | 0.63888013 | 0.93278421 | 1.25121857 | 1.23581796 |
| 36 | 1 | 0.93041613 | 1.24693323 | 1.24693323 |

The same run gives $\eta=1.11645079081983137464$ and $1/A(1)=0.63101648003809660864$ to the shown places. The last two columns use the trial value for $\eta$ and the printed lower endpoint for $\alpha$.

**PROVED · Error check.** Evaluate $A(1)$ on the degree-26 trial by summing the cosine coefficients. For $B(2)=B(0)$ sum with alternating signs since the left endpoint corresponds to cosine argument $-1$. Section 37.9 bounds each log error by $600\cdot10^{-24}$. Reciprocation preserves this log bound. Multiplying each rational answer by $1\pm12\cdot10^{-22}$ suffices since $|e^t-1|\le2|t|$ for $|t|\le1/2$ by the exponential series. The check also verifies overlap of the extension interval with the interval from $\alpha/\eta^2$ of (274z).
