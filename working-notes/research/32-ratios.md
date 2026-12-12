## 32. How the ratios approach the rate

### 32.1. The size and direction of the oscillation

**PROVED · Two explicit terms.** Write $r_n=P_n/P_{n-1}$, $e=(-1)^n$ and let $G_2=a_+-a_-$ from (175). With
$$
 d_e=eG_2-c_{-e},\qquad K_e=d_e+\Delta_*^2/2
$$
we have
$$
 \log r_n=V+\frac{e\Delta_*}{n}+\frac{d_e}{n^2}+O(n^{-3}),\qquad
 \frac{r_n}{\rho}=1+\frac{e\Delta_*}{n}+\frac{K_e}{n^2}+O(n^{-3}).
\tag{195}
$$
In particular these second coefficients need no fit of $a_+$ and $a_-$ separately.

For the proof set $q_n=\cos(\pi n/2)-\sin(\pi n/2)$. Subtract (152) at $n-1$ from the equation at $n$. The expansions
$$
 (n-1)^{-1}=n^{-1}+n^{-2}+n^{-3}+O(n^{-4}),\quad
 (n-1)^{-2}=n^{-2}+2n^{-3}+O(n^{-4})
$$
follow from the geometric series and its square. The cube is $n^{-3}+O(n^{-4})$. The previous cosine is $\sin(\pi n/2)$. Thus the first formula in (195) has the more precise remainder
$$
 n^{-3}(w_e+\Delta_4 q_n/2)+O(n^{-4}),\qquad
 w_e=b_e-b_{-e}-2a_{-e}-c_{-e}.
$$
We used $c_e-c_{-e}=e\Delta_*$ and $a_e-a_{-e}=eG_2$. On exponentiating, the linear and quadratic terms give the second formula in (195). Its remainder has the same form with $w_e$ replaced by $w_e+e\Delta_* d_e+e\Delta_*^3/6$, since terms of fourth and higher degree in a quantity of order $1/n$ contribute $O(n^{-4})$ by the exponential series.

**NUMERICAL · Rational bounds.** Combining (100), (154), (175) and the bounds in Section C.5 by interval arithmetic gives the table. All four intervals and the margins from $\Delta_4/2$ are computed by `code/ratio_bounds.py`.

| Coefficient | Lower | Upper |
|:--|--:|--:|
| $d_+$ | $0.36546959834915$ | $0.36546959839987$ |
| $d_-$ | $0.18121269606550$ | $0.18121269611622$ |
| $K_+$ | $0.38198030532243$ | $0.38198030537316$ |
| $K_-$ | $0.19772340303879$ | $0.19772340308952$ |

**PROVED · Monotonicity.** For all sufficiently large $n$, $r_n$ decreases toward $\rho$ on even sizes and increases toward $\rho$ on odd sizes. More strongly, each of
$$
 (-1)^n n\log(r_n/\rho),\qquad
 (-1)^n n(r_n/\rho-1)
$$
decreases to $\Delta_*$ from above on even sizes and increases to $\Delta_*$ from below on odd sizes.

For the unscaled ratio take the step-two difference of (195). The change in $r_n/\rho$ is $-2e\Delta_*/n^2+O(n^{-3})$, which has the stated sign by (74). For the stronger claim call either displayed expression $S_n$ and use $b=d_e$ or $K_e$ accordingly. We have $S_n=\Delta_*+eb/n+O(n^{-2})$. Since $q_{n+2}=-q_n$, the more precise remainders give
$$
 S_{n+2}-S_n=\frac{-e(2b+\Delta_4 q_n)}{n^2}+O(n^{-3}).
\tag{196}
$$
Indeed the part with the same constant at $n,n+2$ changes by $O(n^{-3})$ after scaling, while the reversing part contributes $-e\Delta_4 q_n/n^2+O(n^{-3})$. Here $q_n=\pm1$ and the smallest of the four lower bounds for $2b-\Delta_4$ is greater than $0.0509$. Thus the leading term of the change is strictly negative for even sizes and strictly positive for odd ones.

**PROVED · An eventual bracket from three ratios.** In particular
$$
 \left(\frac{r_n^n}{r_{n-2}^{n-2}}\right)^{1/2}
      <\rho<\sqrt{r_n r_{n-1}}
\tag{197}
$$
for all large $n$, with errors of order $n^{-2}$. In fact the log of the first side minus $V$ is half the difference of $n\log(r_n/\rho)$ at $n$ and $n-2$, hence is $(-d_e+\Delta_4 q_n/2)/n^2+O(n^{-3})$ by (196). For the other side use (138) at $n$ and $n-2$. Its log minus $V$ is $-c_e/n^2+O(n^{-3})$ since $r_n r_{n-1}=P_n/P_{n-2}$. The strict negative signs of both $c_e$ are verified in Section C.5.

**NUMERICAL · Exceptions at small sizes.** Through $n=36$, the raw ratio is on the predicted side of $\rho$ except at $n=1$. In comparisons of $r_n$ to $r_{n-2}$ starting at $n=3$, only $n=3,9$ fail the strict direction predicted above. The lower inequality of (197) fails at $5,7,8,11,12,15,23,27,31,35$ and the upper one at $4,6,10$ in this range. For the relative version of (196) with the comparison ending at $n$, the exceptions are $5,7,8,11,12,15,23,27$. The tested range alone gives no bound on the last exception.

### 32.2. A fourth-order bracket using only the counts

**PROVED.** Fix an even positive integer $k$ and an integer $h>0$ with $h\equiv2\bmod4$. Define
$$
 L(k,h)=\frac{1}{24h^4}\sum_{j=0}^4
     (-1)^j\binom4j(k+jh)^3\log P_{k+jh}.
\tag{198}
$$
Uniformly in these $h$, as even $k\to\infty$,
$$
 L(k,h)=V+\frac{(-1)^{k/2}\Delta_4}{3h^4}
                     +O\!\left(\frac1{k h^4}\right).
\tag{199}
$$
Thus for all sufficiently large even $k$ the two values $\exp L(k,h)$ and $\exp L(k+2,h)$ strictly bracket $\rho$. The upper estimate is the one whose starting index is divisible by 4. Choosing $h$ comparable to $k$ gives width $O(k^{-4})$ and the geometric mean has error $O(k^{-5})$. The expressions use just the integers $a(n)$ and factorials.

To prove this multiply (152) by $n^3$ and restore the terms $n^4V+n^3\log C$. On even sizes the result is a quartic polynomial with leading coefficient $V$, plus $\Delta_4(-1)^{n/2}/2+O(1/n)$. In (198) the fourth forward difference on this polynomial gives $24h^4 V$. This follows by expanding the four differences into their binomial sum and observing that $x^d$ changes by $d h x^{d-1}$ plus lower terms in a single step. At $n=k+jh$ the cosine changes by the factor $(-1)^j$ relative to its value at $k$. Hence its contribution before division is $16\Delta_4(-1)^{k/2}/2$. The remaining errors before division total at most $16C'/k$ for some constant $C'$, since every argument is at least $k$. This proves (199) with a bound independent of the upper argument. Positivity in (153) gives opposite signs after increasing $k$ by two. Adding the estimates cancels the explicit errors. The exponential preserves the inequalities and the error orders since its derivative is bounded on any fixed bounded interval containing these values.

**NUMERICAL · Check from the integer data.** In the range through 36 the following are all the possible starting values at step 6. The last column tests the signed coefficient in (199) against its limiting magnitude $0.31146226\ldots$.

| $k$ | $\exp L(k,6)$ | $3\cdot6^4(L(k,6)-V)$ |
|--:|--:|--:|
| 2 | $0.784223462203667$ | $-2.3125699660$ |
| 4 | $0.784693003577354$ | $0.0146118250$ |
| 6 | $0.784550306725597$ | $-0.6924873960$ |
| 8 | $0.784857685857638$ | $0.8304946282$ |
| 10 | $0.784651609036735$ | $-0.1904954187$ |
| 12 | $0.784758693221456$ | $0.3400775108$ |

All the signs at spacing 2 or 6 in this range agree with (199), despite the large variations in the scaled size of the error. The raw results, including the two-ratio comparisons, are in `data/ratio-bounds.txt`.

**PROVED · Checking procedure and stress test.** The code uses exact rational intervals. To compute each $\log P_j$ multiply by 2 until the argument lies in $[4/5,8/5)$, then subtract the corresponding multiple of $\log 2=\log(4/3)+\log(3/2)$. For all these logs use the series and geometric remainder of Section 6.4 through degree 97, then round the final enclosure outward to 43 decimal places. The signs compare rational expressions or these log intervals to the intervals of Section 6.6. For the exponentials in the table the code checks both endpoint arguments have modulus below 1. It sums through degree 56 with absolute tail at most $2/57!$ by the term ratio, then checks both endpoints round identically.

The delicate point is that the scaled monotonicity claim needs more than just the second-order ratio expansion. A bounded term of order $n^{-3}$ in (195) that changes freely with $n$ would become order $n^{-2}$ in (196), the same size as the proposed main term. Formula (152) identifies its reversing component and the positive margins above bound it strictly below $2b$. Likewise, using a step divisible by 4 in (198) would annihilate the component that determines the two sides. Neither the asymptotic bracket nor (197) gives an effective starting index. The proof of the rate and its numerical enclosure are independent of all these tests. Section 35.20 uses the later frequency analysis to obtain shorter differences and bounds through seventh-order accuracy.
