### 14.3. Using the two bounds separately

**PROVED · Exceptional outcomes.** Equation (34) still holds by the unchanged analytic moments. Every occurrence of (36) in proving (37) needs only an absolute constant in its exponent. Use (13) on each signed real or imaginary part with bounds $7|d_s|$ to obtain that estimate. The size of the label set is now $2n$ and Section 13.2 gives the circulant restriction. The proof of (38) uses only the entry bound.

For (39) choose $p>1$ with $p\alpha<R$. With the notation of Section 9.3, $|d_s+f_s|\le f_s$ since $|z_{ij}|\le1$. Thus $|p d_s+R|\le R$ by the triangle inequality. The objective $\operatorname{Re}\sum_s\xi_s d_s-L$ is exactly $\operatorname{Re}\sum_s\eta_s d_s$. Apply the first bound of (58) separately to each score. This bounds the expected exponential of $p$ times the objective by 1 for every fixed choice of vectors, as required. The net remains valid since only the fixed bound on $|\eta|$ changes the approximation error. This proves (39) and (40).

**PROVED · A local replacement for (45).** The deterministic scaling in Section 10.1 still holds with $|Z_{ij}|\le(1269/250)p_{ij}$. Use this constant in the derivative bounds. Section 10.2 uses only boundedness, independence and the same first two analytic moments, so (44) is unchanged. Retain $H,Q,E,D,\ell,d$ from Section 10, with $Q$ again a matrix. We have $\|D\|\le\alpha$, $\operatorname{tr}D=O(1)$, $D_{ss}=O(1/n)$, $\|\ell\|_2^2\le2\xi^*D\xi$. Also
$$
 \|D\xi\|_\infty\le C\|\ell\|_\infty .
\tag{59}
$$
Indeed $D\xi=E^\top Q\ell$, each column of $E$ has sum $2f_s\le2$, and the inverse of $H$ on $\mathcal U$ has bounded sup norm by the proof for $J_0$ with $\Delta=0$.

For any fixed $q>1$ sufficiently close to 1 so that $\kappa q\alpha<1$, choose a sufficiently small $\delta>0$. Write $\mathcal A=\{d\le\delta\}$. We claim
$$
 \mathbb E\left[{\bf1}_{\mathcal A}
       \exp(q\xi^*D\xi/2)\right]=O(1).
\tag{60}
$$
As in (45) let $X,Y$ be independent real standard Gaussian vectors. Set $a=\sqrt q\,D^{1/2}X$, $b'=\sqrt q\,D^{1/2}Y$. For fixed $\xi$ the exponential in (60) is the Gaussian integral of $\exp(a^\top\operatorname{Re}\xi+(b')^\top\operatorname{Im}\xi)$. After dividing by that integral the weighted Gaussian measure gives $a,b'$ the respective means $qD\operatorname{Re}\xi,qD\operatorname{Im}\xi$ and unchanged covariance $qD$ for each. This follows by completing the square in $X,Y$ before applying $D^{1/2}$, including when $D$ is singular.

On $\mathcal A$ these means have sup norms at most $h/4$ by (59) and the choice of $\delta$. Under the weighted measure the probability of $\|a\|_\infty>h/2$ or $\|b'\|_\infty>h/2$ is at most $O(n)e^{-c n}$ because the coordinate variances are $O(1/n)$. Indeed for a centered real Gaussian of variance $\sigma^2>0$ the probability of absolute value above $r$ is at most $2\exp(-r^2/(2\sigma^2))$ by the exponential moment with multiplier $r/\sigma^2$ and its negative. A zero variance needs no estimate. Thus for large $n$ restricting the Gaussian integral to the stated two sup balls retains at least half its mass. Multiply by two, average, and drop the angle indicator in this nonnegative restricted integral. There $|a_s-\mathrm i b'_s|\le h$. The local bound in (58) gives the upper bound
$$
 2\,\mathbb E\exp\{\kappa(\|a\|_2^2+\|b'\|_2^2)/2\}
             =2\det(I-\kappa q D)^{-1}=O(1).
$$
The last estimate follows from the trace bound as in (45). This proves (60).

Choose the moment exponent $p>1$ in the argument after (45) with $p<q$, reducing $\delta$ until $p(1+4C\delta)\le q$ for the constant in (42). The same proof using (60) gives
$$
 P_n(1,1)e^{-nV_n}
  = C_0(n)\,\mathbb E[{\bf1}_{\mathcal A}e^{-\xi^\top D\xi/2}]+o(1).
\tag{61}
$$
Here the indicator must be kept on the right because (60) gives only a restricted moment.

**PROVED · The Gaussian integral with the indicator.** Let $v=D^{1/2}X$. For fixed $\xi$ the characteristic identity of (47) gives $e^{-\xi^\top D\xi/2}=\mathbb E_X e^{\mathrm i v^\top \xi}$. In (61) restrict this last integral to $\|v\|_\infty\le h/2$. The error after averaging is $o(1)$. In fact the absolute integrand is $e^{-v^\top\operatorname{Im}\xi}$. Its full integral is $\exp((\operatorname{Im}\xi)^\top D\operatorname{Im}\xi/2)$, at most $e^{\xi^*D\xi/2}$. The corresponding shifted Gaussian for $v$ has mean $-D\operatorname{Im}\xi$, bounded by $h/4$ on $\mathcal A$ by (59), and covariance $D$. Its excluded tail is $O(n)e^{-c n}$ as above. Apply (60).

In the restricted integral we may remove $\mathbf 1_{\mathcal A}$ with error $o(1)$. Choose $1<p\le2$ with $\kappa p^2\alpha<1$. Integrating the $p$-th power of the absolute integrand over the angles gives at most $e^{\kappa p^2\|v\|_2^2/2}$ by (58), since $p\|v\|_\infty\le h$. Its Gaussian mean is bounded by $\det(I-\kappa p^2 D)^{-1/2}=O(1)$. Hölder's inequality and (37) give the claimed error. We can now average over the angles exactly and obtain the product in (47), still restricted to the sup ball. Its absolute value is at most $e^{\|v\|_2^2/2}$, with bounded $p'$-th moments whenever $1<p'<1/\alpha$. The original Gaussian probability of the excluded region tends to zero by the same coordinate tail estimate, so Hölder's inequality removes this last restriction. The small-cube estimate and log expansion after (47) now apply verbatim. Thus (61) gives (48) for $(1,1)$.

The trace argument of Section 13.2 has a single residue class for this pair. Equations (49)–(52) follow, proving (54) also for $(1,1)$.

**PROVED · Stress test.** The restricted moment in (60) cannot justify deleting its indicator directly. We cut off the Gaussian coordinates first, using the shifted means controlled by (59). Only then is the exponent uniformly in the local range of (58) and the bad angle event negligible by Hölder's inequality. This order avoids requiring a global subgaussian estimate with parameter $\kappa$.
