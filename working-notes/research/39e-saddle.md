### 39.7. The range of the factorial approximation

**PROVED · Coefficient theorem.** For $N=X,Y$ or $L$ put $W(w)=V_N(w)-V$ and $a=W'(0)>0$. For $t=\ell/n$ positive and sufficiently small choose $x=x(t)>0$ by
$$
 x W'(x)=t,\qquad \sigma^2(x)=xW'(x)+x^2 W''(x).
\tag{347}
$$
Then, uniformly as $\ell\to\infty$ with $0<\ell/n\le t_0$ for some $t_0>0$,
$$
 \frac{\Pr(N=\ell)}{P_n}
  =(1+o(1))\frac{C_N(x)}C
      \frac{e^{nW(x)}}{x^\ell\sqrt{2\pi n\sigma^2(x)}} .
\tag{348}
$$
For fixed $\ell\ge0$ the ratio is asymptotic to $(na)^\ell/\ell!$. All three statistics have the same sharp range for this last approximation. Along any sequence with $0\le\ell\le t_0 n$, the relative error tends to zero exactly when $\ell=o(\sqrt n)$. More precisely, as $\ell/\sqrt n\to b\in[0,\infty)$ the ratio of the true answer to $(na)^\ell/\ell!$ tends to
$$
 \exp\!\left(\frac{V_N''(0)}{2a^2}b^2\right).
\tag{349}
$$
The ratio tends to zero if $\ell/\sqrt n\to\infty$ and $\ell\le t_0n$.

Here and below counts or probabilities are always divided by the zero-event count or probability before applying the factorial approximation. For fixed $\ell$, (327) at $w=z/n$ divided by $P_n$ tends to $e^{az}$ uniformly on a fixed bounded $z$-disk. Extract its coefficient by circle integration. For the growing case, $xW'(x)$ has derivative $a+O(x)$ on the positive real axis, giving the unique small positive solution, $x=t/a+O(t^2)$ and $\sigma^2=t+O(t^2)$. Write $W=\sum_{j\ge1}w_j z^j$ with real coefficients. The bound $1-\cos(j\theta)\le j^2(1-\cos\theta)$ follows by summing $j$ increments of $e^{\mathrm i\theta}$ and squaring moduli. Hence for $x$ sufficiently small
$$
 \operatorname{Re}(W(xe^{\mathrm i\theta})-W(x))
 \le-\frac{a x}2(1-\cos\theta).
\tag{350}
$$
Indeed $\sum_{j\ge2}j^2|w_j|x^j=O(x^2)$ by the convergent power series on a larger disk.

On the circle of radius $x$ extract the coefficient by integration against $e^{-\mathrm i\ell\theta}$, $-\pi\le\theta\le\pi$, with factor $x^{-\ell}/(2\pi)$. Remove $e^{nW(x)}$. Put $u=\theta\sqrt{n\sigma^2(x)}$. The real bound (350) now gives an absolute majorant $K e^{-c u^2}$ using $1-\cos\theta\ge2\theta^2/\pi^2$ by concavity of sine on $[0,\pi/2]$. This majorant includes the bounded amplitude from (327). For bounded $u$, expansion in $\theta$ gives
$$
 n(W(xe^{\mathrm i\theta})-W(x))-\mathrm i\ell\theta
   =-u^2/2+O(n x|\theta|^3)=-u^2/2+O(|u|^3/\sqrt\ell).
$$
The third derivative in angle is bounded by $\sum j^3 |w_j|x^j=O(x)$. The amplitude, after division by the value at zero with the rate removed, is $C_N(x)/C+o(1)$ there by uniform continuity. Integrate on a fixed bounded interval in $u$, then take the interval large by the Gaussian majorant. The integral of $e^{-u^2/2}$ is $\sqrt{2\pi}$, by squaring and using polar coordinates. Since the amplitude at $x$ stays bounded away from zero, this proves (348) with relative error.

Compare with the identical circle argument for $e^{naw}$ at radius $t/a$ and variance $t$, whose coefficient is exactly $(na)^\ell/\ell!$. The quotient is
$$
 (1+o(1))\,\frac{C_N(x)}C\sqrt{\frac{t}{\sigma^2(x)}}\,e^{n\Psi(t)},
 \qquad
 \Psi(t)=W(x)-t-t\log(ax/t).
\tag{351}
$$
Now $t=ax+V_N''(0)x^2+O(x^3)$ gives
$\Psi(t)=V_N''(0)t^2/(2a^2)+O(t^3)$
by expanding the log at 1. The prefactor tends to 1 as $t\to0$ and remains bounded over the stated range. By (346) and (346a) decrease $t_0$ if needed so that $\Psi(t)\le-c t^2$ for all three. This proves (349) and the assertion for $\ell/\sqrt n\to\infty$. Bounded values of $\ell$ are covered by the fixed-coefficient argument. For necessity, if $\ell/\sqrt n$ fails to tend to zero, pass to a subsequence bounded below by a positive number, then one tending to infinity or a finite positive limit. In both cases the ratio fails to tend to 1.

### 39.8. When higher multiplicities first occur

**PROVED · Conditional law.** Let $N=X$ or $Y$. For fixed $j\ge3$ put $d_j=\binom j2$ for $X$, and $d_j=j-1$ for $Y$. Condition on $N=\ell$. Let $R_j$ count labels with exactly $j$ occurrences. If $\ell/n^{1-1/d_j}\to b\in[0,\infty)$ then
$$
 R_j\ \longrightarrow\ \operatorname{Poisson}
       \left(\kappa_j(b/\lambda)^{d_j}\right)
 \quad\text{in distribution,}\qquad
 \Pr\{\exists s:N_s>j\mid N=\ell\}\longrightarrow0.
\tag{352}
$$
If $\ell/n^{1-1/d_j}\to\infty$ with $\ell=o(n)$ then $R_j\to\infty$ in conditional probability. In particular triples first have a nondegenerate law at order $\sqrt n$ for $Y$ and at order $n^{2/3}$ for $X$.

Mark $\omega_j=w^{d_j}$ by multiplying it by $v\in[0,1]$, optionally marking every larger multiplicity too. For these polynomials in $v$ the bounds of Sections 39.1 to 39.4 can be chosen uniformly, since the bounds on $\omega_i$ and the operators at zero are common. Write $V_v$ for the resulting exponent. We claim
$$
 V_v(w)-V_1(w)=(v-1)\kappa_j w^{d_j}+O(|w|^{d_j+1}).
\tag{353}
$$
Indeed the branch is differentiable in $v$ by the same converging iteration on a neighborhood of $[0,1]$, allowing for instance $|v|<2$ in the construction of (328). The stationary derivative is the integral of the direct derivative of $\log U$. Its numerator is $w^{d_j} c(w)^j/j!+O(|w|^{d_j+1})$ because the exponents strictly increase, and its denominator is $1+c(0)+O(|w|)$. The log pair and hence $c$ change by $O(|w|)$. Integration in $v$ gives (353).

Take $\ell\to\infty$, $\ell=o(n)$ and use the unmarked radius of (347) for both coefficients. If $n x^{d_j}$ is bounded and tends to $l$, then on the central arc of bounded $u$ the extra exponential tends to $\exp((v-1)\kappa_j l)$ by (353), and is bounded on the whole circle. The two amplitudes both tend to $C$ before division by the zero-event amplitude. The integral argument for (348) gives that exponential as the limit of the marked coefficient divided by the original coefficient. For bounded $\ell$ use the fixed-coefficient argument, giving limit 1. Since $x\sim\ell/(n\lambda)$, the limit when $\ell/n^{1-1/d_j}\to b$ is $\exp((v-1)\kappa_j (b/\lambda)^{d_j})$.

This coefficient ratio is the conditional probability generating function of the marked count. For completeness, from any subsequence take nested subsequences on which the probability at each nonnegative integer converges, and then take the diagonal. For each $0<v<1$ the tail after degree $h$ is at most $v^{h+1}$. Thus the generating function of the limits is $e^{m(v-1)}$ with $m=\kappa_j(b/\lambda)^{d_j}$. By successively taking $v\downarrow0$, subtracting the constant and dividing by $v$, the limits are $e^{-m}m^i/i!$ at every $i$. They sum to 1, and the same values on every such subsequence prove convergence. Apply the result to marking all multiplicities from $j+1$ on with $b=0$ on that higher scale, giving the second assertion in (352).

For $n x^{d_j}\to\infty$ fix $v=1/2$ and mark just $j$. Bound the marked integral in modulus using (350) for its own exponent (its linear coefficient stays $\lambda$). The Gaussian majorant argument bounds it by a constant times $x^{-\ell} e^{nV_v(x)}/\sqrt{n x}$. Divide by the unmarked asymptotic from (348). This gives at most a constant times $e^{-c n x^{d_j}}$ by (353) and $\kappa_j>0$, hence tends to zero. For every fixed $h$ the probability of at most $h$ such scores is at most $2^h$ times this generating function, proving divergence in probability.

**PROVED · Stress test.** A fixed-coefficient expansion does not imply (349) or (352). For example the second-order term in the exponent stays of constant size at $\ell\asymp\sqrt n$. Inequality (350) controls the entire integration circle with no appeal to independent defects. In (352) the radius is the same for the marked and unmarked integrals, so the two saddle exponents, which can each have large higher-order terms, cancel before taking the small-mark limit.

**PROVED · Multiplicities given $L$.** Put $a=\sum_{j\ge2}\kappa_j$ and $\pi_j=\kappa_j/a$. For fixed $\ell$, given $L=\ell$ the joint law of $(R_j)_{j\ge2}$ converges in total variation to the histogram of $\ell$ independent draws with probabilities $(\pi_j)_{j\ge2}$. Indeed each fixed histogram has probability tending to $\ell!\prod \pi_j^{r_j}/r_j!$ by (345) and the fixed-$\ell$ estimate of Section 39.7. These masses sum to 1 since they count all ordered lists of draws, sorted by histogram. For each $\epsilon>0$ a finite set of histograms has limiting mass at least $1-\epsilon$. On it the absolute differences sum to $o(1)$ and off it they sum to at most $2\epsilon+o(1)$.

For $\ell\to\infty$, $\ell=o(n)$ the empirical frequencies $R_j/\ell$ converge to $\pi_j$ in total variation in conditional probability. More precisely, for every fixed bounded sequence $v_j\ge0$ with at least one positive entry,
$$
 \frac{1}{\ell}\log\mathbb E\left[\prod_{j\ge2}v_j^{R_j}\mid L=\ell\right]
       \longrightarrow \log\sum_{j\ge2}v_j\pi_j .
\tag{353a}
$$
Use $0^0=1$ and the weights $\omega_j=v_j w$ for $j\ge2$. The linear coefficient of the exponent is $a_v=\sum v_j\kappa_j>0$ by (328) and the direct derivative in Section 39.5. The proof of (348) through (351) uses only (327), real power series coefficients and positivity of this linear term. At the marked radius $x_v=t/a_v+O(t^2)$ the amplitude and variance quotient in (351) tend to 1, and $n\Psi_v(t)=O(\ell^2/n)$ by expansion at zero. Thus the log of the marked coefficient divided by the unmarked one is $\ell\log(a_v/a)+O(\ell^2/n)+o(1)$. Division by $\ell$ proves (353a).

For any fixed set $J$ of multiplicities take $v_j=e^h$ on $J$ and 1 elsewhere. With $p=\sum_{j\in J}\pi_j$, the limit in (353a) is $ph+O(h^2)$ for small real $h$. On $\sum_{j\in J}R_j/\ell\ge p+\epsilon$ the marked product is at least $e^{\ell h(p+\epsilon)}$ for $h>0$. Choosing $h$ sufficiently small makes this event have exponentially small probability in $\ell$ by (353a). Use $h<0$ and $p-\epsilon$ for the other side. Apply these bounds to each singleton through a fixed cutoff and to the entire tail above the cutoff. The sum of absolute differences on that tail is bounded by its empirical mass plus its limiting mass, which can be made arbitrarily small in probability by increasing the cutoff. This proves the claimed convergence.

**PROVED · Distinction of scales.** For example (353a) with $v_2=1$ and $v_j=0$ for $j>2$ gives probability $\exp(\ell\log(\lambda/a)+o(\ell))$ of doubles only, given $L=\ell\to\infty$, $\ell=o(n)$. Here $\lambda<a$ since $\kappa_3>0$. In (352) for $X,Y$, doubles only still have probability tending to 1 throughout the ranges below the respective triple thresholds. The strict increase of $d_j$ used in (353) is essential there.
