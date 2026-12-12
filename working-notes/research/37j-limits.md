### 37.16. From falling factorials to the distribution

**PROVED · Both signs of the exponential moment.** Take $\sqrt k\le b_k=o(k)$ and put $s_k=b_k^2/k$. For fixed $\lambda\in\mathbb R$ we will show
$$
  \log\mathbb E\exp\left(\lambda\frac{b_k}k(X_i-\mu_i)\right)
                 =s_k\{\lambda^2\sigma^2(z)/2+o(1)\}.
\tag{274aq}
$$
For $\lambda=0$ the assertion is exact. Otherwise choose the first case of Section 37.15 if $\lambda>0$ and the second if $\lambda<0$. Then $\lambda(X_i-\mu_i)=|\lambda|(Z-kw_k)$ since $Y_i=k-X_i$.

Put $t=|\lambda|b_k/k$, $u=e^t-1$, $\nu=kw_k u$. Let $L$ have probabilities $e^{-\nu}\nu^l/l!$ on the nonnegative integers. By the binomial expansion of $(1+u)^Z$,
$$
 \mathbb E e^{t(Z-kw_k)}
       =e^{\nu-tkw_k}\,\mathbb E_L F_L,\qquad
        F_l=\mathbb E(Z)_l/(kw_k)^l.
\tag{274ar}
$$
Here $F_l=0$ for $l>k$. The mean parameter $\nu$ is between two positive constant multiples of $b_k$ since $u=t+O(t^2)$ and $w_k$ is bounded above and away from zero.

We justify using (274aj) inside the average. For all $l$ we have $F_l\le w_k^{-l}$ since $Z\le k$, and for $D$ sufficiently large
$$
 \mathbb E_L[{\bf1}_{L>D b_k}F_L]\le
   e^{-D b_k}\mathbb E_L(e/w_k)^L
     =\exp\{-D b_k+\nu(e/w_k-1)\}\le e^{-b_k}.
$$
For fixed $\epsilon>0$, $\Pr(|L-\nu|>\epsilon b_k)\le2e^{-c_\epsilon b_k}$ for some $c_\epsilon>0$. Indeed the exponential moment of $\pm a(L-\nu)$ is $\exp(\nu(e^{\pm a}-1\mp a))$ by summation. With $0<a<1$ the exponent is at most $2\nu a^2$ by the series, and we can choose $a$ small enough to have $2\nu a^2\le a\epsilon b_k/2$. Divide by $e^{a\epsilon b_k}$ on the corresponding tail. For $l\le D b_k$ the bound (274aj) gives $|\log F_l|=O(s_k)$ uniformly as $s_k\ge1$. Since $s_k=o(b_k)$, both exceptional parts are negligible relative to the contribution from $|L-\nu|\le\epsilon b_k$, increasing $D$ to cover that interval. On it we may replace $L^2$ by $\nu^2$ in (274aj) at cost $O(\epsilon s_k)$ for $0<\epsilon<1$. Bounding the average above and below this way and letting $\epsilon$ tend to zero gives
$$
    \log\mathbb E_L F_L
                 =-\frac{\nu^2\theta_k}{2k w_k^2}+o(s_k).
$$
The series for $e^t$ gives $\nu-tkw_k=kw_k t^2/2+O(kt^3)$ and $\nu^2/(k w_k^2)=kt^2+O(kt^3)$. Here $kt^2=\lambda^2 s_k$, $kt^3=o(s_k)$ and in either case $w_k-\theta_k=v_k-\chi_k$. This proves (274aq). The $O(1)$ difference between $\mu_i$ and $kv(i/k)$ costs $O(b_k/k)=o(s_k)$.

**PROVED · Normal limit.** Set $b_k=\sqrt k$ in (274aq), using the continuum centering. This gives convergence of exponential moments for every real argument to those of a centered normal variable of variance $\sigma^2(z)$. The last two paragraphs of the proof in Section B.2 apply verbatim. Their inputs are these two-sided exponential moments, which bound those of the absolute value, and the Gaussian integral. They give convergence of every integer moment and convergence of distribution functions. For real absolute moments use bounded continuous truncations and the uniform exponential bound for the omitted tails. In detail, on any fixed compact interval a continuous truncated function is uniformly approximated by step functions whose intervals have endpoints of zero limiting mass. The tails of $|x|^p$ beyond $R$ for fixed $p\ge0$ are at most $\sup_{t\ge R}t^pe^{-t}$ times the expectation of $e^{|x|}$. This tends uniformly to zero. The first and second moment convergence give the assertion about variances in (274af).

**PROVED · Moderate deviations.** Now $s_k\to\infty$. For either sign put $D_k=\pm(X_i-kv(i/k))/b_k$ and $\Lambda_k(a)=s_k^{-1}\log\mathbb E e^{s_kaD_k}$. By (274aq) we have $\Lambda_k(a)\to a^2\sigma^2(z)/2$ for every fixed real $a$. For $t>0$ and $a=t/\sigma^2(z)$, dividing the exponential moment by $e^{s_kat}$ gives the upper bound in (274ag).

For the lower bound choose $\epsilon>0$ and $a=(t+\epsilon)/\sigma^2(z)$. Weight the original probability by $\exp(s_k(aD_k-\Lambda_k(a)))$, which integrates to one. Under this probability $D_k$ lies between $t$ and $t+2\epsilon$ with probability tending to one. Indeed for each sign and $h=\epsilon/\sigma^2(z)$, the log probability divided by $s_k$ that $\pm(D_k-(t+\epsilon))\ge\epsilon$ is bounded above by
$$
 \Lambda_k(a\pm h)-\Lambda_k(a)\mp h(t+\epsilon)-h\epsilon
        \ \longrightarrow\ -\epsilon^2/(2\sigma^2(z)) .
$$
On the indicated interval undoing the weight costs at most a factor $\exp(s_k(a(t+2\epsilon)-\Lambda_k(a)))$ in the denominator. Thus the lower limit in (274ag) is at least $a^2\sigma^2(z)/2-a(t+2\epsilon)$. Letting $\epsilon\downarrow0$ gives the required lower bound.

**PROVED · Stress test.** In (274ar) a negative value of $u$ would leave alternating terms and invalidate the probability argument. Replacing $X_i$ by its exact complement $Y_i$ before expanding avoids this. The equality $w_k-\theta_k=v_k-\chi_k$ for both choices is essential in obtaining the same constant on the two sides.
