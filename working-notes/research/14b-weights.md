### 14.2. A different score variable

**PROVED · Two moment bounds.** Let $w=e^{\mathrm i\theta}$ with the same angle density as in Section 9. Use independent copies of
$$
 \eta=Q(w)/1000,\quad \xi=\eta-1,\qquad
 Q(w)=\sum_{j=1}^{10}a_j w^j
$$
with coefficients in increasing order
$$
 (2000,-913,578,-418,319,-252,202,-162,130,-102).
$$
Since $\mathbb E w=1/2$ and $\mathbb E w^j=0$ for $j\ge2$, this still gives $\mathbb E\eta=1$, $\mathbb E\eta^j=0$ for $j\ge2$ and $\mathbb E\xi^2=-1$. Here $|\eta|\le1269/250$ by addition and $|\xi|\le7$. We use
$$
\begin{aligned}
 \mathbb E e^{\operatorname{Re}(z\eta)}&\le1
                  &&\text{if } |z+R|\le R,\quad R=37/50,\\
 \mathbb E e^{\operatorname{Re}(z\xi)}&\le e^{\kappa|z|^2/2}
                  &&\text{if } |z|\le h,\quad \kappa=27/20
\end{aligned}
\tag{58}
$$
for some fixed $h>0$. In particular $\alpha<R$ and $\kappa\alpha<1$.

For the local bound, the covariance of the real and imaginary parts of $\xi$ is zero by reflection. Since $\mathbb E\eta^2=0$ their variances are respectively $\mathbb E|\eta|^2/2-1$ and $\mathbb E|\eta|^2/2$. The larger is
$$
 \frac{\sum a_j^2+\sum_{j=1}^9 a_j a_{j+1}}{2\cdot10^6}
 =\frac{1337499}{10^6}<\kappa ,
$$
by integrating the constant and first Fourier modes. The exponential expansion has zero linear mean and the terms of degree three and higher have sum in absolute value at most $e^{7|z|}(7|z|)^3/6$. Taking $h$ small enough and using $1+t\le e^t$ proves the bound.

For the disk bound it suffices by convexity on line segments to check $z=R(v-1)$ with $v=e^{\mathrm i t}$. Put $x=\sin^2(t/2)$, $b=2R(1269/250)$. Then $|\operatorname{Re}(z\eta)|\le b\sqrt x$. In the expectation on the first line of (58) subtract 1 and truncate the exponential through degree 40. The absolute tail is at most
$$
 \frac{b^{41}x}{41!(1-b/42)}<3\cdot10^{-14}x,
$$
since $x^{41/2}\le x$. The retained part is a polynomial $p(x)$ with zero constant term. We specify all finite arithmetic for bounding it.

Let $q_{ji}$ be the coefficient of $w^i$ in $Q(w)^j$, zero outside its support, initialized with $q_{00}=1$ and computed by convolution with the ten coefficients. Define
$$
 m_{jk}=\sum_i q_{ji}(2q_{ki}+q_{k,i-1}+q_{k,i+1}) .
$$
Integration of the three Fourier modes gives $\mathbb E Q(w)^j\overline{Q(w)}^k=m_{jk}/2$. Start $L_{-40},\ldots,L_{40}$ at zero. For each $j,k\ge0$ with $j+k\le40$ and $0\le l\le j+k$, add to $L_{l-k}$ the rational
$$
 \frac{m_{jk}}{2j!k!}
 \left(\frac{R}{2000}\right)^{j+k}
 (-1)^{j-l}\binom{j+k}{l}.
$$
This expands $(v-1)^j(v^{-1}-1)^k=(-1)^k(v-1)^{j+k}v^{-k}$ in the truncated exponential of $(z\eta+\bar z\bar\eta)/2$. The resulting coefficients satisfy $L_l=L_{-l}$. Form $B_0=2$, $B_1=2-4x$, $B_{l+1}=(2-4x)B_l-B_{l-1}$. These are $v^l+v^{-l}$ by multiplication. Hence $p=L_0-1+\sum_{l=1}^{40}L_l B_l$, and $p(0)=0$ because $z=0$ there. Write $p(x)=\sum c_j x^j$. The 40 comparisons given by this arithmetic are
$$
 100\sum_{j=0}^i c_{j+1}\binom ij/\binom{39}j<-1
 \qquad(0\le i\le39).
$$
These are precisely the Bernstein coefficients of $100p(x)/x$ by Section 6.4. Thus $p(x)\le-x/100$ for the full interval. Adding the tail verifies (58).

**NUMERICAL · Integer and fraction check.** The script `code/contour.py` gives all range endpoints in `data/contour.txt`, including an upper bound $-0.014288042534$ on the largest degree-39 coefficient of $p(x)/x$. In particular the finite checks have a margin exceeding $0.004$ relative to the threshold $-0.01$.
