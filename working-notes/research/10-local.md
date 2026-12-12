## 10. Estimating the principal contribution

### 10.1. Scaling typical complex matrices

**PROVED.** Write
$$
 H=\begin{pmatrix}I&P\\ P^\top&I\end{pmatrix},\qquad
 {\cal U}=\{(u,v)\in\mathbb C^{2n}:\sum u_i=\sum v_j\}.
$$
Here $H$ denotes a matrix, independently of the earlier vacancy function. It annihilates $({\bf1},-{\bf1})$. On the common constant vector it acts as multiplication by 2. On pairs with both sums zero the off-diagonal part has norm at most $b$ by (33). Hence $H$ on $\mathcal U$ is real symmetric positive with spectrum in $[1-b,2]$. Write $Q$ for its inverse there, extended by zero on the missing direction.

Put $d=\|\Delta\|+\|\ell\|_\infty$. For $d$ sufficiently small we will scale $Z$ to a complex matrix $W_{ij}=Z_{ij}\exp(u_i+v_j)$ with every row and column sum 1. Let $w=(u,v)\in\mathcal U$, and let $F(w)$ denote these sums minus 1. It maps into $\mathcal U$ and $F(0)=\ell$. Its derivative at zero is
$$
 J_0=H+\operatorname{diag}(\ell)+
              \begin{pmatrix}0&\Delta\\ \Delta^\top&0\end{pmatrix}.
$$
Thus $\|J_0-H\|\le d$ because the norm of the off-diagonal block matrix is $\|\Delta\|$. If $d<(1-b)/2$ this derivative is invertible on $\mathcal U$ with inverse norm at most $2/(1-b)$ by the lower bound on $\|J_0 w\|_2$. The inverse also has bounded sup norm, uniformly in $n$. Indeed, if $y=J_0 w$, each diagonal entry has modulus at least $1-d$ and the other entries of any row have Euclidean norm at most $2C/\sqrt n$ by (33). Thus
$$
 (1-d)\|w\|_\infty\le\|y\|_\infty+(2C/\sqrt n)\|w\|_2
 \le (1+4\sqrt2 C/(1-b))\|y\|_\infty .
$$

For $\|w\|_\infty\le1$ the derivative difference $J(w)-J_0$ has absolute row and column sums $O(\|w\|_\infty)$ because $|Z_{ij}|=2p_{ij}$ and $|e^z-1|\le e^{|z|}|z|$. Hence both its sup and Euclidean operator norms obey that bound. For the latter, if the largest absolute row and column sums of a matrix $D$ are $a,b'$, then $|\sum_j D_{ij}x_j|^2\le a\sum_j|D_{ij}|\,|x_j|^2$ and summing gives $\|D\|^2\le ab'$. For $d$ sufficiently small, $w\mapsto w-J_0^{-1}F(w)$ is therefore a contraction with factor at most $1/2$ on the sup ball of radius $2\|J_0^{-1}\|_{\infty\to\infty}\|\ell\|_\infty$, and takes zero to the half-radius ball. It therefore takes the ball to itself by the triangle inequality. Starting at zero, successive differences in sup norm are bounded by the radius times $2^{-j}$ at step $j\ge1$. Their sum converges, so the iterates converge in this closed finite-dimensional ball. Continuity gives a fixed point, and two fixed points would have distance at most half their distance, forcing equality. The solution satisfies
$$
 \|w\|_\infty=O(\|\ell\|_\infty),\qquad
 \|w\|_2=O(\|\ell\|_2),\qquad
 \|w+Q\ell\|_2=O(d\|\ell\|_2).
\tag{41}
$$
For the last two estimates integrate the derivative on the segment from zero to $w$, giving $0=\ell+Hw+O_2(d\|w\|_2)$, where $O_2$ bounds Euclidean norm. Use the lower bound $1-b$ to absorb the error for small $d$, then apply $Q$.

Define $\mathcal L(w)=\sum_{ij}Z_{ij}e^{u_i+v_j}-\sum_i u_i-\sum_jv_j$. At the solution this equals $n-\sum_a w_a$. At zero its value is $n+\mu$, gradient $\ell$, and Hessian $J_0$. Integrating the derivative bounds for $J(w)$ twice, then replacing $J_0$ by $H$, gives
$$
 -\sum_a w_a-\mu
 =\ell^\top w+\tfrac12w^\top H w+O(d\|w\|_2^2)
 =-\tfrac12\ell^\top Q\ell+O(d\|\ell\|_2^2).
\tag{42}
$$
The last equality follows by completing the square with $w+Q\ell$ and (41). These are complex bilinear forms, without conjugation.

The scaled $W$ has $\|W-Z\|_F=O(\|w\|_\infty)$ by the entrywise bound on $Z$. Thus $B=W-J_n$ obeys the hypotheses of (28) uniformly for small enough $d$, with gap at least $(1-b)/2$. By scaling the permanent back and writing $B_0=P-J_n$, we get on $d\le\delta$ for a fixed sufficiently small $\delta$,
$$
 e^{-\mu}{\cal P}(Z)=
 \exp\{-\tfrac12\ell^\top Q\ell+O(d\|\ell\|_2^2)\}
 \left[\exp\!\left(\tfrac12\sum_{l\ge1}
   \frac{\operatorname{tr}((B^\top B)^l)}{l}\right)+o(1)\right].
\tag{43}
$$

### 10.2. The correction from using each score only once

**PROVED.** By (37), $d\to0$ in probability, and by the second-moment bound in Section 9, $\|\ell\|_2^2$ is bounded in probability. Indeed its probability of exceeding $M$ is at most $\mathbb E\|\ell\|_2^2/M$. Consequently their product tends to zero in probability by first taking $M$ large and then $n$ large.

For every fixed $l\ge2$, the trace in (43) differs from $\operatorname{tr}((B_0^\top B_0)^l)$ by a quantity tending to zero in probability. Telescope the $2l$ factors. One difference has operator norm $o(1)$ in probability, two other factors have bounded Frobenius norms and the rest have bounded operator norms. Apply the trace inequalities of Section 8 after cycling factors. The geometric trace bounds give uniformly small tails. At $l=1$ there are only two factors and the difference matters. Since $\|W-Z\|_F$ tends to zero in probability and all Frobenius norms involved are bounded on $d\le\delta$,
$$
 \operatorname{tr}(B^\top B)-\operatorname{tr}(B_0^\top B_0)
 =2\sum_{ij}(B_0)_{ij}p_{ij}\xi_{2j-i}
        +\sum_{ij}p_{ij}^2\xi_{2j-i}^2+o_{\Pr}(1).
$$
Here $o_{\Pr}(1)$ denotes convergence to zero in probability. Each sum groups into independent score terms with deterministic coefficients $O(1/n)$, since each label has at most $n$ cells of weights $O(1/n)$. The expected squared modulus of each centered sum is $O(1/n)$ because the coefficients are squared, $|\xi|\le3$, and the cross expectations vanish. Both sums are therefore within $o_{\Pr}(1)$ of their means, which are respectively 0 and $-\|P\|_F^2$ using $\mathbb E\xi^2=-1$. We conclude that the bracket in (43) is bounded and equals
$$
 C_0(n)+o_{\Pr}(1),\qquad
 C_0(n)=
 e^{-\|P\|_F^2/2}\det(I-B_0^\top B_0)^{-1/2}.
\tag{44}
$$
The determinant is positive since $\|B_0\|\le b<1$. The scalar log series on its eigenvalues identifies it with the exponential. In particular $C_0(n)$ is bounded above and away from zero.

### 10.3. Averaging the quadratic term

**PROVED.** Define the real $2n$ by $3n$ matrix $E$ by adding $p_{ij}$ in row $i$ and row $n+j$ of column $2j-i$ for every cell. Label columns by $S_n$. Each such location is used at most once. Then $\ell=E\xi$. Set $D=E^\top Q E$. This is positive semidefinite. For any vector $w=(u,v)$,
$$
 \|E^\top w\|_2^2
 =\sum_s\left|\sum_{2j-i=s}p_{ij}(u_i+v_j)\right|^2
 \le\alpha\sum_{ij}p_{ij}|u_i+v_j|^2=\alpha w^*Hw .
$$
Applying this to $Q^{1/2}w$ shows $\|D\|\le\alpha$. Further, $\operatorname{tr}D\le\|Q\|\|E\|_F^2=O(1)$ since $\|E\|_F^2=2\|P\|_F^2$, and $D_{ss}=O(1/n)$ since each column of $E$ has at most $2n$ entries of size $O(1/n)$. Finally $\|\ell\|_2^2\le2\xi^*D\xi$, since $\ell\in\mathcal U$ and $Q\ge I/2$ there.

We record an integrability estimate. For fixed $q>0$ with $2q\alpha<1$,
$$
 \mathbb E\exp(q\xi^*D\xi/2)\le\det(I-2qD)^{-1}=O(1).
\tag{45}
$$
Let $X,Y$ be independent real standard Gaussian vectors of length $3n$, independent of the angles. For fixed $\xi$ the exponential on the left equals the expectation over $X,Y$ of
$$
 \exp\{\sqrt q(X^\top D^{1/2}\operatorname{Re}\xi
                     +Y^\top D^{1/2}\operatorname{Im}\xi)\}.
$$
This follows by completing the square in each Gaussian integral. For fixed $X,Y$, (35) bounds the angle expectation by $\exp(qX^\top D X+qY^\top D Y)$. Diagonalizing $D$ by an orthogonal change of variables, the Gaussian density is unchanged and each one-dimensional integral for an eigenvalue $\lambda$ gives $(1-2q\lambda)^{-1/2}$ by rescaling. Both vectors together yield (45). Its log bound follows from $-\log(1-x)\le x/(1-x)$ and the trace and norm bounds on $D$.

Choose $\delta>0$ in (43) so small that for some $p>1$, $q=p(1+4C\delta)$ satisfies $2q\alpha<1$, where $C$ bounds the error constant in (42). This is possible by (33). By (45), the right side of (43) on $d\le\delta$ has uniformly bounded $p$-th absolute moment. Indeed $|\xi^\top D\xi|\le\xi^*D\xi$ by factoring $D^{1/2}$, and $\|\ell\|_2^2\le2\xi^*D\xi$. The same moment bound holds for $e^{-\xi^\top D\xi/2}$. Thus (40), (43) and (44) imply
$$
 P_n e^{-nV_n}
   = C_0(n)\,\mathbb E e^{-\xi^\top D\xi/2}+o(1).
\tag{46}
$$
To justify the passage to the mean, on the good event both the exponent error and the bracket error tend to zero in probability. Since the main random exponential is bounded in probability by (45), the difference from the proposed main term also tends to zero in probability. Multiplying by the good-event indicator preserves uniform $p$-th moments. For a sequence $Y_n$ with these moments and tending to zero in probability, $\mathbb E|Y_n|$ is at most $\epsilon+(\mathbb E|Y_n|^p)^{1/p}\Pr(|Y_n|>\epsilon)^{1-1/p}$, tending to zero as $n\to\infty$ then $\epsilon\downarrow0$. The omitted part of the main term is negligible by the same bound and (37).

Let $X$ be a real standard Gaussian vector and put $v=D^{1/2}X$. The Gaussian characteristic identity gives
$$
 \mathbb E_\xi e^{-\xi^\top D\xi/2}
 =\mathbb E_X\prod_s e^{-\mathrm i v_s}(1+\mathrm i v_s).
\tag{47}
$$
Indeed for a real standard Gaussian $G$, $\mathbb E e^{zG}=e^{z^2/2}$ extends to complex $z$ because the power series integrates absolutely on bounded $z$-sets by the integrability of $e^{R|G|}$, and the coefficients agree by the real formula. With $z=\mathrm i(D^{1/2}\xi)_j$ this gives the equality before the angle average. Interchanging expectations is allowed since (35) bounds the conditional absolute expectation by $e^{\|v\|_2^2}$, integrable by $2\alpha<1$. Now $\mathbb E_\xi e^{\mathrm i v_s\xi_s}=e^{-\mathrm i v_s}(1+\mathrm i v_s)$ from Section 9.

The absolute product in (47) is at most $e^{\|v\|_2^2/2}$. This majorant has bounded $p$-th moments for any fixed $1<p<1/\alpha$ by the same Gaussian integration and trace bound. Also
$\mathbb E\sum_s|v_s|^3=(\mathbb E|G|^3)\sum_s D_{ss}^{3/2}=O(n^{-1/2})$.
Thus with probability tending to one every $|v_s|<1/2$ and the sum of cubes tends to zero in probability. On this event
$$
 \log(1+\mathrm i v_s)-\mathrm i v_s=v_s^2/2+O(|v_s|^3)
$$
by bounding the remaining log series geometrically. The product therefore differs from $e^{\|v\|_2^2/2}$ by $o_{\Pr}(1)$ and the moment argument after (46) applies. Integration gives
$$
 \mathbb E_\xi e^{-\xi^\top D\xi/2}
    =\det(I-D)^{-1/2}+o(1).
$$
Inserting this in (46) proves
$$
 P_n e^{-nV_n}=C_n+o(1),\qquad
 C_n=\frac{\exp(-\|P\|_F^2/2)}
 {\sqrt{\det(I-B_0^\top B_0)\det(I-D)}} .
\tag{48}
$$

**PROVED · Stress test.** Using only $\|\Delta\|\to0$ inside the determinant in (43) would incorrectly discard $e^{-\|P\|_F^2/2}$. The two-factor trace in (44) is the exception to the operator-norm argument. The signed second moment $-1$, the small variance after grouping by scores and the separate uniform-integrability estimates are all needed.
