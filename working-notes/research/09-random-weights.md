## 9. Random complex weights and large deviations

**PROVED · Setup.** For large $n$ let $P=(p_{ij})$ be the real matrix of (26). This uppercase $P$ without a subscript denotes a matrix. The probability of a valid permutation is $P_n$. We have fixed constants
$$
 0<c/n\le p_{ij}\le C/n,\qquad f_s\le\alpha<1/2,\qquad
 \|P-J_n\|\le b<1 .
\tag{33}
$$
For the last inequality choose $0<c<1$ in the entry bound. Write $P=cJ_n+(1-c)W$ for a nonnegative matrix $W$ with row and column sums 1. Then $\|Wx\|_2^2\le\sum_{ij}W_{ij}|x_j|^2=\|x\|_2^2$ by convexity, so on the orthogonal complement of constants $P$ contracts by $1-c$ and $P-J_n$ annihilates constants.

### 9.1. Exact cancellation and an exponential moment bound

**PROVED.** Independently for each score $s$ choose $\theta_s$ on $[0,2\pi]$ with density $(1+\cos\theta)/(2\pi)$ and set
$$
 \eta_s=2e^{\mathrm i\theta_s},\quad \xi_s=\eta_s-1,\quad
 Z_{ij}=p_{ij}\eta_{2j-i},\quad \Delta=Z-P,\quad \mu=\sum_s f_s\xi_s.
$$
Integrating the Fourier modes gives $\mathbb E\eta=1$, $\mathbb E\eta^j=0$ for $j\ge2$. Thus $\mathbb E\xi=0$, $\mathbb E\xi^2=-1$ and $|\xi|\le3$. In particular
$$
 \mathbb E(e^{-f\xi}\eta^l)=
  e^f\begin{cases}1-f&l=0,\\1&l=1,\\0&l\ge2.\end{cases}
$$
This follows by expanding the absolutely convergent exponential, since $|\eta|=2$. Multiplying over all scores cancels every invalid permutation. For a valid one the factors $p_{ij}$ supply one $h_s$ per occupied score and the expectation supplies $h_s$ at every vacant score. Using $\sum f_s=n$, (26) and (27), we obtain the exact identity
$$
 \mathbb E [e^{-\mu}{\cal P}(Z)]=P_n e^{-nV_n}.
\tag{34}
$$

For all complex $z$ we have the bound
$$
 \mathbb E e^{\operatorname{Re}(z\xi)}\le e^{|z|^2}.
\tag{35}
$$
Write $x=\operatorname{Re}z$, $t=|z|^2$, and put $A(t)=\sum_{j\ge0}t^j/(j!)^2$ and $B(t)=\sum_{j\ge0}t^j/(j!(j+1)!)$. Expanding $\exp(z e^{\mathrm i\theta}+\bar z e^{-\mathrm i\theta})$ and integrating selects matching powers for the constant part of the density and powers differing by one for its cosine part. The result including the shift is $e^{-x}(A+xB)$. Now $A=B+tB'$ and $B'\le B/2$ coefficientwise since the coefficient ratio is $1/(j+2)$. Therefore $\log B\le t/2$ by integration from zero, and
$$
 e^{-x}(A+xB)=B e^{-x}(1+tB'/B+x)\le B e^{tB'/B}\le e^t.
$$
For deterministic complex $d_s$, independence and (35) imply
$$
 \Pr\left(\left|\sum_s d_s\xi_s\right|>z\right)
 \le 4\exp\left(-z^2/(8\sum_s |d_s|^2)\right)\quad(z>0).
\tag{36}
$$
One of the two signed real or two signed imaginary parts must exceed $z/\sqrt2$. For each use the exponential moment with multiplier $z/(2\sqrt2\sum |d_s|^2)$ and divide by the exponential at that threshold. If all coefficients are zero the probability is zero.

### 9.2. Exceptional outcomes

**PROVED.** Write $\ell=(\Delta{\bf1},\Delta^\top{\bf1})$. For every fixed $\delta>0$ there is $c_\delta>0$ such that for large $n$,
$$
 \Pr(\|\Delta\|+\|\ell\|_\infty>\delta)\le e^{-c_\delta n}.
\tag{37}
$$
For each entry of $\ell$ the scores are distinct and the sum of squared weights is $O(1/n)$, so use (36) and sum over $2n$ entries. Also $\mathbb E\|\ell\|_2^2=O(1)$ by independence. For the operator norm, regard the $3n$ consecutive labels as residues of a cyclic group of order $m=3n$. The matrix $(\xi_{2j-i})_{ij}$ is a submatrix of the circulant $(\xi_{v-u})_{u,v}$ because the residues $2j$ for $0\le j<n$ are distinct. The vectors $m^{-1/2}(e^{2\pi\mathrm i ju/m})_u$ are an orthonormal basis by summing a geometric series. Multiplying by the circulant shows its norm is $\max_j|\sum_s\xi_s e^{2\pi\mathrm i js/m}|$.

By (26) and continuity, for any fixed $\epsilon>0$ approximate $P$ entrywise to error $\epsilon/n$ by a sum of a fixed number of rectangular blocks of constants $c_{ab}/n$. Use a fixed fine rectangular partition and evaluate $g_*$ once per rectangle. The error after multiplying entrywise by $\xi$ has Frobenius norm at most $3\epsilon$. The norm of each block is at most $|c_{ab}|/n$ times the circulant norm, since restricting rows and columns cannot increase the norm. Choose $3\epsilon<\delta/4$ and apply (36) to each of the $3n$ Fourier sums with a fixed positive multiple of $n$ as threshold. This proves (37).

### 9.3. Bounding the permanent on exceptional outcomes

**PROVED · Scaling inequality.** For a complex matrix $Z$ with $|Z_{ij}|\le C'/n$, define
$$
 \Theta(Z)=\max\operatorname{Re}\sum_{ij} Z_{ij}\langle u_i,v_j\rangle
$$
over unit vectors in $\mathbb C^{2n}$, with inner product conjugate-linear in its first argument. A maximizer exists by compactness. We claim uniformly
$$
 |{\cal P}(Z)|\le\exp\{\Theta(Z)-n+o(n)\}.
\tag{38}
$$

At a maximum let $d_i,e_j$ be the sums of the real terms in the respective rows and columns. Each is nonnegative since otherwise flipping that vector's sign increases the objective. Both sets of sums total $\Theta$. For arbitrary complex $x_i,y_j$, append the coordinate $t x_i$ to $u_i$ and $t y_j$ to $v_j$, then normalize each to unit length. This is still allowed because $2n$ vectors span at most $2n$ dimensions. The coefficient of $t^2$ in the real objective for real $t$ must be nonpositive. Expanding the two normalizing factors gives
$$
 2\operatorname{Re}(x^*Zy)\le\sum_i d_i|x_i|^2+\sum_j e_j|y_j|^2 .
$$
For $\epsilon=n^{-1/8}$ set $W_{ij}=Z_{ij}/\sqrt{(d_i+\epsilon)(e_j+\epsilon)}$. Substitute vectors divided by the same square roots in the inequality and vary a phase. Taking unit vectors gives $\|W\|\le1$. Also $\|W\|_F\le C'/\epsilon$.

Use the complex Gaussian representation of Section 8.1 with this $W$ in place of $B$, taking the full product $\prod_i X_i\prod_jY_j$. No zero-sum condition is required for this product. Arithmetic–geometric means bound its modulus by $(S/n)^n$, so $|{\cal P}(W)|\le h_n(\sigma)$. With $b'=1+\epsilon$ the generating function bound of (30) gives
$$
 \log h_n(\sigma)\le n\log(1+\epsilon)+
               \frac{\sum_j\sigma_j}{\epsilon}
 \le n\epsilon+C'\sqrt n/\epsilon^2=o(n)
$$
when the left side is finite, with the zero case immediate. Scaling back contributes at most $\exp(\Theta-n+n\epsilon)$ by $\log x\le x-1$ on each factor. This proves (38).

**PROVED · A subexponential moment.** For some $p>1$,
$$
 \mathbb E|e^{-\mu}{\cal P}(Z)|^p\le \exp(o(n)).
\tag{39}
$$
Here $p$ is a scalar moment exponent. For any admissible unit vectors write $z_{ij}=\langle u_i,v_j\rangle$ and
$$
 d_s=\sum_{2j-i=s} p_{ij}(z_{ij}-1),\qquad
 L=\sum_{ij}p_{ij}(1-\operatorname{Re}z_{ij})=-\operatorname{Re}\sum_s d_s .
$$
Then $\Theta(Z)-n-\operatorname{Re}\mu$ is the supremum of $\operatorname{Re}\sum_s\xi_s d_s-L$. Since $|z_{ij}|\le1$, Cauchy–Schwarz within each label gives
$$
 \sum_s |d_s|^2\le \alpha\sum_{ij}p_{ij}|z_{ij}-1|^2\le2\alpha L.
$$
Choose $p>1$ with $2\alpha p<1$. For each fixed choice, (35) bounds the expected exponential of $p$ times this objective by $\exp((2\alpha p^2-p)L)\le1$.

We must control the supremum before taking expectation. For each fixed $\epsilon>0$, the set of vectors $(d_s)_s$ admits a net of radius $\epsilon\sqrt n$ in Euclidean norm, with at most $\exp(o_\epsilon(n))$ **actual** representatives. Here $o_\epsilon(n)/n\to0$ for fixed $\epsilon$. To construct one, first use the rectangular approximation of (37) with entry error $\tau/n$. It changes any $d_s$ by at most $2\tau$, since there are at most $n$ cells of each label. For the approximating vector take the Fourier transform $\widehat d(j)=m^{-1}\sum_s d_s e^{-2\pi\mathrm i js/m}$, $m=3n$. Its sum of absolute values is bounded by a constant depending only on the approximation. Indeed, for one rectangle $I\times J$ with coefficient $c/n$, the part containing $z_{il}$ has Fourier coefficient
$$
 \frac{c}{mn}\left\langle
 \sum_{i\in I}e^{-2\pi\mathrm i ji/m}u_i,\,
 \sum_{l\in J}e^{-4\pi\mathrm i jl/m}v_l
 \right\rangle .
$$
By orthogonality the sums over $j$ of the two squared norms are $m|I|$ and $m|J|$, using again that the $2l$ are distinct residues. Cauchy–Schwarz bounds the sum of absolute coefficients by $|c|$. The constant $-1$ term has the same bound using constant unit vectors. Sum over the fixed rectangles.

If this absolute sum is at most $K$, keeping the $q$ largest Fourier coefficients leaves squared tail at most $K^2/q$, since each discarded coefficient is at most $K/q$. Fourier orthogonality multiplies the squared error by $m$ on returning to the original coordinates. Choose $\tau$ sufficiently small, then $q$ sufficiently large and round the retained complex numbers to a sufficiently fine fixed mesh in the disk of radius $K$. This makes total error at most $\epsilon\sqrt n/2$. There are at most $(C_\epsilon m)^q$ rounded descriptions, as $q$ is fixed. Take one actual vector from every nonempty description. The triangle inequality proves the net claim.

Replacing a vector by its representative changes the objective by at most $4\sqrt{3}\epsilon n$, using $|\xi_s|\le3$ and the formula for $L$. Bound the maximum of the exponentials by their sum on the net, apply the preceding fixed-vector bound and (38), divide the resulting log by $n$ and take the upper limit. This gives at most $4p\sqrt{3}\epsilon$ for every $\epsilon>0$. This proves (39). Finally, for the exceptional event in (37), Hölder's inequality gives
$$
 \mathbb E\big[|e^{-\mu}{\cal P}(Z)|\,{\bf1}_{\rm exceptional}\big]
 \le \exp(o(n))\exp(-c_\delta n(1-1/p))=o(1).
\tag{40}
$$
Here the two-factor Hölder bound follows by dividing the factors by their respective $L^p,L^{p/(p-1)}$ norms and integrating $uv\le u^p/p+v^{p/(p-1)}(1-1/p)$ for $u,v\ge0$, obtained by minimizing in $u$.

**PROVED · Stress test.** Pointwise cancellation of invalid permutations does not allow one to discard rare complex matrices just because their probability is small. The scale bound (38), the net with a fixed accuracy before $n\to\infty$, and the strict inequality $2\alpha p<1$ together provide the required estimate (40).
