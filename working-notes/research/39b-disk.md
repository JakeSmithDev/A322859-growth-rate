### 39.3. A uniform estimate for the expectation

**PROVED · The rare matrices.** We now show that the expectation in (333) has a nonvanishing analytic limit. We give the changes needed in Sections 9 to 11 because neither the matrix $P$ nor the second analytic moments need be real.

The estimates (36) and (37) hold with a factor $1+\delta$ in the denominator of the exponent in (36) and possibly smaller exponential rates in (37). Indeed the proof of (36) optimizes the multiplier using (334). The circulant argument is unchanged. The rectangular approximation of $P$ in (37) is uniform by (330) and the common Lipschitz bound, with complex constants allowed. In the Frobenius bound on its random error use $|\xi_s|\le4$. As before $\mathbb E\|\ell\|_2^2=O(1)$ by independence and the entry bound.

Write $p^0_{ij}$ for $p_{ij}$ at zero. We have $|p_{ij}-p^0_{ij}|\le K_1r/n$ by Section 39.1. In the maximization (38) put $z_{ij}=\langle u_i,v_j\rangle$, $d_s=\sum_{2j-i=s}p_{ij}(z_{ij}-1)$ and
$$
 L_0=\sum_{ij}p^0_{ij}(1-\operatorname{Re} z_{ij})
     =\tfrac12\sum_{ij}p^0_{ij}\|u_i-v_j\|_2^2 .
$$
With $\bar u,\bar v$ the vector averages, both sets of sums of the perturbation vanish, so
$$
 \sum_{ij}(p_{ij}-p^0_{ij})(z_{ij}-1)
     =\sum_{ij}(p_{ij}-p^0_{ij})\langle u_i-\bar u,v_j-\bar v\rangle .
$$
This is $O(rL_0)$. Indeed the bound on the entries and $2ab\le a^2+b^2$ bound it in modulus by
$K_1r(\sum\|u_i-\bar u\|_2^2+\sum\|v_j-\bar v\|_2^2)/2$.
The parenthesis is at most $n^{-1}\sum_{ij}\|u_i-v_j\|_2^2$ by expanding the squares (the remaining term is $n\|\bar u-\bar v\|_2^2$). Use the positive lower bound in (33) for $p^0$.

It follows, using also $|p_{ij}|\le(1+O(r))p^0_{ij}$ and the section Cauchy–Schwarz bound in Section 9.3, that
$$
 \operatorname{Re}\sum_s d_s\le-(1-O(r))L_0,\qquad
 \sum_s|d_s|^2\le(1+O(r))2\alpha L_0.
\tag{335}
$$
The quantity $\Theta(Z)-n-\operatorname{Re}\mu$ is the supremum of $\operatorname{Re}\sum_s(1+\xi_s)d_s$. For each choice the expected exponential of $p$ times this expression inside the supremum is at most 1 by (334), (335) when $p>1$ is close enough to 1 and $r$ small. This uses $2(1+\delta)\alpha<1$. The net in Section 9.3 works without change for complex coefficients on the rectangles, since the sum of absolute Fourier coefficients there used only their moduli. Replacing $d$ by a representative at distance $\epsilon'\sqrt n$ changes the objective by at most $4\sqrt3\epsilon' n$ by (332). Apply (38), take the log of the sum bound and then let $\epsilon'\downarrow0$ as in (39). This proves (39) and (40) uniformly.

**PROVED · Typical matrices.** Use $H_w,Q_w,E_w$ from Sections 10.1 and 10.3 with the present $P$ and put $D_w=E_w^\top Q_w E_w$. The subspace $\mathcal U$ and missing direction are unchanged by the exact row and column equations. We have
$$
 \|H_w-H_0\|+\|Q_w-Q_0\|+\|E_w-E_0\|_F=O(r).
\tag{336}
$$
For the first and third terms sum squared entry bounds. For the inverse use a geometric series on $\mathcal U$ and the gap in (33) at zero. Also $\|P-J_n\|\le b+O(r)<1$. In the proof of (41) start with the positive lower bound for $\|H_w q\|_2/\|q\|_2$ on $\mathcal U$ from (336), and use $|Z_{ij}|\le4|p_{ij}|=O(1/n)$ for the off-diagonal row bounds and for the absolute sums in the derivative differences. This gives the same contraction and estimates (41) to (43) for $d=\|\Delta\|+\|\ell\|_\infty$ below a fixed small cutoff. Completing the square uses only the symmetry under transpose. The trace comparison leading to (44) uses the norms unchanged. The variance bound after grouping the terms by score still holds since the fourth absolute moments are bounded. In the mean of the two-factor trace $\mathbb E\xi_s^2=-\gamma_s$ now gives the deterministic contribution $-\sum_{ij}p_{ij}^2\gamma_{2j-i}$. Thus the replacement for $C_0(n)$ in (44) is
$$
 C_0(n,w)=\exp\left\{-\frac12\sum_{ij}p_{ij}^2\gamma_{2j-i}
    +\frac12\sum_{l\ge1}\frac{\operatorname{tr}((B_0^\top B_0)^l)}l\right\},
 \qquad B_0=P-J_n .
\tag{337}
$$

To justify averaging with complex $D_w$, put $F=E_w-E_0$ and use the real positive semidefinite majorant
$$
 \mathcal A=(1+K_2r)D_0+K_2 r^{-1}\operatorname{Re}(F^*F).
$$
Here real part is entrywise. For a complex vector $x$,
$\|Fx\|_2^2\le2(\|F\operatorname{Re}x\|_2^2+\|F\operatorname{Im}x\|_2^2)=2x^*\operatorname{Re}(F^*F)x$.
By Section 10.3, $\|E_0 x\|_2^2\le2x^*D_0x$. Expand $x^\top D_w x$ using $E_w=E_0+F$. The term involving only $E_0,Q_0$ is bounded by $x^*D_0 x$ by its real square root. The change in $Q$ in that term costs $O(r)x^*D_0x$. The remaining terms cost at most a constant times $r\|E_0x\|_2^2+(1+1/r)\|Fx\|_2^2$ by $2ab\le r a^2+b^2/r$. Taking $K_2$ sufficiently large thus gives
$$
 |x^\top D_w x|\le x^*\mathcal A x,\quad
 \|E_w x\|_2^2\le K_3 x^*\mathcal A x,\quad
 \|\mathcal A\|\le\alpha+O(r),\quad \operatorname{tr}\mathcal A=O(1).
\tag{338}
$$
For the last two estimates use $\operatorname{tr}\operatorname{Re}(F^*F)=\|F\|_F^2=O(r^2)$, which bounds its norm by positivity.

Choose $q>1$ with $2q(1+\delta)\|\mathcal A\|$ uniformly below 1 by decreasing $r$. For any independent entries of $x$ satisfying (334), the two real Gaussian integrations of (45) give
$$
 \mathbb E\exp(q x^*\mathcal A x/2)
 \le\det(I-2q(1+\delta)\mathcal A)^{-1}=O(1).
\tag{339}
$$
For $x=\xi$, $\ell=E_w\xi$. With $1<p<q$, take the cutoff for $d$ small enough to absorb the error $O(d\|\ell\|_2^2)$ in (43) using (338), so that the $p$-th absolute moment on this event is bounded by (339) times a constant. By the same truncation in probability as for (46), with (40) on the exceptional event,
$$
 Z_n(w)e^{-nV_n(w)}
       = C_0(n,w)\mathbb E e^{-\xi^\top D_w\xi/2}+o(1).
\tag{340}
$$
All bounds used in this passage were uniform on the disk.
