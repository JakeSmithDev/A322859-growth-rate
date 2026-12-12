### 37.14. Fluctuations of the available choices

**PROVED · Statement.** The two tails in (274ad) have a common quadratic rate at all scales between $\sqrt k$ and $k$. More precisely let $i/k\to z\in[0,1]$ with $0\le i\le k$. There is a continuous function $\sigma^2(z)>0$ such that
$$
     \frac{X_i-kv(i/k)}{\sqrt k}\ \Longrightarrow\
              N(0,\sigma^2(z)),
\qquad
     \frac{\operatorname{Var}X_i}k\ \longrightarrow\ \sigma^2(z).
\tag{274af}
$$
Convergence of the scaled variables holds in all moments as well. If $\sqrt k\ll b_k\ll k$, meaning that both successive ratios tend to zero, then for each sign and fixed $t>0$,
$$
 \lim_{k\to\infty}\frac{k}{b_k^2}
    \log\Pr\{\pm(X_i-kv(i/k))\ge t b_k\}
                 =-\frac{t^2}{2\sigma^2(z)}.
\tag{274ag}
$$
We give the variance formula first. Sections 37.15 and 37.16 prove the probability limits.

**PROVED · Formula.** Use the exact finite matrix $P$ in (274v) and its real incidence matrix $E_0$ in (274w). The row index runs over the real and dummy copies of $[0,k)$, the column index over $[0,2k)$ and the score index over $[-k,2k)$. In this proof put
$$
 \begin{aligned}
   M_0&=\begin{pmatrix}I&P\\P^\top&I\end{pmatrix}-E_0E_0^\top,\qquad
   z_0=({\bf1},-{\bf1})/\sqrt{4k},\qquad T=M_0+z_0z_0^\top,\\
   a_j&=B_jH_{j-i},\qquad v_k=k^{-1}\sum_j a_j=\mu_i/k,\qquad
       a^*_s=a_{s+i},\\
   h&=(0,\ v_k{\bf1},\ a),\qquad g=h-E_0 a^*,\\
   \chi_k&=k^{-1}g^\top T^{-1}g,\qquad
        \sigma^2(z)=\lim_{k\to\infty}(v_k-\chi_k).
 \end{aligned}
\tag{274ah}
$$
The three portions of $h$ are real rows, dummy rows and columns. Extend any column list in a shifted expression by zero outside its range. The star here denotes the shift from columns to scores. The sums of the row and column halves of $h$ agree, as do those of every incidence column, so $h,g$ are orthogonal to $z_0$. The inverse in (274ah) is thus the gauge inverse of $M_0$ on the needed vector.

To prove existence and continuity of the limit, $T$ lies between $\gamma I$ and $2I$ for some $\gamma>0$ and large $k$. This follows as in Section 37.12 from the norm gap on the gauge, the section inequality there and the added eigenvalue 1 on its orthogonal complement. Consequently
$$
       T^{-1}=\tfrac12\sum_{l\ge0}(I-T/2)^l
$$
with tail after $l=L$ bounded in norm by $\gamma^{-1}(1-\gamma/2)^{L+1}$, by diagonalizing the real symmetric matrix. The squared norm of $g$ is $O(k)$ since all absolute row sums of the incidence matrix are bounded and $h,a^*$ have bounded entries. Therefore it suffices to take limits in each fixed polynomial expression $k^{-1}g^\top T^j g$.

These limits use the kernels of check 5 after (274w). A row or column entry of $P$ supplies $G(x,y)$ or $B(y)$, the two incidence blocks use $G(x,s+x)$ and $G(y-s,y)$ on the indicated board, and the gauge terms supply $\pm1/4$, each with step $1/k$. The lists $a,a^*$ use $B(y)H(y-z)$ and $B(s+z)H(s)$ with zero extension. Also $v_k\to v(z)$ by Section 37.13. Expanding a fixed product and removing identity factors gives sums with one normalized step per free index, including the initial $1/k$. All factors are bounded. For the clipping of $a^*$ at the two ends discard strips of total width $O(|i/k-z|+1/k)$ in the score variable, with the same order of error by counting mesh points. Off these strips Lipschitz continuity gives uniform convergence. The remaining boundaries are fixed affine cuts as in the proof of (274w), affecting only $O(1/k)$ of the mesh boxes. Thus each limit is the corresponding integral. Moving $z$ changes the integrals continuously by the same strip and Lipschitz bounds. The common geometric bound gives a continuous limiting $\chi(z)$, proving that the limit defining $\sigma^2(z)$ exists.

**PROVED · Nondegeneracy.** For real arrays on the square use the form
$$
 [\psi,\phi]=\sum_{rj}p_{rj}\psi_{rj}\phi_{rj}-
      \sum_s\left(\sum_{\substack{r\ {\rm real}\\j-r=s}}p_{rj}\psi_{rj}\right)
            \left(\sum_{\substack{r\ {\rm real}\\j-r=s}}p_{rj}\phi_{rj}\right).
$$
It is nonnegative on squares by Cauchy–Schwarz on each section since its mass is at most one. Take $\psi_{rj}=H_{j-i}$ on dummies and $\psi_{rj}=-B_{j-r+i}$ on real rows. For any $w=(u,v')$ put $\phi_{rj}=u_r+v'_j$. Directly $[\phi,\phi]=w^\top M_0w$ and $[\psi,\phi]=g^\top w$. In the second identity the dummy part gives $h^\top w$. On score $s$ the real multiplier $-B_{s+i}$ is reduced by the factor $1-f_s=H_s$, giving $-a^*_s$. Minimizing $[\psi-\phi,\psi-\phi]$ over the gauge by completing the square yields
$$
        k\chi_k\le[\psi,\psi]
            =\sum_j B_jH_{j-i}^2+\sum_j B_j^2 H_{j-i}f_{j-i}.
$$
Subtract from $k v_k$ and use $H_s+f_s=1$. Hence
$$
 \sigma^2(z)\ \ge\
   \int_0^2 B(y)(1-B(y))H(y-z)(1-H(y-z))\,dy>0 .
\tag{274ai}
$$
Indeed $0<B<1$, $H>0$, and $1-H(s)>0$ on $(-1,2)$ by positivity of $G$ on each section of positive length. Conversely $\chi_k\ge\|g\|_2^2/(2k)\ge v_k^2/2$ by the upper bound on $T$ and the dummy entries of $g$. In particular $\sigma^2(z)<v(z)$.

**PROVED · Stress test.** The variance of the sum of the cell statistic $\psi$ alone would use $[\psi,\psi]$ in place of $kv_k$. The positive difference in (274ai) cannot be neglected. Each availability indicator asks for two simultaneous vacancies, one of a column and one of a score. The next calculation keeps those two tests together.
