### 38.21. An inverse check for the two variances

**PROVED · The inverse kernel.** Here is a calculation of the remaining two limits in the comparison table of Section 38.17, with a separate check on $\sum\mu_i$ and $B_0$. Work again with $K$ extended by zero on constants. Put
$$
       J=(I+K)^{-1}-I=\Gamma-\Pi .
$$
The last equality holds by (324r) on centered functions and by annihilation on constants. In the eigenbasis of (324e) the inverse acts by $(1+\lambda_i)^{-1}$, with value one on constants. Its norm is at most one and $\|J\|_F\le\|K\|_F<1/2$ because the nonzero eigenvalues of $J$ are $-\mu_i$. In particular $J$ has an integral kernel. For instance its finite eigenfunction kernels are Cauchy in squared-integral norm by orthogonality and their limit acts as the indicated operator by the operator norm bound.

Take the signed polynomial trial $\widehat K$ of Section 38.18 and a trial $\widehat J$ of degree 30 represented by its two matrices on the upper triangle, with transposition for the lower triangle. Test $\|\widehat J\|_F<1/2$ by the squared integral. Test the entries of
$$
               \widehat J+\widehat K+\widehat K\widehat J
$$
in absolute value on both triangles by the exact product rule (C.6) and (C.4), with degree $27+30+1=58$. If the maximum bound is $b_*$, the residual norm is at most $\sqrt8\, b_*$ because there are eight entries over the two signs. Apply the true inverse to the residual with $\widehat K$ changed to $K$. The product inequality in Section 38.18 proves
$$
       \|\widehat J-J\|_F\le r=3b_*+\tfrac32\kappa .
$$
No invertibility assumption on the trial is needed.

For $\sum\mu_i$ use
$$
      \sum_i\mu_i=T_1+\langle K,J\rangle_F,
      \qquad \sum_i\mu_i^2=\|J\|_F^2 .
$$
These are the scalar identity $\mu_i=\lambda_i-\lambda_i\mu_i$ summed in the eigenbasis and the norm formula. Replacing the inputs by trials costs at most $4\kappa+(\kappa+r)/2$ and $r$ respectively by splitting each product. The second quantity divided by eight is the limiting variance of $X_k+U$ under $\mathbb V$, by the log moment bound used for (324u) and the replacement of the normals in (324b).

**PROVED · Prefix and log tests.** For (324v) integrate in the prefix endpoint first. The kernel for this integration is $F(y,y')=1-\max(y,y')$ as in Section 38.17. It has norm $\|F\|_F\le1$. We get
$$
                 \lim\mathbb E_{\mathbb V} W
                   =2/3+4\langle J,F\rangle_F .
$$
Absolute integrability follows from Cauchy–Schwarz and bounded indicators. In a diagonal sign block $\sigma$ of the folded coordinates of Section 38.18, the entry of $F$ is
$$
    \tfrac18\left[1-|y_i-y'_j|
               +\sigma(1-|y_i+y'_j-1|)\right],
   \qquad y_i=\frac{2i+t}4,\quad y'_j=\frac{2j+w}4 .
$$
Indeed multiply out the two changes of variables. The two terms obtained by reflecting neither or both coordinates sum to $1-|y_i-y'_j|$, and the two single reflections give $1-|y_i+y'_j-1|$. The factor $1/8$ includes the weight $1/4$ and the two normalized sign coefficients. Only these diagonal blocks are needed since $J$ preserves the signs. On $t<w$, $y_i>y'_j$ precisely for $i>j$, and $y_i+y'_j>1$ precisely for $i=j=1$ away from the boundary. Thus the kernel in brackets is affine there. Integrate its product with $\widehat J$ by the triangle rule and double for the other triangle. The total error is at most $4r$.

For (324s) use the centered log trial of (274). Write $p(z)$ for the centered polynomial in $z=2\min(y,1-y)$. The bound on its uncentered cosine coefficient sum is $1/2$. Thus after centering its squared-integral norm is at most $1/2$, where the norm includes the square root. Its distance from the true centered log in this norm is at most $10^{-69}$ since projecting off constants is a contraction. In the sign coordinates it has only the positive block, with entries $p_i(t)/\sqrt2$ for
$$
                     p_0(t)=p(t/2),\qquad p_1(t)=p(1-t/2).
$$
Hence the trial variance equals
$$
       \tfrac12\int_0^1 p(z)^2\,dz
          +\tfrac12\sum_{i,j}\int_{t<w}
            p_i(t)\widehat J^+_{ij}(t,w)p_j(w)\,dt\,dw .
$$
We used $\Gamma=\Pi+J$, the factor $1/2$ in (324s) and equality of the integrals on the two triangles. Products with a monomial $t^a w^b$ of the kernel are integrated by multiplying the coefficient vectors of $t^a p_i(t)$ and $w^b p_j(w)$ against the matrix $1/((l+1)(l+k+2))$ in their respective power indices $l,k$. The error from the two logs is below $10^{-68}$ by the true inverse norm, and that from the kernel is at most $r/8$ by the squared norm of the centered trial and the outside factor $1/2$.

**PROVED · A ratio of determinants.** There is an independent check on the normalizer that needs no eigenvalue or inverse trial. Let $D_s,D_d$ be the limits of the determinants of the sum and difference systems in Section 15.3 with the true $g_*$. Their product has a positive limit by (52) and the perturbations of Sections 15.2–3, since the same averaging argument there holds for the bounded Lipschitz $g_*$. For the difference system, eliminating scores gives $I-A_m A_m^\top$ where $A_m$ is the weighted grid of $S_x$. The limiting log determinant is
$$
                 \log D_d=-\tfrac12\iint g_*^2-E_0 .
$$
Indeed $A_m$ converges to $S_x$ as a step kernel in squared-integral norm by the boundary estimate. The squared operator norm is eventually below $3/4$ by the bound on $X$ in (324r). The trace of $A_m A_m^\top$ tends to the squared kernel integral of $S_x$, equal to $\iint g_*^2/2$ by $s=2y-x$. At every higher power the trace has the limit used in (324g) by the cyclic products there. The log determinant expansion is justified by bounding each trace at power $l$ by $(3/4)^{l-1}$ times the bounded first trace. This proves existence of both limits. Combining the formula with (52) and (324p) cancels the squared density, giving
$$
                          B_0=\sqrt{2D_d/D_s}.
$$

Here are explicit errors for this evaluation. On the paired grids before the change (66), interpolate from the true density to the degree-26 trial. This is the same trace-zero change as in Section 15.2 up to the pairing adjustments of vanishing Frobenius norm, with bounds $5,3$ there for the inverse norm and Frobenius distance from identity. For detail, the original lower spectral bound exceeds $0.21$ for all large sizes, the perturbation from (62) is at most $\sqrt6\,\eta+o(1)$ and the starting distance is below $\sqrt8+o(1)$. These bounds leave the needed strict margins. In sum and difference coordinates the derivative of the difference of log determinants inserts the orthogonal sign matrix $-I,I$ on these blocks inside the trace. The change has zero trace separately in both blocks by (65), so the identity part of the inverse still cancels. Multiplying by the sign matrix preserves the Frobenius bound. This gives the same bound $15\sqrt6\,\eta$ as in (64) on the difference of the two log determinant errors. The four residual tests (68) add at most $32\cdot10^{-23}$ to that bound. Use the four downward values at 22 places printed in Section 15.5. Each exceeds $1/2$, so the log loss from truncating each is at most $2\cdot10^{-22}$ by the derivative of the log. With $\eta=30\cdot4\cdot10^{-22}$, after the factor $1/2$ the total log error is less than $3\cdot10^{-19}$. Use the rational square root and exponential bounds of Section 15.5.

**NUMERICAL · Results.** The generator `code/law_inverse.py` used the inverse construction of `code/green.py` on the two centered blocks, with initial degree 88, decimal precision 70 and projection to degree 30. The residual check uses the stored polynomial `data/law-inverse.json` and the preceding inverse trial. The largest residual bound was below $1.43\cdot10^{-26}$. The logs are `data/law-inverse.txt` and `data/law-inverse-check.txt`. The latter also verifies containment in the previous intervals for $\sum\mu_i$ and $B_0$.

| Limit or constant | Lower | Upper |
|:--|--:|--:|
| Variance in (324s) | 0.004334819957054778 | 0.004334819957054782 |
| $\mathbb E_{\mathbb V} W$ | 0.534715377154745195 | 0.534715377154745280 |
| $\sum\mu_i$ | 0.622254999724633902 | 0.622254999724633977 |
| $\operatorname{Var}_{\mathbb V}(X_k+U)$ | 0.014071216963053081 | 0.014071216963053085 |
| $B_0$ | 1.411976918620143287 | 1.411976918620143289 |

**NUMERICAL · Failed reflection check.** A first version used the argument $1+t/2$ in the second panel of the log calculation. The exact zero-mean check failed. The corrected version checks the mean and the entire uniform squared norm against the original one-variable calculation.

**PROVED · Stress test.** The representatives in (66) are in the first half of each **panel**. The second column representative $1/2+t/4$ exceeds $1/2$, so replacing $1-|y_i+y'_j-1|$ by $y_i+y'_j$ throughout would also give an incorrect prefix integral. Reflecting the two coordinates individually in the formula for $F$ gives both cases above. The separate $B_0$ calculation does not require either of these panel substitutions in a column integral.
