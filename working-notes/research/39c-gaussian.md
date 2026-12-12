### 39.4. Replacing the quadratic average

**PROVED.** We give an argument using just the first two analytic moments for the main term in (340). Write $\Gamma=\operatorname{diag}(\gamma_s)$ and take the square roots close to 1 by (331). Let $\zeta_s=\mathrm i\sqrt{\gamma_s}\,G_s$ with $G_s$ independent real standard Gaussians independent of the angles. Then $\zeta_s$ also has mean zero and second analytic moment $-\gamma_s$. It satisfies (334), since the real linear functional has variance at most $|d|^2|\gamma_s|$ with $|\gamma_s|\le1+O(r)$. The same bound holds for $\xi_s,\zeta_s$ multiplied by a real number in $[0,1]$. Consequently (339) holds uniformly for every vector with independent entries chosen in this way.

Set $D=D_w$ and $F(x)=e^{-x^\top D x/2}$. Replace coordinates one at a time. Taylor expand in the varying coordinate $x_s$ from zero through order two, keeping the others fixed. All three expected terms agree by independence and the two moment equalities. For the third derivative at a vector with that coordinate scaled by $t\in[0,1]$, the formula in terms of this vector $y$ is
$$
 \partial_s^3 F(y)=F(y)\{3D_{ss}(Dy)_s-(Dy)_s^3\}.
$$
We have $|D_{ss}|=O(1/n)$ and $\|D_{s,*}\|_2=O(n^{-1/2})$ by $D=E_w^\top Q_w E_w$, the column bound $\|(E_w)_{*,s}\|_2=O(n^{-1/2})$, and (336). For any fixed $k\ge1$, the $k$th absolute moment norm of $(Dy)_s$ is $O_k(n^{-1/2})$. Indeed (36) with the enlarged denominator gives a tail at most $4e^{-cn t'^2}$ at $t'>0$. Integrating the tail against $k(t')^{k-1}$ gives the assertion by substituting $\sqrt n\,t'$. Also $x_s$ has bounded moments of every fixed order by (334), and $F(y)$ has a bounded $q$th absolute moment by (338), (339).

The integral remainder has absolute expectation bounded by the integral of $\mathbb E|x_s^3\partial_s^3 F(y)|$ times $(1-t)^2/2$. Apply Hölder first with exponents $q,q/(q-1)$ to $F$ and the rest, then Cauchy–Schwarz to separate the coordinate and the derivative polynomial. The result is $O(n^{-3/2})$, uniformly in $s,t,w$. The same bounds ensure integrability of the retained terms. Summing the two remainders for each of $3n$ replacements yields
$$
 \mathbb E F(\xi)=\mathbb E F(\zeta)+O(n^{-1/2})
   =\exp\left(\frac12\sum_{l\ge1}
       \frac{\operatorname{tr}((\Gamma^{1/2}D_w\Gamma^{1/2})^l)}l\right)
       +O(n^{-1/2}).
\tag{341}
$$
For the second equality the matrix $S=\Gamma^{1/2}D_w\Gamma^{1/2}$ has norm at most $\alpha+O(r)<1$ by (336) and Section 10.3. At real $w$ it is real symmetric, so orthogonal diagonalization and scalar Gaussian integration give the stated series for $\mathbb E\exp(G^\top S G/2)$. Both sides are analytic throughout the small disk. For the expectation expand the exponential using the integrable majorant $\exp(\|S\|\|G\|_2^2/2)$ with a uniform norm bound below 1 for fixed dimension. For the series use the norm bound and the dimension. The equality on the real interval forces every power series coefficient at 0 to agree by successively dividing the difference by $w$ and taking the limit. This proves (341).

**PROVED · Limit of the scalar factors.** Define $C(w)$ as the limit of (337) times the exponential in (341). To see that the logarithms given by these formulas converge uniformly, the $l$th trace of $S$ is bounded in modulus by
$$
 \|E_w\Gamma^{1/2}\|_F^2\,\|Q_w\|\,\|S\|^{l-1},
$$
by the Frobenius trace bound, with the first two factors bounded. The other series has the bound in (28). For each fixed power the truncation of $Q_w E_w$ in (50) works with a common geometric bound, since the constant directions are the same and $\|P-J_n\|<1$ with a fixed gap. The trace error proof there uses the two Frobenius factors with $\Gamma^{1/2}$ inserted, still bounded. At fixed truncation apply the parity Riemann sums of Section 11.1 with $G$ in place of $g_*$, using (330), and multiply the score columns by
$$
 \left(1-\frac{U_{cc}(c(s),w)}{U(c(s),w)h(c(s),w)^2}\right)^{1/2}
$$
on the branch near 1. By (330), (331) this replaces the exact multiplier with uniform error $O(1/n)$. This kernel and $G$ have uniformly bounded Lipschitz norms on their domains, so the boundary boxes and all other errors have the same uniform bounds as in Section 11.1. The scalar sum in (337) converges by the board midpoint rule with the square of this extra multiplier at the score. Thus each fixed trace converges uniformly, and the summable bounds prove the assertion for the series. As in Section 39.1 the limit of the logarithms is analytic in the interior. Its exponential never vanishes, is real positive on the real diameter and gives (51) at zero. Equations (330), (340), (341) prove (327) on a slightly smaller closed disk.

**PROVED · Stress test.** Matching analytic moments alone does not justify applying the quadratic exponential to the replacements. Without an absolute moment bound the Taylor remainder could dominate the main term. The key strict inequality is $2(1+\delta)\alpha<1$ at the unperturbed optimum. The real matrix in (338) preserves room in that inequality with only an $O(r)$ norm loss and bounded trace. Thus (339) applies to all intermediate vectors in the replacement, including those with a fractional Gaussian coordinate.
