## 13. General linear scores

### 13.1. The exponential rate for every fixed slope

**PROVED · Theorem.** For $up(i)-vi$ with fixed positive coprime integers $u,v$, let $P_n(u,v)$ be the valid fraction, $r=u+v$, $M=\max(u,v)$ and $m=\min(u,v)$. Define
$$
 (T_{u,v}g)(s)=\frac1u\int_0^1 g(x,(s+vx)/u)\,dx,
 \qquad -v\le s\le u .
$$
Replace $T$ and the score interval in (1) by these choices, retaining the coefficient $-1$ and the constraint $T_{u,v}g\le1$. Call the supremum $V_{u,v}$. Then
$$
 \lim_{n\to\infty} n^{-1}\log P_n(u,v)=V_{u,v}.
\tag{53}
$$
For $M\ge2$ there is also a single positive finite constant $C_{u,v}$ with
$$
 P_n(u,v)=(C_{u,v}+o(1))e^{nV_{u,v}}.
\tag{54}
$$
For $(1,1)$ this section proves (53) and Section 14 proves (54) with a different moment estimate.

**PROVED · Upper bound.** Use $S_n=\{-vn,\ldots,un-1\}$ and $(r-1)n$ auxiliary rows. Each cell has a unique label within its row and its column since $u,v>0$. A competing cell still has two distinct owners, and each auxiliary choice has one. The proof of (2)–(4) therefore applies with $(r-1)n$ replacing $2n$ in the number of auxiliary rows, their total entropy and their clock loss. Specifically, putting $a=(r-1)n$, the auxiliary contribution after removing their bijections is
$$
 a\log a-\sum_s\varphi(h_s)-a-\log(a!)=-\sum_s\varphi(h_s)+O(\log n).
$$
The real-row contribution is unchanged. The case of $D_n>2$ is sufficient because the uniform profile gives $V_{u,v}>-1$. Indeed its vacancy lies strictly between 0 and 1 on a set of positive length. For interpolation use the centered cell noise $uU-vW$ with independent uniforms on $[-1/2,1/2]$. If $K_c$ denotes its density, the contribution of label $k$ in Section 2.3 now uses $K_c(ns-k-(u-v)/2)$, since the cell center has that score shift in integer units. Conditional on $U$ the noise has density $1/v$ on an interval of integer length $v$. Integer translates of that interval cover almost every point exactly $v$ times. Thus the kernel again has translates summing to one, and the convexity comparison in Section 2.3 gives the upper bound.

**PROVED · Interior approximation.** Exchange $u,v$ if necessary by inverting the permutation, which negates the set of scores with the coefficients exchanged. Use $u=M$. At uniform density, the score density is at most $1/M$. If $M\ge2$, mixing with the uniform density gives strict slack as in Section 3. If $M=1$ use instead
$$
 g_0(x,y)=1-\tfrac12(2x-1)(2y-1).
$$
Both marginals are 1, $1/2\le g_0\le3/2$, and at $s\ge0$ the integral of the product $(2x-1)(2x+2s-1)$ over $0\le x\le1-s$ is $(1-s)((1-s)^2/3-s^2)$ by translating $x$ to its interval midpoint. Hence $T_{1,1}g_0(s)=5/6-s/2-s^3/3$ on $[0,1]$, and exchanging the variables gives the same formula at $|s|$. The slack is at least $1/6$.

After mixing with positive weight $\delta$ of the specified profile, both the minimum density and minimum vacancy have positive lower bounds depending on $\delta$. In truncation the marginal repairs add at most $d/u+d/v$ to the line integral by substitution. In smoothing, the shift $(a,c)$ of a density $w$ gives $(T_{u,v}w)(s+va-uc)$. The wrapping error on a section is at most $2B(a/u+c/v)$. Indeed the two vertical strips have total width $2a$, the horizontal strips occupy at most $2uc/v$ in the $x$ coordinate, and the Jacobian is $1/u$. The union of shifted support intervals has bounded length for fixed coefficients. These bounds tend to zero in the order of choices of Section 3. The same entropy estimates therefore produce positive Lipschitz targets with strictly positive vacancies arbitrarily close in value to the supremum.

**PROVED · Lower bound.** In a section $uj-vi=k$, admissible $i$ satisfy $vi\equiv-k\bmod u$. Multiplication by $v$ is one-to-one on residues modulo $u$, since coprimality implies $u\mid v(i-i')$ only if $u\mid i-i'$. Thus exactly one residue is used, including for $u=1$. The mesh along the interval $0\le x<1$, $0\le(k/n+vx)/u<1$ is $u/n$. As in (6), endpoint errors are $O(1/n)$ and each complete mesh interval costs $O(1/n^2)$ because $u,v$ are fixed. Dividing the sum with mesh weights by $u$ gives $T_{u,v}g(k/n)+O(1/n)$. This proves (7) on the new interval. The counting lemma (8) only assumes $O(n)$ labels, distinctness in each row and column, bounded positive weights on the $1/n$ scale and positive label slack. All have just been checked. This proves (53).

### 13.2. Extension of the prefactor argument

**PROVED.** Assume $u=M\ge2$. We give the changes to each estimate where arithmetic or section geometry enters.

1. In (18) replace $-3$ by $-r$ because the board and vacancy masses sum to $r$. The reduced expression (20) is unchanged with the new $T$ and domain. In the cyclic minimization take $q=1-1/u$. Then $T(AB)\le(\max B)\int A/u\le1/(u q)$ after updating the column factor, so the new $H$ is at least $1/(1+1/(u q))=q$. The decrease, Hessian and convergence arguments of Section 7.2 use only the two marginal integrals and the substitution bounds $1/u,1/v$ in place of $1/2,1$. They give continuous factors with $\max Tg_*\le1/u$. This is strictly below $1/2$ for $u>2$, while $u=2$ forces $v=1$ and (24)–(25) give strictness. In the regularity estimate the column equation gives $\omega_B(d)\le C_0\omega_H(ud)$, while the error after approximating $A$ by $L$ is bounded by $C_\epsilon d+\epsilon\omega_B(d/u)/u$. For the Lipschitz part integrate $L((uy-s)/v)B(y)/v$ in $y$ with endpoints clipped to $[0,1]$. These inequalities give Lipschitz factors by choosing $\epsilon C_0<u$.

2. The grid uses $x_i=(i+1/2)/n$, $y_j=(j+1/2)/n$ and $s_k=(k+(u-v)/2)/n$, so $uy_j-vx_i=s_{uj-vi}$. Extend $H$ by 1 off $[-v,u]$, continuously since the endpoint sections have zero length. The integer section mesh just proved also holds for $s_k$ with the shifted sample points. The finite minimization of Section 7.3 applies because $T_n1\le1$ and labels are distinct in each coordinate. It gives (26). The only change to the midpoint comparison in Section 7.4 is for $H-1$ and $\log H$, both Lipschitz and zero off the interval. For either function these shifted samples form the midpoint rule on $[-v+\Delta_n,u+\Delta_n]$ with $\Delta_n=(u-v-1)/(2n)$. The integral changes by $O(1/n^2)$ since the functions vanish at the endpoints and $|\Delta_n|=O(1/n)$. The variation approximation in Section 7.4 works uniformly on these shifted intervals by approximating on a single slightly larger interval. Hence $n(V_n-V_{u,v})\to0$.

3. The permanent estimate uses no labels. In (34) the mean sum $\sum f_s=n$ is unchanged. In (37) and the Fourier net argument take cyclic order $(u+v)n$ and row and column residues $vi,uj$, respectively. Both lists are distinct within themselves because their spans are less than the order. The same circulant restriction and Fourier orthogonality estimates hold. There are $rn$ entries of the angle vector, so only fixed factors such as $\sqrt r$ replace $\sqrt3$. In Section 10 each occurrence of $3n$ is a score dimension or a bound on the number of independent terms, and $rn$ has the same linear size. Each column of $E$ has at most $2n$ entries and the proof of (45) uses precisely the verified strict bound $\alpha<1/2$.

4. In (50) a row-score incidence now requires $k+vi\equiv0\bmod u$ and the point $(x,(s+vx)/u)$ on the board. A column-score incidence requires $uj-k\equiv0\bmod v$ and $((uy-s)/v,y)$ on the board. Split every summation variable by its residue modulo $uv$. For fixed residues both congruences are decided and each restricted sum, with its $1/n$ weight, tends to $1/(uv)$ times the integral by the same bounded-boundary-box argument with mesh $uv/n$. The fixed endpoint shifts have length $O(1/n)$ and do not change these limits. Thus the trace series (51) converges along the full sequence with these kernels and gives (54).

**PROVED · Degenerate and signed scores.** Common nonzero factors do not change equality of scores. A sign change of one coefficient is handled by reflecting the values or positions, which negates one term up to an additive constant. Thus the results describe all nonzero rational ratios by reduction to a positive primitive pair. For irrational $u/v$, an equality at two different rows would imply $u/v=(i-i')/(p(i)-p(i'))$, impossible. If exactly one coefficient vanishes the scores are automatically distinct. In these cases the fraction is 1. If both vanish, the fraction is zero for $n\ge2$.

### 13.3. An explicit expansion for large primitive coefficients

**PROVED.** Write $\tau=m/M$ and $x_+=\max(x,0)$. The following estimate is uniform in $0<\tau\le1$ as $M\to\infty$.
$$
 V_{u,v}=\Phi_{u,v}(1)+\frac1{2M^2}
  \left(\frac{\tau}{15}-\frac{\tau^2}{180}
               -\frac{(2\tau-1)_+^5}{60\tau^4}\right)
               +O(\tau/M^3),
\tag{55}
$$
where $\Phi_{u,v}$ is the functional in (53) and
$$
 \Phi_{u,v}(1)=
 -\sum_{j\ge2}\frac{1-\tau+2\tau/(j+1)}{j(j-1)M^{j-1}} .
\tag{56}
$$
In particular $V_{u,v}=-(1-\tau/3)/(2M)+O(M^{-2})$.

Let $K=T_{u,v}1$ and $u=M$. This trapezoid has height $1/M$, plateau length $M-m$ and two linear ramps of width $m$, by measuring $[0,1]\cap[-s/v,(u-s)/v]$ and dividing by $u$. Hence $\int K^j=M^{1-j}(1-\tau+2\tau/(j+1))$. For $\psi(z)=z+(1-z)\log(1-z)$, integrating the series of $-\log(1-z)$ gives $\psi(z)=\sum_{j\ge2}z^j/(j(j-1))$. At $z=1$ the sum is 1 by telescoping. Thus $\Phi_{u,v}(g)=-\int\varphi(g)-\int\psi(T_{u,v}g)$ and (56) follows, by uniform convergence since the coefficients are summable.

For a function on the board write $\Pi w$ for $w$ minus its row and column means plus its full mean. It has both marginals zero. Its difference from $w$ is a sum of two one-variable functions and is therefore orthogonal to every function with both marginals zero, so $\|\Pi w\|_2\le\|w\|_2$. Put
$$
 F(x,y)=M K(My-mx),\qquad Z=\Pi\log(1-F/M).
$$
For large $M$, $\|Z\|_\infty=O(1/M)$ by the four terms defining $\Pi$. The function $F$ equals 1 except on two corner triangles of total area $\tau$. Subtracting the constant plateau value of $\log(1-F/M)+F/M$ leaves magnitude at most $C/M^2$ there and zero elsewhere, by the log series. Thus
$$
 \|Z+\Pi F/M\|_2=O(\sqrt\tau/M^2),\qquad
 \|\Pi F\|_2\le\|F-1\|_2\le\sqrt\tau .
$$

Convexity of $\psi$ and $\psi'(K)=-\log(1-K)$ give
$$
 \Phi_{u,v}(g)-\Phi_{u,v}(1)\le -\int g\log g+\int gZ
                   \le\log\int e^Z.
$$
The projection can be inserted because $g-1$ has both means zero, and the second inequality follows by integrating $d(g,e^Z/\int e^Z)\ge0$. The last log equals $\|Z\|_2^2/2+O(\tau/M^3)$ since $\int Z=0$ and $\int |Z|^3\le\|Z\|_\infty\|Z\|_2^2$. The additional log remainder is $O((\int Z^2)^2)$. For the reverse inequality take $g=1+Z$. Its marginals are correct, it is positive for large $M$, and its score density is at most $(1+\|Z\|_\infty)/M$. The board entropy costs $\|Z\|_2^2/2+O(\tau/M^3)$ by Taylor expansion with bounded third derivative near 1. The tangent score gain is $\int Z^2$ and its quadratic error is $O(\int (T_{u,v}Z)^2)=O(\tau/M^3)$, since $\psi''$ is bounded on $[0,1/2]$ and Cauchy–Schwarz gives $\int (T_{u,v}Z)^2\le\|Z\|_2^2/M$. This proves the improvement over (56) is $\|\Pi F\|_2^2/(2M^2)+O(\tau/M^3)$.

To evaluate this last norm, $F=1-(x-y/\tau)_+-(1-x-(1-y)/\tau)_+$. Its row mean is $1-\tau(x^2+(1-x)^2)/2$ and its column mean is $1-((1-y/\tau)_+^2+(1-(1-y)/\tau)_+^2)/2$ by integration. The first two moments of $F$ are $1-\tau/3$ and $1-\tau/2$ by the moments of $K$. Thus its variance is $\tau/6-\tau^2/9$. The row-mean variance is $\tau^2/180$ because $\int_0^1(x-1/2)^4dx-(\int_0^1(x-1/2)^2dx)^2=1/80-1/144=1/180$. The column-mean variance is $\tau/10+(2\tau-1)_+^5/(60\tau^4)-\tau^2/9$. Indeed the two fourth powers integrate to $2\tau/5$ before division by four, and the cross term uses $\int_0^d z^2(d-z)^2\,dz=d^5/30$ on the overlap of width $d=(2\tau-1)_+$. Subtracting both variances from the full variance gives (55), since centered row and column functions are mutually orthogonal by integrating one variable at a time.

**PROVED · Stress test.** The primitive reduction is essential. Using a common multiple of the coefficients would insert nonexistent score labels into the capacity calculation. For the constant, the score quadrature also requires the shift $(u-v)/(2n)$. Equal parity alone no longer represents all the incidence restrictions, which is why the trace proof assigns residues modulo $uv$.
