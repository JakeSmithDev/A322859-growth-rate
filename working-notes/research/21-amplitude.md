## 21. A rational check on the size of the oscillation

**NUMERICAL.** A check independent of all permutation counts gives
$$
 0.181717951635410734\le\Delta_*\le 0.181717951635442735 .
\tag{100}
$$
The inputs are `data/refined.json` and `data/parity.json`. The latter was proposed by `code/parity_trial.py`, with raw output in `data/parity-trial.txt`. The integer and fraction checks use `code/certify.py --deep` and `code/parity_check.py`, with output in `data/certify-deep.txt` and `data/parity-check.txt`. The proof of the oscillation in Sections 16–20 uses no computer calculation.

### 21.1. An error estimate including the edges of the board

**PROVED.** The $L^2$ bound (62) alone gives no control at $x=0,1$. We prove that the refined trial $G$ satisfies
$$
 \sup_{[0,1]^2}|G-g_*|\le10^6\epsilon,\qquad
            \epsilon=4\cdot10^{-22},
\tag{101}
$$
when panel boundary values are taken from either adjacent panel. Use a tilde to denote the trial factors in this subsection. Before gauge normalization they satisfy $0.95<\widetilde A<1.05$, $1.33<\widetilde B<1.88$ and $0.51<\widetilde H<1.01$ by the coefficient checks. Normalize the first two factors as in Section 7, dividing the first by its geometric mean, in $[0.95,1.05]$, and multiplying the second by the same number. They remain within the end-of-round bounds of Section 7.2. The product is unchanged.

Replace $\widetilde H$ temporarily by $H_0=(1+T(\widetilde A\widetilde B))^{-1}$. The change is at most $\epsilon$ by division of the score residual. Since $\widetilde A\widetilde B<2$, the two new marginal errors are at most $3\epsilon$ in sup norm. Hence the norm of the gradient in (23) is at most $5\epsilon$. On the segment from the trial logs to the optimal logs both first factors lie in $[1/2,2]$ and both second factors in $[1/2,4]$. Thus the reduced vacancy is at least $1/5$ and reduced board density at least $1/20$, giving a Hessian lower bound $1/100$. Integrating (23) and using the zero gradient at the optimum gives an $L^2$ difference of the log pair at most $500\epsilon$. By the bounded exponential derivatives and Cauchy–Schwarz,
$$
 \|A-\widetilde A\|_1\le1000\epsilon,\qquad
 \|B-\widetilde B\|_1\le2000\epsilon .
$$
Splitting the product in $T$ as in Section 7.2 bounds $\|H-H_0\|_\infty$ by $(4\cdot1000/2+2\cdot2000)\epsilon$. Thus $\|H-\widetilde H\|_\infty\le6001\epsilon$.

In the row and column reciprocal equations, the differences of the corresponding denominators computed with the trial factors and the exact factors are bounded by $(2000+4\cdot6001)\epsilon$ and $(1000+2\cdot6001)\epsilon$ respectively, by adding and subtracting a mixed product using $H\le1$. Since the old residuals are at most $\epsilon$ and the exact factors at most 2 and 4, the sup errors of $A,B$ are at most $2(1+2\cdot26004)\epsilon$ and $4(1+4\cdot13002)\epsilon$. For instance
$|\widetilde A-A|=A|\widetilde A/A-1|$, and $\widetilde A/A$ is the trial factor times the exact row denominator. Splitting $G-g_*$ into the three factor differences now costs at most
$$
 (4\cdot104018+2\cdot208036+8\cdot6001)\epsilon<10^6\epsilon,
$$
using the exact $H$ in the first two terms. This proves (101).

### 21.2. Response polynomials

**PROVED.** For each $e=1,-1$ write $\tau=-e$. Reflection invariance of $g_*$ follows by reflecting the unique optimizer of Section 7, using continuity for the boundary values. Hence $L(1-s)=R(s)$ away from finitely many endpoints. The operators $S,S^*$ intertwine reflection in the two domains by substitution. Thus $Y_e(1-s)=\tau Y_e(s)$ almost everywhere and $U_e(1-x)=\tau U_e(x)$. Moreover
$$
 \langle W_e,Y_e\rangle=2\langle L,Y_e\rangle=4U_e(0),
 \qquad
 \Delta_*=\frac{U_{-1}(0)-U_1(0)}8.
\tag{102}
$$
The first equality uses $W_e=L+\tau R$ and reflection. The second uses $s=2y$ in $(S Y_e)(0)$, and the last follows by subtracting the two coefficients in (75).

For a proposed pair $u,v$ approximating $U_e,Y_e$, the input gives polynomial $u$ on $[0,1]$ and two panels $v_0(t)=v(t-1)$ and $v_1(t)=v(t)$ on $[0,1]$. Use $v(2-t)=\tau v_0(t)$ on the remaining panel. The checked symmetries are $u^*=\tau u$ and $v_1^*=\tau v_1$. The input uses the Chebyshev convention of Section 6.4. Use $A,B_0,L_0,M_0$ here for the four polynomial **trial** factors of the refined check, with $L_0,M_0$ the two vacancy panels. Define $S_\tau(p)=(p+\tau p^*)/2$. For the operators and endpoint functions computed with $G$, the residuals $u-S_G v$ and $v-W_{e,G}-S_G^*u$ have three distinct polynomials
$$
\begin{aligned}
 u-&A\,S_\tau\!\left([B_0,L_0v_0]^*+[M_0v_1,B_0]\right),\\
 v_0-&L_0\left(\tau A(0)B_0+[B_0,Au]^*/2\right),\\
 v_1-&M_0\left(2 A(0) S_\tau(B_0)+S_\tau([Au,B_0])\right).
\end{aligned}
$$
For the first use the row split in Section 6.4 with $H$ multiplied by $v$, so the reflected half has an extra $\tau$. For the second use the clipped section $s=t-1$ with factor $A u$ and only the endpoint $x=1$ present. For the third both endpoints are present with $B_0(t)$ and $B_0(1-t)$, and the second half of the section with $A u$ acquires the sign $\tau$. The verifier evaluates a correlation also by the identity
$$
 [p,q](t)=\sum_{i,j}
       \frac{p_i q_j^*}{(i+j+1)\binom{i+j}i}
          (1-t)^{i+j+1}
$$
for ordinary power coefficients of $p$ and $q^*$. This follows by integrating $x^i(1-t-x)^j$ using the factorial integral of Appendix A.

**NUMERICAL.** The Bernstein bounds in `data/parity-check.txt` give $|u|,|v|\le8$ and all three absolute residuals below $10^{-17}$ for both signs. The trial value of (102) is $0.181717951635426734131183945200$.

**PROVED · Propagation and stress test.** Put $\epsilon_g=4\cdot10^{-16}$ as in (101). For the exact operators, the first residual is bounded by $10^{-17}+8\epsilon_g$, since the row has length one. The second is bounded by $10^{-17}+2\epsilon_g+4\epsilon_g$, since two endpoint values enter and $\|S_G^*-S^*\|_{\infty\to\infty}\le\epsilon_g/2$. These are essential suprema on the score panels, which suffice for the row integrations. Let $a=\|u-U_e\|_\infty$, $b=\|v-Y_e\|_\infty$. Then
$$
 a\le b+10^{-17}+8\epsilon_g,\qquad
 b\le a/2+10^{-17}+6\epsilon_g
$$
by Section 16. Hence $a\le2(2\cdot10^{-17}+14\epsilon_g)$ for either parity. The error in (102) is at most one quarter of this last bound, less than the conservative allowance $16\cdot10^{-15}$ used in (100). The passage to a boundary evaluation is justified by the marginal equations in (101), which control the trial there despite the fact that area integrals alone cannot detect changes on the boundary.
