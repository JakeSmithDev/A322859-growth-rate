## 16. Why the successive ratios alternate

**PROVED · First correction theorem.** Return to $2p(i)-i$ only. With $\rho$ and $C$ as in (1) and (49), there are real numbers $c_+,c_-$ such that
$$
 \log\frac{P_n}{C\rho^n}=\frac{c_{(-1)^n}}{n}+o(1/n),
 \qquad c_+-c_-=\Delta_*>0.
\tag{72}
$$
In particular
$$
 \lim_{n\to\infty}(-1)^n n
       \left(\frac{P_n}{\rho P_{n-1}}-1\right)=\Delta_* .
\tag{73}
$$
We give an explicit formula for the difference. Its proof is separate from the existence and evaluation of $\rho$ and $C$.

Write $g=g_*$, and set
$$
\begin{aligned}
 L(s)&={\bf1}_{0<s<2}\,g(0,s/2),\\
 R(s)&={\bf1}_{-1<s<1}\,g(1,(s+1)/2),\\
 (S v)(x)&=\int_0^1 g(x,y)v(2y-x)\,dy,\\
 (S^*u)(s)&=\tfrac12\int_0^1 g(x,(s+x)/2)u(x)\,dx.
\end{aligned}
$$
As before $g$ is zero outside the board. The claimed constant is
$$
 \Delta_*=\tfrac18\langle L,(I-S^*S)^{-1}R\rangle,
\tag{74}
$$
where the inner product is the integral on the score interval. Substitution shows that $S^*$ is the real adjoint of $S$. Their sup operator norms are bounded by 1 and $\max Tg<1/2$, respectively, by nonnegativity, the row equation and (25). Thus the inverse in (74) is the uniformly convergent geometric series on bounded functions. Its terms preserve nonnegativity. Already $\int LR>0$ because $L,R$ are positive on $(0,1)$. The inner product is also symmetric in $L,R$ by moving $S,S^*$ under the integral in each term.

**PROVED · Structure of the proof.** We establish three estimates for the same finite quantities as in Sections 7–11. Only the first will have a parity-dependent term at this order. Put $e=(-1)^n$, $W_e=L-eR$ and $Y_e=(I-S^*S)^{-1}W_e$. For constants $d_0,\gamma$ independent of parity the estimates are
$$
\begin{aligned}
 n(V_n-V)&=\frac{1}{n}
       \left(d_0-\frac{\langle W_e,Y_e\rangle}{32}\right)+o(1/n),\\
 \log C_n&=\log C+o(1/n),\\
 P_n e^{-nV_n}/C_n&=1+\gamma/n+o(1/n).
\end{aligned}
\tag{75}
$$
We prove the first line in this section, the second in Section 17, and the third in Sections 18–20. The last line requires more precision than (48). Merely expanding $V_n$ without controlling the errors in the permanent argument would leave open whether there is another parity term.

### 16.1. Regularity and elementary quadrature

**PROVED.** The functions $A,B$ of Section 7 are continuously differentiable with one-sided derivatives at the endpoints and are twice continuously differentiable on finitely many closed pieces in the one-sided sense. The same piecewise statement holds for $H$, with possible jumps in the first derivative only at 0 and 1. Here is a proof.

Approximate the Lipschitz $H$ by the piecewise linear interpolants of Section 7.4. Their slopes are Cauchy in $L^1$. For a piecewise linear approximation the derivative of $\int B(y)H(2y-x)\,dy$ is the integral with $H$ replaced by minus its slope. This follows by splitting at the breakpoints, where the moving endpoint terms cancel by continuity. The integrals of the slopes are continuous in $x$ since a shift of finitely many breakpoints changes the corresponding intervals by lengths tending to zero. Differences of these derivatives are bounded uniformly by $\|B\|_\infty/2$ times the $L^1$ difference of the slopes by substitution. The derivatives thus converge uniformly, and integration between any two points proves continuous differentiability of the limit. The column equation works in the same way, with derivative factor 2 and integration in $x$. Taking reciprocals preserves continuous differentiability by the positive lower bounds. This gives the assertion about the first derivatives of $A,B$.

In $T(AB)$ split at $s=0,1$. On each piece the integration endpoints in $x$ are affine. Differentiate using $B'$, adding the two moving endpoint terms. Those terms are continuously differentiable on the piece. In the remaining integral change variables to $y=(s+x)/2$ so the integrand is $A(2y-s)B'(y)/2$. Differentiating next uses only $A'$ and the endpoint values of these continuous factors. This proves the stated piecewise regularity of $H$. In the first derivatives of the two marginal denominators change variables to $s=2y-x$, and split the integrals at 0 and 1. A further derivative now uses only $A'$ or $B'$ and the endpoint values of the appropriate one-sided pieces of $H'$. For $A$ the outer endpoints are $-x,2-x$ and for $B$ they are $2y-1,2y$, so an extra break can occur at $y=1/2$. This proves all the assertions. In each differentiation with moving endpoints the formula follows by splitting the difference into the integrand change on the common interval and the signed integrals over the two short end segments. Uniform continuity of the respective derivative and endpoint values gives the limits.

For a function $f$ with continuous second derivative on a closed piece, an interval of length $1/n$ in that piece contributes
$$
 \frac{f(\text{midpoint})}{n}-\int_{\text{interval}} f
 =-\frac{f''(\text{midpoint})}{24n^3}+o(n^{-3})
$$
uniformly by integrating the second-order Taylor formula. The quadratic term uses $\int_{-1/2}^{1/2} t^2 dt=1/12$, and the remainder is bounded after scaling by the modulus of continuity of $f''$ times $1/(24n^3)$. A cell containing a break with continuous first derivative costs $O(n^{-3})$ by integrating the bounded one-sided second derivatives. A cell containing just a Lipschitz corner costs $O(n^{-2})$.

Apply these estimates to the fully sampled grid dual (18), before optimizing any factor. In the two-dimensional term integrate first in $x$ at fixed $y_j$. All possible corners $x=2y_j,2y_j-1$ are grid boundaries, since $2ny_j=2j+1$ is an integer. The integral over $x$ at any fixed $y$ is 1. All second derivatives on the closed pieces have uniform moduli of continuity there. Consequently the sampled dual equals
$$
 V+d_0/n^2+o(n^{-2}),\qquad
 d_0=\frac1{24}\left(
 \int(\log A)''+\int(\log B)''
 +\int(\log H)''-\int H''-\iint g_{xx}\right).
\tag{76}
$$
Here only ordinary derivatives in the interiors of the pieces are integrated. The score corners are grid boundaries as well. In passing from the sums of second derivatives to the integrals, boundedness and continuity on the finitely many pieces suffice by the boundary-box argument of Section 11. In particular $d_0$ is independent of parity.

### 16.2. The two section endpoints

**PROVED.** For an arithmetic progression of step $h$ in an interval $[a,b]$, let $\alpha,\beta$ be the distances of its first and last sample from the respective endpoints, divided by $h$. For a uniformly Lipschitz, piecewise twice continuously differentiable integrand with a bounded number of pieces and uniformly bounded derivatives on each, the sum weighted by $h$ minus the integral is
$$
 h\big((1/2-\alpha)f(a)+(1/2-\beta)f(b)\big)+O(h^2).
\tag{77}
$$
Integrate on cells of length $h$ centered at the samples, extending $f$ constantly past the ends if needed. The midpoint errors are $O(h^2)$ in total as just shown. The two end segments have signed lengths $h(1/2-\alpha)$ and $h(1/2-\beta)$, and replacing the function there by its endpoint value costs $O(h^2)$. This also works if the interval contains no point, using for the first point the next one to the right of $a$ and for the last the preceding one to the left of $b$. In that case $b-a=h(\alpha+\beta-1)$ and the formula follows by approximating $f$ by $f(a)$ over this short interval.

Write $\chi_k=(-1)^k$, $\lambda=1/(4n)$, $\nu(x,y)=A(x)B(y)$. Apply (77) to the section at $s_k=(k+1/2)/n$. The row indices have parity $k$ and the mesh is $2/n$. At the left end $x=0$, when present, the first distance as a fraction of the mesh is $1/4$ for even $k$ and $3/4$ for odd $k$. At $x=1$, when present, the nearest distance is $1/4$ if $k$ has parity $n-1$ and $3/4$ otherwise. If the left end is clipped to $-s_k$ the nearest row index is $-k$ with distance $1/n$. If the right end is clipped to $2-s_k$ the nearest index is $2n-k-2$, also with distance $1/n$. These statements use the extended progression in the empty case. Multiplication by $H(s_k)$ and the $1/2$ in $T$ now give the uniform formula
$$
 H(s_k)(T_n\nu(k)-T\nu(s_k))
                    =\lambda\chi_k W_e(s_k)+O(n^{-2}).
\tag{78}
$$
This is the place where the relative sign of the two endpoint errors enters.

### 16.3. Recoupling the row and score equations

**PROVED.** Let $U_e=S Y_e$. To see that $S v$ is Lipschitz for bounded $v$, use $s$ as variable, integrate $g(x,(s+x)/2)v(s)/2$ over $[-x,2-x]$ and bound the two endpoint changes and the common interval separately. The same holds for $S^* u$ by its displayed integral. Hence $U_e$ is Lipschitz and $Y_e=W_e+S^* U_e$ is piecewise Lipschitz with finitely many jumps.

Perturb the sampled first log by $\lambda\chi_i U_e(x_i)$, leave the second log fixed and optimize the vacancy factor exactly at these perturbed coordinates. Denote the new product of the row and column factors by $\nu'$. Since $\chi_i=\chi_k$ throughout a section,
$$
 \delta_k:=H(s_k)(1+T_n\nu'(k))-1
       =\lambda\chi_k Y_e(s_k)+O(n^{-2}).
\tag{79}
$$
To obtain this, expand the perturbed exponential uniformly to first order. For its linear term the section sum with $U_e$ differs from the integral by $O(1/n)$ by the Lipschitz mesh estimate of (6). That term therefore adds $\lambda\chi_k S^*U_e(s_k)$ to (78).

Write
$$
 J_e(x,y)=U_e(x)-Y_e(2y-x).
$$
The vacancy factor is now $H(s_k)/(1+\delta_k)$, so the new board density at $(i,j)$ is
$$
 g(x_i,y_j)(1+\lambda\chi_i J_e(x_i,y_j))+O(n^{-2}).
\tag{80}
$$
Both marginal errors are $O(n^{-2})$ uniformly. Indeed $g$ itself has midpoint errors of that size on every slice, including the bounded number of cells with corners. In a row the integral of $g J_e$ is $U_e-S Y_e=0$, and its midpoint sum has error $O(1/n)$ by bounded piecewise Lipschitz continuity. In a column the alternating sum divided by $n$ is $O(1/n)$ by pairing successive indices. The sum of the pair differences is bounded by the total variation of the slice, uniformly bounded by the Lipschitz constants and jumps. An unpaired term is bounded too.

The actual grid optimum changes the density and vacancy in (80) by $O(n^{-2})$ uniformly. To see the size of this correction, repeat the minimization on the ball of Section 7.3 around the perturbed logs. In the lower bound for the change of dual value replace $C n^{-1}$ by $C n^{-2}$, since the new gradient norm is $O(n^{-2})$. The same boundary argument gives an interior zero of the gradient at distance $O(n^{-2})$ in weighted $L^2$. Two zeros agree after gauge adjustment by integrating (23) along their segment. The distinct rows and columns in each section turn the $L^1$ change into a uniform $O(n^{-2})$ change of the vacancy, and the two marginal equations then bound the individual factors as in Section 7.3. The dual value changes by $O(n^{-4})$, by minimizing the quadratic lower bound in the increment norm. In particular (80) holds for $np_{ij}$ itself.

To compute the value change, first perturb the row log while keeping the vacancy sampled. In (18) the linear term left over is the sampled row error times the perturbation, averaged over rows, hence $O(n^{-3})$. The quadratic term is $\lambda^2\int U_e^2/2+o(n^{-2})$ by midpoint convergence and the row equation. The exponential remainder is $O(\lambda^3)$ uniformly. Optimizing the vacancy then decreases the value by
$$
 \frac1n\sum_k(\delta_k-\log(1+\delta_k))
      =\lambda^2\int Y_e^2/2+o(n^{-2}),
$$
by the one-factor minimization formula in Section 7.2, (79) and the log series. Since $\|Y_e\|_2^2-\|U_e\|_2^2=\langle W_e,Y_e\rangle$ by adjointness, combining these changes with (76) proves the first line of (75).

**PROVED · Stress test.** Treating the section errors in (78) as independent would lose the cross term between $L$ and $R$. Ignoring the response of the row weights would replace $(I-S^*S)^{-1}$ by the identity. Formula (80) tests the joint correction against both marginal equations, to an accuracy one order better than the correction.
