### 6.6. A corner formula and an independent certificate

**PROVED · A second identity for the rate.** At a positive stationary product with uniform marginals and $H+TG=1$, continuous factors and piecewise continuous bounded first derivatives, one has
$$
 e^V=\frac1{A(1)B(1)}.
$$
If $B(0)=B(1)$ then $G(1,0)=1/e^V$ since $H(-1)=1$. Reflection also gives $G(0,1)=1/e^V$ when $A(0)=A(1)$. In the full study Sections 7 and 16 prove these hypotheses for the unique optimizer. Here we obtain the identity and a usable error bound directly, without needing the existence assertion to certify the rate.

Use any trial factors of this regularity with $H(-1)=H(2)=1$. Write $a=\log A$, $b=\log B$, $c=\log H$, $G=A B H(2y-x)$, and
$$
 r=R_G-1,\qquad t=C_G-1,\qquad z=H+TG-1,\qquad m=\iint G .
$$
As before the first two errors are the row and column errors. Integrate $xG_x+yG_y$ over the square in two ways. Integration by parts in each coordinate gives $R_G(1)+C_G(1)-2m$. There are no interior boundary terms because $G$ is continuous. Differentiating the product instead gives
$$
 \int x a'(1+r)+\int y b'(1+t)+\int s c'(1-H+z).
$$
Indeed the score argument is homogeneous, with $-x+2y=s$, so its term uses the pushforward formula in Section 1. Integrating the part without errors by parts, use $(1-H)c'=c'-H'$ and $[s(c-H)]_{-1}^{2}=-3$. The expression without errors becomes
$$
 a(1)+b(1)-\int a-\int b-\int c+\int H-3
                 =a(1)+b(1)+D-m+1
$$
by (18). Equating the results yields
$$
 D+\log(A(1)B(1))
 =r(1)+t(1)-(m-1)-\int xa'r-\int yb't-\int sc'z .
\tag{21a}
$$
At a stationary product the right side vanishes and $D=V$ by (19), proving the identity.

Suppose now that all three residuals have absolute value at most $\epsilon<1/100$ and that
$$
 A>0.90,\quad B>1.30,\quad H>0.48,\qquad
 |a'|<1,\quad |b'|<2,\quad |c'|<2
$$
on their respective pieces. Thus $G>1/2$ and $A(1)B(1)>1$. Since $|m-1|\le\epsilon$ and $\int_{-1}^2|s|\,ds=5/2$, the absolute right side of (21a) is at most $(3+1/2+1+5)\epsilon$. Also $0\le D-V\le60\epsilon^2$ by (21). Hence for the positive rational number $w=1/(A(1)B(1))$ from a rational polynomial trial,
$$
 |V-\log w|\le11\epsilon,\qquad |\rho-w|\le22\epsilon.
\tag{21b}
$$
The second estimate uses $w<1$ and $|e^v-1|\le2|v|$ for $|v|\le 11/100$, by the exponential series bounded by the geometric series.

**PROVED · A fast arithmetic test.** For a polynomial $p(t)=\sum_k c_k T_k(2t-1)$ on the unit interval, its lower bound is $c_0-\sum_{k\ge1}|c_k|$ and a bound on $|p'|$ is $2\sum_{k\ge1}k^2|c_k|$. In fact the recurrence in Section 6.4 and the cosine addition formulas give $T_k(\cos\theta)=\cos(k\theta)$. Differentiation gives $k\sin(k\theta)/\sin\theta$ for $T_k'$ at an interior point. The inequality $|\sin(k\theta)|\le k|\sin\theta|$ follows by induction with the addition formula, and the derivative bound extends to the endpoints by continuity.

Use $A,B_0,L,M$ as in Section 6.4. We check $A=A^*$, $M=M^*$, $L(0)=1$ and $L(1)=M(0)$ exactly. For the lower bounds use $0.90,1.30,0.48,0.48$ and for the derivative limits on the four unit panels use $0.50,1.20,0.70,0.70$. These imply the log derivative bounds in (21b), allowing for the factor two in $z=2y$ for $B_0$.

To check the errors, compute the four residual polynomials of Section 6.4 in powers of $t$. For ordinary power coefficients $p_i$ of $p$ and $q_j^*$ of $q^*$ one has
$$
 [p,q](t)=\sum_{i,j} p_i q_j^*\frac{i!j!}{(i+j+1)!}(1-t)^{i+j+1}.
$$
This follows by integrating $x^i(1-t-x)^j$ by the factorial identity proved in Appendix A. For integer inputs of degree $d$ and common denominator $S$, correlations therefore have denominator dividing $S^2(2d+1)!$. All four residuals have common denominator $2S^3(2d+1)!$. To return to the cosine basis apply
$$
 t^j=4^{-j}\left\{\binom{2j}{j}
                  +2\sum_{k=1}^j\binom{2j}{j+k}\cos(k\theta)\right\},
 \qquad t=(1+\cos\theta)/2.
$$
Expand $(e^{\mathrm i\theta/2}+e^{-\mathrm i\theta/2})^{2j}/4^j$ and pair conjugate terms to verify this formula. The sum of absolute cosine coefficients bounds each panel's sup norm. For $V$ use the odd log series and tail of Section 6.4 at the single rational argument $w$.

**NUMERICAL · 120 decimal places.** For the degree-160 trial `data/edge.json`, `code/precision.py` multiplies each factor by $2-R$, where $R$ is its current marginal or vacancy sum. It keeps the first 161 shifted cosine coefficients, rounds to multiples of $10^{-150}$, and fixes the constant cosine coefficient of $A$ at one by reciprocal rescaling of $A,B$. A final affine change of $L$ fixes both endpoints exactly. See `data/precision.txt`. Verification needs only the final rational coefficients.

Running `python code/edge.py` from the source directory gave the following upper bounds in `data/edge-check.txt`. For the row, column, outer and middle score residuals respectively the bounds are
$$
 2.097\cdot10^{-137},\qquad 1.066\cdot10^{-134},\qquad
 3.848\cdot10^{-137},\qquad 8.153\cdot10^{-138}.
$$
Both endpoints round to the digits below. Each continuation line adds forty digits.

~~~text
rho       0.7846900545 6106745764 1304329790 1882369031
            1012049834 7833231343 0509439841 2758047934
            6530919564 0140799843 4016952986 3312532739

log rho  -0.2424664741 2162691444 0942909243 2040892520
            7080169159 9318673351 5274608496 9663592143
            0917830627 1277593765 9514611126 8098726169
~~~

**PROVED · Stress test.** A jump in the vacancy or a wrong endpoint would add terms in (21a). The checker tests the joins and endpoint values as integer equalities. It bounds the entire residual, including degrees beyond 160, by summing absolute cosine coefficients.
