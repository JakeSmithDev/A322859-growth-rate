### 42.2. The quadratic trace and the shape of the board

**PROVED · Size of the nonuniform part.** Assume $u\ge11$. Use $F=u(T_{u,v}1)(uy-vx)$ as in Section 13.3 and $f_0=T_{u,v}1$. Write $a=1-t/3$. We have
$$
 \begin{aligned}
 &(1-h)^2\le g\le(1-h)^{-2},\qquad
 \delta\le\frac{1+(1-h)^{-2}}{8(1-h)}h\le0.304h,\\
 & b=ha+2h\int qF+\|T_{u,v}q\|_2^2,\qquad
           |\int qF|\le\delta/4,\qquad \|T_{u,v}q\|_2^2\le h\delta^2 .
 \end{aligned}
\tag{403}
$$
Indeed the vacancy is in $[1-h,1]$, so the factor product $A(x)B(y)$ is between $1/(\int A\int B)$ and $(1-h)^{-2}/(\int A\int B)$ by the marginal equations. Also $1\le\int A\int B\le(1-h)^{-1}$ by total mass. This proves the first range. The identity for $b$ uses $\int f_0^2=ha$ from (56) and the pushforward identity. The variance of $F$ on the unit square is $t/6-t^2/9\le1/16$ by Section 13.3 and completing the square. This gives the scalar product bound since $\int q=0$. Section Cauchy–Schwarz using $f_0\le h$ gives the remaining squared norm bound.

For $\delta$ use $\log g=\log A+\log B+\log(1-f(uy-vx))$. The two marginal logs integrate to zero against $q$. Since the vacancy log decreases in $f$,
$$
 \int q\log g
 =\int(f-f_0)\log(1-f)
 \le\int q\log(1-hF)\le\frac{h\delta}{4(1-h)} .
$$
For the last step subtract $\log(1-h a)$ and use the derivative bound and the variance estimate. On the other hand
$$
  (g-1)\log g\ge 2(g-1)^2/(1+g)
$$
by integrating the derivative $1/x-4/(1+x)^2=(1-x)^2/(x(1+x)^2)$ from 1 to $g$ and multiplying by $g-1$. Integrating on the board proves (403), dividing by $\delta$ only when positive.

**PROVED · A cancellation.** Define
$$
 U=u\|X\|_F^2+v\|Y\|_F^2,\qquad
 A_2=\frac53-\frac{5t}6+\frac{t^2}6,\qquad
 L=\frac{2+t-t^2}{12}.
$$
Then
$$
 \begin{aligned}
 U/h&\le A_2+4\delta(1/4+0.106)+12\delta^2,\\
 -L-2(0.106)\delta-\delta^2
   &\le \frac{U/2-b}{h}\le -L+2(0.106)\delta+6\delta^2 .
 \end{aligned}
\tag{404}
$$
To see why the coefficient of $\delta$ is small, use a zero subscript for an operator with $g$ replaced by 1 on the board. Directly taking interval overlaps gives
$$
 X_0(x,x')=h(1-t|x-x'|),\qquad
 Y_0(y,y')=v^{-1}(1-|y-y'|/t)_+ .
$$
Squaring and integrating gives $u\|X_0\|_F^2/h=1-2t/3+t^2/6$ and $v\|Y_0\|_F^2/h=2/3-t/6$. Indeed for either coordinate use $2\int_0^1(1-z)$ times the square of the kernel at distance $z$, and for the second substitute $z=t r$ up to $t$. Their sum is $A_2$ and $A_2/2-a=-L$.

Write $D_x=S_x-S_{x,0}$ and $D_y=S_y-S_{y,0}$ in this subsection. The norms squared are $h\delta^2,\delta^2/v$, respectively, by changing variables. In $\|X\|_F^2$ the linear part after its constant is $4\langle X_0,D_x S_{x,0}^\top\rangle_F$. The remainder is
$$
       2\langle X_0,D_xD_x^\top\rangle_F+\|X-X_0\|_F^2,
$$
which lies between 0 and $6h^2\delta^2$. For the first term use positivity and $\|X_0\|\le h$. For the second telescope to get $\|X-X_0\|_F\le 2\sqrt h\|D_x\|_F$, by the norms in (401) for both $g$ and the uniform input. For $Y$ the remainder is likewise between 0 and $6h\delta^2/v$. These statements use the finite identity $\|AB\|_F\le\|A\|\|B\|_F$, obtained by summing over columns, and its transpose form.

After multiplication by $u,v$, the two linear terms add to $4h\int q\Psi$, where
$$
  \Psi(x,y)=\int_0^1 (2-(1+t)|x'-x|)
                  {\bf1}_{0\le y+t(x'-x)\le1}\,dx' .
$$
In the first term integrate the entry of $D_x$ using $s=uy-vx$, so its factor $1/u$ cancels the Jacobian. At $x'$ the uniform incidence tests $y'=y+t(x'-x)$ and contributes $1/u$, and the other kernel is $X_0(x,x')$. This gives the part with $1-t|x'-x|$. For the second term use $s=uy-vx$ at fixed $y$ to cancel $1/v$. Then $dy'=t\,dx'$ and $Y_0(y,y')$ uses $|y'-y|/t=|x'-x|$. This gives the part with $1-|x'-x|$.

The length of the tested interval in $x'$ is $F(x,y)$. In $\Psi-F$ remove the row function obtained by integrating $1-(1+t)|x'-x|$ with no test, since it contributes zero against $q$. The difference is supported on the two triangles from Section 13.3. In the first, $r=x-y/t>0$ and the missing integral on $0\le x'\le r$ is $r[1-(1+t)(x-r/2)]$. The second triangle is its reflection. The squared norm after removing the row function is thus
$$
 \begin{aligned}
  2t\int_0^1 r^2\int_r^1[1-(1+t)(x-r/2)]^2\,dx\,dr
   &=t\left(\frac{(1-t)^2}{24}+\frac{(1+t)^2}{360}\right)\\
   &\le 1/90 <(0.106)^2 .
 \end{aligned}
$$
For the integral expand about $x=(1+r)/2$ and integrate the constant and square terms. For the inequality the difference from $1/90$, multiplied by 360, is $4(1-t)(1-3t+4t^2)\ge0$. Hence $|\int q(\Psi-F)|\le0.106\delta$. Use (403), including the separate bound for $\int qF$, and the two positive remainders to obtain (404).

### 42.3. Uniform bounds for the remaining traces

**PROVED.** Define the complete second trace $T_2$ by replacing $\mathcal L(M)$ by $\operatorname{tr}M^2$ in $\mathcal T$ of (402). Put
$$
 B=\|Z-q\|_F^2-\tfrac12\|(R-K)w\|_2^2+\tfrac12 b^2 .
$$
In this subsection $B$ is a scalar. Then
$$
 \begin{aligned}
 T_2&=U+2B,\qquad -2h^2/3\le B
          \le h^2\,B_*(t),\\
 B_*(t)&=1.374-t/2-\tfrac32(1-t/3-0.014)^2,\\
 -2\delta^3/3&\le\mathcal T-T_2/2
             \le \frac{m}{3(1-m)}T_2 .
 \end{aligned}
\tag{405}
$$
For the first identity expand $\operatorname{tr}((R-K)W^2(R-K)W^2)$ with $W^2=I-ww^\top/2$. The rank-one changes give $-\|(R-K)w\|_2^2+(w^\top Rw)^2/4$. The two cross blocks of $R-K$ give $2\|Z-q\|_F^2$. Adding the copies of $X,Y$ gives the identity.

For the lower bound $\int(Z-q)=b$ since both transposed incidence kernels take the constant function to $f$, so $\|Z-q\|_F^2\ge b^2$. The vector $(R-K)w$ is $\sqrt2(S_x f,S_y f)$. Each of $S_x f,S_y f$ lies between 0 and $h$ by its row integral and has integral $b$, so their squared norms are at most $hb$ each. Thus $B\ge3b^2/2-2hb\ge-2h^2/3$ by completing the square.

For the upper bound $\|(R-K)w\|_2^2\ge4 b^2$ by its scalar product with $w$. The cross block has the formula
$$
 Z(x,y)/h=\int_0^1g(x,y+t(x-r))g(r,y)\,dr
$$
by $s=uy-vr$. Therefore $Z_0(x,y)/h=F(x,1-y)$ by reflecting the interval test in Section 42.2. This function has squared norm $1-t/2$ and variance at most $1/16$ by Section 13.3. Extend $q$ by zero outside the square. In the expanded integral the first linear term $\int q(x,y+t(x-r))\,dr$ has norm at most $\delta$, by Cauchy–Schwarz and translation of the $y$ integral. The other linear term integrates $q(r,y)$ against an interval indicator. At each $x,y$ subtract the indicator's mean over $r$ because the column integral of $q$ is zero. The resulting weight has squared norm $p(1-p)\le1/4$ for an interval of length $p$. Thus this term has norm at most $\delta/2$. The product term has norm at most $\delta\|q\|_\infty$ by the estimate on the first term with absolute values. By (403), $\delta\le0.304/11<0.028$ and $\|q\|_\infty\le0.21$. Hence
$$
 \|(Z-Z_0)/h\|_F\le1.71\delta<0.048,\qquad
 |\langle Z/h,q\rangle_F|\le(1/4+0.048)\delta .
$$
The last inequality uses $\int q=0$. It follows that
$$
 \begin{aligned}
 \|Z-q\|_F^2/h^2
 &\le (\sqrt{1-t/2}+0.048)^2
                + (0.304)^2+2(0.304)(1/4+0.048)\\
 &\le 1.374-t/2 .
 \end{aligned}
$$
Since $b/h\ge 1-t/3-\delta/2$ by (403), we obtain the upper bound on $B$.

For the last line of (405), the tail $\sum_{l\ge3} x^l/l$ on $0\le x\le m$ is between 0 and $x^2 m/(3(1-m))$. For $-\delta\le x<0$ it is between $-|x|^3/3$ and 0 by grouping alternating terms of decreasing magnitude. Only $J$ can have negative eigenvalues. On their unit eigenvectors $e_i$, write the eigenvalues as $-a_i$ with $a_i>0$. As $J\ge-K$, $a_i\le e_i^\top K e_i$, so $\sum a_i^2\le\sum\|K e_i\|_2^2\le2\delta^2$. For step matrices one can use $WKW$ in this inequality, with norm and Frobenius norm at most those of the sampled $K$. Pass to the limit in the inequalities with (401), using the trace convergence of Section 42.1. This proves (405).

**PROVED · Combining the estimates.** Equations (402), (404) and (405) already prove (399), since $\delta=O(h)$, $m=O(h)$, $T_2=O(h)$ and $B=O(h^2)$ uniformly. In detail $\mathcal E=-h L+O(h^2)$, and $2\log C_{u,v}=1+\mathcal E$. For the explicit lower bound on $\mathcal E$ retain the positive $\delta^2$ in (402). We get
$$
 \begin{aligned}
 \mathcal E
 &\ge -hL-2(0.106)h\delta+(1-h-2\delta/3)\delta^2-2h^2/3\\
 &\ge -3h/16-\left(\frac{(0.106)^2}{1-1/11-2(0.028)/3}
                                    +\frac23\right)h^2>-h/4 .
 \end{aligned}
$$
The second inequality minimizes the quadratic in $\delta$ with the lower bound on its leading coefficient and uses $2+t-t^2\le9/4$. The last comparison follows by inserting $h\le1/11$.

For the upper bound on $\mathcal E$ use (403) to get
$$
  \frac{m}{3(1-m)}\le0.044,\qquad
  2(0.106)\delta+6\delta^2<0.011,\qquad U/h\le A_2+0.05.
$$
For the first use $m\le1/11+(10/11)(0.304/11)$ and for the others use $\delta<0.028$ in (404). Consequently
$$
 \frac{\mathcal E}{h}\le
  -L+0.011+\frac{0.093}{11}
      +0.044(A_2+0.05)+\frac{1.088}{11}\max(0,B_*(t)).
\tag{406}
$$
Here $\delta^2/h\le(0.304)^2/11<0.093/11$, and the last term covers $B/h$ and its occurrence in $T_2/h$. The right side is the maximum of two convex quadratics in $t$. The smaller quadratic leading coefficient is $1/12+0.044/6-1.088/66>0$. Each quadratic is bounded above on $[0,1]$ by the larger of its endpoint values, since subtracting the line between them gives a positive multiple of $t(t-1)$. The right side of (406) at $t=0,1$ is below $-0.071,-0.077$, respectively, by substitution. Both are below $-1/15$. This proves (398) for $u\ge11$.

**PROVED · Stress test.** The term $Y_0$ has height $1/v$. When $v=1$ it fails to be uniformly small pointwise as $u$ grows. The operator estimate uses score sums instead. The separate factor $1/v$ in the squared norm of $D_y$ is canceled by the multiplicity in $U$, which is why (404) still works at that end of the range.
