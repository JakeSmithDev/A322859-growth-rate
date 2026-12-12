### 45.7. A dual bound for the full conditional law

**PROVED · Objective and trial functions.** We give a certificate for the second rate in (488). The argument also quantifies the error caused by using approximate factors. To distinguish the two endpoint profiles, in this subsection write $s$ for the start density called $r$ in (490), and $r=1-s$ for the target density. Set $z=y+d$. The density of the other parity will be denoted by $V(t,z)$ on $0\le t\le1$, $0\le z\le2$. By (274h) the quantity of interest is
$$
 \begin{aligned}
       M_2-I_{2,1}(0)&=\sup_{U,V}\mathcal B(U,V),\\
       \mathcal B(U,V)
         &=-4-\iint\varphi(U)-\iint V\log(V/r)-\int_{-1}^2\varphi(h),\\
       h(w)&=1-\int_0^1 V(t,w+t)\,dt .
 \end{aligned}
\tag{501}
$$
Here $U$ satisfies (491), so $r(z)=\int_0^1 U(d,z-d)\,dd$. The density $V$ has row integral 1, column integral $r$ and is required to have $h\ge0$. We extend densities by zero when needed. Conditional terms with $r=0$ are taken as zero after integration in $t$, since $V=0$ almost everywhere on those columns.

Use positive continuous trial functions $A,D$ on $[0,1]$, $B$ on $[0,2]$ and $H$ on $[-1,2]$, continuously differentiable on each closed unit piece. Assume $H(-1)=H(2)=1$. Write
$$
 \begin{aligned}
   C(z)&=\int_0^1 D(t)H(z-t)\,dt,&
   R(z)&=\int_0^{\min(1,z)} A(d)B(z-d)\,dd,\\
   U_0(d,y)&=A(d)B(y)B(z)C(z),&
   r_0(z)&=B(z)C(z)R(z),\\
   p_0(t\mid z)&=D(t)H(z-t)/C(z),&
   V_0(t,z)&=r_0(z)p_0(t\mid z).
 \end{aligned}
\tag{502}
$$
The target marginal of $U_0$ is exactly the column marginal of $V_0$, even before enforcing any other condition. Put $m=\iint U_0=\iint V_0$. Define four functions $P_J$ on the respective intervals of $J\in\{A,B,D,H\}$ by
$$
 \begin{aligned}
  P_A(d)&=\int U_0(d,y)\,dy,&
  P_B(y)&=\int_0^1 U_0(d,y)\,dd+r_0(y),\\
  P_D(t)&=\int V_0(t,z)\,dz,&
  P_H(w)&=H(w)+\int_0^1 V_0(t,w+t)\,dt .
 \end{aligned}
$$
Use $Y_J=P_J/J$ and $e_J=P_J-1$. The dual value is
$$
                \mathcal U=-7+m+\int H-\sum_J\int \log J .
\tag{503}
$$
Indeed, with $d_0(a,b)=a\log(a/b)-a+b$ and $p(t\mid z)=V(t,z)/r(z)$ on positive columns, direct expansion gives
$$
 \begin{aligned}
   \mathcal U-\mathcal B(U,V)
     =\iint d_0(U,U_0)
      +\int r(z)\int d_0(p(t\mid z),p_0(t\mid z))\,dt\,dz
      +\int d_0(h,H).
 \end{aligned}
\tag{504}
$$
In the expansion, $\log C$ in $U_0$ cancels with $-\log C$ in $p_0$ by the common target marginal $r$. Each log of $A,B,D,H$ integrates with weight 1 by the respective constraints. The total masses of $U$ and $h$ are 1 and 2, and the two conditional densities integrate to 1. This accounts for all the constant terms. Each divergence is nonnegative by convexity, and zero requires equality almost everywhere in the corresponding measure.

**PROVED · Radial identity.** Define
$$
     Q_0=A(1)D(1)B(2)^2,\qquad
     b=P_A(1)+P_D(1)+2P_B(2),\qquad
     E=\sum_J\int x\frac{J'(x)}{J(x)}e_J(x)\,dx .
$$
Then
$$
            \mathcal U=-2-\log Q_0+b-4-2(m-1)-E .
\tag{505}
$$
To prove it integrate
$$
             A(d)B(y)B(y+d)D(t)H(y+d-t)
$$
over $0\le d,t\le a$, $0\le y\le 2a-d$. The left derivative at $a=1$ exists by continuity and is $b$. In fact the top faces in $d,t$ give $P_A(1),P_D(1)$ and the face at $y=2a-d$ moves at speed 2 and gives $2r_0(2)=2P_B(2)$. The integral over $d$ for the start density at 2 is zero. The derivative formula follows by changing one bound at a time, since each divided difference converges to the corresponding face integral by uniform continuity.

Now scale all three variables by $a$. The same derivative equals
$$
                  3m+\sum_J\int xJ'(x)Y_J(x)\,dx
                                -\int wH'(w)\,dw .
\tag{506}
$$
Indeed each log derivative is integrated against its marginal, and the marginal for $w$ is $P_H-H$. The factors have bounded piecewise derivatives and are bounded below. Thus difference quotients after scaling are bounded and converge off the finitely many planes through the piece endpoints. This justifies integrating the derivative. By parts, the last subtracted integral is $3-\int H$. Replacing $P_J$ by $1+e_J$, the sum in (506) is $\log Q_0-\sum_J\int\log J+E$. This uses continuity at joins, the two endpoint values of $H$ and the zero coordinate of each other left endpoint. Substituting into (503) proves (505).

### 45.8. Rounding the full conditional rate

**PROVED · Quantitative statement.** Assume
$$
     1/4<J<2,\qquad |J'|<4,\qquad
       \max_J\|e_J\|_\infty\le\epsilon<10^{-20}
$$
on all pieces. Put
$$
      \delta=b-4-2(m-1)-\sum_J\int xJ'(x)Y_J(x)e_J(x)\,dx .
\tag{507}
$$
Then, writing $\xi=3\cdot10^{16}\epsilon^2$,
$$
 \begin{aligned}
     \left|\sup\mathcal B+2+\log Q_0-\delta\right|&\le \xi,\\
     \left|4\rho^2 Q_0\,\exp(-I_{2,1}(0))-1-\delta\right|&\le\xi .
 \end{aligned}
\tag{508}
$$
The two inequalities will be proved with separate error estimates. The total of the integrals of $|x|$ on the four domains is $11/2$. Thus $|E|\le88\epsilon$ and the error in replacing $E$ by the integral sum in (507) is at most $88\epsilon^2$, since $JY_J=1+e_J$. Also $|b-4|\le4\epsilon$ and $|m-1|\le\epsilon$, so $|\delta|\le128\epsilon$.

**PROVED · Repair of the first density.** Define $T$ on square-integrable functions on the triangle of (491) by taking the row and combined endpoint marginals, as in $P_A,P_B$. Its adjoint on $L^2[0,1]\oplus L^2[0,2]$ is
$$
            T^*(f,g)(d,y)=f(d)+g(y)+g(y+d).
$$
This follows by integration and translation. The adjoint annihilates $z_0=(-2,1)$, the pair of constant functions. We claim that
$$
   \|T^*(f,g)\|_2^2\ge \frac1{4096}\|(f,g)\|_2^2
                      \qquad ((f,g)\perp z_0).
\tag{509}
$$
Here are the constants in the integral version of (495). Write $Q=\|T^*(f,g)\|_2^2$ and $c$ for the mean of $g$ on $C_*=[1/4,7/4]$. Use the two short edges and one long edge of Section 45.4, at $t\in C_*$ and $0<d<1/4$. The three squared edge sums integrated separately are bounded by $Q,Q,Q/2$, since doubling $d$ in the long edge has Jacobian 2. Their signed sum is $2g(t)+2f(d)-f(2d)$. Subtract its mean over $t$ to lower bound its squared integral by $4(1/4)\int_{C_*}(g-c)^2$. The square bound by three times the sum of squares gives $\int_{C_*}(g-c)^2\le8Q$. For each $d$ the set of pairs inside $C_*$ has length at least $1/2$. Hence
$$
      \int (f+2c)^2\le6\left(Q+2\int_{C_*}(g-c)^2\right)\le102Q .
$$
Indeed each position has incident length measure at most 2. Finally from every position outside $C_*$ all inward displacements in $[1/4,1/2]$ reach $C_*$. Using those edges, each counted at most once, bounds the integral of $(g-c)^2$ outside by $12(Q+2\cdot102 Q+2\cdot8 Q)=2652Q$. This last estimate uses that each length and each inside position occurs with measure at most 2. Adding the estimates gives $\|(f,g)-cz_0\|_2^2\le2762Q$, proving (509).

The square bound for the three terms and incident measures at most 2 give $\|T^*\|^2\le6$, hence $\|TT^*\|\le6$ by duality. On $z_0^\perp$, which is preserved, $TT^*$ has inverse of norm at most 4096. For details, with $N=TT^*$ and $\lambda=1/(36\cdot4096)$ one has
$$
    \|(I-\lambda N)v\|_2^2
       \le (1-2\lambda/4096+36\lambda^2)\|v\|_2^2 .
$$
The coefficient is below 1. Thus $\lambda\sum_{j\ge0}(I-\lambda N)^j$ converges in norm there and is the inverse by telescoping. The norm bound follows by taking the inner product with $v$ in (509).

Take $v=(TT^*)^{-1}(-e_A,-e_B)$. The right-hand side belongs to $z_0^\perp$ because $\int P_B=2\int P_A$. Thus $\|v\|_2\le4096\sqrt3\,\epsilon$. The multiplication part of $TT^*$ on each component is the incident measure, at least 1. The other part has kernel of magnitude at most 2 on the two intervals together. For a length, the two endpoint contributions have densities at most 1 each. For a position the two possible directions give at most 2 for the length contribution and at most 1 for the other endpoint. The other part is therefore bounded pointwise almost everywhere by $2\sqrt3\|v\|_2\le4\|v\|_2$. Solving for the multiplication part gives $\|v\|_\infty\le(1+4\cdot4096\sqrt3)\epsilon<30000\epsilon$ for $\epsilon>0$, with the corresponding zero bound at zero. It follows that
$$
                U=U_0+T^*v,\qquad
                \|U-U_0\|_\infty\le90000\epsilon
\tag{510}
$$
satisfies (491) and is positive since $U_0>1/1024$. In particular $0\le r\le1$.

**PROVED · Repair of the second density.** We have $|r-r_0|\le90000\epsilon$ almost everywhere, and $1/64<p_0<64$ since $1/16<C<4$. Set
$$
        a(t)=1-\int_0^2 r(z)p_0(t\mid z)\,dz,\qquad
        V(t,z)=r(z)(p_0(t\mid z)+a(t)).
$$
Then $\int a=0$ and $|a|\le(1+2\cdot64\cdot90000)\epsilon<12\cdot10^6\epsilon$ for positive $\epsilon$, using $|1-P_D|\le\epsilon$. The conditional law stays positive, and both required marginals hold exactly because $\int r=1$. We have
$$
      \|V-V_0\|_\infty\le (64\cdot90000+12\cdot10^6)\epsilon,\qquad
      \|h-H\|_\infty\le18\cdot10^6\epsilon ,
$$
where the last bound also uses $|e_H|\le\epsilon$. Thus $h\ge0$. The estimates avoid division by the vanishing target mass at the left endpoint.

For $u\ge0$ and $v>0$, $d_0(u,v)\le(u-v)^2/v$ by $\log x\le x-1$ and continuity at zero. Apply this inequality to (504). The triangle has area at most 2, the conditional term is averaged with total weight 1, and the vacancy interval has length 3. We obtain
$$
 \begin{aligned}
   0\le\mathcal U-\sup\mathcal B
    &\le \left(2048\cdot90000^2+
                   64(12\cdot10^6)^2+12(18\cdot10^6)^2\right)\epsilon^2\\
    &\le 2\cdot10^{16}\epsilon^2.
 \end{aligned}
$$
Together with (505) and the $88\epsilon^2$ replacement error this proves the first bound of (508). For the second, the log of $4\rho^2 Q_0\exp(-I_{2,1}(0))$ is $\sup\mathcal B+2+\log Q_0$ by (472). Its magnitude is at most $129\epsilon$. The exponential differs from one plus this log by at most $(129\epsilon)^2$, by the series and $129\epsilon<1/2$. Adding the three errors proves (508).
