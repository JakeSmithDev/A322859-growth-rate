### 37.7. A dual problem for the probability of one event

**PROVED · Upper bound and gap identity.** Fix $t=1$ or 2. The optimization for $\lambda(t)/t$ is the supremum in (274h) over all densities on the rectangle with row integral one, column integral $r\le1$ and score density $f_G\le1$, with the additional term $-I(r)/t$. Take positive continuous functions $A(x),H(s)$ on the row and score intervals. Set
$$
 \begin{aligned}
 C(y)&=\int_0^1 A(x)H(y-x)\,dx,\qquad
 \ell(y)=\frac{C(y)^t}{1+C(y)^t},\qquad h(y)=\log(1+C(y)^t),\\
 \mathcal D_t&=-3-\int\log A-\int\log H+\int H+
                      \frac1t\left(\int_0^2 h(y)\,dy-2\log2\right).
 \end{aligned}
\tag{274k}
$$
Here $h$ is a new function, distinct from the binary entropy in Section 37.5. Write $a=\log A$, $c=\log H$. Let $\mathcal F_t(G)$ denote the objective just specified. With $d$ as in (19),
$$
 \begin{aligned}
 \mathcal D_t-\mathcal F_t(G)
   ={}&\iint d\left(G,\frac{r A H}{C}\right)+\int d(1-f_G,H)\\
    &+\frac1t\int_0^2\left(d(r,\ell)+d(1-r,1-\ell)\right)\,dy .
 \end{aligned}
\tag{274l}
$$
Use $d(0,0)=0$ on zero columns. In the first integral the two masses agree by integration over $x$, so its value is
$\int G\log(G/r)-\int a-\int f_G c+\int r\log C$ with the board integral over both coordinates. In the second the vacancy mass is $3-1=2$. In the last line use $\log\ell=t\log C-h$ and $\log(1-\ell)=-h$. The $\log C$ terms cancel and the two $c$ terms add to $-\int c$. Collecting the rest gives (274l), so $\mathcal D_t\ge\lambda(t)/t$.

**PROVED · Trial bounds.** Use an additional positive continuous factor $B(y)$ on $[0,2]$. Put
$$
 \begin{gathered}
 G_0=A(x)B(y)H(y-x),\quad R=\int G_0\,dy,\quad r_0=B C,\quad f_0=f_{G_0},\\
 e=R-1,\qquad b=B(1+C^t)-C^{t-1},\qquad z=H+f_0-1 .
 \end{gathered}
$$
Assume piecewise differentiability with first derivatives bounded by 1 in magnitude, including one-sided derivatives on the pieces, and
$$
 1<A<2,\qquad \tfrac13<B<\tfrac23,\qquad \tfrac25<H<\tfrac{11}{10},
 \qquad \max(\|e\|_\infty,\|b\|_\infty,\|z\|_\infty)\le\epsilon<10^{-3}.
\tag{274m}
$$
Then $2/5<C<5/2$ and $1/10<\ell<9/10$ by the formula at both powers. Also $|r_0-\ell|=|Cb|/(1+C^t)\le\epsilon$ since $C\le1+C^t$ at either power. We have $r_0<1$ and $f_0<1$ by (274m).

Repair just the row sums by $G=G_0/R$. The relative change in each entry is at most $2\epsilon$, hence so are the relative changes in columns and in each positive score density, with zero sections preserved. In particular $|r-\ell|\le3\epsilon$ and $|1-f_G-H|\le3\epsilon$, so $r<1$ and $f_G<1$. In the first term of (274l), $r A H/C=G_0 r/r_0$, which differs from $G_0$ by at most $2\epsilon G_0$. Therefore
$$
 \iint d(G,r A H/C)\le \frac{16\epsilon^2}{1-2\epsilon}\iint G_0
                      \le32\epsilon^2
$$
by (19) and $\int G_0\le1+\epsilon$. The vacancy term is at most $27\epsilon^2/(2/5)$. The binary term is at most $18\epsilon^2/(1/10\cdot9/10)$ since $1/\ell+1/(1-\ell)=1/(\ell(1-\ell))$ and $t\ge1$. We conclude
$$
             0\le\mathcal D_t-\lambda(t)/t\le300\epsilon^2 .
\tag{274n}
$$

**PROVED · Corner evaluation.** To avoid computing any logarithmic integrals put
$$
 w=\frac{(1+C(2)^t)^2}{4 A(1)^t},\qquad
 Y_A=R/A,\qquad Y_H=(H+f_0)/H ,
$$
and form the polynomial integral correction for polynomial trials
$$
 \Delta=e(1)-\int_0^1 e-\int_0^1 x A'Y_A e
            -\int_{-1}^2 s H'Y_H z+\int_0^2 y C' b(1-r_0).
\tag{274o}
$$
Writing $m=\int R$, integrate $x(G_0)_x+y(G_0)_y$ over the rectangle. Integration by parts gives $R(1)+2r_0(2)-2m$. The product rule gives
$$
 a(1)-\int a+\int x a'e
       +\int_0^2 y B'C-3-\int c+\int H+\int s c'z .
$$
Here we additionally require $H(-1)=H(2)=1$, giving the score boundary term as in (21a). The column integral is $2r_0(2)-m-\int_0^2 y B C'$. Since $h'/t=C' C^{t-1}/(1+C^t)$,
$$
 \int_0^2 y B C'=\frac{2h(2)-\int h}t+
                       \int_0^2 \frac{y C'b}{1+C^t} .
$$
Cancel the shared terms to obtain
$$
 \mathcal D_t-\frac{\log w}t
   =e(1)-\int e-\int x a'e-\int s c'z+\int_0^2 y C'b(1-\ell) .
\tag{274p}
$$
On each differentiability interval $|a'|\le1$, $|c'|\le5/2$, and $|C'|\le2$ since $|H'|\le1$ and $A<2$. The last bound also follows by taking differences under the integral and dividing by the step. The right side of (274p) has absolute value at most $(2+1/2+25/4+4)\epsilon<13\epsilon$. Its difference from (274o) has absolute value at most $(1/2+25/4+4)\epsilon^2<12\epsilon^2$, since $A'Y_A=a'(1+e)$, $H'Y_H=c'(1+z)$ and $|r_0-\ell|\le\epsilon$. Hence
$$
 \begin{aligned}
   |\lambda(t)-\log w-t\Delta|&\le312t\epsilon^2,\\
   |e^{\lambda(t)}-w(1+t\Delta)|&\le1100\epsilon^2\qquad (w<1).
 \end{aligned}
\tag{274q}
$$
Indeed (274n) proves the first bound. Also $|v|=|\lambda(t)-\log w|\le28\epsilon$ by (274n) and (274p). The tail $|e^v-1-v|\le v^2/(2(1-|v|))<404\epsilon^2$ for $\epsilon>0$ by summing the geometric estimate. Adding $624\epsilon^2$ proves the second bound. For zero residual the identities are exact.

### 37.8. Checking the two rates

**PROVED · The polynomials.** Reflect $B$ on its second unit panel, use $L,M,L^*$ for $H$ as in Section 6.4, and take $A=A^*$, $M=M^*$, $L(0)=1$, $L(1)=M(0)$. Write $B$ also for its first panel. Using brackets from Section 6.4, on the unit panels we have
$$
 \begin{aligned}
   Y_A&=D+D^*,\quad D=[B,L]^*+[M,B],\\
   C&=[A,M^*]^*+[L^*,A],\\
   Y_L&=1+[B,A]^*,\quad Y_M=1+[A,B]+[A,B]^* .
 \end{aligned}
$$
This follows from the same substitutions as in Section 6.4 with the stretched column already of length two. Thus there is no factor $1/2$ in the row or score integrals. The column integral $C$ reflects on its second panel by substituting $x\mapsto1-x$, so $C(2)=C(0)$. The weights of the outer and middle integrands in (274o) are $2u-3$ and $u$ as in (21c). The column weight on the first unit panel becomes $u-(2-u)=2u-2$ by reflection of $C'$ with reversed sign.

**PROVED · Arithmetic.** For coefficient denominator $S$ and degree $d$, set $D_0=S^2(2d+1)!$ and $N=S D_0$. The four polynomials $Y_A,C,Y_L,Y_M$ have denominator dividing $D_0$, and $R,r_0,z,e$ have denominator dividing $N$. The residual $b$ has denominator dividing $T=S D_0^t$. Thus the column correction has denominator $D_0 T N$ before integrating powers, and the other product corrections have denominator $N^2$. The program `code/group_check.py` computes these exact polynomials and integrals, using the cosine bounds of Section 6.6 for the derivatives and all residuals. It checks the mass equalities $\int R=\int r_0=\int f_0$ and the endpoint $C(0)=\int A L$ using $A=A^*$. For the logarithm it uses (242ag) with $0<(1-w)/(1+w)<1/4$ and $K$ the ceiling of the binary length divided by 4. The power error is below 2 since the contraction is now at most $1/16$, and the omitted scaled tail is at most $2Tu^{2K+1}/(1-u^2)<1$ in the notation of (242ag). Thus the same rounding allowance works.

**NUMERICAL · Generation.** The script `code/group_trial.py` starts with constant $A=3/2$, $B=1/2$, $L=1$, $M=1/2$. It updates $A,L,M$ by the rule $P\mapsto P(2-PY_P)$ and $B$ by $B\mapsto B-b/2$, in order $A,B,L,M$. It uses the polynomial arithmetic in `code/polish.py`, retaining cosine coefficients through degree 64 with scale $10^{80}$. The final affine change of $L$ enforces both endpoints. The sweep counts were 257 and 193. See `data/group1-trial.txt` and `data/group2-trial.txt`. The two input lists are `data/group1.json` and `data/group2.json`.

**NUMERICAL · Certified values.** The largest residuals were bounded by $9.26\cdot10^{-59}$ for $t=1$ and $2.16\cdot10^{-54}$ for $t=2$. Running `python code/group_check.py` with the standard library gave the following rounded values, with 72 places for the two rates in `data/group-check.txt`.
$$
 \begin{aligned}
 \alpha&\simeq0.786538296158641095835682576192,\\
 \alpha_2&\simeq0.621090617211555283517211163079,\\
 \rho^2/\alpha&\simeq0.782846156041281239175735815593,\\
 \rho^2/\alpha^2&\simeq0.995305835538597640939587544671,\\
 \alpha_2/\alpha^2&\simeq1.003957254669295542547928980694.
 \end{aligned}
$$
The same file compares with exact sums in `data/block-stats.txt`. These are the $k$-th roots of the one-event probability, the second moment, the joint probability divided by the product of its marginals, and the second moment divided by the square of the first moment. The displayed values for finite $k$ are rounded down.

| $k$ | One event | Second moment | Joint / independent | Second / square |
|--:|--:|--:|--:|--:|
| 4 | 0.83044213 | 0.69650619 | 0.99846097 | 1.00996478 |
| 8 | 0.80828177 | 0.65782785 | 0.99678077 | 1.00690079 |
| 12 | 0.80106870 | 0.64550989 | 0.99632413 | 1.00591984 |
| 16 | 0.79744921 | 0.63938053 | 0.99608343 | 1.00543347 |
| 18 | 0.79624092 | 0.63734135 | 0.99600116 | 1.00527089 |

**PROVED · Verification and stress test.** Write $m=\binom{2k}k$, $x=\sum_S F(S)F(S^c)$, $y=\sum_S F(S)$ and $z=\sum_S F(S)^2$. The four numbers before taking roots are $y/(m k!)$, $z/(m(k!)^2)$, $xm/y^2$ and $zm/y^2$. For a root of $P/Q$ the code bisects to the largest integer $j$ with $Q j^k\le P 10^{15k}$ and divides by $10^{15}$. In (274l) the delicate point is the free column mass. Treating $r$ as fixed at $1/2$ omits the gain in (274b). Repairing the trial only in rows leaves the actual column marginal free, with its binary entropy loss explicitly included. This also explains why a small row residual by itself would be insufficient.
