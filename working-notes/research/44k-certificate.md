### 44.11. Certifying the boundary rate

**PROVED · A positive inverse.** Suppose a polynomial $W$ on $[0,1]$ satisfies
$$
     2/5<W<2,\qquad |W'|<2,\qquad
     \epsilon=\|e\|_\infty<10^{-20},\qquad e=R_W-1 .
\tag{484}
$$
One may replace $\epsilon$ by an upper bound satisfying the same strict threshold. Let $M$ be the derivative of $R_{W\exp f}$ in $f$ at zero. For a fixed $x\in[0,1]$ it integrates the product $P_W(x,b)$ multiplied by $f(x)+f(|b|)+f(|x+b|)$. Thus
$$
  (Mf)(x)=R_W(x) f(x)+
        2 W(x)\int_0^1 W(y)
    \big(W(|x-y|)+{\bf1}_{x+y\le1}W(x+y)\big) f(y)\,dy ,
\tag{485}
$$
omitting the indicated term outside its range. The integral kernel is symmetric and bounded by 32. Throughout this proof norms on functions are on $[0,1]$. For real $f$ the symmetry of the hexagon gives
$$
     \langle f,M f\rangle
       =\frac16\int_{\mathcal P}P_W
           \big(f(|a|)+f(|b|)+f(|c|)\big)^2 .
$$
Indeed multiplying the derivative integral by $f(x)$ and reflecting to both halves contributes a factor $1/2$, then averaging over the three coordinate choices gives $1/6$. At constant $W=1$ the quadratic form is
$$
 \int_0^1(2-x)f(x)^2\,dx+2\left(\int_0^1 f\right)^2
       +2\int_{x+y\le1,\ x,y\ge0} f(x)f(y)\,dx\,dy .
$$
Write $2{\bf1}_{x+y\le1}=1+(2{\bf1}_{x+y\le1}-1)$ on the square. The last part in parentheses has absolute value 1, so the negative contribution is at most $(\int |f|)^2\le(\log2)\int(2-x)f^2$ by Cauchy–Schwarz. Thus the form at general $W$ is bounded below by $(2/5)^3(1-\log2)\|f\|_2^2>\|f\|_2^2/100$ for nonzero $f$. Here $\log2<0.7$ by summing the first four powers through degree 3 in $\exp(0.7)$.

For clarity, the inverse exists without any compact-operator assertion. The formula gives $\|M\|_{2\to2}\le34$. Choose $\tau=1/(100\cdot34^2)$. Expanding the square gives
$$
      \|(I-\tau M)f\|_2^2
      \le(1-2\tau/100+34^2\tau^2)\|f\|_2^2
                  =(1-\tau/100)\|f\|_2^2.
$$
Thus $\tau\sum_{j\ge0}(I-\tau M)^j$ converges in operator norm, and multiplication on either side by $M$ telescopes to the identity. The quadratic lower bound gives $\|M^{-1}\|_{2\to2}\le100$. For a continuous right-hand side $b$, put $f=M^{-1}b$. The integral part of (485) is continuous in $x$ by bounded convergence against $|f|$, since the moving endpoint affects at most one point in a pointwise limit. Solving for $f$ using $R_W>1/2$ gives a continuous representative and
$$
                 \|f\|_\infty\le 2(1+32\cdot100)\|b\|_\infty
                                  \le6500\|b\|_\infty .
\tag{486}
$$

**PROVED · Existence in (480).** Write $R_{W\exp f}=1+e+Mf+N(f)$. On the continuous ball $\|f\|_\infty\le d=13000\epsilon$, $N(0)=0$ and
$$
          \|N(f)-N(g)\|_\infty\le36d\|f-g\|_\infty .
$$
Indeed in each row we integrate the remainder $\exp(u)-1-u$ with $u$ a sum of three entries of $f$. On $|u|\le3d$ its derivative is at most $6d$ in absolute value, the argument difference is at most $3\|f-g\|_\infty$ and the row mass is at most 2. The map $f\mapsto-M^{-1}(e+N(f))$ has Lipschitz constant below $1/2$ on this ball by (486) and moves zero by at most $d/2$. Iterating from zero stays in the ball and the successive differences are bounded by a summable geometric progression. The uniform limit is a continuous fixed point, giving $W_*=W\exp f$. The solution is unique among positive continuous functions. Indeed two products would both maximize the entropy by Section 44.10 and hence be identical, first almost everywhere and then everywhere by continuity and positive area near every point of the hexagon. Setting all arguments zero identifies $W_*(0)$ and taking $(a,b)=(x,0)$ identifies $W_*(x)$.

**PROVED · A quadratic certificate.** Put
$$
     \Delta_W=3e(1)-\int_0^1 e
                     -3\int_0^1 x W'(x)Y_W(x)e(x)\,dx .
$$
Then
$$
 \left|h_*-\big(1-3\log W(1)+\Delta_W\big)\right|
                  \le320\epsilon^2 .
\tag{487}
$$
To see this, take
$$
               U=-3\int_0^1 \log W+\int_0^1 e .
$$
For any admissible density $P$ on the hexagon with the three marginals 1, subtracting its half entropy from $U$ gives $\tfrac12\int_{\mathcal P} d(P,P_W)$ by expansion using the marginals and $F(1)=2\int R_W$. This proves the upper bound $h_*\le U$. For a lower bound let $f=-M^{-1}e$ and $Z=f(|a|)+f(|b|)+f(|c|)$. Then $P=P_W(1+Z)$ is positive by (486) and has all three marginals 1 since $Mf=-e$ and the product with the adjustment retains all symmetries. Using (19),
$$
           0\le U-h_*\le\tfrac12\int P_W Z^2
                        =3\langle f,Mf\rangle\le300\epsilon^2 .
$$

To evaluate $U$ differentiate $F(r)=r^2\int_{\mathcal P}P_W(ra,rb)$ at $r=1$ from below in (482). The bounded derivatives of $W$ allow differentiation of each factor $W(r|a|)$ and its analogues under the integral. With $L=\log W$ this gives
$$
               6R_W(1)=4\int_0^1 R_W+6\int_0^1 x L'(x)R_W(x)\,dx .
$$
Insert $R_W=1+e$ and use $\int xL'=L(1)-\int L$. Thus $U$ is the expression inside parentheses in (487) with $W'Y_W$ replaced by $L'$. Since $W'Y_W=L'(1+e)$ and $|L'|<5$, the difference is at most $15\epsilon^2/2$. This proves (487). Also $|\Delta_W|<16\epsilon$ for positive $\epsilon$ by the same derivative bound. Consequently
$$
    \left|\exp(h_*-1)-
                  \frac{1+\Delta_W}{W(1)^3}\right|
                         \le \frac{1024\epsilon^2}{W(1)^3}.
$$
Indeed the exponent correction in (487) is bounded by $17\epsilon$, and the error after the linear term of $\exp(t)$ is at most $t^2$ for $|t|\le1/2$ by the series. The sum of $320$ and $17^2$ is below $1024$.

**NUMERICAL · Trial and verification.** The program `code/pair_trial.py` starts at $W=4/5$ and uses $W(3-WY_W)/2$, truncating after degree 96 in the shifted cosine basis. The integer scale was $10^{90}$. It used 712 sweeps. The input for the separate check is `data/pair.json` and the log is `data/pair-trial.txt`. The standard-library verifier `code/pair_check.py` uses the factorial polynomial convolution of Section 6.6 on $W,W$ and on $W,W(1-\cdot)$, reflecting the latter output before doubling. It tests both endpoints of $Y_W$ by direct integration and checks $3\int xW'Y_W=3R_W(1)-2\int R_W$ independently by integration of powers. It then uses the exact cosine norm bound of Section 6.6 for (484).

**NUMERICAL · Results.** The resulting bounds are $0.483<W<1.355$, $|W'|<1.741$ and $\epsilon<1.30\cdot10^{-55}$. The error in (487) is below $5.4\cdot10^{-108}$. Logarithms use the series in `code/edge.py`, splitting $\log2$ into $\log(3/2)+\log(4/3)$. For $\exp(-1)$ the program squares the interval for $\exp(-1/2)$ through degree 100 from `code/certify.py`, whose tail is at most twice the first omitted absolute term by the successive ratios. It reads the first power of $\alpha$ and its log from `data/group-check.txt`. Full intervals and 64 rounded places are in `data/pair-check.txt`. In particular
$$
 \begin{aligned}
       h_* &\simeq 0.33578308265603669239,\\
       e^{h_*-2} &\simeq 0.18933886792767709709,\\
       e^{-I_{1,1}(0)} &\simeq 0.16358911149731352458 .
 \end{aligned}
$$

**PROVED · Stress test.** With unrestricted signs the quadratic form of a three-coordinate marginal map on $a+b+c=0$ could annihilate a linear function. Here its argument is an even function of each coordinate by construction. The explicit estimate after (485) uses that symmetry and prevents a missing inverse direction. Neither the existence step nor the error bound assumes that the numerical iteration converges.
