### 13.5. A rational computation for any integer pair

**PROVED · Check by panels.** For $u\ge v\ge1$ the following gives bounds on $\mathcal V(u,v)$ from trial polynomials. Use polynomials $A_i(t)=A((i+t)/v)$, $B_j(t)=B((j+t)/u)$, $H_k(t)=H(k+t)$ for $0\le t\le1$, in the ranges $0\le i<v$, $0\le j<u$, $-v\le k<u$. Require continuity at joins, $H_{-v}(0)=H_{u-1}(1)=1$, and positive minima. We use the correlation and star notation of Section 6.4. On each panel the three expressions to be compared to 1 are
$$
 \begin{aligned}
 R_i&=\frac{A_i}u\sum_j\big([B_j,H_{j-i-1}]^*+[H_{j-i},B_j]\big),\\
 C_j&=\frac{B_j}v\sum_i\big([A_i,H_{j-i}^*]^*+[H_{j-i-1}^*,A_i]\big),\\
 S_k&=H_k\left(1+\frac1{uv}\sum_i\big([A_i,B_{k+i}]+[B_{k+i+1},A_i]^*\big)\right).
 \end{aligned}
\tag{56c}
$$
Out-of-range factors are zero. For the row at $vx=i+t$ write $uy=j+w$. If $w<t$ the score panel is $j-i-1$ with argument $1-t+w$. Otherwise subtract $t$ from $w$, giving the second correlation. For the column at $uy=j+t$ write $vx=i+w$. The part $w<t$ uses $H_{j-i}(t-w)$, and $w\ge t$ uses $H_{j-i-1}(1+t-w)$. For a score $s=k+t$, write $vx=i+w$ and split at $w=1-t$. The second part uses $z=w+t-1$ between 0 and $t$, and $A_i(1-t+z)B_{k+i+1}(z)$. This proves (56c) with the indicated Jacobians. In particular $\sum_i\int R_i/v=\sum_j\int C_j/u=\sum_k\int(S_k-H_k)$ by integrating the board density in the three orders, which is checked exactly.

Suppose the largest absolute error in (56c) is at most $\epsilon$. Let $m_G,m_H$ be positive lower bounds for $G,H$ and $K_A,K_B,K_H$ bounds on the absolute log derivatives in the original coordinates. Put $b=1+3/u$. Require $3\epsilon<m_G$, $b\epsilon<m_H$. For $w=1/(A(1)B(1))$ we have
$$
 \begin{aligned}
 |\mathcal V(u,v)-\log w|&\le L,\\
 L&=\left(3+\frac{K_A+K_B+(u^2+v^2)K_H}{2}\right)\epsilon\\
  &\qquad+\left(\frac9{m_G}+\frac{(u+v)b^2}{m_H}\right)\epsilon^2 .
 \end{aligned}
\tag{56d}
$$
Indeed (21a) holds for the new score because $x\partial_x s+y\partial_y s=s$ and $[s(\log H-H)]_{-v}^u=-(u+v)$ cancels the new mass constant. The three non-integral errors in (21a) cost at most $3\epsilon$. Integrate $x,y,|s|$ separately for the remaining linear terms. The board repair of Section 6.3 changes the board by at most $3\epsilon$, giving score error at most $b\epsilon$ since $\|T_{u,v}\|_{\infty\to\infty}\le1/u$. This proves the quadratic term by (19). Thus if $L<1/4$, $w(1\pm2L)$ enclose the rate by the exponential series. This also proves the corner formula at a solution for every primitive pair, whose regularity is verified in Section 26.2.

**PROVED · Computing the bounds.** The checker uses Section 6.6 on each panel. The common factorial multiplier for correlations at polynomial degree $d$ is $(2d+1)!$. With input denominator $Q$ the three denominators of (56c) divide $Q^3(2d+1)!$ times $u,v,uv$, respectively. Divide each derivative bound by the corresponding positive factor bound and include the stretches $v,u,1$ for the log derivatives. For the single logarithm use the odd series and its geometric tail in Section 6.4 at $t=(w-1)/(w+1)$. The check uses $|t|<1/4$ and degree 102. Bounds on the rate itself do not need this log check.

**NUMERICAL · Implementation.** The generator `code/rate_project.py` uses no input trial. It starts at $A=1$, $B=(u+1)/u$, $H=u/(u+1)$. Each round updates the row, column and vacancy factors separately by multiplying by 2 minus their current equation, truncating to degree $d$ in the shifted cosine basis and rounding to a fixed denominator. Between column and vacancy updates the constant cosine coefficient on the first row panel is normalized to one by reciprocal rescaling. For the final trial an affine correction makes every join and both vacancy endpoints exact, doubling the denominator. If the two corrections to a panel are $l,r$ in the old units, add $l+r,r-l$ to the first two doubled coefficients, since the affine interpolant is $(l+r)/2+(r-l)(2t-1)/2$. No convergence assumption enters `code/rate_check.py`.

**NUMERICAL · A short run.** With degree 18 and denominator $10^{25}$ before the endpoint adjustment, the ordinary Python and accelerated integer generators gave byte-identical trials for $(1,1),(2,1),(3,2)$. In particular the $(2,1)$ run gave $0.7846900545610633\le\rho\le0.7846900545610721$ rounded outwards. The standard library suffices to generate and check this run from scratch. See `data/rate-plain.txt`.

~~~text
python code/rate_project.py --degree 18 --digits 25 1,1 2,1 3,2
~~~

**NUMERICAL · All primitive pairs through 10.** The next table uses degree 52 and 65 decimal places for the coefficient denominator before doubling. Both ends of each interval in `data/rate-check.txt` round to the number printed. The trial data and run log are `data/rates.json` and `data/rate-project.txt`. The check `python code/rate_check.py` is independent of the optional acceleration in the generator.

| $(u,v)$ | $e^{V_{u,v}}$ | $(u,v)$ | $e^{V_{u,v}}$ |
|:--|--:|:--|--:|
| $(1,1)$ | $0.655453185868347409$ | $(7,5)$ | $0.945304471726477876$ |
| $(2,1)$ | $0.784690054561067458$ | $(7,6)$ | $0.948807192720285970$ |
| $(3,1)$ | $0.847995345241188904$ | $(8,1)$ | $0.939482394691291389$ |
| $(3,2)$ | $0.868500751011169839$ | $(8,3)$ | $0.944855749726660357$ |
| $(4,1)$ | $0.883096620061121559$ | $(8,5)$ | $0.950249728834002128$ |
| $(4,3)$ | $0.905464490509990423$ | $(8,7)$ | $0.955605438174893645$ |
| $(5,1)$ | $0.905134403865373121$ | $(9,1)$ | $0.946007790948055420$ |
| $(5,2)$ | $0.912168871474837085$ | $(9,2)$ | $0.948119971201290608$ |
| $(5,3)$ | $0.919235445674268721$ | $(9,4)$ | $0.952355582856873822$ |
| $(5,4)$ | $0.926248771300489625$ | $(9,5)$ | $0.954478350525035378$ |
| $(6,1)$ | $0.920212772755529132$ | $(9,7)$ | $0.958714912861295698$ |
| $(6,5)$ | $0.939558577785201565$ | $(9,8)$ | $0.960812269104913745$ |
| $(7,1)$ | $0.931167326186192239$ | $(10,1)$ | $0.951264440400287215$ |
| $(7,2)$ | $0.934690771937015813$ | $(10,3)$ | $0.954678367211011421$ |
| $(7,3)$ | $0.938224771090699081$ | $(10,7)$ | $0.961528849699836786$ |
| $(7,4)$ | $0.941767209849857217$ | $(10,9)$ | $0.964927431856659901$ |

**PROVED · Limit of the ordering result.** The intervals give $e^{V_{4,3}}>0.90546$ and $e^{V_{5,1}}<0.90514$. Thus the maximum coefficient alone does not order the rates. This is the first such reversal in the table as the maximum allowed coefficient increases. Through 4 the largest rate for each $u$ is smaller than the smallest rate for $u+1$ when $u=1,2,3$, by the displayed inequalities and Section 13.4.
