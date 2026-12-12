## 36. A sharp power in an upper bound valid at every size

**PROVED · Theorem.** For the original scores the smallest real number $\theta$ for which
$$
                    P_n\le n^\theta\rho^n\qquad(n\ge2)
\tag{243}
$$
is
$$
                   \theta_*=\frac{-2V}{\log 2}.
$$
Equality occurs just at $n=2$. In fact $P_n<n^{0.699}\rho^n$ for every $n\ge3$. The restriction to $n\ge2$ is necessary since $P_1=1>\rho$. Both permutations at $n=2$ are valid, so (243) at that size requires $\theta\ge\theta_*$. By Section 6, $0.699\log 2<2\cdot0.24246<-2V$, giving the claimed separation once we prove the upper bound for $n\ge3$.

**NUMERICAL.** To twelve places $\theta_*=0.699610359594$. This is the exponent for a bound with **unit multiplier at every size**. The asymptotic power $\beta$ in Section 11 is zero.

**PROVED · Plan.** This proof needs the optimizer and a few checked inequalities on its profile. It uses no asymptotic expansion of the permanent or enumeration of large boards. We expose only real rows. At each rank the chance that a competing cell is available depends on whether its score is used. Integrating the main term in this calculation gives exactly the reduced dual of Section 6. The errors come from the row's own entry, the two distinct owners in the competing case and the difference between a sum over ranks and an integral. One needs some of the loss in the entropy inequality, since the desired exponent is slightly below what our first estimate gives.

### 36.1. The entropy inequality at an exact rank

**PROVED.** Fix $n\ge3$. As in Section 2, use a uniform valid permutation and let $p_{ij}$ be its cell probabilities, $F_s$ its probabilities of using each score $s$. Then $0\le F_s\le1$, $\sum_s F_s=n$. In this section write
$$
 [b]=\frac1n\sum_{s\in S_n}b_s,\qquad
 \langle b\rangle=\frac1n\sum_{ij}p_{ij} b_{ij}.
$$
In the second notation a score function is evaluated at the cell's score. Thus $\langle b_s\rangle=[F b]$.

Choose a uniform random row order independently. Consider the row $i$ with precisely $k$ rows later, where $0\le k<n$, and put
$$
 u=\frac{k}{n-1},\qquad b=\frac{k(k-1)}{(n-1)(n-2)},\qquad
 r_k=\frac{1-u}{k+1},\qquad \ell=\frac{n-1}{n-2}.
$$
Given this rank and $i$, the probability that column $j$ and score $s=2j-i$ are both still available is
$$
                u(1-F_s)+b F_s+(1-b)p_{ij}.
\tag{244}
$$
Indeed with probability $1-F_s$ the score is vacant and only the column's owner has to be later. With probability $F_s-p_{ij}$ two distinct owners have to be later, by the argument in Section 2. With probability $p_{ij}$ the cell itself is chosen and is always available. Sampling $k$ of $n-1$ rows uniformly gives the two factors $u,b$.

Let $\nu_{ij}>0$ be any fixed array and define
$$
 c_s=\frac1n\sum_{2j-i=s}\nu_{ij}.
$$
With positive factors $z_s(u)$ give each available cell of this row weight
$$
               w_{ij}=\frac{\nu_{ij} z_s(u)}{(k+1)(1+u c_s)}.
\tag{245}
$$
Write $Y$ for the sum of these weights on the available cells and $L_k=\mathbb E(Y-1-\log Y)$ for its mean loss, including the random identity of the row. $Y>0$ and $L_k\ge0$. Use (2) at each history. Averaging over the row at its rank, the expected negative log of the weight at the actual choice is
$$
    \log(k+1)-\langle\log\nu\rangle+
                        [F\log(1+u c)]-[F\log z].
$$
The mean log of the weight sum is $\mathbb E Y-1-L_k$. Summing these bounds over ranks includes $\sum_k\log(k+1)=\log(n!)$, so we get
$$
 \log P_n\le\sum_{k=0}^{n-1}\left\{
  -\langle\log\nu\rangle+[F\log(1+u c)]-[F\log z]
                         +\mathbb E Y-1-L_k\right\}.
\tag{246}
$$
The argument also works with the summand replaced by zero at $k=0$, since given the earlier observations the last column is forced.

For a score function $a=a_s$ write
$$
 \begin{aligned}
 B_k(a)={}&\left\langle\frac{a\{\nu(1+\ell u)+c(1-2\ell u)\}}{1+u c}\right\rangle
                                 -\left[\frac{a c}{1+u c}\right],\\
 \mathbb E Y={}&
       \left[\frac{z c(1-F+u F)}{1+u c}\right]+r_k B_k(z).
 \end{aligned}
\tag{247}
$$
For the second line insert (244) into the sum of (245), averaging over $i$. The three terms in (244) give
$$
 \frac{1}{k+1}\left\{\sum_s\frac{z_s c_s(u(1-F_s)+b F_s)}{1+u c_s}
                  +(1-b)\left\langle\frac{z\nu}{1+uc}\right\rangle\right\}.
$$
Subtract the first term in the second line of (247). The residual follows from
$$
 u-\frac{k+1}n=-\frac{1-u}n,\quad
 b-u\frac{k+1}n=-\frac{2\ell u(1-u)}n,\quad
 1-b=(1-u)(1+\ell u).
$$

### 36.2. Using the continuous optimizer

**PROVED · The main term.** Write $\nu(x,y)=A(x)B(y)$ with the exact optimizer of Section 7. Take $\nu_{ij}$ to be its geometric mean over the cell, namely $\exp(n^2\int_{\rm cell}\log\nu)$. This is the product of separate geometric means $A_i,B_j$. Thus $\langle\log\nu_{ij}\rangle=\iint\log\nu$ by both uniform marginals. The following is an exact upper bound, with no discretization error added.
$$
            -1-\langle\log\nu_{ij}\rangle+[\log(1+c)]\le V .
\tag{248}
$$
To prove it, extend $H$ by 1 and take
$$
 h_s=\exp\!\left(\int_{\mathbb R} n K(nt-s)\log H(t)\,dt\right)
$$
using the kernel $K=T1$ of Section 1. The integrand weight has integral one and is the score density conditional on a cell of label $s$, by Section 2.3. Hence $\nu_{ij}h_s$ is the geometric cell mean of $g_*$, bounded by the arithmetic mean. This gives $[ch]\le1$. Also by convexity of $e^x-1-x$,
$$
 [h-1-\log h]\le\int_{-1}^2 (H-1-\log H).
$$
Indeed after applying convexity we can add all omitted integer translates of $K$, since the cost is nonnegative, and their full sum is one. Minimizing $(1+c_s)h_s-1-\log h_s$ over $h_s$ gives $\log(1+c_s)$ as in (20). These inequalities and (18) evaluated at the optimizer give (248).

Take $z=1$ for now. With
$$
 h_c(u)=\frac{c}{1+u c},\qquad
 g_c(u)=\log(1+u c)-(1-u)h_c(u)
$$
the two main rank terms $[F\log(1+uc)]$ and the first term of $\mathbb E Y$ add to $[h_c(u)+F g_c(u)]$. The integral over $0\le u\le1$ is $[\log(1+c)]$, since $g_c(u)$ is the negative derivative of $(1-u)\log(1+u c)$. Thus (248) applies. The extra contribution of the rank sum in place of the integral will be denoted by
$$
 Q_n=\sum_k[h_c(u)+F g_c(u)]-n[\log(1+c)].
$$

**PROVED · A first bound without any numerical input.** Already $\log P_n\le nV+O(\log n)$. In fact $\nu_{ij},c_s$ are uniformly bounded by Section 7.2, so the first derivatives of $h_c,g_c$ are bounded. On each of the $n$ consecutive intervals of length $1/n$ the corresponding sampling point $k/(n-1)$ lies in the interval. The sum of the errors after multiplication by $n$ is therefore bounded, using $[1]=3$. Also $B_k(1)$ is bounded by (247) and $\sum_k r_k\le\sum_{j\le n}1/j\le1+\log n$. This proves the assertion by (246), discarding $L_k$. It gives a second proof of the upper rate once the optimizer is known.

### 36.3. Bounds for the weights

**PROVED · Quantities needed.** For $n\ge36$ set
$$
 \mu=[c],\qquad p_0=\langle\nu_{ij}\rangle,\qquad
 x=\langle c\rangle,\qquad
 \gamma=[c^2],\qquad \kappa=[c^2/(1+c)].
$$
In particular $p_0$ here is a mean, independent of the use of subscripts for cells. We will use
$$
 \begin{aligned}
 1.26\le \nu_{ij}\le2,&\qquad 0\le c_s\le1,\qquad
          1.70\le\mu\le1.706,\qquad |p_0-\mu|\le0.005,\\
 &\gamma\le1.27,\qquad \kappa\le0.705+7/n^2 .
 \end{aligned}
\tag{249}
$$

**NUMERICAL · Profile inputs.** Using the gauge of Section 21.3 and $C(t)=T\nu(t)$, the bounds used for (249) are
$$
 \begin{aligned}
 &0.95<A<1.05,\quad 1.33<B<1.88,\quad |A'|<0.37,\quad |B'|<1.82,\\
 &1.7049<\iint\nu<1.705,\quad
 \int_{1/4}^{3/4}B<0.91,\quad
 \operatorname{Var}(A)\operatorname{Var}(B)<0.005^2,\quad
 \int C^2<1.262 .
 \end{aligned}
\tag{250}
$$
The individual bounds in the first line follow from Section 21.3, with the factor two in the derivative of $B$. For the second line the degree-26 trial gives respectively $1.70499746569818\ldots$, $0.90987810167366\ldots$, variances $0.00083503751780\ldots$ and $0.02723886235787\ldots$, and $1.26116269590298\ldots$. See `code/entropy_bound.py` and `data/entropy-bound.txt`.

**PROVED · Arithmetic and first four bounds.** For the means and variances integrate the trial polynomials and their squares by the monomial rule of Section 6.4. The central half integral is the integral of $B_0$ from $1/2$ to 1. For $\int C^2$ square and integrate the two section polynomials computed there, taking the outer one twice. The sup errors of $A,B$ before their reciprocal constant normalization are less than $10^{-15}$ by Section 21.3. Each factor is bounded by 2 and the section operator has sup norm at most $1/2$. Thus the mean product error is at most $4\cdot10^{-15}$, the central integral error at most $10^{-15}$, each variance error at most $8\cdot10^{-15}$ by splitting the two squares, and the section-square integral error at most $3\cdot4\cdot2\cdot10^{-15}$. The checks use $10^{-12}$ of room on each of these numbers.

The first bound of (249) follows by products. Each $c_s$ uses at most $\lceil n/2\rceil$ different columns. Use $A_i\le1.05$ and the arithmetic means of $B$ to bound this sum by $1.05(0.91+0.94/n)<1$. Indeed $B$ increases toward the middle by Section 13.4, so any set of length $1/2$ has integral no larger than the central half. To see this, the parts exchanged in passing to the central half have equal lengths and the new values are at least the removed ones. Any excess length here is at most $1/(2n)$.

On a cell a function with coordinate Lipschitz constants $a,b$ has variance at most $(a^2+b^2)/(12n^2)$ for the normalized cell measure. In one dimension take half the mean squared difference of two independent copies and use that the variance of a uniform interval of length $1/n$ is $1/(12n^2)$ by integration. In two dimensions subtract the conditional mean given the first coordinate, expand the square and use that the conditional mean still has Lipschitz constant $a$. The mixed term integrates to zero. For $\log\nu$ we can use $0.4,1.37$. Taylor's formula for the exponential about its mean log, with second derivative at most 2, therefore puts each geometric mean within $0.18/n^2$ of the arithmetic mean. This proves the bounds on $\mu$.

For $a=\int A$ the function $(e^z-a)^2$ is convex on the log range used here, since its second derivative is $2e^z(2e^z-a)>0$. Thus $n^{-1}\sum(A_i-a)^2\le\operatorname{Var}(A)$. Centering about the actual mean of the $A_i$ can only reduce this sum, by expansion. The same holds for $B$. Now $p_0-\mu$ is the covariance of $A_i,B_j$ under the weights $p_{ij}/n$, since they have uniform marginals. Cauchy–Schwarz proves the fourth bound.


**PROVED · The two section moments.** For either $f(t)=t^2$ or $f(t)=t^2/(1+t)$ on $t\ge0$, we claim
$$
                         [f(c)]\le\int f(C)+7/n^2 .
\tag{251}
$$
Both functions are increasing with $0\le f''\le2$, since the second one equals $t-1+1/(1+t)$. First replace $\nu_{ij}$ by the larger arithmetic cell mean. Denote the resulting section sums by $c_s^0$, extended by zero, and the function of cell means by $\nu^0$. The interpolation of Section 2.3 gives
$$
                 T\nu^0(t)=\sum_{s\in\mathbb Z} c_s^0 K(nt-s).
$$

Adjacent $c_s^0$ differ by at most $2.36/n$. Indeed match by column, changing the row index by one. At most one term is lost and one gained at the ends of the row range, together costing at most $2/n$ by positivity. The common columns number at most $n/2$, since consecutive scores use opposite parities of rows. In each, the change before division by $n$ is at most $0.37\cdot1.88/n$ by translating the cell. For a change of two match by row, shifting the column by one. The end cost is again at most $2/n$, and the common terms contribute at most $\lceil n/2\rceil\cdot1.05\cdot1.82/n^2$, giving $3/n$ overall.

At $nt=j+v$, $0\le v\le1$, the weights on $j-1,j,j+1$ are $(1-v)/2,1/2,v/2$. By Taylor expansion about their weighted mean the difference of the weighted mean of $f$ and $f$ of the mean is at most the weighted variance. This variance is the sum over the three unordered pairs of the product of the two weights times the squared difference, by expanding. Integrating $v$ gives total weight $1/4$ on adjacent pairs and $1/24$ on the pair at distance two. The whole interval has length 3 and outside it the interpolated sums vanish. Integrating the individual kernel weights gives $1/n$ each. Thus
$$
 [f(c^0)]-\int f(T\nu^0)
      \le \frac3{n^2}\left(\frac{2.36^2}4+\frac{3^2}{24}\right).
$$

Write $h=\nu^0-\nu$. The cell variance bound gives
$$
 \|h\|_2^2\le\frac{(0.37\cdot1.88)^2+(1.05\cdot1.82)^2}{12 n^2}
                   \le 0.35/n^2,\qquad
 \|Th\|_2^2\le\|h\|_2^2/2 .
$$
The latter follows by section Cauchy–Schwarz and $T1\le1/2$. The function $C$ is Lipschitz with constant $1.5$. Indeed on each unit panel at most one clipping endpoint moves, at speed at most 1, contributing at most $2/2$. The change of $B$ on the intersection contributes at most $1.05\cdot1.82/4$ per unit change of score. Continuity gives the same global bound. Thus $f'(C(2y-x))$ has coordinate constants $3,6$. In the linear Taylor term $\int f'(C)Th=\iint f'(C(2y-x))h$, subtract the mean of the first factor separately on each cell since $h$ has zero cell means. By the variance bound and Cauchy–Schwarz the absolute result is at most $\sqrt{3.75\cdot0.35}/n^2$. The remaining Taylor error is at most $\|Th\|_2^2$. Adding the three bounds gives (251). For the second $f$ the integral equals $\int C-1$, since $C/(1+C)=Tg_*$ has integral one. Using (250) in (251) proves the rest of (249).

### 36.4. The rank errors

**PROVED · Quadrature over ranks.** The following estimates use $n\ge36$. For the array of (248),
$$
                         Q_n\le0.104-0.15 x^2 .
\tag{252}
$$
For any function on $[0,1]$ the sum over $u=k/(n-1)$ is $(n-1)$ times the composite trapezoid rule plus the mean of the endpoint values. For $g_c$ the trapezoid rule is at most its zero integral by concavity. In fact
$$
 g_c''(u)=-3c^2/(1+uc)^2-2(1-u)c^3/(1+uc)^3\le0 .
$$
The endpoint mean is $(\log(1+c)-c)/2\le-0.15c^2$, since
$c-\log(1+c)=c^2\int_0^1 t/(1+ct)\,dt\ge c^2(1-\log2)$.
Use $\langle c^2\rangle\ge x^2$. For $h_c$ the endpoint mean minus the integral is at most $(3/4-\log2)c$. For $c>0$ the difference divided by $c$ is $(2+c)/(2+2c)-\int_0^1(1+ct)^{-1}\,dt$, increasing since $\int_0^1 t/(1+ct)^2\,dt\ge1/(2(1+c)^2)$. Use the value at one. The trapezoid error is at most $c^3/(6(n-1)^2)$ since $h_c''\le2c^3$. Indeed on $[a,b]$ the chord minus the function is bounded above by $c^3(t-a)(b-t)$, by comparing second derivatives and the equal values at the ends. Integrate and sum. Thus the positive error in $Q_n$ is at most $0.057\mu+\gamma/(6(n-1))<0.104$. This gives (252).

**PROVED · The contribution of the actual cell.** We have
$$
 B_k(1)\le0.005+x+
 \frac{u}{1+u}\left\{3.321-4x-x^2+u(2.487-2x)\right\}.
\tag{253}
$$
At $u=0$ we get $p_0-\mu+x$. For $u>0$ subtract this value and divide by $u$. By (247) the result is
$$
 \left[\frac{c^2}{1+u c}\right]+\ell p_0-
 \left\langle\frac{c\{\nu(1+u\ell)+2\ell+c\}}{1+u c}\right\rangle .
$$
Multiply by $1+u$. The first term is at most $(1+u)\gamma-u[c^3]$, since $c\le1$. In the subtracted term use $(1+u)/(1+uc)\ge1$, $\langle c^2\rangle\ge x^2$ and $\langle\nu c\rangle\ge p_0-2(1-x)$. The upper bound becomes
$$
  \gamma+(\ell-1)p_0+2(1-x)-2\ell x-x^2
                +u\{\gamma-[c^3]+2\ell(1-x)\}.
$$
By Cauchy–Schwarz $[c^3]\ge\gamma^2/\mu$, so $\gamma-[c^3]\le\mu/4\le0.427$ by completing a square. Also $p_0\le1.711$, $(\ell-1)p_0\le0.051$ and $\ell\le1.03$. This proves (253).

**PROVED · A change of weights.** Take $z=1+\xi a$ with $\xi\ge0$ and
$$
                       a_s=\frac{c_s(1+u c_s)}{1+c_s}\in[0,1].
$$
Hold $L_k$ separately at its value for the **new** weights. Compared with $z=1$, the rest of the rank bound in (246) increases by at most
$$
               \xi(\kappa-x)+r_k\xi(1.5-\kappa)+\xi^2/2 .
\tag{254}
$$
In fact $\log(1+y)\ge y-y^2/2$ for $y\ge0$ by differentiation. The linear coefficient from $-[F\log z]$ and the first term of (247) is
$$
      \left[\frac{a c(1-F+u F)}{1+u c}-F a\right]=\kappa-x .
$$
The additional coefficient from $r_k B_k(a)$ is at most $r_k(1.5-\kappa)$, since for $t=\ell u\le1.03$,
$$
 \frac{c}{1+c}\{\nu(1+t)+c(1-2t)\}\le1.5 .
$$
Replacing $\nu$ by 2 makes the difference after clearing $1+c$ equal to $(1-c)(1.5+c-2tc)\ge0$. The quadratic term in (254) uses $[F]=1$.

### 36.5. Combining the errors

**PROVED · Three finite sums.** Write
$$
 W=\sum_k r_k,\qquad I=\sum_k\frac{r_k u}{1+u},\qquad
 J=\sum_k\frac{r_k u^2}{1+u},\qquad d=0.21+5.4 I+2 J .
$$
Then
$$
    3.26<W\le\log n-0.31,\qquad I<0.387,\qquad J<0.114,
              \qquad 2<d<W .
\tag{255}
$$
Indeed $W=\frac n{n-1}(\sum_{j=1}^n1/j-1)$ by summation. Its increment is $(1-W/n)/n$ at size $n$, which is positive since $W<n$ by the defining weights. Once $W>1$, the increment is less than $\log(1+1/n)$, by the inequality after (254), and $W/(n-1)$ decreases by the increment formula. At 36 direct summation gives $3.26<W<3.27$ and $W<\log36-0.31$.

With $q(u)=(1-u)/(1+u)$ we have
$$
 I=\frac1{n-1}\sum_k q(u)\frac{k}{k+1},\qquad
 J=\frac1{n-1}\sum_k u q(u)\frac{k}{k+1}.
$$
The first is at most the right sum for $q$, a decreasing function with integral $2\log2-1$. It is at least that integral minus $W/(n-1)$, using the left sum with $q(1)=0$ and $q(u)/(k+1)\le r_k$. The second is bounded above by the trapezoid sum for $u q(u)=2-u-2/(1+u)$, which is concave and zero at both endpoints. Its integral is $1.5-2\log2$. These bounds give $I>0.29$ and the desired upper estimates. Also $I+J=(n/2-W)/(n-1)>0.406$ by summing $r_k u$ and using $W/(n-1)\le3.27/35$. Thus $d=0.21+3.4 I+2(I+J)>0.21+3.4\cdot0.29+2\cdot0.406=2.008$, and the direct upper bounds on $I,J$ give $d<W$.

**PROVED · Choice of the multiplier.** Put $L=W-d$ and take $\xi=L/n$. The sum of (252), (253) with weights $r_k$, and (254) gives
$$
 \begin{aligned}
 \log(P_n/\rho^n)\le{}&
 0.104-0.15x^2+W(0.005+x)
                 + I(3.321-4x-x^2)+J(2.487-2x)\\
 &+L(\kappa-x)+\frac{W L}n(1.5-\kappa)
                     +\frac{L^2}{2n}-\sum_k L_k .
 \end{aligned}
\tag{256}
$$
Here we used (246)–(248). The quadratic in $x$ has negative leading coefficient and derivative zero at $x=0.7$ by the choice of $d$. Use this maximum, and use $\kappa\le0.705+7/n^2$ since its coefficient is $L(1-W/n)>0$. At rank zero there is only one available column and $Y\ge\nu_{ij}$ on the actual choice. Thus $\mathbb E Y\ge p_0\ge1.695$. Convexity and monotonicity above 1 give $L_0\ge0.695-\log(1.695)>0.165$. Consequently
$$
 \begin{aligned}
 \log(P_n/\rho^n)\le{}&
 0.705W+0.0305+0.031 I+1.087 J-0.165\\
 &+(0.005+7/n^2)L+\frac{0.795W L+L^2/2}n-\sum_{k\ge1}L_k .
 \end{aligned}
$$
The $7L/n^2$ is at most $0.007$ because $L<W-2\le\log n-2.31$ and $(\log n-2.31)/n^2$ decreases for $n\ge36$, where $\log36<3.60$. The last fraction is less than $0.13$. To see this replace $L$ by $W-2$ in its numerator to get $1.295W^2-3.59W+2$. Write $W=3.5+y$ with $y\ge-0.25$. Then
$$
 0.13n\ge0.13e^{3.81} e^y>
 5.85(1+y+0.375y^2)>5.29875+5.475y+1.295y^2 .
$$
For the first strict inequality use $e^{3.81}>45$ and Taylor's integral remainder with $e^t\ge0.75$ between 0 and $y$. For the last subtract and complete a square, with positive leading coefficient and negative discriminant. The final polynomial is the required numerator. Substitution of (255) and $L<W-2$ in the linear term yields
$$
           \log(P_n/\rho^n)\le0.710\log n-0.091-\sum_{k\ge1} L_k .
\tag{257}
$$
For $\log n\le8$ this is already below $0.699\log n$.


### 36.6. A lower bound on the entropy loss

**PROVED.** Suppose $\log n>8$. We use the terms $1\le k\le (n-1)/50$. Since $n>2500$ and $\log n/n$ decreases here, $\xi<8/2500$. For each available cell the numerator $v_j=(k+1)w_{ij}$ of (245) is between $1.26/1.02$ and $2.01$. There are only $k+1$ columns left so $Y\le2.01$. For $0<y\le2.01$,
$$
                   y-1-\log y\ge0.30(y-1)^2 .
$$
For $y\ne1$ the quotient by $(y-1)^2$ equals $\int_0^1 t/(1+t(y-1))\,dt$, by integrating the derivative of the numerator. This decreases in $y$. At $2.01$ the inequality follows from $\log(2.01)<0.70$. Thus a conditional variance lower bound for $Y$ suffices after averaging.

Fix the completed valid permutation and the current row $i$. Put $N=n-1$. For the $N$ other rows let $I_l$ indicate membership in the uniform $k$-subset of later rows, and let $j(l)$ be the assigned column of row $l$. Write $D_i$ for the set of $l$ for which the cell $(i,j(l))$ has a used score. In that case let $\tau(l)$ be the row owning that score. It is different from $l$ and $i$ by injectivity. The map $\tau$ is one-to-one on $D_i$, since the scores in row $i$ are distinct. Hence
$$
          (k+1)Y=v_{\pi(i)}
            +\sum_{l\notin D_i} v_{j(l)} I_l
            +\sum_{l\in D_i} v_{j(l)} I_l I_{\tau(l)} .
\tag{258}
$$
Here and in these two sums only the $N$ other rows are indexed.

We compare the variance with that of the linear part obtained by replacing each $I_l I_m$ in (258) by
$$
                        \frac{k-1}{N-2}(I_l+I_m).
$$
The difference has zero covariance with every linear combination of the indicators. Indeed a constant coefficient on all indicators gives a constant variable. For coefficients $b_a$ of sum zero, the mean of $\sum b_a I_a$ is zero and its mean product with $I_l I_m$ is
$$
 (b_l+b_m)\frac{k(k-1)}{N(N-1)}
                      \left(1-\frac{k-2}{N-2}\right)
$$
by probabilities of including two and three specified rows. Its mean product with $I_l+I_m$ is $(b_l+b_m)k(N-k)/(N(N-1))$. This proves the replacement assertion, including $k=1$. Thus the linear variance is a lower bound by expanding the variance of the two uncorrelated parts.

Let $a_l$ be the resulting linear coefficients. By the same inclusion probabilities,
$$
 \operatorname{Var}\left(\sum a_l I_l\right)
        =\frac{k(N-k)}{N-1}\cdot\frac1N\sum_l(a_l-\bar a)^2 ,
$$
where $\bar a$ is their mean. To verify it subtract $\bar a$ first. The sum of products over distinct indices then equals minus the sum of squares, which yields the displayed coefficient. For $l\notin D_i$ we have $a_l\ge1.26/1.02$. For $l\in D_i$ only the products in (258) contribute, and at most two involve $l$ by injectivity. Hence $a_l\le2\cdot2.01/50$, using $(k-1)/(N-2)\le1/50$. With $d_i=|D_i|/N$ the variance of the coefficients is therefore at least $1.15^2 d_i(1-d_i)$ by the squared-difference formula applied to the two groups.

In row $i$ a used score must have an owner of the same parity as $i$. Thus $d_i\le(\lceil n/2\rceil-1)/(n-1)\le1/2$. To bound the mean in the other direction let $m_s$ be the number of cells on label $s$. Then
$$
 \frac1n\sum_i d_i = \frac{n^{-1}\sum_{s\ {\rm used}} m_s-1}{n-1}
                       \ge\frac{n/8-1}{n-1}\ge0.12 .
$$
The identity counts all cells of the used scores except the chosen ones. For the inequality, among the $n$ used scores the $j$th smallest length is at least $j/4$. Indeed the possible row indices are those of parity $s$ in $[0,n)\cap[-s,2n-s)$. For negative $s$ the length is $\lceil(n+s)/2\rceil$ when nonempty. The opposite end has the same lengths by reflection $s\mapsto n-1-s$. The middle range $0\le s\le n-1$ has length at least $\lfloor n/2\rfloor$. Thus at most four scores have any given positive length below $\lfloor n/2\rfloor$. Summing $j/4$ proves the bound for these $n$.

Average the conditional variances over the row and permutation and divide by $(k+1)^2$ from (258). Since $1-k/N\ge0.98$ and $\mathbb E (Y-1)^2$ dominates the mean conditional variance, this gives
$$
 L_k\ge 0.30\cdot0.98\cdot1.15^2\cdot0.06\frac{k}{(k+1)^2}
                      \ge0.023\frac{k}{(k+1)^2}.
$$
Summing up to $m=\lfloor(n-1)/50\rfloor$ gives at least $0.023(\log n-6)$. Indeed the sum of $1/(k+1)$ over that range is at least $\log(m+2)-1$ by integration, while $\sum_{k\ge1}1/(k+1)^2\le1$ by comparison with $1/(k(k+1))$. Use $m+2\ge n/50$ and $\log50<4$. It follows from (257) that
$$
             \log(P_n/\rho^n)\le0.687\log n+0.047<0.699\log n
$$
for $\log n>8$. This completes the proof for $n\ge36$.

### 36.7. The remaining sizes and checks

**PROVED · Finite test.** For $3\le n\le35$ use (246) with rank zero contributing exactly zero. Set $\nu_{ij}=q=17/10$, $z=1$ and discard every $L_k$. Now $c_s=m_s q/n$. Summing (244) with (245) gives
$$
 \begin{aligned}
 \log P_n&\le U+[F T],\\
 U&=-(n-1)(1+\log q)+
                 \sum_{k=1}^{n-1}\sum_s\frac{u c_s}{(k+1)(1+u c_s)},\\
 T_s&=\sum_{k=1}^{n-1}
 \left(\log(1+u c_s)+\frac{(b-u)n c_s+(1-b)q}{(k+1)(1+u c_s)}\right).
 \end{aligned}
\tag{259}
$$
The last numerator uses $\langle q/(1+uc)\rangle=[F q/(1+uc)]$. Since the actual permutation uses exactly $n$ scores, $[F T]$ is bounded by the mean of the $n$ largest $T_s$ on nonempty labels, by this bound on each realized set of scores. It suffices to compare this upper bound including $U$ with $0.699\log n-0.24247 n$, using Section 6.

**NUMERICAL.** The strict comparisons in `data/entropy-bound.txt` hold with minimum margin above $0.0835$. In the table, both columns have been rounded in the direction that reduces the margin.

| $n$ | Upper bound by (259) | Lower bound on comparison |
|--:|--:|--:|
| 3 | $-0.04298552$ | $0.04051998$ |
| 4 | $-0.14178461$ | $-0.00086025$ |
| 10 | $-1.21096230$ | $-0.99104121$ |
| 20 | $-3.14735954$ | $-2.96374882$ |
| 30 | $-5.02585665$ | $-4.89666304$ |
| 35 | $-6.10168651$ | $-6.00126171$ |

**PROVED · Verification and conclusion.** The script counts cells of each score by looping over all pairs of coordinates, then uses the formulas in (259) with rational arithmetic. For a logarithm of $x\ge1$ first remove powers of two to put the argument in $[1,2]$. Use the odd series in Section 6.4 through degree 63, with remaining error at most $2t^{65}/(65(1-t))$, $t=(x-1)/(x+1)$ for the reduced argument. This bound follows by summing even the skipped powers from degree 65. Round each enclosure outward to 25 decimal places before combining the log values. Use the upper end in each $T_s$, and take the largest $n$ of these upper ends. This bounds the maximum over all choices of $n$ labels without requiring the exact order of the logarithms. The code also checks the elementary log bounds in the proof and tests $e^{3.81}>45$ by the terms through degree 12. The strict finite inequalities now complete (243).

**PROVED · Stress test.** The weakest step is the saving from the variance at late ranks. Treating the $I_l$ as independent would give a different linear projection in (258), and an estimate at order $1/k$ changes the coefficient of $\log n$. The comparison uses the exact inclusion probabilities without replacement and keeps the arrows $\tau(l)$, including the possibility of two opposite arrows. Every conditional calculation after (258) concerns the available weight after the entropy inequality has been applied. Conditioning on the completed permutation inside the entropy itself would give zero and would invalidate the bound. Finally, the loss from replacing (257) by its first two terms alone is real for the argument. Its coefficient $0.710$ exceeds $\theta_*$.


**NUMERICAL · Direct check of the conditional probabilities.** For every valid permutation at sizes 4 through 8, `code/rank_test.py` rebuilt the earlier columns and scores for every choice of current row and later subset. This gave 9,960,704 subsets with a specified row. All 5,182,288 counts of available choices at specified cells and ranks agreed with the two-owner calculation. All 4,523,048 covariances of the residual in the linear projection with individual indicators were exactly zero. The 30 aggregate rank identities (247) also agreed. The input in this test is $\nu_{ij}=1+((2+13i+19j+ij+7j^2)\bmod23)$, $z_s=1+u c_s$, so the $v_j$ in (258) are integers independent of the rank. The raw output is `data/rank-test.txt`. This deliberately asymmetric array tests the identities independently of the profile bounds (249).
