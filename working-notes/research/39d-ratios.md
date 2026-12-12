### 39.5. The cost of a single failure

**PROVED.** In this subsection $c=T(AB)$, $f=c/(1+c)$, $H=1-f$ are evaluated at zero. Put
$$
 B_j(c)=\frac{c^j}{j!(1+c)},\qquad
 \kappa_j=\int_{-1}^2 B_j(c(s))\,ds,\qquad
 \lambda=\kappa_2=\frac{(\int A)(\int B)-1}{2}.
\tag{342}
$$
The last equality follows from $c^2/(1+c)=c-f$ and $\int f=1$. If $N$ denotes one of $X,Y,L$, write $V_N,C_N$ for its functions in (327). Differentiating (328) gives
$$
 V_X'(0)=V_Y'(0)=\lambda,\qquad
 V_L'(0)=\sum_{j\ge2}\kappa_j .
\tag{343}
$$
Indeed all terms from the log pair cancel by stationarity. The direct derivative of $\log U(c,w)$ at zero is $\sum_{j\ge2}\omega_j'(0)B_j(c)$. For $X,Y$ only $j=2$ contributes, and for $L$ all contribute. All series can be differentiated on smaller disks by the factorial bound and circle integration.

Let $a_j(n)$ in this section count permutations having just one repeated score, of multiplicity exactly $j\ge2$. Then
$$
 \frac{a_j(n)}{a(n)}
   = n\kappa_j+\frac{C_{[j]}'(0)}{C}+o(1).
\tag{344}
$$
Here $[j]$ allows $\omega_j=w$ and sets the other repeat weights to zero. The coefficient of $w$ in $Z_n$ is $a_j(n)/n!$. Differentiating (327) after removing the exponential, the derivative of the analytic $o(1)$ is $o(1)$ by the coefficient formula on any fixed interior circle. Division by $Z_n(0)$ gives (344). For one repeated label of any size replace $\kappa_j,C_{[j]}$ by the sum in (343) and $C_L$. More generally for fixed counts $r_2,\ldots,r_m$ of the respective multiplicities and no larger repeats, the number divided by $a(n)$ is
$$
 (1+o(1))\prod_{j=2}^m\frac{(n\kappa_j)^{r_j}}{r_j!}.
\tag{345}
$$
To see this let $\omega_j=t_j w$ for $2\le j\le m$ and zero for $j>m$, with real $0\le t_j\le1$. At $w=z/n$, (327) divided by $P_n$ converges to $\exp(z\sum_j t_j\kappa_j)$ uniformly for bounded complex $z$. Its coefficient of $z^d$ converges by circle integration for $d=\sum r_j$. Both the coefficient and its limit are polynomials of degree at most $d$ in each $t_j$. Values on a fixed product of $d+1$ distinct points per variable recover their coefficients by successive univariate interpolation. Indeed a polynomial of degree at most $d$ vanishing at those $d+1$ points is zero by division, so the square evaluation matrices have inverses. Extract the coefficient of $\prod t_j^{r_j}$ and multiply by $n^d$. This proves (345).

**PROVED · Two different first derivatives.** The mean number of pairs in the unrestricted model satisfies $\mathbb E X/n\to5/24$, whereas (342) gives $\lambda\ge1/4$. For a section of length $l_s$ any two cells in it have different rows and columns, and both are selected with probability $1/(n(n-1))$. Hence the mean is $\sum_s\binom{l_s}{2}/(n(n-1))$. Since $l_s/n=T1(s_s)+O(1/n)$ by the section mesh, division by $n$ gives the limit $\frac12\int(T1)^2=5/24$ from the ramps and plateau in Section 1. The lower bound uses $2\lambda=\int f^2/(1-f)\ge(\int f)^2/\int(1-f)=1/2$ by Cauchy–Schwarz. Thus a Poisson model fitted to the unrestricted mean already gives an incorrect limiting ratio at one failure divided by $n$. This test concerns a Poisson model for the pairs. The separate band heuristic in Section 1 predicts a variational optimization.

### 39.6. The second derivative

**PROVED.** Write $D=B_2(c)=(c-f)/2$ and $q=(1+c)B_2'(c)=(c+f)/2$. Define the operator $\mathcal E$ on a score function by taking the two marginals of $g_*(x,y)$ times that function at $2y-x$. With $M$ the marginal derivative of (329),
$$
 \begin{aligned}
 -V_X''(0)&=\int D^2+
   \langle\mathcal E q,M^{-1}\mathcal E q\rangle,\\
 V_Y''(0)&=V_X''(0)+2\kappa_3,\qquad V_Y''(0)<0 .
 \end{aligned}
\tag{346}
$$
Indeed at fixed logs the second derivative of the integrand $\log U$ is $-D^2$ for $X$ and $2B_3-D^2$ for $Y$. Differentiating the direct first derivative $\int D$ in a log direction $(u,v)$ gives $\int B_2'(c)T(\nu(u+v))=\langle (u,v),\mathcal E q\rangle$ for real data. This is the mixed derivative, so differentiating the two stationarity equations gives log response $-M^{-1}\mathcal E q$ in both cases. Differentiate the stationary value once more to get (346).

For the sign take the pair $b=(1/2,1/2)$ of constant functions. Its form in (329) is $\int f(1-f)\le2/3$ since $\int f^2\ge1/3$. Since $0\le c<1$ by (25), $f\ge c/2$, $q\ge3c/4$ and $\langle b,\mathcal E q\rangle=\int f q\ge3\lambda/2$. Cauchy–Schwarz in the form of $M$ therefore gives
$$
 \langle\mathcal E q,M^{-1}\mathcal E q\rangle
 \ge\frac{27}{8}\lambda^2\ge\frac{27}{32}\lambda
 >\frac23\lambda\ge 2\kappa_3.
$$
For the last inequality use $B_3(c)=cB_2(c)/3$. The strict sign thus requires no numerical curvature estimate.

**PROVED · Counting repeated labels.** For $L$ put
$$
 D_L(c)=\frac{e^c-1-c}{1+c},\qquad q_L=(1+c)D_L'(c).
$$
Here $U=(1+c)(1+wD_L(c))$. The second derivative of its log at fixed logs is $-D_L^2$ at zero and the mixed derivative pairs a log direction with $\mathcal E q_L$, by the same substitution $T(\nu(u+v))$ as in (346). Thus the log derivative of the two factors is $-M^{-1}\mathcal E q_L$ and
$$
 -V_L''(0)=\int D_L^2+\langle\mathcal E q_L,M^{-1}\mathcal E q_L\rangle>0.
\tag{346a}
$$
Indeed $c>0$ on the interior of the score interval, so the first integral is positive. The second term is nonnegative by applying (329) to $M^{-1}\mathcal E q_L$.
