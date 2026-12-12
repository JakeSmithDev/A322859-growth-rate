### 43.6. Checking the insertion constants

**NUMERICAL · Results.** Using the inputs of Section 15 and the additional polynomial list `data/insertion.json`, the calculation in `code/insert_bound.py` yields the following rounded values.
$$
 \begin{aligned}
      w&=0.4635747301534388,\\
      d&=0.5907743158701672,\\
      \sigma^2&=0.0629542169850203 .
 \end{aligned}
$$
The full intervals are in `data/insert-bound.txt`. The check works on the limiting integrals, with a separate finite-grid calculation below.

**PROVED · Augmented form.** Use the square matrix $M_n$ of (63), adjoining an uncoupled identity coordinate for score $2n$. Write $U_n=(r,c,q+\ell)$ using (432), and give each coordinate on each summation grid weight $1/n$ in inner products in this subsection. Eliminate the score block in $M_n t=U_n$. The row and column equations become $L t_{rc}=v$, and $t_s=q+\ell-E^\top t_{rc}$ on the score coordinates. Therefore (432) becomes
$$
    \sigma_n^2=w_n+\langle\ell,\ell\rangle-
                         \langle U_n,M_n^{-1}U_n\rangle .
\tag{438}
$$
In fact the last term is $\langle v,L^{-1}v\rangle+\langle q+\ell,q+\ell\rangle$. The two label lists are disjoint and injective, so the $\ell$ square equals the sum of the $r,c$ squares.

The limit in (438) can be computed by testing an approximate solution of $M_n t=U_n$. This avoids inverting an integral operator. We explain the limiting operations on any fixed bounded piecewise polynomial test. The row and score variables have two classes as in (435). Use their average and half-difference, subtracting the class opposite to $n$ from the one of the same parity before halving. There is just one column component. The mean of the two products of corresponding classes is the product of their averages plus that of their half-differences, by expanding. Thus squared norms are sums of the two squared norms, the column appearing only in the average. Write the column coordinate as $z=2y$, with two unit panels of weight $1/2$. Write scores on three unit panels of weight 1.

Use $G=\widetilde A\widetilde B\widetilde H$ from the degree-26 trial of Section 15. For functions $a(x),b(z),c(s)$ let $\Pi(a,b,c)$ be the row, column and score marginal lists of
$a(x)b(2y)c(2y-x)$. Thus these six panels are the row integral in $y$, the two halves of the column integral in $x$ and the three parts of the transform in (1). The function `proj` of `code/mixed_response.py` evaluates this list. For clarity, with $b_j(t)=b(j+t)$, $c_j(t)=c(j-1+t)$, $j=0,1$ for $b$ and $j=0,1,2$ for $c$, the contribution of column panel $j$ to the four affected components is
$$
 \begin{array}{ll}
 \text{row} & a\{[b_j,c_j]^*+[c_{j+1},b_j]\}/2,\\
 \text{column }j & b_j\{[a,c_{j+1}^*]^*+[c_j^*,a]\},\\
 \text{score }j & c_j[b_j,a]^*/2,\\
 \text{score }j+1 & c_{j+1}[a,b_j]/2.
 \end{array}
$$
Here the brackets and reversal are those of Section 6.4. These expressions follow by splitting a panel at $z-j=x$, using $dy=dz/2$ in the row integral and the factor $1/2$ in the score transform. They are also the two-triangle formulas of that section before using the reflections.

**PROVED · The input and operator in the two classes.** Denote the trial panels by $A$, $B=(B_0,B_0^*)$, $H=(L_0,M,L_0^*)$, reusing the letters in this paragraph for polynomials. The trial $a$ in (421) has limiting marginal list
$$
          (\widetilde r,\widetilde c,\widetilde q)
                  =\Pi(A L_0,(B_0 L_0,B_0^* M),H),
$$
because the high vacancy is $L_0(x)$ and the low vacancy has the two panels $L_0,M$. Integrating the row gives the trial $\widetilde w$. By (435), $\widetilde U$ in the average has first entries $\widetilde r,\widetilde c$ and last three
$$
           \widetilde q+(\widetilde c_0/2,\widetilde c_1/2,\widetilde r^*).
$$
Its half-difference has zero row and no column, with scores $(\widetilde c_0/2,\widetilde c_1/2,0)$.

To apply the limiting trial matrix to functions $(a,b,c)$, form the three lists
$$
   P_a=\Pi(Aa,B,H),\qquad
   P_b=\Pi(A,Bb,H),\qquad
   P_c=\Pi(A,B,Hc)
$$
using panelwise products. In the average, start with the input and add the row of $P_b+P_c$, the columns of $P_a+P_c$ and the scores of $P_a+P_b$ in their respective coordinates. Finally add $(\int a-\int b/2)/2$ on the row and subtract it on the column, the limiting projection $z_0z_0^\top$. In the half-difference set $b=0$, omit both the gauge and the output column, and use the same remaining formulas. These rules are exactly the blocks of (63). In the row-score incidence block equal classes meet and the sums have all the board columns available. In the column-score block the two classes are averaged, as they are also in applying the transpose of the row-column block. Thus neither block involving a column acts on a half-difference. This also proves the limiting test rules by the sums of Section 43.5. For a fixed row or column the panel cuts in the other variable give a bounded number of subintervals, and the mesh sums on each converge with uniform $O(1/n)$ error by bounded derivatives, including endpoints. For a fixed score use the same interval argument on its row class. Isolated score endpoints can have $O(1)$ changes and contribute $O(1/n)$ to the squared error. Hence the products and squared residuals of the tests also converge.

**PROVED · Perturbation errors.** We use the following bounds in the limiting weighted norms. Here hats stand for computations with the trial functions, and unhatted quantities for the exact solution. Differences between finite samples and the corresponding limits give $o(1)$ terms, which may be dropped on taking limits in the inequalities.
$$
 \|g-G\|_2\le1.2\cdot10^{-20},\qquad
             \|H-\widehat H\|_2<10^{-20}.
$$
The first is (62). For the second the residual $|\widehat H+TG-1|\le4\cdot10^{-22}$ is the check in Section 6.5. The transform has norm at most $1/\sqrt2$ since $|Tu|^2\le (T1)T(|u|^2)$ by Cauchy–Schwarz and $T1\le1/2$. Thus add $\sqrt3\cdot4\cdot10^{-22}$ to the first bound divided by $\sqrt2$.

Put $\tau=5\cdot10^{-20}$. The $L^2$ difference of $g(x,y)H(2-x)H(2y-1)$ from the trial version is below $\tau$. Indeed the board term costs the first bound, the high argument has unit slope, the low argument slope 2, and $G<2$, $\widehat H<1.01$ by the ranges in Section 21.1. Thus the remaining terms cost at most $2(1+1.01/\sqrt2)10^{-20}$. In particular $|w-\widetilde w|\le\tau$ by integrating. Each marginal list $r,c,q$ changes in $L^2$ norm by at most $\tau$, by Cauchy–Schwarz or the transform bound, and $\ell$ changes by at most $\sqrt2\tau$ using its disjoint images. So the input difference has norm at most $2\cdot10^{-19}$ by combining the three marginal errors and then adding the label error. The limiting operator error is at most $3\cdot10^{-20}$ by the Frobenius bound of Section 15.2, $\sqrt6$ times the board error. For the inverse the norm bound of 5 in Section 15.2 applies to the exact finite matrices for large $n$.

For a trial vector $t$, check $\|t\|<2$ and squared residual below $10^{-24}$ in the trial calculation. Use the quantity
$$
      2\langle\widetilde U,t\rangle-\langle t,\widetilde M t\rangle
\tag{439}
$$
with the trial operator above. In finite dimension its exact-input analogue differs from $\langle U_n,M_n^{-1}U_n\rangle$ by the squared residual in the inverse form, namely $\langle U_n-M_n t,M_n^{-1}(U_n-M_n t)\rangle$, by expansion. In the limit this costs at most
$$
              5(10^{-12}+2\cdot10^{-19}+6\cdot10^{-20})^2.
$$
Changing the inputs to those in (439) costs at most $4\cdot2\cdot10^{-19}+4\cdot3\cdot10^{-20}$. Check $\|\widetilde\ell\|^2<2$, so its squared norm changes by at most $\sqrt2\tau(2\sqrt2+\sqrt2\tau)$. Including the mean error $\tau$, the total error in (438) is less than $2\cdot10^{-18}$.

**NUMERICAL · Arithmetic.** The two tests used degree 30, with cosine coefficient denominator $10^{26}$. Starting at zero, the generator adds half the residual and rounds the projected coefficients as in `code/mixed_response.py`. The average and difference used 221 and 271 steps respectively. The log is `data/insert-trial.txt`. The separate verification uses the stored lists, the correlations of Section 6.6 and the ordinary integrals of powers, with rational arithmetic. It checks the three ways of integrating the marked density for $w$. The squared norm of the test is below $0.996$ and the sup residual of each component below $3.4\cdot10^{-25}$. It checks the squared residual directly as well. The trial label square is about $0.444357300353307299$ and (439) is about $0.844977813521725770$. The computation uses the interval for $\rho$ from `data/certify-deep.txt` to divide the bounds on $w$ in (420).

**NUMERICAL · Comparison without the polynomial solve.** The program `code/insert_grid.py` starts with all column factors and vacancies equal to one. It updates the two marginal factors successively by the reciprocal rule, normalizes the row factor to mean one by reciprocal rescaling, and updates the vacancies by the score reciprocal rule. It forms (432) on this finite grid and checks the variance a second way by the residual form $[\psi-\phi,\psi-\phi]$ from (436), adding $w_n-\sum p_{ij}A_{ij}^2/n-\sum f_s\ell_s^2/(n h_s)$. Here $\phi$ uses the solution of $L u=v$. The full output is `data/insert-grid.txt`.

| $n$ | $w_n$ | $\sigma_n^2$ | Lower bound in (436) divided by $n$ |
|--:|--:|--:|--:|
| 32 | 0.47792364 | 0.06572943 | 0.03461805 |
| 33 | 0.48247999 | 0.06567422 | 0.03455749 |
| 512 | 0.46446450 | 0.06313401 | 0.03688858 |
| 513 | 0.46479106 | 0.06312798 | 0.03688031 |
| 2,048 | 0.46379709 | 0.06299924 | 0.03700104 |

**PROVED · Stress test.** The low-label vector in (435) vanishes on one class and is present with full magnitude on the other. Its average enters the ordinary input. The remaining half-difference contributes to (439) even in the limit. The two-component test preserves this contribution. As everywhere in this calculation, the grid is a comparison and the polynomial residual supplies the error control.
