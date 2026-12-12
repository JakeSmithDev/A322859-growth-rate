## 22. The period for other primitive slopes

**PROVED · General first correction.** Fix coprime integers $u\ge v\ge1$. Notation for the rate and constant is as in Sections 13–14. For any integer $q\ge1$ put
$$
 b_q(n)=\frac{j(q-j)}{2q^2},\qquad j=n\bmod q\in\{0,\ldots,q-1\}.
$$
There are constants $c\in\mathbb R$, $D_x,D_y>0$ depending on $u,v$ such that
$$
 n\log\frac{P_n(u,v)}{C_{u,v} e^{nV_{u,v}}}
       = c-D_x b_u(n)-D_y b_v(n)+o(1).
\tag{103}
$$
Thus the index-dependent term has least positive period $uv$. For $u=2,v=1$ we recover $\Delta_*=D_x/8$. The extra finite arithmetic of Section 14 is used only for the pair $(1,1)$.

Let $g$ be the optimizer at this slope. Define $S_x f(x)=\int g(x,y)f(uy-vx)\,dy$ and $S_y f(y)=\int g(x,y)f(uy-vx)\,dx$. Their adjoints multiply $g$ by a function of $x$ or $y$ respectively and apply $T_{u,v}$, by the pushforward identity. The endpoint functions are
$$
\begin{array}{ll}
 L_x(s)={\bf1}_{0<s<u}g(0,s/u),
 & R_x(s)={\bf1}_{-v<s<u-v}g(1,(s+v)/u),\\
 L_y(s)={\bf1}_{-v<s<0}g(-s/v,0),
 & R_y(s)={\bf1}_{u-v<s<u}g((u-s)/v,1).
\end{array}
$$
For $z=x,y$, set
$$
 D_z=\langle L_z,(I-S_z^* S_z)^{-1}R_z\rangle .
\tag{104}
$$
The sup operator bounds of Section 16 hold with $\max T_{u,v}g<1$ in place of $1/2$. These inverses again have convergent positive geometric series.

To verify strict positivity even for disjoint endpoint supports, the kernel of $S_x^*S_x$ between scores $s,t$ is $1/u^2$ times the integral in $x$ of $g(x,(s+vx)/u)g(x,(t+vx)/u)$. If $s,t$ lie inside $(-v,u)$ and $|s-t|<u$, the two section intervals have a common subinterval of positive length. Indeed the largest lower endpoint is $\max(0,-s/v,-t/v)$ and the smallest upper one is $\min(1,(u-s)/v,(u-t)/v)$. Each lower choice is less than each upper choice by these strict inequalities. For $S_y^* S_y$ the same reasoning uses endpoints $s/u,(s+v)/u$ and $t/u,(t+v)/u$ clipped to $[0,1]$ and the condition $|s-t|<v$. Each kernel is strictly positive for scores within the indicated distance. Choose one point inside each endpoint support and connect the two points by a finite chain of short subintervals strictly inside the score domain so that consecutive points in them meet this distance condition. The integral for the corresponding power of the positive kernel over these subintervals is positive, proving $D_z>0$.

### 22.1. The section and exponent calculation

**PROVED.** The regularity proof of Section 16.1 holds with $s=uy-vx$. For the row and column equations the derivative of the vacancy argument has the fixed factors $-v$ and $u$ respectively. The uniform derivative estimates use $ds=u\,dy$ at fixed $x$ or $ds=-v\,dx$ at fixed $y$. In differentiating the clipped integral the first derivative acts on $B((s+vx)/u)$ with factor $1/u$ and the second, after changing variables, acts on $A((uy-s)/v)$ with factor $-1/v$. The only section corners are at 0 and $u-v$, counting them once if equal. Thus the pieces still have the stated derivatives, and the coordinate marginals' reciprocal factors are $C^1$ with finitely many $C^2$ pieces.

First the fully sampled dual differs from $V_{u,v}$ by $d/n^2+o(n^{-2})$ with a constant $d$ independent of residues. Here are the additional details about corners needed beyond (76). In one mesh cell a continuous function with a derivative jump $J$ at an interior point of relative coordinate $\theta$ has an additional midpoint error
$$
 -\frac{J}{2n^2}\min(\theta,1-\theta)^2+O(n^{-3}).
$$
Subtract the function $J(x-x_0)_+$ at the break $x_0$ in that cell. The remainder has continuous first derivative and bounded one-sided second derivatives. The subtracted function gives the displayed formula by integrating it and comparing with its midpoint value. At a mesh boundary take the correction to be zero.

The score term is $H-\log H$, equal to 1 outside the interval and with zero first derivative at the endpoints because $H=1$ there. Shifting the integration interval by $O(1/n)$ as in Section 13.2 changes the integral by $O(n^{-3})$ by the bounded second derivatives there. Its interior corners have fixed relative cell coordinate $\{(1-u+v)/2\}$, where braces here mean fractional part, since their scores are integers. The $x$ integral of each column of $g$ equals 1. Its corners at fixed $y_j$ are at $x_0=(uy_j-\sigma)/v$ for $\sigma=0,u-v$ whenever strictly inside $(0,1)$. Their relative coordinate is
$$
 \left\{\frac{uj+u/2-n\sigma}{v}\right\}.
$$
Average over $j$ by residue modulo $v$. Each residue gives the same limiting integral with weight $1/v$ of the derivative jump restricted to the columns meeting that corner, since it is bounded and piecewise continuous. The list of fractional parts is independent of $n$ as a multiset because $uj-n\sigma$ permutes the residues. The sum over all residues thus has a common limit. The smooth-cell errors of Section 16.1 and the $C^1$ log factors have common limits after the same scaling. This proves the assertion about the sampled dual.

For $q=u$ or $v$ put $a_q(i)=1/2-((i\bmod q)+1/2)/q$, with mean zero on its residues. For the $x$ family use $q=u$ and residue $i\bmod u$. For the $y$ family use $q=v$ and $j\bmod v$. For a residue $r$ in the appropriate family put
$$
\begin{aligned}
 W_{z,r}&=a_q(r)L_z-a_q(r-n)R_z,\\
 Y_{z,r}&=(I-S_z^*S_z)^{-1}W_{z,r},\qquad U_{z,r}=S_z Y_{z,r}.
\end{aligned}
$$
All three functions have mean zero over $r$ at every argument. As in Section 16.3 the $U$ functions are Lipschitz, and the $Y$ functions piecewise Lipschitz, uniformly over the finitely many residue choices.

The label $k=uj-vi$ determines both residues. Conversely as $k$ runs through $uv$ successive integers, each residue pair occurs once. Indeed the two congruences are individually invertible by coprimality, and equality of both residues forces $k-k'$ divisible by both $u$ and $v$ and hence by $uv$. Write $r,t$ for the two residues. In the section analogue of (78) the leading term is
$$
 n^{-1}\big(W_{x,r}(s_k)+W_{y,t}(s_k)\big).
$$
For an endpoint at $x=0$ the distance to the first sample divided by the mesh $u/n$ is $(r+1/2)/u$. At $x=1$ the distance back from the endpoint is $1-((r-n)\bmod u+1/2)/u$ in mesh units. The two coefficients from (77), after the section factor $1/u$, are therefore $a_u(r)/n$ and $-a_u(r-n)/n$. When an endpoint is clipped by $y=0$ or 1, measure the same offset in $y$ with mesh $v/n$ and use the factor $1/v$. At a corner through two board edges one could use either edge. If $s_k$ equals an integer corner, $u-v$ must be even, so both coefficients are odd. At a lower edge of a coordinate with mesh $q/n$ the residue then equals $(q-1)/2$ if the section goes through that corner, and at an upper edge its residue minus $n$ equals $(q-1)/2$ modulo $q$. To see this, double the equation $k+(u-v)/2=n s_k$ and reduce modulo $q$ using $s_k$ at the corner. Thus the relevant offsets are half a mesh and the zero endpoint convention is valid. Outside the score interval the section is empty.

Perturb the sampled row and column logs by $U_{x,r}(x_i)/n$ and $U_{y,t}(y_j)/n$, and optimize the vacancies. Along a section both residues are fixed, so the two perturbations add $S_x^*U_{x,r}$ and $S_y^*U_{y,t}$ to the leading error just found. Thus the analogue of (80) is
$$
 np_{ij}=g(x_i,y_j)
 \left(1+\frac{J_{x,r}(x_i,y_j)+J_{y,t}(x_i,y_j)}n\right)+O(n^{-2}),
\tag{105}
$$
where $J_{x,r}(x,y)=U_{x,r}(x)-Y_{x,r}(uy-vx)$ and $J_{y,t}(x,y)=U_{y,t}(y)-Y_{y,t}(uy-vx)$. For the marginal check, the row integral of $g J_{x,r}$ vanishes by definition. The column residues in the $g J_{y,t}$ row sum have zero mean, giving $O(1/n)$ after averaging by grouping successive batches of $v$ and using bounded variation on each slice. The column check interchanges the families and uses batches of $u$. This proves the required $O(n^{-2})$ marginal errors and the Hessian argument after (80) proves (105).

In the dual value comparison the linear errors cost $O(n^{-3})$ as before. In the quadratic terms all mixed products have limiting integral zero by the zero residue means. For board products use the separate row and column meshes, and for score products use the complete pairs of residues modulo $uv$. The row, column and vacancy squares therefore change the coefficient at $n^{-2}$ in the optimized dual from $d$ to
$$
 d-\tfrac12\sum_{z=x,y}\frac1q\sum_{r=0}^{q-1}
                         \langle W_{z,r},Y_{z,r}\rangle ,
\tag{106}
$$
where $q=u,v$ in the respective summands. This uses $\|Y_{z,r}\|_2^2-\|U_{z,r}\|_2^2=\langle W_{z,r},Y_{z,r}\rangle$. Finally, with $j=n\bmod q$,
$$
 \frac1q\sum_r a_q(r)a_q(r-n)
 =\frac1q\sum_r a_q(r)^2-b_q(n).
$$
Indeed the difference of the two shifted lists is $-j/q$ on $q-j$ terms and $1-j/q$ on $j$ terms. Its mean square is $j(q-j)/q^2$. Expand the square to get the identity. Expanding (106) now gives a constant minus $D_x b_u(n)+D_y b_v(n)$, with $D_z$ as in (104).

### 22.2. The other two terms

**PROVED · Finite determinant.** We verify the analogue of (81). The leading kernels are now invariant under adding a common residue modulo $u$ to every row residue and, independently, a common residue modulo $v$ to every column residue. The first correction has mean zero under these two shifts. For the $H+zz^\top$ part this follows from (105) directly. To avoid a notational clash, $z$ here is the vector of Section 11.

For two rows an overlap in $EE^\top$ requires equal residues modulo $u$. The paired columns differ by $v(i'-i)/u$ integer steps, a multiple of $v$. For two columns an overlap requires equal residues modulo $v$ and the paired rows differ by $u(j'-j)/v$ steps, a multiple of $u$. In both cases the integration endpoints are grid boundaries. For two rows the leading integral is the product in Section 17.1 with $y'=y+v(x'-x)/u$, and for two columns use $x'=x+u(y'-y)/v$. As before, products are restricted to the common domain. The averaged inner-coordinate correction in (105) is zero over its residues, so the remaining first correction in each case is linear in the two $J$ factors of the common outer residue. Its mean under a common shift is zero.

For a row and column with indices $i,j$, the corresponding cells have indices $(i,j+v l)$ and $(i-u l,j)$ for some integer $l$. This is exactly the equation of equal scores by coprimality. In physical coordinates the leading integral is over
$$
 \max(-y/v,(x-1)/u)\le t\le\min((1-y)/v,x/u)
$$
of $g(x,y+v t)g(x-u t,y)$, with mesh samples $t=l/n$. Both cell residues are the original $r,t_0$ of $i,j$, writing $t_0$ for the column residue. Thus the integrand correction from (105) again has mean zero under the shifts. In (77), for a lower endpoint from $y=0$ the coefficient after removing $1/n$ is $a_v(t_0)$, and for one from $x=1$ it is $-a_u(r-n)$. For an upper endpoint from $y=1$ it is $-a_v(t_0-n)$, and from $x=0$ it is $a_u(r)$. These follow by taking the distances to the next or previous integer from $-ny/v$, $n(x-1)/u$, $n(1-y)/v$, $nx/u$ respectively. Ties may use the first endpoint in the given maximum or minimum because the distances then coincide. Each such coefficient has mean zero. This proves the two shift assertions with the same uniform remainder and piecewise regularity as in Section 17.1. The squared norm estimate there also holds by averaging the linear part of (105) over the two residues.

For a variable restricted to a fixed residue $r\bmod q$, (77) after division by $q$ gives the integration rule with leading weight $1/q$ and endpoint term
$$
 \frac{a_q(r)f(0)-a_q(r-n)f(1)}{n}.
$$
The same leading correction with remainder $o(1/n)$ holds for the piecewise $C^1$ slices in the determinant argument by the linear midpoint estimate in (83). An empty residue is irrelevant for large $n$. A common shift of all residues of that type preserves the leading determinant while each individual endpoint coefficient has mean zero. The sum of the linear determinant changes also has mean zero by the shift assertions just proved and linearity in the replaced row. The majorant after (84) still works, with the constant enlarged to cover the $u+v$ type and residue choices. This proves $\log C_n=\log C_{u,v}+o(1/n)$.

**PROVED · Random correction.** The proof of (85) is independent of labels. In Section 18.2 the kernel convergence uses the same congruences and reconstructed points as Section 13.2, now in unshifted coordinates with half-open membership as specified in Section 18.2. Splitting by residues modulo $uv$ in the proof there gives the uniform versions for $nE,nT_0,nD,nJ$. The estimate (87) again uses only distinct labels along each row and column. In (88) the cyclic order is $(u+v)n$, the residues are $vi,uj$, and the vacancy sampled at the shifted scores is extended by 1 at empty endpoints. This gives the same adjacent difference bound even at the periodic join since both endpoint values are 1. The proofs of (89)–(93) use only the bounded entries, gap, linear number of scores and bounded score variables, and the integrability bounds checked in Sections 9–10 or 14. The summation rule in Section 20.2 now uses $uv$ times a common denominator to test residues. The raw forms $uj-vi$ are homogeneous and involve both variables, so the checks on formal distinctness of their occurrences in the cycles and in $b^\top Qb$ still apply.

For $(1,1)$ there is one further detail. In (93) retain the indicator of $d\le\delta$ inside the mean, as in (61), using (60) to discard $\{d\le\delta\}\setminus\mathcal A_n$. For (94), with this indicator, the same equality holds up to an exponentially small error, uniformly for any fixed list of insertions. Indeed each insertion is bounded on $|\xi|\le7$. In the truncated characteristic integral of Section 14.3 the absolute Gaussian tail bound is multiplied only by a fixed constant, and the Hölder estimate to remove the exceptional angle event is multiplied by a fixed constant as well. After the angle average the rational functions $\psi_{X^j}$ are bounded by $1+j$ on the real axis, so removing the last Gaussian truncation preserves the exponential tail estimate by the same argument. The analytic moment formula defining $\psi$ is unchanged. The error remains negligible after any of the finitely many polynomially sized summations. This verifies (96)–(99) also in this case. Therefore the third line of (75) holds with a single constant for the given slope.

Together these estimates and (106) prove (103). The two functions $b_q$ vanish exactly at multiples of their respective moduli and are positive elsewhere. Since $D_x,D_y>0$, the maximum of the periodic expression is attained exactly at multiples of both $u,v$, hence precisely at multiples of $uv$. This proves the period claim, including the constant case $uv=1$.

**PROVED · Stress test.** A relation between the two endpoint residues could introduce mixed terms into (106). The map from the score modulo $uv$ to the two residues is bijective, a fact that specifically requires the primitive reduction. At first order in the determinant there are also boundary errors from restricting to residue classes. Averaging just the entries of $E$ would miss them. Averaging the determinant under common shifts of the two families accounts for all these errors.

### 22.3. Testing the arithmetic dependence

**PROVED · Computational identities.** Use the variables $r=vx,z=uy$ in (20). Split $r,z$ at the integers. At a score $s=k+t$, $0<t<1$, a panel $r=i+a$, $0<a<1$, has $z=i+k+a+t$. Split at $a=1-t$ and retain only in-board pieces. The score section weights are $da/(uv)$. These facts follow from $z-r=s$ and $dx=dr/v$. The code uses independent Legendre series for each panel of the row and column logs, deletes just one constant coefficient during Newton steps to fix the gauge, and uses the derivatives of Section 6.2.

The diagonal block of the Hessian at a solution for a row perturbation $U$ is the quadratic form of $I-S_x S_x^*$. In fact the second moment term integrates to $\int g(x,y)U(x)^2\,dx\,dy=\int U^2$ and the squared mean term to $\int(T_{u,v}(gU))^2=\int(S_x^*U)^2$. The column formula replaces $x$ by $y$. By the convergent geometric series,
$$
 D_z=\langle L_z,R_z\rangle+
     \langle S_z L_z,(I-S_z S_z^*)^{-1} S_z R_z\rangle ,
$$
where $z$ here denotes either coordinate as in (104). The code uses the full diagonal blocks for these two solves. The comparison below repeats the finite factor optimization directly on grids in every residue class. Put $F(l)=l^2(V_l-V_{u,v})$. Equations (106) and (104) give, at a multiple $n$ of $uv$,
$$
 \max_{0\le j<uv}
  |F(n+j)-F(n)+D_x b_u(j)+D_y b_v(j)|\ \longrightarrow\ 0 .
$$
This test isolates the residue calculation from both the finite determinant and the permanent correction.

**NUMERICAL.** The complete run is in `data/slopes.txt` from `code/slopes.py --max-grid 720`. The first table uses degree 16 and 56 Gaussian nodes per interval. The last column is a finite determinant. Values here are rounded numerical estimates.

| $(u,v)$ | $\exp(V_{u,v})$ | $D_x$ | $D_y$ | $C_{720}$ |
|:---:|---:|---:|---:|---:|
| $(1,1)$ | 0.655453185868 | 0.27470015 | 0.27470015 | 1.58949313 |
| $(2,1)$ | 0.784690054561 | 1.45374361 | 0.00554772 | 1.58227383 |
| $(3,1)$ | 0.847995345241 | 2.68009257 | 0.00003859 | 1.60090352 |
| $(3,2)$ | 0.868500751011 | 1.19484758 | 0.02553769 | 1.60251779 |
| $(4,3)$ | 0.905464490510 | 1.13896412 | 0.04805625 | 1.61387341 |
| $(5,2)$ | 0.912168871475 | 3.48595021 | 0.00009484 | 1.61889312 |

**NUMERICAL · Maximum absolute discrepancy in the last display.** The modulus 1 case has no nonzero residues.

| $(u,v)$ | $n=60$ | $n=120$ | $n=240$ | $n=720$ |
|:---:|---:|---:|---:|---:|
| $(2,1)$ | $1.36\,10^{-6}$ | $4.61\,10^{-7}$ | $1.30\,10^{-7}$ | $1.57\,10^{-8}$ |
| $(3,1)$ | $5.31\,10^{-4}$ | $2.68\,10^{-4}$ | $1.35\,10^{-4}$ | $4.50\,10^{-5}$ |
| $(3,2)$ | $1.37\,10^{-3}$ | $6.79\,10^{-4}$ | $3.38\,10^{-4}$ | $1.13\,10^{-4}$ |
| $(4,3)$ | $3.35\,10^{-3}$ | $1.66\,10^{-3}$ | $8.29\,10^{-4}$ | $2.76\,10^{-4}$ |
| $(5,2)$ | $2.79\,10^{-3}$ | $1.40\,10^{-3}$ | $7.04\,10^{-4}$ | $2.35\,10^{-4}$ |

### 22.4. A test using actual permutations

**PROVED · A different counting identity.** Split the positions into their $u$ residue classes. Scores in different classes have different residues modulo $u$, since $v$ is invertible modulo $u$. Within a class the consecutive positions differ by $u$, so validity reduces to distinct $x_j-vj$ for the ordered values in the class. Let $F_v(S)$ count these orders on a set $S$, including $F_v(\varnothing)=1$. Define
$$
 Z_k(T)=\sum_{\substack{S\subseteq T\\ |S|=k}} F_v(S).
$$
If $n=ku+r$, $0\le r<u$, then
$$
 n!P_n(u,v)=\sum_{T\subseteq[n]_0}(-1)^{n-|T|}
                  Z_k(T)^{u-r} Z_{k+1}(T)^r .
$$
There are $u-r$ classes of length $k$ and $r$ of length $k+1$. An assignment to the classes with union $W$ appears once in each product with $T\supseteq W$. Its total coefficient is $(1-1)^{n-|W|}$ with value 1 when $|W|=n$. Exactly $n$ values have been assigned counting multiplicity, so union size $n$ means each occurs once.

For these tests the program computes $F_v$ by the recurrence of Section 12.1 with the banned bits shifted $v$ positions. Translation and simultaneous reversal still apply since reflection changes $x_j-vj$ to its negative plus $d-v(k-1)$. Compute $Z_k$ by subset additions as in Section 12.4. Every such sum is at most $n!/(n-k)!$ because it counts a subset of ordered $k$-tuples of distinct entries. The program checks the 32-bit bound for $F_v$ and 64-bit bound for these sums. Products and the signed inclusion-exclusion sum are reduced modulo $2^{128}$, sufficient because the final count is at most $27!<2^{128}$. For $n<u$ the positions are in different classes and the answer is $n!$.

**NUMERICAL.** The CPU programs `code/slope_count.c` and `code/slope_count.py` produced `data/slope-counts.txt`, matching direct permutations through 8 on every slope tested and the first computation of A322859 through 18. For a numerical comparison, `code/slope_check.py` uses $C_{720}$ and the degree-16 data of Section 22.3. For $16\le n\le27$ compute the range, meaning maximum minus minimum, of $n\log(P_n/(C_{720}e^{nV}))$. Compute it again after adding $D_x b_u(n)+D_y b_v(n)$. No coefficients are fitted to the counts. Full output is in `data/slope-check.txt`.

| $(u,v)$ | Exact count at $n=27$ | Range | Adjusted range |
|:---:|---:|---:|---:|
| $(3,1)$ | 202356993803143748312775264 | 0.309132 | 0.011344 |
| $(3,2)$ | 383595301668364221548012256 | 0.145673 | 0.014747 |
| $(4,3)$ | 1179376454676423739472309376 | 0.155375 | 0.026369 |
| $(5,2)$ | 1437556642446170292733380480 | 0.436837 | 0.024421 |

**HEURISTIC · Interpretation.** Removing the predicted variation reduces the range substantially for each slope. At these sizes residual terms can be much larger than a small component of the predicted oscillation. For instance with $(5,2)$ the predicted secondary amplitude $D_y/8$ is about $0.000012$. These finite counts alone would be weak evidence for that component. The strict positivity argument in (104) supplies the reason for including it.
