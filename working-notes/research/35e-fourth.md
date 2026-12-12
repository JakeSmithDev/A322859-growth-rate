### 35.21. The sixth order at general slopes

**PROVED · Theorem.** Use the positive coprime pair $u\ge v$, $d=uv$, and the two orientations $(A,B,G)$ of (239). Write $N_r=\#\{0\le i<n:i\equiv r\bmod B\}$. There are amplitudes $U(A,B),V(A,B)$, both strictly positive if $A<2B$ and both zero otherwise, such that
$$
 \begin{aligned}
 T_4(A,B,G;n)
    &=\sum_{r=0}^{B-1}\left(
         U(A,B)\cos(\pi N_r/2)+V(A,B)\sin(\pi N_r/2)\right),\\
 c_6(n)&=b(n)+\sum_{\text{two orientations}} T_4(A,B,G;n) .
 \end{aligned}
 \tag{242w}
$$
The function $b$ has period dividing $6d$. The notation $V(A,B)$ here denotes a sine amplitude and is distinct from the log rate $V_{u,v}$. The least common multiple of $6d$ and the least period of $c_6$ is
$$
 \begin{cases}
    6d & \text{if }2\mid v\text{ and }u\ge2v,\\
    12d& \text{otherwise}.
 \end{cases}
 \tag{242x}
$$
In the recurrence and singularity assertions of Section 35.12 one may replace the set in (242) by
$$
 \mathcal L^+=\mathcal L\ \cup\!
       \bigcup_{\substack{(A,B)=(v,u),(u,v)\\ A<2B}}
                     (\mu_{4B}\setminus\mu_{6d}).
 \tag{242y}
$$
The added frequencies are precisely those outside $\mu_{6d}$ appearing through order six. For example the bound for the ordinary diagonal rises from four to six and for $(2,1)$ from eight to twelve. The theorem concerns only the indicated orders, leaving open the possible appearance of more frequencies at later orders.

**PROVED · Lattices in the two orientations.** Place the pinned family first by using $X=A i,\ Y=B j,\ S=Y-X$. A swap of the original coordinates changes the sign of the score and uses the transposed density, exactly as in (239). By Sections 35.11 and 35.14 we need only the four displayed systems of Section 35.14 and the identifications of Section 35.15 to test a failure at step $6d$. All other lists have lifts with denominators dividing 6, which suffice on $d\Lambda$. Here a pin occurrence $h$ in (242c)–(242g) has the form $A i_h$. First take integer coordinates before dividing by $n$.

* In $\mathcal B$ the difference $(j-h)/4$ in (242c) is both a row difference and a column difference. It must be divisible by $AB$ by coprimality. Thus $4B\mid i_j-i_h$, where $j$ now denotes the second pin. This suffices since every row and column difference is then a multiple of $AB$, and $Y_{034}$ may be any multiple of $B$.
* In $\mathcal C,\mathcal G$ the two differences $h_2-a$ and $a-b$ in (242d)–(242e) occur in both families. They must be multiples of $AB$ and this is sufficient, taking the free columns indicated there in $B\mathbb Z$. Equivalently, for some $0\le r<B$,
$$
           i_{h_l}=r+Bq_l,\qquad
                -2q_0+q_1+q_2\equiv0\pmod4 .
$$
Indeed $h_2-h_1=2(h_2-a)$ and $a-h_0=2(a-b)$, proving the common residue. The congruence says $a-b$ is a multiple of $AB$, and implies $q_1\equiv q_2\bmod2$, giving the other difference as well. An allowed identification reduces this to divisibility by $4B$ of the index gap.
* In either version of $\mathcal D$, $w$ in (242g) is both a row and a column difference, forcing $4B\mid i_j-i_h$. In the first version write $Y_{05}=B t$, $Y_{26}=B l$. The row $X_{36}=B(l-t)+c$ must be divisible by $A$, which is equivalent to $l\equiv t\bmod A$ since $c$ is a multiple of $A$. These conditions suffice by substitution. Thus the free-index lattice has density $1/A$, as seen by fixing $t$ and taking one residue in $l$. In the second version $-g$ and $X_{36}$ in the notation of Section 35.15 are arbitrary multiples of $B$ and $A$ respectively. Substitution after exchanging the families verifies sufficiency. Their actual indices are unrestricted.

This leaves an independent lattice of the free indices in each case. Every nonfree row except for the extra moving rows in (242g) is a convex average. A pin list obstructing step $6d$ must consist exactly of the displayed pin variables by the singleton and alternative-lift argument of Section 35.15. The alternative denominators 2 and 3 there divide 6 for any integer velocities. Thus the corner reduction of Section 35.16 applies at step $6d$, with the free lattice of density $1/A$ in the first version of $\mathcal D$ on both sides of the comparison. Its last-layer estimate used only a full-rank lattice basis and bounded scaled domains. The test replacements still use just the free coordinate boxes, at the original index scale. In all cases the nontrivial pin sums for the fourth roots now have length $N_r$ and the same phase vectors as before. In particular the mixed endpoint coefficient carries no factor $1/B$. For a pin sum with a nontrivial character the endpoint values are taken at $r/n$ and $(r+B N_r)/n$, within $B/n$ of 0 and 1. The denominator is $1-\zeta^a$ for character exponent $a$ on the index $q_l$, as in (231). The terms for 1 and $-1$ have periods dividing $2B$.

No component has been counted in both orientations. Each displayed structure has a singleton in the pinned family, including after any allowed identification, and no singleton in the other families. The weights, Taylor powers and passage to the log in (242i) are therefore unchanged, with $6d$ in place of 12 and the analytic parameter from Section 35.11. Lower-order products have period dividing $6d$. This proves (242w) with the following explicit integrals, subject to the sign test.

**PROVED · Integrals.** Work now in unit coordinates for both indices. To avoid a conflict with $B$, denote the six integrals from Section 35.16 by $\mathcal B_*,C_1,C_2,\mathcal G_*,D_1,D_2$. Use $G$ in place of $g_*$ and the new lattice factors. With $\alpha=A/(4B)$ let $g_x(t)=G(x,t)$ and set
$$
 Q(t)=g_0(t)g_{1/2}(t)g_{1/2}(t+2\alpha)g_1(t+2\alpha).
$$
All integrals with reversed limits are understood to be zero. Then
$$
 \begin{aligned}
 \mathcal B_*&=\int_0^{1-2\alpha}
    Q(t)g_{1/2}(t+\alpha)g_{1/4}(t)g_{1/4}(t+\alpha)\,dt,\\
 C_1&=\int_0^{1-2\alpha}
    Q(t)g_0(t+\alpha)g_{1/4}(t+\alpha)g_{1/4}(t+2\alpha)\,dt,\\
 \mathcal G_*&=\left(\int_0^{1-2\alpha} Q(t)\,dt\right)
   \int_0^{1-\alpha}g_0(l)g_{1/4}(l)g_{1/4}(l+\alpha)g_{1/2}(l+\alpha)\,dl .
 \end{aligned}
$$
In (242c) the three column shifts are $0,2\alpha,\alpha$ from $Y_{034}/B$ after scaling. In (242d) put $h_0=0$ in scaled coordinates, $h_1/A=1,h_2=0$. The shifts are $0,-\alpha,-2\alpha$, giving $C_1$ by shifting the smallest column to $t$. For $C_2$ use $h_1=0,h_2/A=1$ and column shifts $0,-\alpha,2\alpha$. The seven arguments $x$ and corresponding shifts from $Y_{034}/B$ are
$$
 (1/2,1/2,0,1/4,0,1/4,1),\qquad
 (0,2\alpha,-\alpha,0,0,-\alpha,2\alpha).
$$
Multiply the seven factors and integrate the base column from $\alpha$ to $1-2\alpha$. In (242e) the two independent squares have respective column separations $\alpha$ and $2\alpha$, giving the two factors of $\mathcal G_*$. This uses the same corner as for $C_1$. The other corner has the same value by the half-turn of Section 35.15.

In (242g) write $z=X_{36}/A$ in scaled coordinates. Both versions contain the four factors $Q(t)$ at the pin rows and at the row $1/2$. In the first version put $t=Y_{05}/B$, $l=Y_{26}/B$, so $z=1/2+(l-t)/(4\alpha)$. In the second use $t=-g/B-2\alpha$, with $g$ the free score in (242g) after scaling. The remaining factors give
$$
 \begin{aligned}
 D_1&=\frac1A\int_0^{1-2\alpha} Q(t)
        \int_{\substack{0\le l\le1-\alpha\\ -\alpha\le l-t\le2\alpha}}
       \prod_{x\in\{z-1/4,z\}}\big(g_x(l)g_x(l+\alpha)\big)\,dl\,dt,\\
 D_2&=\int_0^{1-2\alpha} Q(t)
        \int_{1/4}^1g_{z-1/4}(t)g_{z-1/4}(t+\alpha)
                 g_z(t+\alpha)g_z(t+2\alpha)\,dz\,dt .
 \end{aligned}
$$
The condition on $l-t$ just gives $1/4\le z\le1$. Thus the multipliers from Section 35.15 give
$$
 \begin{aligned}
   V(A,B)&=C_1+C_2-\mathcal G_*/2,\\
   U(A,B)&=4\mathcal B_*+2V(A,B)-D_1-D_2 .
 \end{aligned}
 \tag{242z}
$$
For $A\ge2B$ all the integrals vanish by their lengths.

**PROVED · Signs at large coefficients.** Suppose $A<2B$ and $u=\max(A,B)\ge10$. Write $q=1-1/u$ and $m,M$ for the minimum and maximum of $G$. By Section 13.2 the vacancy lies between $q$ and 1. For a fixed row, the ratio of any two density values is at most $q^{-2}$. Indeed the column factors are reciprocals of integrals of the row factor times the vacancy, so their ratio is at most $1/q$. The vacancy ratio costs another $1/q$. Allowing the row factor to vary gives $M/m\le q^{-3}$ by the same marginal equation. Also $M\le q^{-2}$ since the product of the row and column factors lies below $q^{-2}$ divided by the product of their integrals, and the latter product is at least one by the board mass.

In the inner integral of $\mathcal G_*$ compare the first three factors to the three factors following $Q(t)$ in $C_1$, row for row. The total ratio is at most $q^{-6}$, and the fourth factor integrates to at most one by its row marginal. Hence $\mathcal G_*\le q^{-6} C_1<2C_1$ since $(10/9)^6<2$ and $C_1>0$. This proves $V(A,B)>0$.

Write $J=\int_0^{1-2\alpha}Q(t)\,dt>0$. Then $\mathcal B_*\ge m^3J$ and $D_2\le M^3J$, the latter by integrating $g_z(t+2\alpha)$ using its column marginal. The inner domain in $D_1$ has length at most $3\alpha$, giving $D_1\le 3M^4 J/(4B)$. Since $B\ge5$,
$$
 \frac{D_1+D_2}{\mathcal B_*}
 \le q^{-9}\big(1+3q^{-2}/(4B)\big)
 \le(10/9)^9\big(1+3(10/9)^2/20\big)<4.
$$
This proves positivity of $U(A,B)$ for these coefficients.

### 35.22. The finite sign test and the new frequencies

**PROVED · Uniform control for the small slopes.** Here $1\le v\le u\le9$. Use the degree-52 trials in Section 13.5 in their original orientation and let $T=T_{u,v}$. Write $D=a b$ for the exact product of row and column factors and $D_0=a_0 b_0$ for the trial product. Use vacancies $H,H_0$ and densities $g=D H(uy-vx)$, $g_0=D_0 H_0(uy-vx)$ in the sense that the one-variable score factor is evaluated at this argument. For the true solution $1/4\le H\le1$ and $D\le4$. This follows from Section 13.2 and its marginal bound just used, or for $(1,1)$ from Section 14.1, where each board factor is at most two and $H$ is above $1-0.735$. Set $E=10^{-22}$. The checks below use
$$
    0<D_0\le4,\qquad 0<H_0\le2,\qquad 16\Gamma<E^2 ,
$$
where $\Gamma$ is the quadratic term in (56d). In particular the verified residual $\epsilon$ in (56c) is below $E$ since $\Gamma\ge9\epsilon^2/8$.

The two nonnegative integrals in (19) have sum bounded by $\Gamma$, by the repair in Section 13.5 and optimality of the true solution. Since all densities and vacancies used here are at most 8, the second derivative of $x\log x$ between their values is at least $1/8$. Integrating twice gives $d(x,y)\ge(x-y)^2/16$, whence $\|g-g_0\|_2,\|H-H_0\|_2<E$. This estimate needs strengthening since some factors in the integrals of Section 35.21 use fixed rows. From $H(D-D_0)=g-g_0+D_0(H_0-H)$ on the board,
$$
              \|D-D_0\|_1\le20E .
$$
Indeed the integral of the absolute vacancy difference pulled back to the board equals its integral against $T1$, which has mass one and is bounded by one. Apply Cauchy–Schwarz.

Normalize $\int b=\int b_0=1$ by constant changes of gauge. Then $a,a_0\le4$ by integrating $D,D_0$ over columns, and $\|a-a_0\|_1\le20E$. Since $\int D\ge1$ and $\int D_0\ge1-20E>1/2$, we have $b\le4$ and $b_0\le8$ by integration over rows. The $L^1$ difference between $b\int D$ and $b_0\int D_0$ is at most $20E$, so $\|b-b_0\|_1\le40E$ by adding $b_0(\int D_0-\int D)$ inside this comparison and using $\int b_0=1$. The score equation is now pointwise. Using $H(1+TD)=1$ and $|H_0(1+TD_0)-1|\le E$ gives
$$
 \|H-H_0\|_\infty
 \le E+2\big(4\cdot40E+8\cdot20E\big)=641E .
$$
Here $D-D_0=a(b-b_0)+(a-a_0)b_0$. Integrating the first difference on a score line costs at most its $L^1$ norm divided by $v$, the second at most its $L^1$ norm divided by $u$.

Subtract the two row equations, using $a\int b H=1$ and $|a_0\int b_0 H_0-1|\le E$ at each row, with arguments understood. This gives
$$
 \|a-a_0\|_\infty\le 4\big(E+4(40E+641E)\big)\le11000E .
$$
Indeed the integral difference is at most $40E+641E$ using $H\le1,\int b_0=1$. Multiply it by $a_0$, add the residual and multiply by $a$. At a column use $\int a_0\le4$ in the integral difference to obtain
$$
 \|b-b_0\|_\infty\le4\big(E+8(20E+4\cdot641E)\big)\le83000E .
$$
Thus the uniform density error is at most $(4\cdot11000+4\cdot83000+4\cdot641)E<10^{-16}$, expanding $D-D_0=(a-a_0)b+a_0(b-b_0)$ and then the score factor. Transposing the board preserves the bound.

**PROVED · Integral enclosures.** Use the lower and upper bounds from the shifted cosine coefficients as in Section 13.5, taking the constant coefficient minus the remaining absolute sum for the lower bound and the full absolute sum for the upper bound. For the finer integration take $m=4,8,16,\ldots$ pieces per unit of the stretched coordinates $X=A x,Y=B y,S=Y-X$. If $A>B$, use the three original panels at $Y,X,-S$ respectively, since the score is negated upon transposition. For an interval of one mesh step on a panel use its local coordinate $(j+t)/m$, $0\le t\le1$, starting at the integer mesh index $j$ within the panel. If the numerator polynomial has coefficients $p_i$ in local powers, the coefficient of $t^l$ after clearing a further denominator $m^{52}$ is
$$
              \sum_{i\ge l}p_i\binom il j^{i-l}m^{52-i}.
$$
Use the constant term plus the sum of all negative nonconstant terms as a lower bound, and the analogous positive sum as an upper bound. At a single mesh endpoint use the constant term alone. A nonpositive lower bound can be replaced by the positive panel bound above. Multiply the three intervals, round out to multiples of $10^{-9}$ and expand by one more such unit at both ends. This covers the uniform error just proved.

The univariate integrals use pieces of length $1/(mB)$ since every column offset is a multiple of that step and every fixed row is on the $1/(mA)$ mesh. For $D_1$ the two mesh variables are $mBt,mBl$ and for $D_2$ they are $mB(t+2\alpha),mAz$. Cut each unit mesh square along its increasing diagonal. All coordinates of each cell in stretched mesh units, including its score, are integers plus one of the two fractional parts, their difference, a negative of one of these, or zero. This follows by substitution, in particular $mAz=mA/2+mBl-mBt$ for $D_1$. Thus the range on the triangle lies within one mesh step and is determined by the vertex values. Every domain boundary is also on these cuts. For example in $D_1$ the difference of the two mesh variables lies between $-mA/4$ and $mA/2$. With lower-left mesh indices $i,j$ its range for the second minus the first is $[j-i-1,j-i]$ on the lower triangle and $[j-i,j-i+1]$ on the upper. Keep only triangles inside the domain. Multiply the interval products by $1/(2A(mB)^2)$ for $D_1$ and $1/(2m^2 AB)$ for $D_2$, then add. Endpoints shared by intervals and edges shared by triangles have measure zero. Finally use (242z), reversing interval ends on a negative multiplier. All these operations use rational numbers.

At uniform density the six values in order are, with $w=1-2\alpha$ and $z=(1-3\alpha)_+$,
$$
           w,\quad w,\quad z,\quad w(1-\alpha),\quad
           (w(1-\alpha)-z^2)/A,\quad 3w/4 .
$$
For $D_1$ each of the two excluded angles of the rectangle cuts off a right triangle of legs $z$ if $z>0$. When $z=0$ the exclusions have zero area. All other expressions are the interval lengths or their products.

**NUMERICAL.** The calculation `code/eighth_slopes.py` used the full trials `data/rates.json`. Each input passed the bounds on $D_0,H_0,\Gamma$ and each uniform integral matched at $m=4$. Of the 41 oriented cases with $A<2B$, 40 gave positive lower bounds for both amplitudes at $m=4$. For $(1,1)$ the intervals at $m=4,8$ both crossed zero. At $m=16$ they were enclosed in $[0.19380550,1.73240538]$ and $[0.06804255,0.42959747]$. Over all 41 cases the respective final lower bounds exceeded $0.0915$ and $0.0641$. The raw input checks and interval outputs are in `data/eighth-slopes.txt`.

**PROVED · Frequency check.** This completes the signs of (242z). Write $U=U(A,B)$, $V=V(A,B)$ locally and let $w_j$ have successive values $U,V,-U,-V$ extended periodically. Equation (241) holds for $T_4$ with this $w_j$, by counting the lengths $N_r$. Thus the centered second difference vanishes off the multiples of $B$ and equals $-2w_k$ at $n=B k$. The function has period $4B$ and changes sign after a shift by $2B$, so its frequencies must satisfy $\lambda^B=\pm\mathrm i$. At each such frequency the real part of the Fourier coefficient of the second difference is
$$
          -\frac{1}{2B}\operatorname{Re}\sum_{k=0}^3
                        w_k\lambda^{-Bk}=-U/B .
$$
Division by $\lambda+\lambda^{-1}-2<0$ gives a positive real part whenever $A<2B$. In particular two contributions at the same frequency cannot cancel, including when $u=v=1$.

For $A$ even, $4B\mid6d$. For $A$ odd and $\lambda^B=\pm\mathrm i$ we have $\lambda^{6d}=-1$. The remaining roots in $\mu_{4B}$ belong to $\mu_{2B}\subseteq\mu_{6d}$. Thus a new frequency outside $\mu_{6d}$ occurs precisely from an orientation with $A$ odd and $A<2B$. This happens in the first orientation if $v$ is odd, and otherwise precisely when $u<2v$, since $u$ is then odd. Each such orientation contributes a primitive $4B$-th root. Its order has least common multiple $12d$ with $6d$ since $A$ is odd. Conversely $12d$ is a period throughout, proving (242x).

All frequencies outside $\mu_{6d}$ in (242w) make their first appearance at this order. Products of lower-order terms have periods dividing $6d$, so they appear also after exponentiation. The proof of Section 35.8 with common period $12d$, using five radial differentiations as in Section 35.17 at the new frequencies, proves the assertion for (242y). An orientation with $A$ odd and $A<2B$ adds $2B$ roots. When both orientations qualify they share just $\mathrm i,-\mathrm i$, since a common root satisfies $\lambda^{4u}=\lambda^{4v}=1$ and $\gcd(u,v)=1$, and each of $u,v$ is odd. Thus $(1,1)$ adds two roots to the four in (242), whereas $(2,1)$ adds four to the previous eight. At $(1,1)$ the six roots exhaust the possible frequencies through order six by Section 35.19.

**PROVED · Stress test.** The most sensitive change from A322859 is the congruence between the two free columns for the first version of $\mathcal D$. For instance take $(A,B)=(3,2)$, $h=0,j=24$, $Y_{05}=0$, $Y_{26}=2$. The pin congruence is satisfied but $X_{36}=14$ is not an allowed row coordinate. Omitting $1/A$ would count such assignments. The independent uniform area formula above keeps the same index constraint.

### 35.23. An integer test of the extra index constraint

**PROVED · Independent counts.** Use the uniform substitution of Section 35.13. With $\ell_n$ from Section 35.18 and oriented coefficients $A,B$, the sums (242l) become
$$
 \begin{aligned}
 \mathcal B_*(n)&=\sum_s\ell_n(0,4Bs)\ell_n(0,2As),\\
 D_1(n)&=\sum_{s,d'}\ell_n(0,4Bs,B(2s+d'),B(s+d'))
                             \ell_n(0,2As,Ad',A(s+d')),\\
 D_2(n)&=\sum_s\ell_n(0,4Bs)\ell_n(0,Bs)\ell_n(0,2As).
 \end{aligned}
$$
Indeed the pin indices now differ by $4Bs$. In the first version of $\mathcal D$ use $l-t=A d'$ for the difference of the two column indices in Section 35.21. The two additional row indices are then shifted from the first pin by $B(2s+d')$ and $B(s+d')$. In the second version the two auxiliary rows are $Bs$ apart in index units. These give precisely the indicated spans. In (242m) replace the two pin index offsets by $B(2x-y),B(2x+y)$, so $J=\ell_n(0,B(2x-y),B(2x+y))$. Then
$$
 C(n)=\sum_{x,y}J\ell_n(0,-Ax,Ay),\qquad
 \mathcal G_*(n)=\sum_{x,y}J\ell_n(0,Ax)\ell_n(0,Ay).
$$
These follow by solving the congruence of Section 35.21, since the sum of the two offsets is a multiple of $4B$ and their difference a multiple of $2B$. Use $y=-2x$ or $2x$ in $C(n)$ for the first or second identification and $y=2x$ in $\mathcal G_*(n)$ for its single identified type.

To evaluate the sums, reflect all shifts together to take $s\ge0$ with multiplicity two for $s>0$. In $D_1(n)$ the spans are unchanged by $d'\mapsto s-d'$. For $0\le d'\le s$ both spans are constant, $4Bs$ and $2As$. For $s<d'\le 2s$ they are $4Bs$ and $A(s+d')$. For $d'>2s$ they are $B(2s+d')$ and $A(s+d')$. The last two ranges have multiplicity two under the reflection. These facts follow by taking the maxima and minima in the two lists. In the other double sums group terms by $X=|x|$, $Y=|y|$. The row span divided by $B$ is $\max(2X+Y,2Y)$. The column span for $C(n)$ divided by $A$ is $X+Y$ for like signs and $\max(X,Y)$ otherwise. For $\mathcal G_*(n)$ the two numbers are $X,Y$. At $X=0$ use one sign for $x$, and at $Y=0$ one for $y$. Thus at fixed $X$ one may split at $Y=X,2X$ and truncate each range at the last positive factor. On each piece in either double sum one only needs the sum of a product of two affine functions of the inner variable, times a fixed multiplier. The code uses $\sum_{j=1}^m j=m(m+1)/2$ and $\sum_{j=1}^m j^2=m(m+1)(2m+1)/6$, both verified by subtracting the formula at $m-1$ and starting at zero.

The small direct check uses no pin parametrization. Assign a row index to every row vertex of the table in Section 35.14, allowing arbitrary equalities. A repeated score at rows $i,i'$ forces the column difference $j'-j=(A/B)(i'-i)$. Join the corresponding columns by these constraints, using one reference column per component. Along a traversal compute each displacement from that reference in row units by adding the successive row differences. Reject a failure of any constraint, and reject any displacement not divisible by $B$, by coprimality. In a component where the largest minus smallest displacement is $s$, exactly $(n-As/B)_+$ choices of the reference index work. Multiply these numbers across components. Count both the unrestricted assignments and those satisfying the row identifications. This verifies each term including the index density in the first version of $\mathcal D$.

**NUMERICAL.** We used `code/eighth_integer.py` with the eight raw counts of Section 35.18 at each orientation. The 1,920 direct checks through 12 matched. On each residue modulo $12d$ we interpolated the counts at six positive sizes, using the formula in Section 35.18, and tested the next two. All 46,080 held-out counts matched. We combined the linear and quadratic coefficients with the weights in Section 35.15 and compared their differences at $n$ and $n+6d$, divided by two, to that projection of $T_4$ using the uniform areas in Section 35.22. All 2,880 comparisons matched, including the cases where the projection vanishes. As before the interpolation is only a finite check. The recurrence bounds in the table count distinct roots in (242) and (242y) by their arguments in turns, using the fractions $j/m$ for $0\le j<m$ in $\mu_m$. The integer sums and projections are in `data/eighth-integer.txt`.

| $(u,v)$ | Bound (242) | Bound (242y) | $(u,v)$ | Bound (242) | Bound (242y) |
|:--|--:|--:|:--|--:|--:|
| $(1,1)$ | 4 | 6 | $(5,2)$ | 18 | 18 |
| $(2,1)$ | 8 | 12 | $(5,3)$ | 20 | 34 |
| $(3,1)$ | 12 | 18 | $(5,4)$ | 28 | 36 |
| $(3,2)$ | 12 | 16 | $(7,3)$ | 22 | 36 |
| $(4,3)$ | 16 | 24 | $(10,3)$ | 22 | 42 |
