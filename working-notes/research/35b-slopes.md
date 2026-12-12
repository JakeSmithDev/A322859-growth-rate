### 35.11. The third and fifth orders for all primitive slopes

**PROVED · Theorem.** Let $u\ge v\ge1$ be fixed and coprime, $d=uv$. Use the coefficients of (129) and the maximizing density $g$ of this pair. Take two orientations,
$$
                (A,B,G)=(v,u,g),\quad (u,v,g^\top).
$$
For each use $N_r=\#\{0\le i<n:\ i\equiv r\bmod B\}$ for $0\le r<B$. Use (234) with $\lambda=A/(3B)$ for $U,V,W$, and put
$$
 \begin{aligned}
 T_2(A,B,G;n)
    &=\tfrac18 I(G,A/(2B))\sum_r (-1)^{N_r},\\
 T_3(A,B,G;n)
    &=\tfrac89\sum_r\left((U+V+W)\cos(2\pi N_r/3)
                    +\frac{U}{\sqrt3}\sin(2\pi N_r/3)\right).
 \end{aligned}
\tag{239}
$$
Here $I$ is the four-factor integral in Section 28. With the sums below taken over both orientations, the following are periods of the indicated functions.

| Function | A period |
|:--|--:|
| $c_1,\ c_2$ | $d$ |
| $c_3-\sum T_2$ | $d$ |
| $c_4$ | $2d$ |
| $c_5-\sum T_3$ | $2d$ |

Thus the joint period through five divides $6d$. The expression for $c_3$ is an alternative derivation of (155). The least period of $c_5$ divides $2d$ **exactly when** $3\mid v$ and $u\ge3v$. More generally the least common multiple of $2d$ and the least period of $c_5$ is
$$
 \begin{cases}
  2d,&3\mid v,\quad u\ge3v,\\
  6d,&\text{otherwise}.
 \end{cases}
\tag{240}
$$
Here and below a positive period of 1 is allowed for a constant function. The use of $2d$ in (240) avoids the need to decide which smaller periods occur in the terms of $c_5$ left unspecified by (239).

**PROVED · The interpolation for these slopes.** Use (218) with each occurrence of $2j-i$ changed to $uj-vi$, and the optimizer and angles of Sections 13 and 14. For $u\ge2$, the positive bounds, norm gaps and $\alpha<1/2$ hold by Section 13.2. The net in Section 35.1 uses the Fourier phases of $vi,uj$ on the group of order $(u+v)n$ as there. The real expansions and complex disk bounds apply with constants depending on $u,v$. The proof uses only the corresponding matrix estimates and the expansions on the panels of Section 26.

For $(1,1)$ we detail why the local moment estimate suffices even at complex parameters. At real $0\le t\le1$ the objective in Section 35.1 is
$$
      \operatorname{Re}\sum_s t\eta_s d_s - (L_t-tL).
$$
The last parentheses are nonnegative. In the argument of Section 14.3, $|ptd_s+R|\le R$ by $p\alpha<R$ and $|d_s+f_s|\le f_s$. The disk bound of (58) therefore gives the same subexponential estimate uniformly in $t$. Perturbing the matrix and the tilt to a nearby complex parameter changes the objective by at most a constant times $n$ times the displacement because $|\xi_s|\le7$. This controls the exceptional event as in Section 35.1.

On the event $d_{\rm loc}\le\delta$ of Section 26.4 the absolute exponential in the scaling estimate at a complex parameter near a real $t_0$ is bounded by
$$
 \exp(\xi^*D'\xi/2),\qquad
 D'=D_{t_0}+\epsilon E^\top E ,
$$
where $\epsilon$ can be made as small as desired by shrinking $\delta$ and the disk radius, as in Section 35.1. The trace is bounded and the diagonal entries are $O(1/n)$. With $\kappa$ as in (58) we have $\kappa q\|D'\|<1$ with a fixed strict margin for a suitable $q>1$, since $\|D_{t_0}\|\le\alpha$ and $\|E\|^2\le2\alpha$. Moreover
$$
 \|D'\xi\|_\infty=
 \|E^\top(t_0^2 Q_{t_0}+\epsilon I)\ell\|_\infty
 \le C\|\ell\|_\infty
$$
by the absolute column sums of $E$ and the uniform sup inverse bound of Section 10.1 for $P(t_0)$. Choose $\delta$ smaller if necessary. These are all the hypotheses used in the shifted Gaussian proof of (60). In particular the shifted means remain at most $h/4$ in sup norm, and both variances and the log determinant have the same uniform bounds. This proves the bounded complex neighborhood assertion.

For real parameters use the same estimate with $\epsilon=0$ and the indicator retained in (136). In removing the Gaussian restriction for the polynomial insertions use $D_{t_0}$ in Section 22.2. The coordinate tails there are exponentially small uniformly by the preceding diagonal and mean estimates. The local angle bound there uses a $p>1$ with $\kappa p^2\alpha<1$, independent of $t_0$. The identities for the analytic moments are unchanged. All estimates of Section 26.4 on typical angles apply because the absolute row and column sums of the perturbed matrix at real $t$ are bounded by $1269/250$ and the remaining deterministic norm gaps and product bounds are uniform. Thus the three assertions about expansions in Section 35.1 hold on this slope too.

**PROVED · Lattices.** In (221) use coordinates $X=vi$, $Y=uj$. In an integral basis of the unrestricted lattice $\Lambda$ of (221), split into cosets of $d\Lambda$. This imposes the prescribed divisibilities of $X,Y$ and fixes all residues in Section 26.2. The boxes are $0\le X<vn$, $0\le Y<un$. All other cuts are again at integer multiples of $n$ on a single vertex coordinate, including the score. A lift of arbitrary integer pin values with denominators dividing $q$ therefore gives (224) with $D=dq$, by multiplication. Leading score cuts are marked since the limiting factors are continuous, as are the internal joins in the other coordinates. For clarity, write each one-variable piecewise factor as a smooth extension of its first panel plus the sum, over internal knots, of the step at the knot times the difference of consecutive panel extensions. Both extensions agree at that knot. At any required finite order, extensions outside a closed panel can be made by the Taylor polynomial at each end. The score coordinates stay in their permitted range whenever the box tests hold, so imposing an additional score box is unnecessary.

Every argument in (220), (222)–(225) is unchanged. For instance the three columns of a single equation still have entries $1,1,-1$ in the used positions, and the scalar powers count free variables before the restriction to residue classes. Consequently the order-four period divides $2d$. The exceptional six-cell cases for order five are the same, and formulas (226)–(228) use only that $A,B$ are coprime. The comparison of Section 35.6 applies with step $2d$. Every required integral translation remains available since the lattice of index assignments before applying the box tests contains all the shifts from $d\Lambda$. In the comparison the additional interval in $y$ uses one existing coordinate and the leading corner integrals are in unit coordinates $i/n,j/n$ exactly as in (234). Hence there is no additional factor from the stretched lattice. In particular the actual remaining summation index is $j$ and its spacing is one. Equations (229)–(235) now give the second line of (239) up to a function of period dividing $2d$, proving the order-five assertion.

**PROVED · Lower orders by the same test.** Through order three, (225) gives $r+\delta\le6$. For $r=6$ all entries are unpinned pairs so all constants can be set to zero. At $r=5$ parity forces $\delta\ge3$. At $r=4$ the only case requiring attention is $(2,0,0)$ with two missing entries. With none or one we can prescribe constants. At $r=3$ the only possible deficits are $(1,1,1)$, already of cost three, and the constant test works unless all three families contain pins. In that last case a score pin is marked for the leading term. At $r=2$ the rank bound gives $\delta\le2$, so two families would have to be pairs, forcing a repeated triple. At $r=1$ no unpinned variable could occur twice. This proves the integral lifting assertion needed at step $d$ through order two.

At $r=4$ with two missing entries in the same family, the other two families are distinct perfect matchings. Their union is a four-cycle by the absence of repeated links. The unpinned vertex of the first family uses two positions of the same alternating sign, because consecutive positions have already used a link and cannot share two vertices. For an unmarked exception the pinned family is one of the board coordinates. Equality in (223) again rules out attached edges or merges. In the notation of Section 35.5 the cells are $(c,j_0),(h_0,j_0),(c,j_1),(h_1,j_1)$ with
$$
        c=(h_0+h_1)/2,\qquad B(j_1-j_0)=A(c-h_0).
$$
These follow by equating the score at $(c,j_0)$ to the one at $(h_1,j_1)$ and the score at $(c,j_1)$ to the one at $(h_0,j_0)$, as in (226). The two outer positions use different vertices since otherwise all first coordinates would agree. There are five blocks of size two, and the two cyclic rotations of the alternating positions give a symmetry factor of two. The multiplier is $-1/2$. All four edges are random since the scores are paired. In the factorization (230) the Taylor shift is now 4, so taking the log again leaves this multiplier at $t=1$.

The congruence is $h_i=r+Bq_i$ with $q_0+q_1$ even. Here the two $h_i$ are the unique potentially exceptional list of unmarked pins, because neither of their singleton vertices can remain unpinned after removal of private coordinates. The middle row is automatically inside its box. At either mixed corner the integral is $I(G,A/(2B))$ by the displayed formula for the column step and reflection. Section 35.6 applies with $p=2$ and step $d$, since the preceding lift analysis covers every shorter list and every other unmarked two-pin list. The replacement by the multilinear polynomial leaves the parity character $(-1)^{q_0+q_1}$ in the analogue of (231), with exterior factor $1/(2n^2)$. Each of the two mixed corners contributes $-(-1)^{N_r} I(G,A/(2B))/4$ before the exterior factor by the affine sum rule there. The equal corners have constant phase. Multiplying by the exterior $1/2$ at this order and by the partition multiplier $-1/2$ gives exactly $T_2$.

If $n=B k+j$, $0\le j<B$, the sum of signs in (239) is $(-1)^k(B-2j)$. Dividing it by eight and subtracting $B B_2(n/(2B))$ gives a function of period $B$. Indeed under a shift by $B$ the original value minus the shifted one is $(-1)^k(B-2j)/4$ in both expressions, by $B_2(x)-B_2(x+1/2)=1/4-x$ on $[0,1/2]$. This recovers (155).

### 35.12. Counting the frequencies

**PROVED · The criterion (240).** Fix an orientation in (239). The function $T_3$ vanishes identically for $A\ge3B$, since each integration interval in (234) then has nonpositive length. If $A<3B$ then $V>0$. Put
$$
       a=\tfrac89(U+V+W),\qquad b=\tfrac{8}{9\sqrt3}U,\qquad
       w_j=a\cos(2\pi j/3)+b\sin(2\pi j/3).
$$
Thus $a>0$ and $0\le b\le a/\sqrt3$. The value $w_0=a$ is strictly larger than $w_1,w_2$, which are nonpositive. At $n=B k+j$, $0\le j<B$, the sum of the $B$ terms in (239) is
$$
                  T_3(n)=(B-j)w_k+jw_{k+1}.
\tag{241}
$$
This is maximal exactly at multiples of $3B$. Indeed for $j>0$ at least one term uses a nonmaximizing residue. Thus its least period is $3B$. The sum over active orientations is maximal precisely at the common multiples of those periods and has their least common multiple as its least period. This conclusion also holds if one orientation vanishes. The row orientation is always active.

For a periodic function of least period $k$, every period is divisible by $k$ since subtracting multiples of $k$ would otherwise produce a smaller positive period. By the last line of the table after (239), among multiples of $2d$ the periods of $c_5$ and $\sum T_3$ coincide. Thus we must take the least common multiple of $2d$, $3u$, and also $3v$ if $u<3v$. The factor $3u$ divides $2d$ exactly when $3\mid v$, in which case $3v$ does not divide $2d$ by coprimality. Each additional factor divides $6d$. This gives (240), including the vanishing of the transposed term at $u=3v$.

**PROVED · A recurrence bound for every pair.** Write $\mu_h$ for the set of all complex $h$-th roots of 1. The following set gives a lower bound on the order of any nonzero polynomial-coefficient linear recurrence for $n!P_n(u,v)$. Specifically, the order is at least the number of distinct elements of
$$
 \begin{aligned}
 {\cal L}={}&\mu_u\cup\mu_v\\
 &{}\cup\!\!\!\bigcup_{\substack{(A,B)=(v,u),(u,v)\\ A<2B}}
                           (\mu_{2B}\setminus\mu_d)\\
 &{}\cup\!\!\!\bigcup_{\substack{(A,B)=(v,u),(u,v)\\ A<3B}}
                           (\mu_{3B}\setminus\mu_{2d}) .
 \end{aligned}
\tag{242}
$$
Also $\sum_{n\ge0}P_n(u,v)z^n$ is singular at $e^{-V_{u,v}}/\lambda$ for every $\lambda\in{\cal L}$. We prove nonvanishing at each claimed frequency, since a lower bound on the least period by itself would be insufficient.

Use the averaging rule of Section 35.8 on any common period of all the functions under consideration, for instance $6d$. For an $h$-periodic summand, a frequency outside $\mu_h$ has coefficient zero by summing the translates by $h$. Inside $\mu_h$ the coefficient is the average of the summand times $\lambda^{-n}$ over $h$ consecutive indices. The centered second difference
$$
                 f(n+1)-2f(n)+f(n-1)
$$
multiplies a Fourier coefficient by $\lambda+\lambda^{-1}-2$, which is real and strictly negative on the unit circle except at 1. For $b_h$ in Section 22 this second difference equals $-1/h^2+\mathbf1_{h\mid n}/h$, by substitution including at residue zero. Thus every nonconstant Fourier coefficient of $b_h$ on $\mu_h$ is strictly negative. By (103) and $D_x,D_y>0$, the nonconstant frequencies in the first line of (242) are present at order one. The constant frequency is present at order zero in the probability divided by its leading term.

At order three the second line of (242) gives new frequencies since orders one and two have period dividing $d$. Each occurs with positive coefficient by (155) and $B_2(n/(2B))=1/6-2b_{2B}(n)$ on integer arguments. The coefficient $I$ in (155) is positive exactly when $A<2B$, by its integration interval and positivity. Several contributions at the same frequency therefore add.

Finally on a term (241) the centered second difference vanishes off multiples of $B$ and at $n=Bk$ equals
$$
              w_{k+1}-2w_k+w_{k-1}=-3w_k .
$$
This follows by computing the slopes on the two adjacent intervals of length $B$, and holds also at $B=1$ by direct subtraction. If $\lambda\in\mu_{3B}\setminus\mu_{2d}$, then $\lambda^B$ is a nontrivial cube root, since $B\mid d$. Over a period of length $3B$ the real part of the Fourier coefficient of this difference is
$$
   -\frac{1}{B}\operatorname{Re}\sum_{k=0}^2
          w_k\lambda^{-Bk}=-\frac{3a}{2B}<0 .
$$
Indeed the real parts of the three phases are $1,-1/2,-1/2$ and $w_1+w_2=-a$. Division by the strictly negative difference multiplier gives positive real part for the coefficient of $T_3$. All contributions at such a frequency add with positive real part. Orders one through four have period dividing $2d$, so these frequencies are new. This proves the asserted first occurrences in the log expansion. Exponentiating adds only terms of smaller-order origins, with periods dividing $d$ up to order three and $2d$ up to order five for the frequencies tested. Hence the first occurrences hold for the normalized probability as well.

Apply the recurrence proof and radial derivative proof of Section 35.8 with the period $6d$ in place of 12 and $e^{V_{u,v}}$ in place of $\rho$. They use only the first occurrence of each distinct frequency, its nonzero coefficient, and the expansion with one further order in the error. All three conditions have just been verified by (129), (239) and the Fourier calculations. This proves both conclusions of (242).

**PROVED · Stress test.** At a slope for which $u\ge3v$ the transposed six-cell sums may still have many assignments on finite boards. In the exceptional corner test their integral intervals have nonpositive length, so they supply no term in (239). When also $3\mid v$, the remaining oscillation of period $3u$ already has a period dividing $2d$. This is why (240) has an exceptional case. The recurrence test excludes frequencies that could already occur at the earlier orders. For $(2,1)$ formula (242) contains exactly the eight roots of Section 35.8. For the ordinary diagonal $(1,1)$ it gives $1,-1$ and the two nontrivial cube roots, since both orientations then have $A=B=1$.

### 35.13. Separate integer test across slopes

**PROVED · Translation counts at constant density.** Here substitute $G=1$ in the four- and six-cell sums before normalization. This is a test of the lattice and signs. The maximizing $g$ is still needed for the actual asymptotic coefficients. Define
$$
 Q(n;x,y)=\sum_{m\in\mathbb Z}(n-x|m|)_+(n-y|m|)_+,\qquad
 z_+=\max(z,0)
$$
for positive integers $x,y$. The counts for the four-cycle, then $H_2,V,W$ are
$$
          Q(n;2B,A),\quad Q(n;3B,2A),\quad
          Q(n;3B,A),\quad Q(n;3B,2A).
$$
Indeed in the four-cycle the outer rows differ by $2Bm$ and the columns by $Am$. In $H_2$ the two distinct outer indices differ by $3Bm$ and the second-coordinate offsets are $0,Am,2Am$ up to sign. In the paths the row gap is $3Bm$ in total, and the second-coordinate span is $A|m|$ or $2A|m|$ by (227). In each case the number of translations in an index interval of length $n$ is $n$ minus the span, truncated at zero. The two translations are independent for fixed $m$. To evaluate $Q$, sum the quadratic on $1\le m\le\lfloor(n-1)/\max(x,y)\rfloor$, double and add $n^2$.

For $H_3$ write $h_i=c+Bz_i$ so $\sum z_i=0$. The second indices have differences of magnitudes $A|z_i|$ by (226), covering all three pairs. The zero triple contributes $n^2$. Every other triple up to order and sign is
$$
       (-l,l-m,m),\qquad m\ge1,\quad \lceil m/2\rceil\le l\le m .
$$
To see this, choose a largest absolute entry, make it positive and call it $m$. The other two are nonpositive since otherwise one would have magnitude exceeding $m$. Call the more negative one $-l$. These choices force the other entry and the range displayed. The multiplicity is 12 in the interior, 6 at $2l=m$ where two entries coincide, and 6 at $l=m$ where reversing sign just permutes the entries. The summand per ordering and sign is
$$
                         (n-B(m+l))_+(n-A m)_+ .
$$
Consequently the outer sum ends at $M=\min(\lfloor(n-1)/A\rfloor,\lfloor2(n-1)/(3B)\rfloor)$ and the inner sum ends at $\min(m,\lfloor(n-1)/B\rfloor-m)$. It starts at $\lceil m/2\rceil$ and sums an affine function in $l$.

All five integer counts are polynomials of degree at most four on each residue modulo $6d$, for positive $n$. For $Q$ this follows from its quadratic sum and $\max(x,y)\mid6d$. For $H_3$ first sum over the full range up to $m$ in the inner sum without truncating the first factor at zero. This gives a polynomial of degree at most three in $m,n$ for each parity of $m$, using the two boundary multiplicities. Sum on each parity to $M$. The parity of $M$ stays fixed on a residue since whichever of the two upper bounds is smaller before flooring is fixed and increases by an even integer under $n\mapsto n+6d$. For the correction subtract the omitted tail $l=\lfloor(n-1)/B\rfloor-m+1,\ldots,m$ only for $m>\lfloor(n-1)/(2B)\rfloor$. It always misses the lower endpoint since $m\le M$. Thus the correction uses only the upper endpoint multiplicity adjustment. Its inner sum is polynomial of degree at most three in $m,n,\lfloor(n-1)/B\rfloor$, independent of the parity of $m$. When $A\ge2B$ the correction range is empty. Otherwise its lower and upper bounds are ordered up to a possible empty interval and affine on each residue. Summing powers as in Section 35.2 proves the asserted degree and period bounds.

**NUMERICAL · Comparison.** The independent calculations in `code/period_test.py` and `code/thirds_test.py` agreed on 3240 integer counts, using every $1\le n\le27$ in each orientation of twelve pairs. The longer run interpolated each polynomial on five sizes and tested the next two, giving 28800 checks. From the linear coefficients it formed the four-cycle term with weight $-1/2$ and the six-cell term with weights (229). From the first list and its prediction subtract their respective averages on residues equal modulo $d$. For the second list do this modulo $2d$. The comparison with (239) then gave 5760 exact agreements. See `data/period-test.txt` for the individual counts, coefficients and projected differences. The table gives the period of $\sum T_3$ in this test, its least common multiple with $2d$, and the **lower bound** from (242) for recurrences of the actual counts.

| Pair | Period of $\sum T_3$ | Combined period | Minimum order bound |
|:--|--:|--:|--:|
| $(1,1)$ | 3 | 6 | 4 |
| $(2,1)$ | 6 | 12 | 8 |
| $(3,1)$ | 9 | 18 | 12 |
| $(3,2)$ | 18 | 36 | 12 |
| $(4,3)$ | 36 | 72 | 16 |
| $(5,2)$ | 30 | 60 | 18 |
| $(5,3)$ | 45 | 90 | 20 |
| $(7,3)$ | 63 | 126 | 22 |
| $(9,2)$ | 27 | 108 | 28 |
| $(10,3)$ | 30 | 60 | 22 |
| $(11,4)$ | 132 | 264 | 42 |
| $(13,6)$ | 234 | 468 | 30 |

**PROVED · Stress test.** The parity split in the $H_3$ sum could have introduced a spurious second factor of two at the point where the upper limit on $l$ changes. Splitting off just the deleted tail removes the lower limit $\lceil m/2\rceil$ from this part of the calculation. The only parity-dependent sum then ends at $M$, whose parity is fixed. Furthermore the operation on linear coefficients is justified by degree and normalization. Dividing the four-cycle count by $n^4$ sends its linear term to order three, and dividing the six-cell counts by $n^6$ sends their linear terms to order five. Subtracting the period averages removes exactly the unspecified functions in the table after (239).
