### 35.19. Which frequencies can actually occur?

**PROVED · Theorem.** For A322859, the union of the frequencies in $P_n/(C\rho^n)$ through order six consists of **exactly** the twelve roots of unity of orders $1,2,3,4,6,8$. In particular no primitive twelfth root occurs yet. In (242a) the background $b_{12}$ is a sum of two functions of periods dividing 4 and 6 respectively. The same frequency restriction holds through order six in (129).

For every fixed positive primitive pair put $d=uv$. Through order six the frequencies in (129) and in the expansion of $P_n(u,v)/(C_{u,v}\exp(nV_{u,v}))$ have orders dividing $3d$ or $4d$. For arbitrary order $j\ge1$ put
$$
  \tau=\frac{\log(4/3)}{\log 3},\qquad
  \chi=4^{1/(3+\tau)},\qquad Q_j=\lfloor\chi^j\rfloor .
 \tag{242o}
$$
Every frequency $\lambda$ through order $j$ satisfies
$$
            \lambda^{dq}=1\quad\text{for some }1\le q\le Q_j .
 \tag{242p}
$$
In particular the number of different frequencies through that order is at most $d Q_j(Q_j+1)/2$. A common period is $d$ times the least common multiple of $1,\ldots,Q_j$. This bound applies to individual frequencies before taking the common period. We give the translation argument needed to retain that distinction.

**PROVED · A refinement of Section 35.3.** Use one lattice coset and one smooth weight with the indicated tests, with no other dependence on $n$ beyond that in the lemma. For an independent list $J$ of tests let $d_J$ be the least positive step for a simultaneous translation in (224). The possible steps form $d_J\mathbb Z$. Indeed the allowable integers are closed under subtraction, and there is a positive one by solving the independent equations with rational coefficients in a lattice basis and clearing denominators. Division with remainder by the least positive one proves the assertion. Take $d_\varnothing=1$.

The coefficient at order $p$ has frequencies in
$$
         \bigcup_J\{\lambda:\lambda^{d_J}=1\},
 \tag{242q}
$$
where we take independent lists of length less than $p$, also length $p$ if every member is unmarked. This applies term by term after splitting sums into smooth weights with their tests. We use a frequency of a periodic function in the sense of Section 35.8. For any common period $D$, write the function as a linear combination of $\lambda^n$ over $\lambda^D=1$ using the finite geometric sum there with $D$ in place of 12. This representation is unique since averaging against $\lambda^{-n}$ extracts its coefficient. Enlarging the period leaves the nonzero coefficients unchanged.

We prove (242q) by induction on $p$. Existence of an expansion with some period, and the constant leading term at $p=0$, follow as in Section 35.3. Compare the normalized sums at $n+1$ and $n$. As in that proof, on common sites expand the change of the smooth expression on the full old domain and subtract the resulting terms on old-only sites. The full-domain terms have an outside $1/n$ or higher power, so by induction their needed orders use lists of length at most $p-1$, now allowed to include marked tests. For old-only and new-only sites use the first failed test $i$, with constant tests already evaluated. The possible levels of $A_i z-n b_i$ lie in a fixed bounded interval. They form a fixed finite list on each residue of $n$ modulo $d_i=d_{\{i\}}$, by the rational spacing and translation as in Section 35.3.

Choose a lattice translation $l_i$ for test $i$ at step $d_i$. On one such level and residue write $z=n l_i/d_i+z_0+w$ with fixed $z_0$ and $w$ in the kernel lattice, as in Section 35.3. For an independent projected list $H$ let $d'_H$ denote its step in that lattice with velocities $b_a-A_a l_i/d_i$. Then
$$
                  d_{\{i\}\cup H}=\operatorname{lcm}(d_i,d'_H).
 \tag{242r}
$$
In fact the union is independent by the kernel criterion in Section 35.3. A simultaneous translation for the union at step $s$ has $d_i\mid s$. Subtracting $(s/d_i)l_i$ leaves the projected translation. Conversely for a multiple of both steps we can add $(s/d_i)l_i$ to a projected translation to obtain one for the union.

The lattice sum for this level has an outside $1/n$. After the Taylor expansion for its fixed offset, apply induction to the projected expressions, first viewed as sums for all $n$ with the offsets just chosen. The inequalities defining the layer keep the scaled variables bounded because they include the tests of one of the two original domains. The leading restriction for an unmarked $i$ retains the vanishing on every projected marked plane. For a marked $i$ it is zero. Thus any list attaining length $p$ in the original variables is entirely unmarked. All Taylor corrections need at most $p-2$ further tests, if they enter at all. To restrict back to the chosen residue, multiply each coefficient by its residue indicator. A period-$d'_H$ function times this indicator has period dividing the right side of (242r). This puts each level contribution in (242q), including when there are no further tests.

The order-$p$ coefficient in the difference at step one is the first difference of the desired coefficient plus a linear combination of shifts of lower coefficients, by expanding the powers of $1/(n+1)$. Those lower coefficients already have frequencies in (242q) by induction. Uniqueness of each order follows by taking limits on the finitely many common residues in succession. Since the first difference multiplies a frequency by $\lambda-1$, only frequency 1 could escape this test, and it is already in (242q). This finishes the proof.

**PROVED · Application to arbitrary orders.** Consider (222) at any one fixed degree $R$ of the analytic parameter in Section 35.1, using the lattices and cuts of Section 35.11. For an order $j$ coefficient we need lists of $p$ pins with $j_0+p\le j$. The finite-factor expansion suffices, since truncating (220) past $j+m$ leaves error $O(n^{-j-1})$ after allowing for the dimension in (222). Factors depending on residues of $n$ modulo $d$ are handled separately on each residue, followed by multiplication by the residue indicator. A lift of the integer pin data with denominators dividing $q$ gives $d_J\mid dq$, as in Section 35.11. This same period works after multiplying by the indicator.

Use the removal procedure of Section 35.4. If there are no equations left, or if all pins can be given their values by constants within the families on the remaining equations, we need only $q=1$. Otherwise at least two missing occurrences remain, since a single missing entry in any family can be satisfied by constants. Let $b$ be the number of missing occurrences, and put
$$
 \epsilon=\sum_{\text{unpinned }w}(\deg w-2)=\delta-b,\qquad
       r+\epsilon\le 2j-2 .
$$
This follows from $r+\delta=2(2r-I)$ and (223). All degrees in this sum are at least two. Let $q$ be the least positive integer killing the finite group of Section 35.4. It suffices for the lift there.

Select $r$ independent unpinned columns. The absolute determinant $D$ of this square matrix kills the group by cofactors, so $q\le D$. For any one of the three families expand the determinant by the columns of that family. The number of possible choices of their distinct rows with nonzero entries is at most the product of their degrees. Each remaining determinant has absolute value at most one. Indeed it uses at most two families. Change column signs so their entries, when nonzero, are $1$ in the first family and $-1$ in the second. If a row has at most one nonzero entry expand along it and induct, with empty determinant 1. If all rows have two entries the columns sum to zero. Taking the product of the three bounds on $D$ gives
$$
        q^3\le\prod_{\text{selected }w}\deg w
         \le 2^r(3/2)^\epsilon
         \le 4^{j-1}(3/4)^\epsilon .
 \tag{242s}
$$
For the middle inequality start at degree two. Each unit increase multiplies the degree by at most $3/2$.

There is a complementary bound $q\le 2\cdot3^\epsilon$. To prove it use all the links first. By Section 35.4 the resulting group is a direct sum of free cyclic groups and groups killed by two, one summand per component. Project the remaining relations to the free coordinates. Their columns have full rank there, since otherwise a real linear functional vanishing on these columns would give a nonzero map from the finite group to the additive reals. Select a square nonsingular minor in these free coordinates, using determinant 1 in dimension zero. Each of its columns has absolute sum at most the original degree, since the projection sends each generator to a signed coordinate vector or to zero. The absolute determinant $D'$ is at most the product of these degrees by the expansion over permutations, bounded by the sum over all choices of rows. For $l\ge3$, $l\le3^{l-2}$, by equality at three and an increase factor of at most three at each step. Thus $D'\le3^\epsilon$. Multiplication by $D'$ sends every element of the free part into the span of the projected relations by the integer cofactor formula. After lifting these combinations back, the remaining element is killed by two, proving the complementary bound.

Consequently $(q/2)^\tau\le(4/3)^\epsilon$. Multiplication in (242s) gives $q^{3+\tau}\le 2^\tau 4^{j-1}<4^j$ since $0<\tau<1$. This proves (242p) for the lattice sums. The estimate is uniform in $R$.

At each fixed order take a common period in the analytic expansion as in Section 35.1, enlarged by the claimed periods. Averaging the coefficients against each forbidden frequency is a finite linear combination. Every Taylor coefficient of this combination vanishes at zero by the result just proved. The overlapping disks argument of Section 27.2 makes the combination zero at one as well. This applies to $F_n$ of (218) and its slope variants. The leading value is constant and positive. Products of terms of orders $j_i>0$ with $\sum j_i=j$ have frequencies of orders dividing $d\prod q_i$, where $\prod q_i\le\chi^j$. Indeed the orders of the factors divide $dq_i$, each dividing that common multiple. This proves the same bound on taking the logarithm or exponential to any fixed order by their series at the leading value. The exponent $nV_n$ introduces only periods dividing $d$ by Section 26.2. This proves (242p) as stated. Summing $dq$ over $1\le q\le Q_j$ gives the asserted upper bound on the number of frequencies.

**PROVED · The first six orders.** We check why we may use $q$ in $\{1,2,3,4\}$ for each individual list through order six. A single lift that works on all lists was not needed in (242q). At $2r-I\le5$ the cases in Section 35.4 use constants, links with zero relations, or one free generator cut down by a coefficient of magnitude at most three. In the last case there is no component with an odd cycle, since those links are from just two families. Thus the available choices are 1, 2 and 3. Order six with $2r-I=6$ requires an entirely unmarked list, as in Section 35.14.

Review the few places in Section 35.14 where a common annihilator of 6 could have hidden a need for simultaneous factors of 2 and 3. In the one-triple test a coefficient of magnitude three requires three different nodes of like sign in a free component. Whenever that test was used there, the surviving components contain a perfect matching on their nodes. At six edges use family 3 in the matching case, at seven use family 2 outside its killed component, and at eight use family 2. Thus three like signs require at least six nodes by including their respective partners. A separate surviving odd-cycle component would have even size at least four, impossible on at most eight nodes. Consequently in this case 3 kills the group. A coefficient of magnitude one needs at most 2 and one of magnitude two at most 4, by doubling the relation. In the tree case on seven nodes, imbalance three requires at least five nodes, leaving too few for an odd cycle. In this case too, a coefficient of magnitude three needs just 3. Smaller nonzero imbalances require 2 or 4 at most, as above. All other cases have the direct lifts of Sections 35.4 and 35.14 with one of the stated four denominators. This argument applies also to the stretched lattices of Section 35.11.

It follows from (242q) that the possible frequencies through order six for $F_n$ have orders dividing $3d$ or $4d$. More precisely, through order two they divide $d$, through four they divide $2d$, and through five they divide $2d$ or $3d$. For the first two orders use the last paragraph of the lattice argument in Section 35.11. The disk argument above preserves each restriction. Multiplication in the logarithm or exponential cannot mix the factors of two and three at these orders. A term requiring a frequency outside the $2d$-th roots first becomes possible at order five, so the remaining factors have total order at most one and frequencies among the $d$-th roots. This proves the asserted restriction for all slopes. For $d=2$ the two sets of roots are of orders dividing 6 or 8. All twelve of their distinct members have already been exhibited for A322859 by Sections 35.8 and 35.17. Subtracting $L_8$ in (242a) leaves only orders dividing 6 or 4, giving the claimed decomposition.

**PROVED · Stress test.** Taking a common period before projecting a layer may introduce spurious candidate frequencies. For instance the sum of a function of period 4 and a function of period 6 has period 12, yet has zero coefficient at every primitive twelfth root by the geometric sum. The residue indicator in the proof of (242q) could have produced a new order in precisely this way if multiplied by an unrelated periodic function. Equality (242r) ensures that its product is charged to a single independent list of the allowed length.

### 35.20. Short differences giving bounds from the counts alone

**PROVED · Theorem.** The frequencies just determined give count-based estimates of $V$ with controlled eventual signs. For $s$ in the following table and positive integer $h$ coprime to the indicated $p$, put $S_h f(k)=f(k+h)$. Use every entry of the list $D_s$, including repetitions. The span $m_s$ is the largest index difference in units of $h$. Set
$$
 \begin{aligned}
 G_s(x)&=\prod_{a\in D_s}(x^a-1),\qquad
 M_s=(s+1)!\prod_{a\in D_s} a,\\
 V_s(k,h)&=\frac{G_s(S_h)[k^s\log P_k]}{M_s h^{s+1}} .
 \end{aligned}
 \tag{242t}
$$

| $s$ | $p$ | $D_s$ | $m_s$ | $M_s$ |
|--:|--:|:--|--:|--:|
| 1 | 2 | $1,1$ | 2 | 2 |
| 3 | 4 | $1,2,2,2$ | 7 | 192 |
| 5 | 6 | $1,2,2,4,4,4$ | 17 | 184320 |
| 6 | 8 | $1,4,4,4,4,6,6$ | 29 | 46448640 |

Then, uniformly in these $h$ as $k\to\infty$,
$$
 \begin{aligned}
    M_s h^{s+1}(V_s(k,h)-V)&=R_s(k,h)+O(1/k),\\
    R_1&=2\Delta_* (-1)^k,\\
    R_3&=4\Delta_4\big(\cos(\pi k/2)-\cos(\pi(k+h)/2)\big),\\
    R_5&=9(S_h-1)(S_h^4-1)L(k),\\
    R_6&=-32(S_h-1)S_h^6 L_8(k).
 \end{aligned}
 \tag{242u}
$$
Here $L,L_8$ are the terms in (217) and (242a) defined in Sections 35.10 and 35.14. Each $R_s$ has both signs and no zero on its $p$ residues. For fixed $h$ and sufficiently large starts, any pair with opposite signs in the table below gives strict lower and upper bounds on $\rho$ by exponentiating (242t). The threshold on the starts may be taken independent of $h$. In particular taking $h$ comparable to $k$ gives brackets of width $O(k^{-2})$, $O(k^{-4})$, $O(k^{-6})$ and $O(k^{-7})$ respectively. The estimates themselves use only the counts and factorials.

**PROVED · Derivation.** Multiply the expansion of $\log P_k$ through order $s$ by $k^s$. At each frequency $\lambda$ this gives $\lambda^k$ times a polynomial, with the overall error $O(1/k)$. On a term $\lambda^k k^l$, any forward difference of length $b$ with $\lambda^b=1$ lowers the degree by at least one, with the leading factor $lb$ when $l>0$, by the binomial theorem. Other forward differences never increase the degree. All $s+1$ factors in $G_s$ work on the polynomial at frequency 1, so the only part of that polynomial left is $M_s h^{s+1}V$. For $s\ge3$ the $s$ even lengths kill the degree at most $s-1$ at frequency $-1$. For $s\ge5$ the $s-2$ lengths divisible by 4 kill the degree at most $s-3$ at the two fourth-root frequencies of order four. At $s=6$ the two lengths divisible by 6 kill the degree at most one at all frequencies of orders three and six. By Section 35.19 there are no further background frequencies. In particular one need not allow a length divisible by 12.

For $s=1$ the surviving oscillatory term before differencing is $\Delta_* (-1)^k/2$. At $s=3$ it is $\Delta_4\cos(\pi k/2)/2$. The multipliers at the even lengths for the latter term are all $-2$, giving (242u). At $s=5$, for each $\lambda$ of order three or six we have $(\lambda^{2h}-1)(\lambda^{4h}-1)=3$, since $\lambda^{2h}$ has order three and the sum of it and its inverse is $-1$. Two such pairs leave the two indicated factors. At $s=6$, for each $\lambda$ of order eight the four lengths $4h$ give a factor 16 and $(\lambda^{6h}-1)^2=-2\lambda^{6h}$, since $\lambda^{12h}=-1$. These are the remaining formulas in (242u). The error before normalization is bounded by $2^{s+1}$ times a constant divided by $k$, since all the arguments are at least $k$.

**NUMERICAL · Signs.** In each row the entries in the last column correspond in order to $k=0,\ldots,p-1$ modulo $p$.

| $s$ | $h\bmod p$ | Signs of $R_s$ |
|--:|--:|:--|
| 1 | 1 | $+,-$ |
| 3 | 1 | $+,+,-,-$ |
| 3 | 3 | $+,-,-,+$ |
| 5 | 1 | $+,+,-,-,-,-$ |
| 5 | 5 | $+,-,-,-,-,+$ |
| 6 | 1 | $-,-,+,+,+,+,-,-$ |
| 6 | 3 | $+,-,-,-,-,+,+,+$ |
| 6 | 5 | $+,+,+,+,-,-,-,-$ |
| 6 | 7 | $-,-,-,+,+,+,+,-$ |

**PROVED · Sign checks and averaging.** For the first two orders in the table use positivity of $\Delta_*,\Delta_4$. To check the fifth-order signs using only coarse intervals, let $A,B,U,W$ denote $A_6,B_6,A_3,B_3$. In order of residue the entries of $2L$ are
$$
 \begin{aligned}
    &2A+2U,\ \ A+B-U-W,\ \ -A+B-U+W,\\
    &-2A+2U,\ \ -A-B-U-W,\ \ A-B-U+W .
 \end{aligned}
$$
Use the intervals $2.319<A<2.320$, $0.709<B<0.710$, $0.956<U<0.957$, $0.236<W<0.237$ of Section 35.9. For example at $h=1$, apply $9/2$ times the combination of entries with offsets $5,4,1,0$ and signs $+,-,-,+$. In order this puts the six results within $1/5$ of $44.23,44.23,-19.45,-12.01,-24.78,-32.23$ respectively. Indeed replacing each amplitude by the midpoint changes any entry of $2L$ by at most $0.002$, hence a result by at most $0.036$. At $h=5$ the same list is translated by one residue, since $(S_1^{-1}-1)(S_1^{-4}-1)=S_1^{-5}(S_1-1)(S_1^4-1)$ and $L$ has period six. The entries of $L_8$ are
$$
 2U_8,\ U_8+V_8,\ 2V_8,\ V_8-U_8,\
 -2U_8,\ -U_8-V_8,\ -2V_8,\ U_8-V_8 .
$$
By the bounds in Section 35.17 we have $U_8>3V_8>0$. Thus in increasing order these entries have indices $4,5,3,6,2,7,1,0$ starting the numbering at zero. Comparing indices $k+6h,k+7h$ modulo eight in this ordering gives the last four rows.

The finite set of nonzero values of each $R_s$ has positive minimum absolute value. This proves the eventual signs uniformly by (242u). The derivative of the exponential is bounded on a fixed interval containing all the estimates for large $k$, giving the stated widths. For $s=1,3,6$, taking starts $k$ and $k+p/2$ reverses the sign and preserves the magnitude since each surviving frequency has that property. At $s=5$ use all six consecutive starts, whose oscillatory terms sum to zero by periodicity of the difference in (242u). In each case the geometric mean of the corresponding exponentials has error $O(1/(kh^{s+1}))$.

**PROVED · Minimal span for these differences.** Fix $h$ coprime to six. Among real polynomials $G$ independent of $k$ for which
$$
        G(S_h)[k^s\log P_k]= V + W_s(k)+o(1),
 \tag{242v}
$$
where the permitted orders for $W_s$ are $\{2\},\{4\},\{3,6\},\{8\}$ in the order of the table, the unique shortest polynomial is $G_s/(M_s h^{s+1})$. Here we take the first index to be zero and minimize the degree, allowing skipped indices.

Indeed a zero of multiplicity $b$ at $\lambda^h$ acts on $\lambda^k$ times a polynomial of degree $l$ with nonzero leading coefficient by reducing the degree exactly by $b$ if $b\le l$, and killing the term otherwise. Factor out $(x-\lambda^h)^b$. Each such factor reduces a positive degree $a$ by one with multiplier $\lambda^h a h$, and the other factor in the polynomial multiplies the resulting leading coefficient by its nonzero value at $\lambda^h$. Contributions from distinct frequencies cannot cancel to $o(1)$ unless all polynomial coefficients vanish, by taking the highest degree on each residue and then using the finite Fourier inversion of Section 35.19.

At 1 the multiplicity must therefore be exactly $s+1$ since $V\ne0$. The first appearances in Sections 35.8 and 35.17 require multiplicity at least $s$ at $-1$ if $s\ge3$, at least $s-2$ at each primitive fourth root if $s\ge5$, and at least two at each primitive third and sixth root if $s=6$. Indeed at the first appearance, order $i$, the polynomial degree is $s-i$, and raising those frequencies to power $h$ merely permutes them within each order. The same first appearances hold for the log coefficients, since lower-order products cannot supply any of the new frequencies, as checked in those sections. The required multiplicities add to $2,7,17,29$ respectively. At equality all roots with multiplicities are prescribed and the normalization at frequency 1 fixes the scalar multiplier. This proves minimality within (242v).

**NUMERICAL · A limitation at small sizes.** The standard-library computation `code/brackets.py` tested every possible $h,k$ in (242t) with $k\ge0$ and last size at most 36. The log and exponential procedures were those of Section 32.2. The code checked the moments on all residue classes needed for the background terms and compared every surviving multiplier to (242u) using rational amplitude coefficients. The complete estimates are in `data/brackets36.txt`. For $s=1$ all signs matched. For $s=3$ the exceptions were exactly $h=3$, $k=3,4,9$. At $s=5$, $h=1$, the seven starts $0,1,2,3,5,6,8$ failed. At $s=6$, $h=1$, the four starts $2,3,6,7$ failed. In particular the seventh-order accuracy when $h$ is comparable to $k$ is an asymptotic statement. A shorter proved span does not by itself make the estimates accurate on the smallest available boards.
