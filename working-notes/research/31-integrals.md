## 31. A rational enclosure of the second parity difference

**PROVED · Method.** We now enclose (190). We use the degree-26 density and inverse polynomials certified in Appendix C and the two first responses of Section 21. The additional inputs are six one-variable polynomials for (186). Here and below the proof of each error estimate is separate from the numerical checks of the stated rational inequalities.

### 31.1. Controlling both responses

**PROVED.** Let hats denote the trial inputs. Both the density and vacancy errors are below $2\cdot10^{-21}$ by Section C.2. For the vacancy use directly the coefficient distance there and the degree-160 version of the vacancy bound in Section 21.1. In the last inequalities of Section 21.2 use this sharper density error in place of $4\cdot10^{-16}$. Then $a\le2(2\cdot10^{-17}+14\cdot2\cdot10^{-21})<5\cdot10^{-17}$ and $b\le a/2+10^{-17}+6\cdot2\cdot10^{-21}<5\cdot10^{-17}$. By (185) this bounds every component error of the first response by $5\cdot10^{-17}$ and each cell error of $t_h$ by $10^{-16}$.

To check (186), regard each vector as having one row panel, two column panels and three score panels, in increasing order of coordinate. For a separable product $a(x)b(z)c(z-x)$ the three projections are exactly the three lines in (56c) at $u=2,v=1$ using these factors, **omitting** the extra vacancy term in the third line. The $z$ variable there is already in our units. Use the correlation identity of Section 21.2 for evaluation. Products such as $g t_0 t_1$ are sums of four such products by (185). At $z=j+w$, $j=0,1$, $0<w<1$, the marked term $j_h(z)$ in (186) uses the score panel $j-h$ at the same argument $w$. Thus it contributes to just the corresponding column and score panels, with the indicated different multipliers.

On an input $(X,Y,D)$ the three left sides to check, using trial $g$, are
$$
 \begin{aligned}
 X+\Pi_x(\widehat g(Y+D))+\eta,\qquad
 Y+\Pi_z(\widehat g(X+D))-\eta,\qquad
 D+\Pi_s(\widehat g(X+Y)),\\
 \eta=\tfrac12\left(\int_0^1 X(x)\,dx-\tfrac12\int_0^2 Y(z)\,dz\right).
 \end{aligned}
\tag{191}
$$
This is just the action of $I+\widehat{\mathcal K}$, with $\eta$ the gauge term. Subtract the right sides computed with trial factors and first responses. All six residuals can be evaluated exactly as rational polynomials and bounded by their sums of absolute shifted cosine coefficients as in Section 6.6.

**NUMERICAL.** The trials in `data/mixed.json` use degree 36 and denominator $10^{34}$. For generation `code/mixed_response.py` added half the signed residual, right side minus left side, to the current trial, truncating and rounding the cosine coefficients after each step. It stopped after 297 steps. The checks in `data/mixed-response.txt` give bounds $1.671$ for each first-response component, $1.032$ for each mixed component and $1.3\cdot10^{-30}$ for the largest residual. Only the final polynomial check matters for the error bound.

**PROVED · From residual to solution.** We can use $1.7$ for each exact or trial first component, $3.4$ for each $t_h$ and $1.3$ for $g$ and its trial. For any of the projections in (186) the error in its $b$ input is at most
$$
 1.3\cdot6.8\cdot10^{-16}+3.4^2\cdot2\cdot10^{-21}.
$$
The integration mass is at most 1. There are at most four weighted endpoint contributions per equation, each with error at most $1.3\cdot10^{-16}+3.4\cdot2\cdot10^{-21}$. For the last product in (186) use $|H|\le1$ and the first component bounds, giving error at most $2\cdot10^{-16}$. In (191) replacing the operator costs at most $5\cdot1.04\cdot2\cdot10^{-21}$ since the trial vector is bounded by $1.04$ and the total mass is 5. Including the checked residual leaves less than $1.7\cdot10^{-15}$. The sup norm inverse bound $33.5$ from Section C.2 therefore gives component error below $6\cdot10^{-14}$ and cell error of $T$ below $1.8\cdot10^{-13}$.

In the order $g,\mathsf L,\mathcal A_h,\mathcal B$, we obtain the bounds $b_*$ on absolute values of exact and trial entries and $\delta_0$ on their differences. These include the stated one-sided evaluations.
$$
 \begin{aligned}
 b_*&=(1.3,\ 2.7,\ 4.5,\ 20),\\
 \delta_0&=(2\cdot10^{-21},\ 7\cdot10^{-18},\
                       2\cdot10^{-16},\ 3\cdot10^{-13}).
 \end{aligned}
\tag{192}
$$
For $\mathsf L$ use the direct inverse estimate in Section C.2. For $\mathcal A_h$ the calculation is that for a single endpoint contribution. For $\mathcal B$ use $|T|\le3\cdot1.04$ and add $1.3\cdot1.8\cdot10^{-13}+3\cdot1.04\cdot2\cdot10^{-21}$ to the error for $b$. The estimates also cover the unsigned cell inputs used in (187).

### 31.2. A four-variable integration rule

**PROVED.** Divide each physical unit panel into halves as in Sections 15 and C.2. On panel $p$ use the coordinate
$$
 p+t/2\quad\text{or}\quad p+1-t/2,\qquad 0<t<1,
$$
and let the side sign $\omega$ be $+1$ or $-1$ respectively. This gives four row types, four column types and twelve score types with measure $dt/4$ per type. Integer shifts between columns and scores preserve $t$ and $\omega$. Restore $\mathsf L$ on these types by (C.1) and Section C.2. For $t<u$ use the upper triangle trial in the order of its arguments and for $t>u$ use its transpose with the arguments interchanged.

Each contraction in (187)–(189) uses at most four free vertex variables. To see its polynomial subdivision, for the board terms take the row-column block. In an ordinary kernel take **its two arguments** as variables. A missing cell coordinate is $s=z-x$, $z=s+x$ or $x=z-s$. Tests that it belongs to a full unit panel or to the board use integer boundaries. Within the two open halves the only possible interior cut is equality of the two folded coordinates. Indeed a signed sum of the two fractions $\pm t/2,\pm u/2$ is strictly between $-1$ and 1 and can be integral only at zero. The one-variable factors here use full panels, even though their arguments come from half-panels. The trial $\mathsf L$ already uses only this same equality. At a shift entry the two variables become one, with prescribed values from Section 30.7. At a marked row the folded coordinate of that argument is zero. Hence every term is polynomial on each strict ordering of its free folded variables. The order simplex in the unit cube has integer vertices, since its successive differences with endpoints 0 and 1 are nonnegative and sum to 1, and a vertex has just one of them equal to 1.

Use Section C.3 with $M=1$ and step $1/m$ on each folded panel. For a positive orientation use $t=j/m$ for $0\le j<m$, displacing by a positive infinitesimal. For its reverse use $1\le j\le m$ with negative displacement. The value is the **limit** from that direction. Use increasing displacement magnitudes for the first and second outer variables, followed by the two middle integration variables when needed. The measure per site is $1/(4m)$. There are no unresolved order cuts in free variables with these choices. For a component of total degree through 33 the mean over the two orientations is a polynomial in $1/m^2$ of degree at most 18 by Section C.3. Use the same 19 values and weights as in Section C.4, now with $m=k$ itself. The weighted sum integrates all these components exactly.

**PROVED · Special evaluations.** At a column-score pair representing a marked row $h$ use equal folded coordinates, both moving together as the column moves. With their common side $\omega$, the difference of the physical coordinates is $h+\omega(t_c-t_s)/2$. For an inside prescription at $h=0$ take $\omega(t_c-t_s)>0$ and at $h=1$ take it negative. Thus the upper triangle $t_c<t_s$ for $\mathsf L$ is used just when $(2h-1)\omega>0$. Evaluate the cell input itself at $x=h$, with the score panel selected by the column. At a fixed row and a varying vertex the row with folded coordinate zero precedes the other argument, also at its approached lower endpoint. At a row-row corner either restriction of $\mathsf L$ can be chosen once and kept fixed, since the true kernel is continuous there.

To evaluate $\mathcal D_h$ take the ordinary product by contracting the two matrices with the middle variable last in the displacement order. In the two outer arguments of $\mathcal D_0$ use ranks $1,2$, in $\mathcal D_1^\top$ use ranks $2,1$ for the arguments of $\mathcal D_1$. In each case either outer rank precedes the middle rank, so the product can use a common matrix of $\mathsf L$ and the transpose of a common matrix of $\mathcal A_h$, each stored with its first variable preceding its second in displacement magnitude. This follows since only the pairwise order of the arguments enters these matrices. For $\mathsf L\mathcal U_h$ there is no freely integrated middle argument. The comparison for $\mathsf L$ uses the order of the two outer arguments and is therefore reversed in the second product. The evaluation for $J_{10}$ at equal folded coordinates can reuse these same products. In its ordinary contraction both arguments precede the middle one, as before. Its shift part uses a continuous block of $\mathsf L$ as shown after (189). We allow $2\kappa$ for choosing either trial restriction at such continuous ties, since both approximate the same true entry. All of these choices are restrictions of polynomials on the indicated pieces. No such allowance is used to cross a true jump.

### 31.3. Degree tails and integer evaluation

**PROVED · A common polynomial bound.** For nonnegative variables $g,l,a,b$ representing the four inputs of (192), use the polynomial $\mathcal E$ given by
$$
 \begin{aligned}
 w&=g b+a^2+8g a,& j&=25l b+8l a,\\
 q&=2(10l a+25l^2a+4l^2g),& p&=4l^2,\\
 d&=5l a+2l g,\\
 r&=25a^2+8g a+2(25d a+4d g)+25d^2,\\
 \mathcal E(g,l,a,b)&=(2w+j+2q+p+r)/16 .
 \end{aligned}
\tag{193}
$$
This bounds the absolute sum for (190) after removing all cancellations. It applies both to integrals and to either lattice orientation since the masses of the free sets agree. Here are the counts.

* In $W$ the ordinary integrand is $g\mathcal B+\mathcal A_0\mathcal A_1$ on the row-column block, of measure 1. Each endpoint term has factor 2 with boundary mass 2, at two endpoints. In $J$ use total mass $5^2$ for the free pair and the same boundary count. This gives $w,j$.
* For each $J_h$ there are two fixed rows, with single and double integrals of masses 5 and 25 and a coefficient 2 on the single one. The shift term has two directions with boundary mass 2. This gives $q$, and four fixed pairs give $p$.
* For $\mathcal D_h$ use mass 5 on the middle variable, or at most two possible shifts for the second argument. This gives $d$. The first line in (189) uses the same free and boundary masses as $J$. The second has one pair of directions of a single shift, and the third has a free pair for the last product. This gives $r$.

Because all coefficients in (193) are nonnegative, if each input of absolute size at most $b_*$ changes by at most the corresponding component of $\delta$, the change of (190) is bounded by
$$
 E(\delta)=\mathcal E(b_*+\delta)-\mathcal E(b_*).
$$
Indeed expand each product with the increments, and bound all terms using at least one increment by absolute values. This proves the error bound $E(\delta_0)$ on replacing true inputs by trials in the integrals.

We next substitute nonnegative polynomials in a formal degree variable for $g,l,a,b$ in (193). A coefficient at degree $j$ bounds the absolute sum of components of that assigned degree on any one piece. Use the following rules, padding all coefficient lists with zeros.

* For $g$ multiply the absolute shifted cosine coefficient lists of the factors, taking the degreewise maximum over the two vacancy panels. Reflecting a unit panel only changes signs. Here all these lists are from the **full** panels.
* For $t_h$ take the sum of the list for the row and the list for the score, using maxima across both signs in (185) and all panels at each degree. The half sum and half difference are both bounded by the maximum. For $T$ add the three lists from the mixed solution, using a maximum over the panels of each type. Call the lists thus obtained $t,T$. Use $a=g t$ and $b=g(t^2+T)$, with multiplication of polynomials.
* For $l$ use the degreewise maximum of the lists for $\mathsf S+\mathsf G-\mathbf1\mathbf1^\top/4,\mathsf U,\mathsf J$ from (C.1), with the first bounded by adding the two majorants and $1/4$ at degree zero. The component bounds of Section C.2 are in `data/degree.json`.

Each shifted cosine polynomial of degree $j$ is bounded by 1 on its panel. The triangle components for the inverse have their separate sup bounds from Section C.2. Upon restriction to a piece and any of the affine substitutions in the contractions the degrees can only go down. By multiplying and adding the resulting bounds the sum $T_{34}$ of coefficients from degree 34 upwards in (193) controls the discarded high-degree terms in the integral and in each lattice mean. This bound works without computing the high-degree terms separately on a mesh.

**PROVED · Integer calculation.** Use $S_0=2^{56}$ and $w_0=4m$. The code `code/marked_grid.py` evaluates the trial inputs by integer polynomial arithmetic, with argument denominator $2m$ on the physical unit panels and $m$ in the folded triangle polynomials. For the first use one-variable powers as in Section C.4 and form all products for $g,\mathcal A_h,\mathcal B$ in rational arithmetic before rounding. For the second use the two integer power vectors of that section with denominator parameter $m$. For an integer numerator $p$ and positive denominator $q$ round the scaled value by
$$
 \left\lfloor (p S_0+\lfloor q/2\rfloor)/q\right\rfloor .
$$
Only the resulting inputs and bounded indices or signs are stored as fixed-width integers. The code checks that these scaled inputs have absolute value below $2^{62}$. Every multiplication of two scaled values is in arbitrary precision. Thus the input perturbation for each oriented lattice sum relative to the trial polynomials is bounded by
$$
 \delta_1=(0,2\kappa,0,0)+S_0^{-1}(1,1,1,1)
$$
including the possible continuous ties of Section 31.2.

For clarity, the ordinary products for $\mathcal D_h$ have common denominator $w_0 S_0^2$. Their numerators are the matrix products of the stored entries plus $w_0$ times each unnormalized shift product. The two outer sums in their pairing give denominator $(w_0 S_0)^4$. All other terms in (187)–(189) use at most three free integrations and three input factors, so their denominators divide this same fourth power. Thus the orientation mean of (190) can be stored with denominator $32(w_0 S_0)^4$. The checker reads these integers directly.

Let $v$ be the weighted mean of the 19 recorded values, with the weights $\ell_k$ of Section C.4 and $W_*=\sum|\ell_k|$. By exactness on the retained degrees and the three separate error estimates,
$$
 |v-(a_+-a_-)|\le E(\delta_0)+T_{34}
                   +W_*\{E(\delta_1)+T_{34}\}.
\tag{194}
$$
The replacement of trial inputs by rounded ones is bounded for the full expressions. We used degree decomposition only to compare the **unrounded** integrals to the **unrounded** grid means.

### 31.4. Results and checks

**NUMERICAL.** The raw grids are in `data/marked-grid.txt`. The rational check in `code/marked_check.py` gives the following values, with successive initial portions of the list of mesh sizes and their own interpolation weights. The file `data/marked-check.txt` gives the bounds for the full list.

| Number of grids | Weighted value |
|--:|--:|
| 4 | $0.00126951910740036066$ |
| 8 | $0.00126947532405778649$ |
| 12 | $0.00126947532411234405$ |
| 16 | $0.00126947532411101441$ |
| 18 | $0.00126947532411086333$ |
| 19 | $0.00126947532411087213$ |

The computed $W_*$ is below $30.253$, $T_{34}$ below $6.47\cdot10^{-14}$, $E(\delta_0)$ below $2.024\cdot10^{-12}$ and $E(\delta_1)$ below $2.283\cdot10^{-13}$. Evaluation of (194) before rounding these bounds gives at most $1.09506416\cdot10^{-11}$ and the outward interval (175).

**NUMERICAL · Direct sum check.** For $m=1,2,3$, `code/marked_scalar.py` recomputes the six separate input contractions in (190) in both orientations by scalar sums, directly evaluating rational polynomials at the physical arguments. It uses the same trial coefficients and restoration of the inverse kernels, with separate code for the site geometry, tie decisions and contractions. All 36 rational comparisons to the matrix code were equal, as recorded in `data/marked-scalar.txt`. In particular the two orientations really do give different answers. At $m=2$ the positive one gives approximately $0.00895778$ and the negative one $-0.00079512$.

**PROVED · Consequence and stress test.** In particular $a_+>a_-$. The most sensitive step in this enclosure is the use of degree 33 with just 19 grids. An extra free variable would change the bound from $\lfloor(33+4)/2\rfloor$ to $\lfloor(33+5)/2\rfloor$, and a single nonintegral simplex vertex could introduce a period. In (189) the only term needing four variables is the ordinary product inside each of the two $\mathcal D$ factors with the two outer variables. Middle integrations are distinct and shifts require no extra free argument. All the remaining cuts are order cuts by Section 31.2, **because** full panels are used for every reconstructed coordinate. Splitting the missing coordinate into half-panels as well would require a new analysis of the subdivision. This is the reason the degree estimate for the density in Section C.2 was replaced here.
