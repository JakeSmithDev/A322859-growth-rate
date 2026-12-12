### 42.4. A finite check for small slopes

**PROVED · Matrix error bound.** For $u\ge11$ use the true density itself in this paragraph, with $\eta=0$. For $1\le u\le10$ let $G$ denote a bounded piecewise polynomial trial and suppose
$$
       \|G-g\|_2\le\eta\le10^{-6},\qquad
                   .99\le\int G^2\le1.09 .
\tag{407}
$$
In either case $\delta<1/3$ by (403) or $\|g\|_2\le\sqrt{1.09}+\eta$ and $\delta^2=\|g\|_2^2-1$. Also $\|P-J_n\|\le\|P-J_n\|_F\to\delta$ by the grid approximation. In (63) we have $H+zz^\top\ge(2/3) I$ for all sufficiently large $n$. Section 10.3 with occupancy at most $0.735$ gives
$$
 \begin{pmatrix} H+zz^\top&E\\E^\top&I\end{pmatrix}
              \ge (2/3)(1-\sqrt{0.735}) I>0.09 I.
$$
Indeed $|x^\top E y|\le\sqrt{0.735}\sqrt{x^\top(H+zz^\top)x}\|y\|_2$ and twice the product of the last two factors is bounded by the sum of their squares. The squared Frobenius norm of the perturbation from identity tends to $6Q-1<6$ as in Section 15.2.

Replacing by $G$ and then coarsening as in Section 42.1 changes the matrix by trace-zero perturbations of combined Frobenius norm at most $\sqrt6\eta+o(1)$ by (26), the fixed-slope grid comparison and the six copies of each cell. Along the segment the inverse norm stays below 12 and the perturbation from identity has Frobenius norm below 3. Thus by the proof of (64) the change to the log determinant is at most $90\eta+o(1)$. The squared-density integral changes by at most $3\eta$ by Cauchy–Schwarz. The corresponding error in $\log C_{u,v}$ from (52) is therefore at most $47\eta$ in the limit. This proves the stability used in Section 42.1 without assuming the trace formula (402).

**PROVED · Input check.** Use the degree-52 trial of Section 13.5 for each primitive pair through $u=10$. Write $G_0$ for its board product. The check there gives a rational upper bound $b_0$ on the dual gap. Here are the precise operations for (407).

1. Check that the product of the three largest sums of absolute shifted cosine coefficients, one maximum over the unit panels of each factor, is at most 8. This bounds $G_0$ pointwise. Also $g\le4$ by the marginal argument of (403) for $u\ge2$ or by $A\le2$ in Section 14.1 for $(1,1)$. Hence $\|G_0-g\|_2\le\sqrt{16 b_0}$ by the proof of (62). Use the upper square-root rule of Section 15.5 to 34 decimal places.
2. Truncate each panel to degree $d$, beginning at 2, and round each retained coefficient to the nearest multiple of $10^{-16}$ with ties away from zero. For each factor bound its change in sup norm by the largest sum of absolute changes in its cosine coefficients on any panel, including discarded terms. Call these three bounds $x,y,z$ and the original three bounds $a,b,c$. Use
$$
         \eta=\overline{\sqrt{16b_0}}+xbc+(a+x)yc+(a+x)(b+y)z
$$
by telescoping. Stop at the first $d$ with $\eta<10^{-9}$. Check simultaneous reflection of the new factors by reversing the panel order and negating the odd cosine coefficients. The polynomial product is $G$. It need not match across panel ends because (407) and the norm comparisons use integrals.
3. Apply the section rules in Section 13.5 to the three **squared** factors. More explicitly, if $P_i,Q_j$ are the squared row and column factors on panels $i,j$ of $vx,uy$, add $[P_i,Q_j]/(uv)$ to score panel $j-i$ and $[Q_j,P_i]^*/(uv)$ to panel $j-i-1$. These are the two integrals on either side of the local diagonal by the substitution in Section 13.5. Multiply each score polynomial by the squared vacancy there and integrate by powers. The sum is $\int G^2$. Use the two comparisons in (407).

**PROVED · Smaller determinants.** For each of the three block types of Section 42.1 having nonzero multiplicity, use the augmented form before eliminating scores. Apply the reflection splitting of (66) to the panels of $vx,uy,s$. Their left halves have parameters $i+t/2$ for integer panel number $i$ and weights
$$
                 a_R=1/(2v),\qquad a_C=1/(2u),\qquad a_S=1/2 .
$$
The reflected stretched coordinates are $v-vx,u-uy,u-v-s$. After taking the direct entry plus the reflection sign times the reflected-column entry, multiply by the weight for its column type, exactly as in (66). This similarity multiplies the inverse bound by at most $\sqrt u\le u$. To justify using one common mesh of $m$ midpoints, take $n=2uvm$. Then the three group intervals of Section 42.1 have precisely these numbers of points per half-panel. For the finite reflection identity, values at ties may be made reflection-symmetric since only different types have nonconstant entries there. As in Section 15.4 the trace-zero change affects the log determinant by $o(1)$.

Use $W(t,s')$ for the polynomial kernel on the triangle $t<s'$ and $V(t,s')$ for the other polynomial minus $W$, locally as in (67). A change in a derived coordinate can cross a panel endpoint only at $t=s'$ inside the square, since the doubled stretched coordinates are even integers plus or minus their one variable. Select the panels using the two points of Section 15.4. The degree bound in each variable is $2d$. If $S=10^{16}$, the coefficients have denominator dividing $4uv S^3$ since $T_k(2x-1)$ is integral in the doubled variable by its recurrence, and all factors and weights are as in Section 42.1. Use the construction (67)–(70), with $N$ equal to the block's number of types times $2d+1$.

Compute $Y$ by (70), rounding each coefficient to denominator $10^{55}$ if $u=1$ and $10^{32}$ otherwise, ties upward. Start with degree $2d+150$ at $u=1$ and $2d+26$ otherwise. At $u=1$ if necessary replace 150 by 200 or 275 in that order. Otherwise replace 26 successively by $44,72,110,165$ as needed. As in Section 15.4, bound the residual through its **full** degree. Use $r,w,\nu,y$ for the sums of absolute coefficients of the residual, $W,V,Y$, respectively. Take the first proposed degree passing
$$
                   rw\le\lambda=10^{-12}/u^2 .
\tag{408}
$$
By (68)–(69), and the inverse bound $12u$ just obtained, the residual perturbation changes the log determinant by at most $24u\lambda+o(1)$ for each reflection block. Indeed the norm of the change is at most $\lambda+o(1)$, so the inverse bound holds with $24u$ throughout by the geometric inverse series. The proof there uses the separate Frobenius bounds for the two rectangular factors.

Here one can shorten the integer calculation by rounding also in the final small matrix. Its inverse has norm at most
$$
                         L=1+24u(1+\nu)wy .
\tag{409}
$$
In the notation of Section 15.4 the inverse of $I+Y_m W_m$ has norm at most $24u(1+\nu)+o(1)$ by multiplying the perturbed inverse on the right by $I+V_m$. The identity
$$
      (I+W_mY_m)^{-1}=I-W_m(I+Y_mW_m)^{-1}Y_m
$$
is checked by multiplication. With $\|Y_m\|_F\le y$ it gives (409) up to $o(1)$ on the approximating matrices. Pass to the limit using the corresponding lower bounds on the norms of images of every vector. This also proves invertibility of the limiting matrix. Its determinant is positive by the factorization in Section 15.4 and convergence.

Take the smallest nonnegative $j$ with $2N^2 L\le 10^j\lambda$. Round each small matrix entry to the nearest multiple of $10^{-j}$ with ties upward. The Frobenius error is at most $N10^{-j}$ and the inverse norm stays at most $2L$ on the segment. Thus the log determinant change is at most $\lambda$ by bounding the trace derivative by $N$ times the product of these two bounds. Compute the determinant as an integer after clearing the common denominator and divide by $10^{jN}$. Multiply the two signed-reflection determinants per block type with the multiplicities $1,u-1,v-1$, using lower and upper rational bounds at 36 decimal places before multiplying. Let this product have bounds $D_-,D_+$. The total error allowance in $\log C_{u,v}$ is
$$
                  E=47\eta+(24u+1)(u+v-1)\lambda .
\tag{410}
$$
The two reflections cancel the factor $1/2$ in the propagation of log determinant errors. Use the square-root and exponential rules of Sections 6.4 and 15.5 to bound
$$
       \sqrt{2/D_+}\exp(-\textstyle\int G^2/2-E)
       \le C_{u,v}\le
       \sqrt{2/D_-}\exp(-\textstyle\int G^2/2+E).
$$
Use square roots to 36 places and degree 36 for the exponential with its stated remainder.

**NUMERICAL · Results.** The 32 checks in `code/prefactor.py` with `data/rates.json` produced `data/prefactor.txt`. The file gives every block order, residual product bound, rounding precision, determinant lower limit and resulting interval. Here are the first six pairs, rounded outwards to seven decimal places. The distinct calculation for $(2,1)$ in Section 15 lies inside this check.

| Pair | Lower bound on $C$ | Upper bound on $C$ |
|:--:|--:|--:|
| $(2,1)$ | $1.5822730$ | $1.5822732$ |
| $(1,1)$ | $1.5894923$ | $1.5894925$ |
| $(3,1)$ | $1.6009024$ | $1.6009026$ |
| $(3,2)$ | $1.6025167$ | $1.6025169$ |
| $(4,1)$ | $1.6126064$ | $1.6126066$ |
| $(4,3)$ | $1.6138720$ | $1.6138722$ |

The additional check `code/prefactor_check.py` uses the recorded intervals. It gives the margins in `data/prefactor-check.txt` and checks the rational inequalities in the large-$u$ argument. Among all 32 pairs the smallest observed margins above and below the two exponential bounds for $C$ in (398) exceed $0.0069$ and $0.0051$, respectively.

**PROVED · Finite comparisons and conclusion.** For $1\le u\le10$ take $1\le v\le u$ omitting shared factors. Compare the lower bound just computed with the degree-36 exponential upper bound at $1/2-1/(8u)$, and the upper bound with the exponential lower bound at $1/2-1/(30u)$. These 64 rational comparisons give the strict inequalities in (398). The same checks for $4\le u\le10$ give $C_{u,v}>1.61$. For $u\ge11$ we have $C_{u,v}>\exp(1/2-1/88)>1.61$ by (398) and even the sum of the first five nonnegative series terms at $1/2-1/88$. This proves the first four positions in the ordering and the whole asserted band. Along $(u,1)$ with $u$ tending to infinity the band tends to $\sqrt e$, proving the supremum assertion.

**PROVED · Stress test.** Treating the score residue as a single common mode would lose $u-1$ copies of the row contribution and $v-1$ of the column contribution. In (402) the error would already affect the linear trace. The orthogonal splitting retains those modes, and the multiplicities enter both the determinant product and (410). A second danger is rounding a determinant whose matrix may be close to singular. The transfer of the inverse bound to the small matrix in (409) precedes the rounding step.

**NUMERICAL · Rejected cutoff.** At $(1,1)$ the first positive-reflection block failed (408) with degree 159 and 32 decimal places. The residual product was at least $1.8418\cdot10^{-10}$ against a cutoff of $10^{-12}$. See `data/prefactor-pilot.txt` for the run of `code/prefactor.py --pilot`. At degree 184 with 55 decimal places the upper bound was less than $1.10\cdot10^{-13}$ on each reflection block.
