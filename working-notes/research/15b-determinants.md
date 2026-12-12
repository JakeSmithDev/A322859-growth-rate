### 15.4. Four finite polynomial calculations

**PROVED.** In any one block let $d=6$ or $4$ be its number of types, and let $b$ be twice the trial polynomial degree. Each entry of (66) is a polynomial of degree at most $b$ in each of $t,u$ separately on each of the two triangles $t<u$ and $t>u$. In fact each doubled coordinate $2x,2(2y),2s$ in its own half-panel is an even integer plus or minus its parameter. In a direct row-column kernel compute $s=2y-x$, in a row-score kernel compute $2y=s+x$, and in a column-score kernel compute $x=2y-s$. A required endpoint of a panel occurs when one of those derived doubled quantities hits an even integer. For $0<t,u<1$ this is possible only on $t=u$, since $0<t+u<2$ and $|t-u|<1$. Thus each triangle has fixed polynomial choices, determined by evaluating the inequalities at $(1/4,3/4)$ or $(3/4,1/4)$. Each variable enters at most two of the three factors in $G$, giving the degree bound.

Extend the polynomial on the first triangle to the entire square and call it $W(t,u)$. Call the difference between the second polynomial and this extension $V(t,u)$, using $V$ locally for a matrix kernel. Use the first polynomial at ties. This tie change concerns only different types since all diagonal-type entries are constant. It has zero trace and Frobenius norm $O(m^{-1/2})$, so the log determinant effect tends to zero by Section 15.2. Thus the matrix of interest is
$$
 I+V_m+U_m W_m,\qquad
 (V_m)_{pq}=m^{-1}{\bf1}_{q<p}V(t_p,t_q).
\tag{67}
$$
Here $N=d(b+1)$, $U(t)$ is the $d$ by $N$ block row $(I,tI,\ldots,t^b I)$, and $W(t,u)=U(t)B(u)$, where $B(u)$ stacks its matrix coefficients in powers of $t$. The block rows of $U_m$ are $U(t_p)/\sqrt m$ and the block columns of $W_m$ are $B(t_q)/\sqrt m$. All normalizations are chosen so that their product has entries scaled by $1/m$.

Take any $d$ by $N$ polynomial $Y(t)$ and form the polynomial residual
$$
 R(t)=Y(t)+\int_0^t V(t,u)Y(u)\,du-U(t).
\tag{68}
$$
Let $r$ be the sum of the absolute values of **all** coefficients of $R$, and let $w$ be the same sum for $B$. These bound the suprema of the respective Frobenius norms because every monomial is at most one in absolute value. With $Y_m$ formed like $U_m$, put $R_m=(I+V_m)Y_m-U_m$. Then
$$
 \|R_m\|_F\le r+o(1),\qquad\|W_m\|_F\le w.
$$
Indeed in each $p$ block the midpoint sum up to $q<p$ differs from the integral up to $t_p$ by $O(1/m)$ before division by $\sqrt m$. The fixed polynomial integrand has bounded first derivative, and the extra final half-cell has length $1/(2m)$. Squaring, summing over $p$ and taking a square root gives the first inequality. The second follows directly from the definition.

Suppose $rw\le\lambda$, where $\lambda$ will be $10^{-17}$ or $10^{-23}$. Add $R_m W_m$ to (67). Before adding it the inverse norm is bounded by $5\sqrt2+o(1)$ by Sections 15.2–15.3. Along the addition segment the norm of the inverse stays below 8 for large $m$ since the added operator norm is at most $\lambda+o(1)$. The determinant of each starting block is positive for large $m$. Before the small tie perturbation it is similar to a positive definite block by (63) and the small perturbation estimate, and the determinant cannot change sign on this short segment. The derivative of the log determinant in absolute value is at most
$$
 |\operatorname{tr}(A^{-1}R_m W_m)|
 \le \|A^{-1}\|\|R_m\|_F\|W_m\|_F
 \le8\lambda+o(1)
$$
for the current matrix $A$. This bound uses only two rectangular matrices with bounded Frobenius norms. The new matrix factors as
$$
 (I+V_m)(I+Y_m W_m).
$$
The first determinant is 1 by strict block triangularity of $V_m$. By the block elimination identity of Section 11.2, the second is $\det(I_N+W_mY_m)$, tending to
$$
 D_{\rm small}=\det\left(I_N+\int_0^1 B(u)Y(u)\,du\right).
\tag{69}
$$
This is entrywise midpoint convergence of a fixed polynomial matrix followed by a finite polynomial in the entries. Our arithmetic checks that each of the four values of (69) is positive. The accumulated log determinant error is at most $32\lambda+o(1)$.

**PROVED · Constructing and checking the residual.** Write $V(t,u)=\sum V_{ab}t^a u^b$ with the indices $a,b$ local to this sum. Write $Y(t)=\sum_{k=0}^D Y_k t^k$. In the coefficient at degree $l$ of (68) the integral contributes
$$
 \sum_{a+b+1+k=l} V_{ab}Y_k/(l-a).
\tag{70}
$$
This follows by integrating $u^{b+k}$ between 0 and $t$. Only $k<l$ occurs. Starting with degree zero, take the coefficient of $U$ minus (70) and round each entry to the nearest multiple of $10^{-80}$, with ties rounded upward. Use $D=92$ or $130$ respectively. The order of additions is immaterial since all quantities before rounding are rational. The verifier then substitutes this entire $Y$ back into (68), checking the residual through degree $D+\max(a+b+1)$ over nonzero coefficients of $V$. This last check is necessary because truncating the recurrence at $D$ does not bound the higher coefficients.

The kernel coefficient arrays are obtained just by polynomial multiplication in (65)–(66). If the input denominator is $d_0$, a common denominator is $8d_0^3$. Indeed each factor is a sum of Chebyshev polynomials at an integer affine form, divided by $d_0$, and the remaining factors divide 8. Multiplying by the least common multiple of the integers from 1 through the residual degree supplies the divisors of (70). For (69), integrate each product $u^j u^k$ with weight $1/(j+k+1)$, clearing the denominators with the least common multiple through $D+b+1$ where $b$ again denotes twice the trial degree. The code uses the integer matrix operations of `python-flint`. All residual sums and determinant comparisons are exact. In particular the rounding in the construction is not a floating-point error model.

### 15.5. Total error

**PROVED.** Let $D_*$ be the product of the four values of (69) for the trial. Equations (52), (62), (64) and (67)–(69) give
$$
 \left|\log C-\frac{\log 2-\log D_*-\int G^2}{2}\right|
 \le \frac{15\sqrt6+3}{2}\eta+16\lambda .
\tag{71}
$$
In the first run this is below $4\cdot10^{-11}$. In the refined run it is below $3\cdot10^{-19}$. The program encloses each positive small determinant outward at 44 decimal places and multiplies the resulting intervals. For a positive rational $a$ the integer square root of $\lfloor10^{82}a\rfloor$ divided by $10^{41}$ gives a lower bound on $\sqrt a$ within $10^{-41}$, by the two consecutive integer squares. Apply this to the endpoints for $2/D_*$. Multiply by the exponential of $-\int G^2/2$ shifted down or up by the allowed log error, using the tail bound of Section 6.4. No asymptotic error term from finite $n$ is being estimated numerically. All such terms have already tended to zero in (71).

**NUMERICAL · Determinant outputs.** The complete logs of `code/fredholm.py` and its `--deep` run are `data/fredholm.txt` and `data/fredholm-deep.txt`. Here are the component determinants in the second run, rounded down. Both rational residual checks passed in all four components.

| Pair coordinates | Reflection sign | Order in (69) | Determinant |
|:---|:---:|---:|---:|
| Sum | $+$ | 318 | $0.9099803340278420082613$ |
| Sum | $-$ | 318 | $0.5931080299067134128555$ |
| Difference | $+$ | 212 | $0.5860666101039465929319$ |
| Difference | $-$ | 212 | $0.9180028524436165275516$ |

The first run gives $1.58227309525556<C<1.58227309538215$. The refined calculation gives
$$
 1.582273095318854536089736
      \le C\le
 1.582273095318854537039101 .
$$

**PROVED · Stress test.** A small Frobenius error by itself does not control determinants of increasing order. A perturbation $I/n$ has norm $1/\sqrt n$ in Frobenius norm, yet $\det(I+I/n)\to e$ as follows by bounding $n\log(1+1/n)$ between $n/(n+1)$ and 1. In (64) the trace is exactly zero. In (68)–(69) the two separate rectangular factors give a dimension-independent trace bound. This also explains why the tie convention changes only different types, and why we check the entire residual after truncating (70).
