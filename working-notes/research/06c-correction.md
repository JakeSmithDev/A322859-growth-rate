### 6.7. Twice the precision from the same four polynomials

**PROVED · An integral correction.** Keep the hypotheses of Section 6.6 for (21b). The identity (21a) contains the first-order error in the corner evaluation. Each term with a logarithmic derivative is already multiplied by a residual. Thus even a first-order approximation to the derivative ratio suffices. We can form that approximation from polynomials already used to test the residual.

Use the four polynomials $P=A,B_0,L,M$ of Section 6.4. Denote the four residuals on the unit panels by
$$
 e_A(u)=r(u),\quad e_B(u)=t(u/2),\quad
 e_L(u)=z(u-1),\quad e_M(u)=z(u).
$$
In subscripts write $B$ for $B_0$. Let $Y_P$ be the polynomial multiplying $P$ in the corresponding check of Section 6.4, so that $P Y_P=1+e_P$. In the same order put
$$
 W_A(u)=u,\quad W_B(u)=u-1,\quad W_L(u)=2u-3,\quad W_M(u)=u .
$$
Define the rational correction
$$
 \Delta=e_A(1)+e_B(0)-\int_0^1 e_A
       -\sum_P\int_0^1 W_P P'Y_P e_P .
\tag{21c}
$$
Then
$$
\begin{aligned}
 -67\epsilon^2 &\le V-\log w-\Delta\le 7\epsilon^2,\\
 |\rho-w(1+\Delta)|&\le160\epsilon^2.
\end{aligned}
\tag{21d}
$$

**PROVED · Derivation.** In (21a), $t(1)=e_B(0)$ by column reflection and $m-1=\int e_A$. For the column integral set $y=u/2$ and $y=1-u/2$ on the two halves. The derivative contributes $2$ or $-2$ times $B_0'/B_0$, with an absolute Jacobian $1/2$. The two weights sum to $u/2-(1-u/2)=u-1$. For the two outer score panels set $s=u-1$ and $s=2-u$. The weights sum to $(u-1)-(2-u)=2u-3$. The row and middle panel need no substitution. Thus the right side of (21a) is (21c) with $P'Y_P$ replaced by $P'/P$. Since $P'Y_P=(P'/P)(1+e_P)$, the resulting difference is exactly
$$
       D-\log w-\Delta=\sum_P\int_0^1 W_P(P'/P)e_P^2 .
$$
Undoing the substitutions bounds its absolute value by
$$
 \epsilon^2\left(\int_0^1 x\,dx+2\int_0^1 y\,dy+
                          2\int_{-1}^2 |s|\,ds\right)
 =\tfrac{13}2\epsilon^2 .
$$
Use $0\le D-V\le60\epsilon^2$ to obtain the first line of (21d). Write $v=V-\log w$. By (21b), $|v|\le11\epsilon<11/100$. Summing the absolute exponential tail from the second term gives
$$
 |e^v-1-v|\le\frac{|v|^2}{2(1-|v|)}\le 68\epsilon^2.
$$
With $w<1$, adding $67\epsilon^2$ proves the second line with room to spare. No numerical logarithm is needed to bound $\rho$.

**PROVED · Exact implementation.** Put $N=2S^3(2d+1)!$. With integers representing $P$ at denominator $S$ and $Y_P$ at denominator $N/S$, the residual numerator is their product minus $N$. Each integrand in the sum in (21c) has denominator $N^2$ and degree at most $1+(d-1)+(2d+1)+(3d+1)=6d+2$. Integrate powers $u^j$ with weights $1/(j+1)$. These are full polynomial products. Retaining only the first $d$ coefficients could discard part of the correction.

**NUMERICAL · Reproduction and stress test.** The command `python code/edge.py --corrected --places 256` gave $160\epsilon^2<1.82\cdot10^{-266}$ for the same degree-160 trial. The endpoints for each answer agree on rounding to 256 places. See `data/edge-corrected.txt`. A separate polynomial implementation in `code/high_check.py` gave exactly the same two rational endpoints for $\rho$ before printing and overlapping log intervals, recorded in `data/double160-check.txt`.

The reflected weights in (21c) are sensitive to signs. The test `python code/correction_test.py` truncates to degree 32, fixes the joins and perturbs one of the four factors at a time by changing a cosine coefficient by $10^{-10}$. For a score factor the opposite change at degree zero keeps the endpoints fixed. Changes of $A,B_0$ produced corrections of magnitude above $7\cdot10^{-11}$. Changes of $L,M$ left $w$ fixed and both corrections were below $5\cdot10^{-20}$ in magnitude. All corrected intervals for $\rho$ had width below $5\cdot10^{-17}$ and contained the original tighter interval. See `data/correction-test.txt`.

**PROVED · Why the last two cases matter.** When $w$ stays fixed, (21d) forces $\Delta$ to stay within $67\epsilon^2$ of the fixed $V-\log w$. Its individual terms may be linear in the perturbation. A test only at the high-precision trial would give much less information about this cancellation.
