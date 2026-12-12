### 38.3. A strict comparison on the scale of one changed value

**PROVED · Eventual exact maximum.** For all sufficiently large $k$ the only maximizing sets for $F(S)F(S^c)$ are $S_0$ and $S_0^c$. More precisely, for some fixed $c>0$ all other sets satisfy
$$
                   F(S)F(S^c)\le a(k)^2 e^{-c/k}.
\tag{283}
$$
There is no effective starting size here. We use one additional finite rational inequality, checked below. No part of (275)–(276) requires this stricter result.

We will work on an arbitrary sequence with $m=|S\triangle S_0|>0$ and $m=o(k)$. Put $\eta=m/k$. The goal is a log loss at least a fixed positive multiple of $\eta$. This suffices. If (283) failed for every $c$ at arbitrarily large sizes, take an increasing sequence with log ratios greater than $-1/(lk)$ at its $l$-th size. By (275) the ratios tend to one. After possibly swapping the two sets, (276) gives $0<m=o(k)$, contradicting the stated loss since $m\ge1$.

**PROVED · A common grid.** Write $A_0=S_0$ for the set of even values in this subsection. Compare two perturbed sets, the first $S$ and the second $S^c-1=\{j-1:j\in S^c\}$. A common translation of all the values does not affect $F$. Relative to $A_0$ the changes of their indicators are
$$
 e_j={\bf1}_{j\in S}-{\bf1}_{j\in S_0},\qquad
 e_j^+=e_j,\qquad e_j^-=-e_{j+1},
\tag{284}
$$
using zero extensions for $e$. The column universe is now $-1\le j\le2k-1$. All scores are still in $[-k,2k)$. This translation turns the sum of the two perturbations into a difference at adjacent indices.

Use superscript $0$ for the exact optimizer of the $k$-row even set, with row factors $A_i^0$, vacancy factors $h_s^0$ and values $B^0_j$ extended to the whole column universe by
$$
     (B^0_j)^{-1}=\frac1k\sum_i A_i^0 h_{j-i}^0,\qquad
     p^0_{ij}=k^{-1} A_i^0 B^0_j h^0_{j-i}.
\tag{285}
$$
Thus all columns sum to one, even the extensions. Row and score sums always concern only the selected columns. Here and below $p^0$ is specific to this comparison. Set $y'_j=(j+1)/(2k)$, $s'_r=(r+1/2)/k$. We have a choice of gauge with
$$
        \log B^0_j=b(y'_j)+O(k^{-2}),\qquad
        k p^0_{ij}=g_*(x_i,y'_j)+O(k^{-1}).
\tag{286}
$$
Indeed $2y'_j-x_i=s'_{j-i}$. Equations (79)–(80) and the final sup correction there give
$$
 A_i^0=A(x_i)(1+\lambda\chi_i U_e(x_i))+O(k^{-2}),\qquad
 h_s^0=H(s'_s)(1-\lambda\chi_s Y_e(s'_s))+O(k^{-2})
$$
with $e=(-1)^k$, $|\lambda|=1/(4k)$ and alternating $\chi$. These are the estimates on the original size $k$ board. They apply also to unused labels as the grid vacancy formula in (79) includes them. In the reciprocal in (285) the leading term is $1/B(y'_j)+O(k^{-2})$ by midpoint integration. The two first-order terms have alternating signs in $i$, and their coefficients before the factor $\lambda$ have bounded variation uniformly by Section 16. Pairing neighbors gives $O(1/k)$ for each such average before that factor. The product of the two perturbations is $O(k^{-2})$. This proves (286), including the extra endpoint columns.

**PROVED · Cost of changing the selected columns.** Evaluate the two discrete objectives $\mathcal J^\pm$ as in Section 37.2 using the common trial (285) at increment zero. Put
$$
 \lambda_s^\pm=\sum_{j-i=s} e_j^\pm p^0_{ij},
 \qquad
 T_i^\pm=\sum_j e_j^\pm p^0_{ij}.
$$
Both errors are $O(\eta)$ and $\sum_s\lambda_s^\pm=0$ by the extended column equation. Each new $1+c_s$ is the old one times $1+\lambda_s^\pm$. Thus, writing $V_k$ for the optimal grid value of Section 7.3,
$$
 \begin{aligned}
 \mathcal J^+(0)+\mathcal J^-(0)-2k V_k
   ={}&-\sum_j e_j(\log B^0_j-\log B^0_{j-1})\\
      &-\left(\tfrac12+O(\eta)\right)
             \sum_s\{(\lambda_s^+)^2+(\lambda_s^-)^2\}.
 \end{aligned}
\tag{287}
$$
Here the sum with $e_j$ is only over $0\le j<2k$. The remainder follows by summing $\log(1+z)=z-z^2/2+O(|z|^3)$.

Define the signed measure $\mu=\sum_j e_j\,\delta_{y'_j}$, where $\delta_t$ in this expression is a unit point mass. It has total mass zero and total variation $m$. Write
$$
 N(t)=\mu([0,t]),\qquad
 f(s)=\int g_*(2t-s,t)\,d\mu(t)
$$
with zero extension off the board, including the values on the board boundary when the first coordinate is 0 or 1. The function $N$ is integer-valued. By (286), the first line of (287) equals
$$
              \frac1{2k}\int_0^1 b''(t)N(t)\,dt+O(m/k^2).
$$
Indeed the first difference of $b$ is $b'(y'_j)/(2k)+O(k^{-2})$ by bounded piecewise second derivatives and continuity of the first. Summing $b'(y'_j)=b'(1)-\int_{y'_j}^1 b''$ with the signed weights gives the formula.

Also $k\lambda_s^+=f(s'_s)+O(m/k)$ and $k\lambda_s^-=-f(s'_{s+1})+O(m/k)$ by (286). The indicator of an admissible row is exact, since $2y'_j-s'_s=(j-s+1/2)/k$. Each term of $f$ has bounded sup norm and variation, independently of $t$, by Lipschitz continuity on the board and at most two boundary jumps. Thus $f^2$ has sup norm and variation $O(m^2)$ by factoring differences. Replacing the sample sums with weight $1/k$ by integrals costs $O(m^2/k)$, by multiplying each interval variation by its length and summing, with the same bound for one shifted endpoint. The uniform errors in $k\lambda_s^\pm$ cost the same by factoring differences of squares. Since $m^2/k^2=o(\eta)$,
$$
 \mathcal J^+(0)+\mathcal J^-(0)-2kV_k
 =
  \frac1k\left\{\tfrac12\int_0^1 b''N-(1+O(\eta))\int_{-1}^2 f^2\right\}
     +o(\eta).
\tag{288}
$$
Taking a minimum in each of the two duals can only decrease the left side.

### 38.4. An inequality from the two outer score intervals

**PROVED · Comparison.** With the preceding $f,N$ we have
$$
      \int_{-1}^2 f^2\ge
       \int_0^1\left(\tfrac12 |b''(t)|+\tfrac15\right)N(t)^2\,dt .
\tag{289}
$$
In particular (288) is at most $o(\eta)$. Indeed $|N|\le N^2$ for integer $N$ and $|b''|$ is bounded, so the positive margin in (289) absorbs the relative $O(\eta)$ error for all sufficiently small $\eta$. This use of integer changes is essential in this estimate.

To prove (289), set $G(t)=g_*(1,t)$ and, for $0\le y\le t\le1/2$,
$$
 K(t,y)=\partial_y g_*(1+2y-2t,y)
    = H(2t-1)\big(2 A'(x)B(y)+A(x)B'(y)\big),\qquad x=1+2y-2t .
$$
The derivative is along the indicated line of constant score. For almost every $0<t<1/2$,
$$
           f(2t-1)=G(t)N(t)-\int_0^t K(t,y)N(y)\,dy.
$$
Indeed the included atoms have $0\le y\le t$. For each such atom subtract the integral of $K$ from $y$ to $t$ from $G(t)$ and sum. For the other outer interval reflect both board coordinates, sending the score to $1-s$. Under $y\mapsto1-y$ the new cumulative mass is $-N(1-y)$ away from jumps. All integrals over the middle score interval are nonnegative in the square estimate and may be dropped.

Let $w(t)=1+4(2t)^6$. The scalar inequality needed on $0\le t\le1/2$ is
$$
 \begin{aligned}
   2G(t)^2-\tfrac12|b''(t)|-
       \frac2{w(t)}\bigg\{&
          G(t)\int_0^t |K(t,y)| w(y)\,dy\\[-2pt]
          &+\int_t^{1/2}G(u)|K(u,t)|w(u)\,du\bigg\}>\tfrac15 .
 \end{aligned}
\tag{290}
$$
At an endpoint use the one-sided value. In twice the integral of the square of the expression for $f(2t-1)$ drop the square of the integral term. The absolute cross term is bounded by integrating $4G(t)|K(t,y)|\,|N(t)N(y)|$. Apply
$$
 2|N(t)N(y)|\le N(t)^2 w(y)/w(t)+N(y)^2 w(t)/w(y)
$$
from nonnegativity of the corresponding square. Collecting the coefficient of $N(t)^2$ gives the two integrals in (290). This proves the left-half bound by the change of variables $s=2t-1$, and the reflected bound gives the rest of (289).

**PROVED · Transfer of the second derivative.** For verification of (290) use the trial polynomials of Section 21.3 in their original gauge. On the unit interval let $\beta(z)=B(z/2)$, $L(z)=H(z-1)$, $M(z)=H(z)$ and use subscripts 0 for trial functions. Section 21.3 gives errors of at most $10^{-15}$ in value and $10^{-12}$ in first derivatives. We show that for $0\le t\le1/2$ with $z=2t$
$$
 \left| b''(t)-
   4\,\frac{\beta_0(z)\beta_0''(z)-(\beta_0'(z))^2}{\beta_0(z)^2}
       \right| <10^{-8}.
\tag{291}
$$
Let $C(z)=\int_0^1 A(x)H(z-x)\,dx=1/\beta(z)$ and $C_0$ the corresponding convolution of trials. The two pieces split at $x=z$. Differentiating gives
$$
 \begin{aligned}
 C_0'&=\int_0^1 A_0(x)H_0'(z-x)\,dx+J A_0(z),\\
 C_0''&= A_0(0)M_0'(z)-A_0(1)L_0'(z)
           +\int_0^1 A_0'(x)H_0'(z-x)\,dx+J A_0'(z)
 \end{aligned}
$$
where $J=M_0(0)-L_0(1)$ and $H_0'$ uses the separate panels. The second formula follows by changing variables to $z-x$ in the first integral before differentiating. The same formulas hold for the true factors with $J=0$. Since $|J|\le2\cdot10^{-15}$ and all factors and first derivatives are bounded by 2, each value or derivative difference through order two for $C,C_0$ is bounded by $2\cdot10^{-11}$. Both functions are at least $1/2$ since $C=1/\beta$, $\beta<1.89$, and their first and second derivatives are bounded by 5 and 13, respectively, by the formulas. For $P=C,C_0$ use $(\log P)''=P''/P-(P'/P)^2$. The first quotient changes by at most $(2+4\cdot13)2\cdot10^{-11}$, the second squared quotient by at most $20(2+4\cdot5)2\cdot10^{-11}$. To keep sufficient precision in this bound, use the following sharper estimates.

From Section 21.3 all first derivatives here are bounded by $1.01$ and $A,A_0\le1.06$. Thus $|C'|,|C_0'|\le1.08$, $|C''|,|C_0''|\le3.2$. The two errors in the log second derivative now total at most
$$
        (2+4\cdot3.2+4.32(2+4\cdot1.08))2\cdot10^{-11}.
$$
The trial residual $r=\beta_0 C_0-1$ has all degree-256 Bernstein coefficients bounded by $4\cdot10^{-22}$. Differentiating twice bounds $|r'|,|r''|$ by $512$ and $4\cdot256\cdot255$ times this number respectively. Thus $|(\log(1+r))''|<2\cdot10^{-16}$ by the same quotient formula. Since $\log\beta=-\log C$ and $\log\beta_0=\log(1+r)-\log C_0$, multiplying the total error bound by 4 gives (291).

**NUMERICAL · Rational inequalities.** The verification in `code/outer_check.py` uses `data/refined.json`. Its output in `data/outer-check.txt` gives these lower bounds on the entire left side of (290), rounded down. The last subdivision also gives $|b''|\le2.891$.

| Pieces per half | Lower bound |
|--:|--:|
| 64 | 0.173049 |
| 128 | 0.284477 |
| 256 | 0.339636 |

**PROVED · Checking the arithmetic.** Divide $[0,1/2]$ into $p$ equal pieces and use indices $0\le i,j<p$ for $t,y$. All trial values and first derivatives are bounded on their unit panels by restricting to the corresponding subintervals of length $1/p$ and using the Bernstein formula of Section 6.4 at the polynomial's own degree. Explicitly for ordinary coefficients $a_l$ of degree $d$ on the unit interval, the coefficient of $z^h$ after the substitution $(i+z)/p$ is $\sum_{l\ge h} a_l\binom lh i^{l-h}p^{-l}$. The Bernstein coefficient at index $r$ is obtained by summing these over $h\le r$ with factors $\binom rh/\binom dh$. Common denominators use $p^d d!$ times the old denominator. Enlarge all value and first derivative ranges by $10^{-12}$, covering the transfer errors. Bound $\beta_0''$ as a polynomial with no transfer. Use the enlarged factors containing the trials in the quotient of (291) and add $10^{-8}$.

In a square with $j\le i$, $x=1+2y-2t$ for the portion in the triangle lies in the union of pieces $p+j-i-1,p+j-i$ of the unit interval, omitting the latter when it equals $p$. Take the range over this union in $K$. In each integral use the upper bound on the nonnegative integrand times $1/(2p)$, charging the whole diagonal square for each integral. Use the upper and lower endpoint values of the increasing $w$ as needed. Products use the four combinations of endpoints. The script rounds outward in units of $10^{-12}$ and uses rational division in the final comparison. These rules bound (290) throughout the triangle and prove (289).

### 38.5. Cancellation of the changes to the fitted factors

**PROVED.** Write $p^\pm$ for the new optimal entries, extended by (285) with the corresponding new factors. We need two bounds. On the entire column universe
$$
       \max_{ij} k|p^\pm_{ij}-p^0_{ij}|=O(\eta).
\tag{292}
$$
On the baseline grid there is the stronger cancellation
$$
 \frac1{k^2}\sum_{i=0}^{k-1}\sum_{j\in A_0}
            k|p^+_{ij}+p^-_{ij}-2p^0_{ij}|=o(\eta).
\tag{293}
$$

For (292), at the trial (285) the new reduced entries are $p^0_{ij}/(1+\lambda^\pm_{j-i})$. The trial marginal errors are $O(\eta)$ by the estimates before (287), including the row change $T_i^\pm$. The Hessian bounds and contraction of (268) use only common positive bounds on $k p$ and incidence injectivity. Hence the corrections to the selected log factors are $O(\eta)$ in sup norm. So is the vacancy change by its reciprocal formula. This also changes the log of every inactive column factor by $O(\eta)$ using (285). This proves (292). Choose a gauge in each case so that the log increments on the rows and on the **baseline** columns have equal sums. A shift and its negative of size $O(\eta)$ suffice.

For (293) denote the Euclidean norm divided by $\sqrt k$ on index lists by $\|\cdot\|_{\rm av}$. The two forcing terms in the linearized equations satisfy
$$
 \|T^++T^-\|_{\rm av}+\|\lambda^++\lambda^-\|_{\rm av}=o(\eta).
\tag{294}
$$
Indeed $p^0_{ij}-p^0_{i,j-1}=O(k^{-2})$ by (286) and Lipschitz continuity. The first bound therefore holds even in sup norm with error $O(m/k^2)$ by (284). For a given change at $j$, compare the two adjacent columns indexed by their scores. The entries for the same score have row indices differing by one. Their difference on the overlap is again $O(k^{-2})$, and there are just two unmatched endpoints of size $O(1/k)$. The norm $\|\cdot\|_{\rm av}$ of this column difference is $O(k^{-3/2})$. Summing over $m$ changes proves (294).

Let $w^\pm=(u^\pm,v^\pm)$ be the log increments restricted to the baseline grid, and let $R,M$ be (268) at its optimum. With $v_j^\pm$ defined on the other columns as well by extension, Taylor expansion gives
$$
 \frac{p^\pm_{ij}}{p^0_{ij}}-1
  =u_i^\pm+v_j^\pm-\lambda^\pm_{j-i}
               -(R^\top w^\pm)_{j-i}+O(\eta^2).
\tag{295}
$$
In fact the reciprocal vacancy relative to its old value is
$1+\lambda_s^\pm+(R^\top w^\pm)_s+O(\eta^2)$, by expanding the log factors in each term of the section sum. Using the old selection for the linear term costs at most $m$ terms of size $O(\eta/k)$ per section. Inverting and multiplying by the two factor ratios gives (295).

Multiply (295) by $p^0_{ij}$ and sum over old columns for a row, or over rows for an old column. For a row the sum of the entry differences over old columns is $-T_i^\pm+O(\eta^2)$ by (292) and the new row normalization. For a column it is exactly zero, including a column that has become inactive. Collecting terms gives
$$
            Mw^\pm=R\lambda^\pm-\binom{T^\pm}{0}+O_\infty(\eta^2).
$$
The sum $w^++w^-$ belongs to the equal-sums subspace of the old board. By the lower eigenvalue bound of (268), the bounded norm of $R$ and (294), its average norm is $o(\eta)$. In averaging (295) on the old grid, each score occurs at most $k$ times. Thus the mean absolute value there of any score vector is bounded by $\sqrt3$ times its average norm by Cauchy–Schwarz. The corresponding row and column bounds follow directly. Adding the two instances of (295) and using bounded $k p^0_{ij}$ proves (293).

### 38.6. Which determinant terms have a strict loss?

**PROVED · Log series and a uniform tail comparison.** Write $C^0,C^\pm$ for the three finite counting factors of (270), and write
$$
 B=\begin{pmatrix}0&p\\p^\top&0\end{pmatrix}+zz^\top-RR^\top
$$
for each corresponding optimal board, with $R$ its row and column incidence matrix with scores. We show that for an absolute $c_1>0$,
$$
             \log C^++\log C^--2\log C^0
                    \le -c_1\eta+o(\eta).
\tag{296}
$$
All these matrices have a uniform gap $\|B\|\le b_1<1$. The lower spectral bound for $I+B$ was proved in (268) on $z^\perp$, and on $z$ it is the identity. For the upper bound write $w=({\bf1},{\bf1})/\sqrt{2k}$. Before subtracting $RR^\top$, $B$ has eigenvalue 1 on $w$, zero on $z$ and norm at most $b<1$ on their common orthogonal complement by (33). Moreover
$$
               \|R^\top w\|_2^2=\frac2k\sum_s f_s^2\ge\frac23,
$$
since the $3k$ score sums $f_s$ total $k$. If a unit test vector's squared distance from the span of $w$ is at least $\epsilon$, the upper bound for its quadratic form is $1-(1-b)\epsilon$. Otherwise its image under $R^\top$ has norm at least $\sqrt{(1-\epsilon)2/3}-\|R\|\sqrt\epsilon$. This is bounded away from zero for fixed small enough $\epsilon$ since $\|R\|$ is uniformly bounded. Subtraction gives the required gap.

Consequently (270) has the expansion
$$
 \log C_S=-\tfrac12\|p\|_F^2+\tfrac12\log 2
           +\sum_{r\ge1}\frac{(-1)^r}{2r}\operatorname{tr}(B^r).
\tag{297}
$$
To compare two series, align their common columns and match the remaining columns in arbitrary order. Every entry of $B$ is $O(1/k)$. Corresponding entries differ by $O(\eta/k)$ except in the $O(m)$ matrix rows or columns belonging to changed column indices. Indeed a physical row incidence list has at most $m$ changed membership tests, each of size $O(1/k)$, with common entries changing by $O(\eta/k)$ by (292). A retained column incidence list has no membership changes. Taking an inner product of any two such lists therefore costs $O(\eta/k)$ in the difference. The entrywise absolute sum of the matrix difference is $O(m)$. In a telescoped difference of traces of order $r\ge3$, the remaining $r-1$ factors in cyclic order give a matrix with entries $O(b_1^{r-3}/k)$. Use a row and a column of norm $O(1/\sqrt k)$ at the ends and operator norms between. Thus the difference of the tails after order $r_0\ge2$ in (297) is bounded by $K b_1^{r_0-2}\eta$ by the geometric series. This bound with a common constant applies to the two changed boards against two copies of the old board.

**PROVED · Fixed products.** The first trace is $1-2\|p\|_F^2$ by the definitions of $z,R$. Thus the expressions outside the traces with $r\ge2$ involve only constants and the cell sum $\|p\|_F^2$.

For $r\ge2$ expand a trace as a sum over a cycle of $r$ vertices, each independently a row or a selected column. At each edge choose one of three terms.

* The off-diagonal $p$ terms join opposite types and have weight $p_{ij}$.
* The term from $zz^\top$ has a constant signed weight $1/(2k)$.
* The term from $-RR^\top$ introduces a new score vertex and two incidence edges, with an overall minus sign. A row $i$ and score $s$ use $p_{i,i+s}$ with selector $\mathbf1_{i+s\ {\rm selected}}$. A column $j$ and score $s$ use $p_{j-s,j}$ with the fixed test $0\le j-s<k$.

All column vertices use one selector at that vertex. A row-score edge also requires $-1\le i+s\le 2k-1$, understood in the selector. Thus if the enlarged cycle has $d$ vertices it has $d$ edge factors, each bounded by $K/k$. Equivalently use $d$ sums with weight $1/k$ and $d$ bounded factors. The separate sum of squares uses two independent indices and two factors, with one column selector. The selectors in a product have arguments of the form $j$ at column vertices and $i+s$ at row-score edges. Any two such arguments have rank two since the formal indices are separate. In particular a row-score edge cannot be repeated formally. The only cycle with two edges after subdivision has no score vertex, because $r\ge2$. A term with two specified different selectors restricted to the changed set of at most $m$ arguments costs $O(m^2/k^2)=O(\eta^2)$ in the normalized sum. This follows by fixing all but two pivot indices, for which at most $m^2$ solutions are possible. One restricted selector likewise costs $O(\eta)$.

For every fixed product expand the selectors as old indicators plus $e_j^\pm$, and the entries as old $p^0$ plus their changes, with the extensions in (285) for unselected columns. The estimates just proved and (292) bound all terms with at least two changes by $O(\eta^2)$. The constants can depend on the product since the series tail has already been treated. For one changed entry with all old selectors, add the terms for the two boards. Its cell uses an old even column. For any specified cell there are at most $O(k^{d-2})$ assignments to all indices, since its two endpoints determine the cell and conversely. This holds also on incidence edges. Thus (293) bounds each such paired contribution by $o(\eta)$.

**PROVED · A single changed selector.** Consider first any product in which the row-score edges form a proper subset of the enlarged cycle. Their graph is a union of paths and isolated vertices. The parity forms $i+s$ on the paths are independent over the two-element field. Indeed in a sum giving zero, a leaf index forces the coefficient of its only incident edge to vanish, and induction removes all edges. The parity forms for column vertices are independent of these and each other. This argument also covers the separate sum of squares. Fix one selector argument at $j$. With all others still required even, the contribution with this selector removed and its argument fixed is
$$
                         k^{-1}\{A_*(j/k)+o(1)\}
\tag{298}
$$
uniformly for $-1\le j\le 2k-1$, with a Lipschitz coefficient function $A_*$ for the given product and choice of selector. In particular the leading coefficient is the same for even and odd $j$.

To verify (298), eliminate the marked column index if the selector is at a vertex. If the selector is on a row-score edge, eliminate the score index by $s=j-i$. The score is then automatically in $[-k,2k)$ by the range of $j,i$. The marked column membership need no longer be tested. All remaining parity constraints have the same independent rank for both parities of $j$, by the independence just proved, so the proportion of admissible residue assignments is $2^{-b}$ for $b$ remaining selectors. This follows by solving for $b$ pivot bits for each choice of the other bits. Replace the scaled factors $kp^0$ by $g_*$ using (286) and moving scaled arguments by $O(1/k)$ to the unshifted continuum coordinates. At the two outside edges of the universe use coordinate clipping to $[0,1]$ for these continuous functions. Keep the membership inequalities separately. Each remaining moving boundary has a nonzero coefficient on an uneliminated variable. For another row-score test this follows from independence of its argument from the marked one. For a column-score test $0\le j'-s'<k$ either its score or its column remains free, since only one index has been eliminated. Other boundaries are just coordinate bounds. Thus slicing in a free variable as in Section 11 gives boundary volume $O(1/k)$ uniformly in the marked value. This estimate includes the effect of changing half-open endpoints by $1/k$. On the rest the factors are uniformly Lipschitz. For each allowed parity choice take midpoint boxes of mesh $2/k$ with their endpoint errors. The same integral occurs for every choice, with total weight $2^{-b}$, besides the factor $1/k$ of the eliminated variable. The resulting integral is Lipschitz in $j/k$, since an argument displacement $h$ sweeps volume $O(|h|)$ over each of the same moving planes and changes other values by $O(|h|)$. The formula extends to the small extra interval at the left by the same clipped functions and inequalities. This proves (298).

By (284), the paired contribution is therefore
$$
             \frac1k\sum_{j=0}^{2k-1} e_j
                     \{A_*(j/k)-A_*((j-1)/k)+o(1)\}=o(\eta).
$$
It is important here that we translated the second set. The test at the marked column has disappeared entirely, even for $j=0$ or $2k-1$.

**PROVED · The strict loss.** The only remaining products are pure cycles of row-score edges. These use the incidence choice on all $r$ edges of the unexpanded trace and all original vertices are rows. Their total sign in (297) is positive, since the $r$ minus signs cancel $(-1)^r$. Each summand is nonnegative. If all but one selector arguments are even, the last is even too, since the sum of the $2r$ arguments is twice the sum of all the vertex indices. Thus no insertion contributes to a term with a single changed selector. Every deletion contributes with a negative sign.

In the term with $r=2$, already for one specified edge each deleted even $j$ costs at least $c_2/k$ for fixed $c_2>0$. Indeed take its row $i$ between $k/3$ and $2k/3$, and the other row $i+h$ with $h$ even, $0<|h|\le k/4$, positive if $j<k$ and negative otherwise. The other score is chosen so that the value in row $i$ is even in $[k/2,3k/2]$. The four values $j,j+h,j',j'+h$ are all old selected columns in range for large $k$, where $j'$ is this last even choice in row $i$. The two scores are determined by $j,j'$ and $i$. There are at least a fixed multiple of $k^3$ such choices, and the four entries are each at least a fixed multiple of $1/k$ by (286). The factor $1/4$ in (297) is fixed. This count is for a linear term in the expansion of the selectors, with the other selectors kept at their old values. Cases where another selector also changes are already covered by the $O(\eta^2)$ remainder. Across the two boards there are $m$ deletions. Hence the fixed-order sum through any $r_0\ge2$ changes by at most $-c_2\eta+o_{r_0}(\eta)$. Choose $r_0$ so the uniform tail bound is below $c_2\eta/2$. This proves (296).

### 38.7. The correction at order $1/k$

**PROVED · Stability of the correction.** For any sequence of boards in Section 38.3 with $m=o(k)$ we claim, with $D'$ any of their three column sets and $\mathcal J_{\min}$ the corresponding minimized objective,
$$
          \log L(D')=\mathcal J_{\min}+\log C_{D'}+\gamma/k+o(1/k)
\tag{299}
$$
with precisely the $\gamma$ of (75). It would be insufficient to insert a bounded, set-dependent coefficient here. We check the changes in Sections 18–20. In this subsection reuse their matrix notation, particularly $E$ for the two incidence blocks called $R$ in Section 38.6, $D=E^\top Q E$ for a matrix and $J=D(I-D)^{-1}$. The raw score of a cell is $j-i$, using its **actual** selected column $j$. On the baseline column list $j=2l$ this is exactly $2l-i$.

**PROVED · Deterministic arrays.** The gaps in Sections 9 and 10 persist by (286), (292) and the uniform $O(\eta)$ change of vacancies established in Section 38.5. In particular (25) still permits a fixed $\alpha<1/2$ for all large $k$. The extra column $-1$ in the universe is distinct modulo $3k$ from every other possible column. Thus the checks for the Fourier and exceptional-set arguments in (270) apply also after the translation. The rectangular approximation can use $y'_j$ throughout by (286), (292).

Here are the kernel comparisons that replace uniform convergence in Section 18.2. All entries below are scaled by $k$, and remain bounded. On common row and column indices, the two grids agree up to uniform $o(1)$ for $p$, $R_0-I$, $Q-I$ and $\Gamma^0$. This holds for $p$ by (292). For a fixed product of the centered matrices in the geometric series for $R_0-I$, the assignments using a changed internal column are an $O(m/k)$ fraction on either list, by fixing the remaining indices. The others have uniform $o(1)$ change in scaled integrands. The scaled entry tails are uniformly geometric as in Section 18.2 since the row and column Euclidean norms are $O(1/\sqrt k)$ and the operator gap persists. This gives the comparison for $R_0-I$ and hence for $Q-I$ and $\Gamma^0$ by their formulas. Row and column diagonals of $k{\cal B}(p)^2$ also change by $o(1)$ on common indices by the direct sums of squares.

For $E$ at common indices the same comparison holds except possibly at a row $i$ and a score $s$ with $i+s$ in the symmetric difference of the two lists. This follows from the membership test on that edge. At a fixed score there are at most $m$ such rows. In $(Q-I)E$ these rows and the changed column indices have total scaled contribution $O(m/k)$. Hence $T_0=QE$ has only the same possible exceptions as $E$. In $D=E^\top T_0$ at any two scores at most $2m$ row exceptions and the changed columns contribute $O(m/k)$ in total after scaling. This proves a uniform $o(1)$ scaled difference in $D$ without exceptions, then also in $J$ by the geometric tail in Section 18.2.

**PROVED · Uniform analytic estimates.** The hypotheses for (85) hold on the small perturbation event of Section 10.1 as before. In (88) one can use the exact factors of the new optimizer. The matrix $\Delta$ is a restriction of the circulant with entries $h_s\xi_s$, multiplied by bounded row and column diagonals and divided by $k$. The Fourier sums are of independent centered terms with coefficients of modulus at most one. Thus (36) gives the same $O(k)\exp(-c\log^2 k)$ bound on exceeding $\sqrt k\log k$ in any of these sums. This proves the needed operator bound without requiring small successive differences of the fitted $h_s$. The two other tests in (89) use the scaled entry bounds and at most $k$ terms per label. All the estimates for the complements of the small perturbation events follow from the same moment bound (45) and the exceptional-set argument just checked.

The proof of convergence of $M_B$ in Section 18.3 gives the same $\mu_0$. Indeed the traces involving $p-J_k$ change by $o(1)$ at each fixed order by the common-index comparison and removal of an $O(m/k)$ fraction of the assignments. This includes the squared norm of $p$. The tails use the uniform gap. Estimates (86)–(87) use the same operator and Frobenius bounds and independence of distinct scores in each row or column. In the resulting single and double averages the scaled entries of $\Gamma^0$ and the diagonal corrections have just been compared, also on the diagonal itself. Each individual score still occurs in at most $2k$ ordered off-diagonal entries. Thus averaging the powers of $\xi_s$ in the last step of Section 18.3 has the same vanishing variance bound, and the deterministic averages have the same limits. This confirms the coefficient from (85). The Taylor estimates for (90)–(93) use only (88)–(89), the two inverse bounds of Section 10.1, the moment bounds and these assertions about (85), so they give (93) on each of the three boards.

**PROVED · Equality constraints in the averaged polynomial.** The uniform scaled comparison for $J$ gives the same coefficient in (96) and an $o(1)$ change after scaling in (97), uniformly on distinct inserted score indices. This follows from the fixed Gaussian pairing products, with at most the one extra normalized score sum in (97). It remains to check the exceptional indices of $E,T_0$ and the varying column domains in the outer sums. The following argument does this even on the equalities between score variables.

Use the partitions of Section 20.2 with column variables $j$ ranging over the actual selected values. The rank of equalities between expressions $j-i$ and fresh scores is unchanged from the baseline using $2l-i$, by the invertible real change of each column coordinate $j=2l$. The order checks in Section 20.3 are unchanged too. The raw forms have distinct formal index pairs in the same cases, both endpoint coefficients are nonzero, and the two identical edges on a length-two cycle still give the centered square. There are $O(k)$ choices per variable so the pivot count still gives (99) whether or not all integer solutions belong to the column set.

In a partition with $d$ variables and equality rank $r$, the solutions that use any changed column, or a row-score pair with a changed $i+s$, number at most $O(m k^{d-r-1})$. Indeed the homogeneous system before the range tests is invariant under adding 1 to **all column and score variables** while leaving every row fixed. The inserted scores can be fresh variables or raw cell scores, and both increase by 1. Any index equality from an identity matrix has already identified indices of the same type. Therefore prescribing a column, or a sum $i+s$ in a row-score incidence, adds one independent equation, even on this solution space. There are at most $m$ prescribed values to sum over for each such position, and only a fixed number of positions. This proves the count by the same pivot argument. If no such position occurs there is no exceptional contribution.

All other assignments occur on both grids, with the same scores. Their scaled kernels agree up to $o(1)$ by the preceding comparisons. Together the two bounds give a difference $o(1)$ after normalizing each term by its order in (99). The orders of all nonconstant terms there are at most $1/k$ by Section 20.3. Thus the averaged polynomials in (93) have the same correction as on the baseline. Taking the log using $\log(1+x)=x+O(x^2)$ proves (299).

**PROVED · Conclusion and stress test.** Subtract (299) for two copies of the baseline from the sum for the two changed boards. The common $\gamma/k$ cancels. The two minima together differ from the baseline by at most $o(\eta)$ by (288)–(290). The log of the counting factor loses at least $c_1\eta+o(\eta)$ by (296). Finally $o(1/k)=o(\eta)$ since $m\ge1$. The resulting strict loss proves (283) by Section 38.3.

The weakest point in using an expansion here is that changing a vanishing fraction of a matrix can change every entry of a lower-dimensional sum, such as a diagonal. A bound in average over free cells would not preserve the coefficient of $1/k$. The translation test above shows that the extra restriction always removes a free direction even after imposing the relevant equalities. The coefficient at order zero required a different argument. The evenness constraint on a cycle with one fixed edge is dependent, and precisely these terms produce the strict loss in (296). Neither the assertion for sufficiently large sizes nor the exhaustive tests through $n=36$ in Section 38.11 decide every finite size.
