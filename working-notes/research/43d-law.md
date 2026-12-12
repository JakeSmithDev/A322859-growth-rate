### 43.5. The insertion variance and the two tails

**PROVED · Variance formula.** Use the array $a_{ij}$ of (421). Define its row, column and score sums $r_i,c_j,q_s$ respectively. Put
$$
 \begin{aligned}
  \ell_s&=\sum_{\alpha_i=s}r_i+\sum_{\beta_j=s}c_j,\\
  v&=(r,c)-E(q+\ell),\\
  \sigma_n^2&=w_n-\frac1n
               \{v^\top L^{-1}v+\|q\|_2^2+2q^\top\ell\}.
 \end{aligned}
\tag{432}
$$
Then the variance in (422) is $\sigma^2=\lim_n \sigma_n^2$.

First take $Z=X$. The singletons give $W_1\bar u=(r,c)$ and $W_1\bar b=q+\ell$. We claim
$$
 W_1^2\kappa_n=\|r\|_2^2+\|c\|_2^2+
                         \|q\|_2^2+2q^\top\ell+O(1).
\tag{433}
$$
The possible clashes between two cells are equality of the rows, of the columns or of the used scores, and a used score equaling one of the vacancies of the other cell. Equality of two vacancy labels already means equality of their rows or of their columns. The displayed main terms sum the weights from the listed clashes with multiplicity. Fix the first cell. A clash constrains the second to a particular row, column or score. The row constraints are equality of rows and testing whether the second row gives the first used score as its high vacancy. These are different when both exist since that score differs from the first high vacancy. The two column constraints are different for the same reason. The three possible score constraints are distinct by (416). Thus two different constraints are either incompatible or determine at most one second cell. Its weight is $O(1/n)$, and the sum of all first-cell weights is $O(n)$. This proves (433).

For either $Z$ expand (431) using $x=t+t^2/2+O(t^3)$. With $\mu_n=w_n$ for $X$ and $1-w_n$ for $n-X$, it gives
$$
 \log\mathbb E_n e^{t(Z-n\mu_n)}
    =\tfrac12 nt^2 c_n(Z)+o(b_n^2/n),\qquad
 c_n(Z)=\frac{W_1+2W_2+2W_1^2 J_n}{n}.
\tag{434}
$$
Indeed $O(nt^3)+O(t)=o(b_n^2/n)$ by the range of $b_n$. The coefficients $c_n(Z)$ are bounded by (428)–(430). For $Z=X$, $W_2=0$, so substituting (425), (433) and the two mean vectors cancels the row and column squares and gives $c_n(X)=\sigma_n^2+O(1/n)$.

**PROVED · Existence of the limit.** The gap of (33) and the section bound before (45) place $L$ between $\gamma I$ and $2I$ for a fixed $\gamma>0$. The vectors $r,c,q,\ell,v$ have bounded entries by the row, column and score bounds. Expand $L^{-1}$ as $\tfrac12\sum_{j\ge0}(I-L/2)^j$ with the uniform geometric tail of Section 37.14. We explain in detail why the limits in (432) are independent of parity.

Use row, column and score variables on $[0,1],[0,1],[-1,2]$ respectively. Mark each row or score index by its parity **relative to $n$**, giving each class weight $1/2$ in its limiting integral. A column needs no class. Set
$$
 A_0(x,y)=H(2-x)H(2y-1),\quad
 R(x)=\int_0^1g(x,y)A_0(x,y)\,dy,\quad
 C(y)=\int_0^1g(x,y)A_0(x,y)\,dx .
$$
By (26) and midpoint summation the limits of $r,c$ are $R,C$, and the score list $q$ uses the score transform of $gA_0$ from (1). The latter assertion follows by summing in the appropriate row parity with step $2/n$, exactly as in (6). The limiting list $\ell$ is
$$
  {\bf1}_{1<s<2}R(2-s)+
     {\bf1}_{-1<s<1}{\bf1}_{\text{score parity}=\text{parity of }n}
                   C((s+1)/2).
\tag{435}
$$
Indeed a high label determines its row with no parity restriction. The low equation $s_{\rm integer}=2j-n$ is soluble in integers exactly in the indicated class. In either case the coordinate shift between the formula and the midpoint is $O(1/n)$. Values at the finitely many endpoints of these intervals do not affect the limit.

Now expand any fixed power in the inverse calculation and eliminate identities. The remaining summations have one factor $1/n$ per free index, including the outside normalization. The off-diagonal blocks $P$ use $g$ and $E$ uses the two kernels in Section 11.1, with equality of row and score parities equivalent to equality of their relative classes. The gauge term has kernel $\pm1/2$. Each endpoint vector uses the preceding lists. The clipping boundaries and those of (435) are fixed affine cuts up to shifts $O(1/n)$, so the boundary-box count in Section 11.1 applies, including the omitted or added endpoints. Off these cuts all factors converge uniformly to the indicated continuous pieces. Each relative class gives a Riemann sum of mesh $2/n$ with the same half weight for both parities. This proves the fixed-power limits, and the uniform geometric bound proves convergence in (432). Averaging the low part of $\ell$ across the two parities *before* multiplication would not in general preserve these products.

**PROVED · Strict positivity.** Use the square form of Section 37.14 with $2j-i=s$ and all cells real, and put
$$
       A_{ij}=h_{\alpha_i}h_{\beta_j},\qquad
       \psi_{ij}=A_{ij}-\ell_s/h_s,\quad s=2j-i .
$$
For a sum $\phi_{ij}=u_i+u'_{j}$ the cross form $[\psi,\phi]$ equals $v^\top(u,u')$. In fact $A$ contributes $(r,c)-Eq$. The score-only part $-\ell_s/h_s$ contributes $-E\ell$ since the section subtraction leaves a multiplier $1-f_s=h_s$. The same subtraction gives
$$
  [\psi,\psi]=\sum p_{ij} A_{ij}^2-\|q\|_2^2
                  -2q^\top\ell+\sum_s f_s\ell_s^2/h_s .
$$
As in Section 37.14, nonnegativity on squares and minimization over marginal increments give $v^\top L^{-1}v\le[\psi,\psi]$. By Cauchy–Schwarz with the unit row and column weights,
$$
 r_i^2\le h_{\alpha_i}^2\sum_j p_{ij}h_{\beta_j}^2,\qquad
 c_j^2\le h_{\beta_j}^2\sum_i p_{ij}h_{\alpha_i}^2.
$$
Since all high and low labels are distinct as indices run through their lists, (432) now gives
$$
 \begin{aligned}
 n\sigma_n^2&\ge\sum_{ij}p_{ij} A_{ij}(1-A_{ij})
                                  -\sum_s f_s\ell_s^2/h_s\\
 &\ge\sum_{ij}p_{ij}h_{\alpha_i}h_{\beta_j}
                         (1-h_{\alpha_i})(1-h_{\beta_j}).
 \end{aligned}
\tag{436}
$$
For the second step use $1-ab-(1-a)b-(1-b)a=(1-a)(1-b)$. The last sum divided by $n$ tends to a strictly positive integral. Indeed $g$ is positive and both limiting vacancies are strictly between 0 and 1 in the interior of the square. Thus $\sigma^2>0$.

**PROVED · Agreement of the two signs.** There is no need to evaluate the size-two weight of the blocked diagrams to identify their limit. Put $Y_n=(X-nw_n)/\sqrt n$. Taking $b_n=\sqrt n$ in (434) gives bounded $\mathbb E_n e^{a|Y_n|}$ for each fixed $a>0$ by adding the two signs. Hence for $|\lambda|\le1$,
$$
       \mathbb E_n e^{\lambda Y_n}
          =1+\lambda\mathbb E_nY_n
                 +\tfrac12\lambda^2\mathbb E_n Y_n^2+O(|\lambda|^3)
$$
uniformly. Bound the series remainder by $|\lambda|^3 |Y_n|^3 e^{|Y_n|}$ and use the exponential bound at 2. On any subsequence choose a further one on which the first two moments and $c_n(n-X)$ converge, by boundedness. For positive $\lambda$ the limit of the left side is $\exp(\lambda^2\sigma^2/2)$ by (434). Divide after subtracting 1 by $\lambda$ and let $\lambda\downarrow0$ to see that the limiting first moment is zero. Now divide by $\lambda^2$ to see that the limiting second moment is $\sigma^2$. For negative $\lambda$ the same Taylor formula with these two limits shows that the limit of $c_n(n-X)$ must be $\sigma^2$. Since the argument applies to every subsequence the full limit is $\sigma^2$.

It follows for both signs that
$$
  \log\mathbb E_n\exp\{\lambda b_n(T-nw)/n\}
               =(b_n^2/n)\{\lambda^2\sigma^2/2+o(1)\}
\tag{437}
$$
for every fixed real $\lambda$. Indeed $T-X$ is bounded by 1 and $n(w_n-w)=O(1)$, so the change in log moment is $O(b_n/n)$. The proof following (274ar) uses just such a two-sided estimate. Apply it with $n$ in place of $k$ and the variance of (432), obtaining (422) and (423) including convergence of moments.

For (424), (437) with $\lambda=\pm1$ implies a fixed $B>0$ and $\delta>0$ such that for all sufficiently large $n$ and $n^{-1/2}\le t\le\delta$,
$$
          \log\mathbb E_n e^{\pm t(T-nw)}\le Bnt^2 .
$$
Otherwise with $B>\sigma^2/2+1$ take violations for $n$ tending to infinity and $\delta$ decreasing to zero. The choice $b_n=nt$ on this subsequence contradicts (437). Since $|T-nw|\le2n$, take $a>0$ with $2a\le\delta$ and $Ba\le1/2$. At $\sqrt n/a\le x\le2n$ use $t=ax/n$ in both signs and divide by $e^{tx}$ to obtain $2e^{-ax^2/(2n)}$. Smaller $x$ and the finitely many excluded sizes are covered by increasing the constant.

**PROVED · Stress test.** Keeping just the first term $w_n$ of (432) would count the fluctuations of independent rare moves without the constraints of a permutation. In particular the term $2q^\top\ell$ counts incompatibility between an actual occupied cell and a vacancy needed by a different exchange. The projection bound in (436) verifies that after all these subtractions the predicted variance is still strictly positive.
