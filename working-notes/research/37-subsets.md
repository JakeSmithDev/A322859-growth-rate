## 37. Conditioning on the set of values in one parity

### 37.1. An exponential rate for each sequence of sets

**PROVED · Statement.** In zero-based indexing let $S\subset\{0,\ldots,2k-1\}$, $|S|=k$. Let $F(S)$ count the orders $b_0,\ldots,b_{k-1}$ of $S$ with $b_i-i$ distinct, and put $L(S)=F(S)/k!$. If $S$ is uniform over these subsets, the splitting identity of Section 12 says
$$
                  P_{2k}=\mathbb E[L(S)L(S^c)].
\tag{260}
$$
The count for just one set has its own limiting rate. Write $j_0<\cdots<j_{k-1}$ for its elements. On $I_l=[l/k,(l+1)/k)$ put $Q_k(t)=j_l/k$. Suppose that along a sequence of sets with $k\to\infty$,
$$
                      \|Q_k-Q\|_1\longrightarrow0.
$$
One can take $Q$ nondecreasing into $[0,2]$ with $Q(t')-Q(t)\ge t'-t$ for $t'\ge t$. Put
$$
 \begin{aligned}
    T_Q g(s)&=\int_0^1 g(Q(t)-s,t)\,dt,\qquad -1\le s\le2,\\
    V(Q)&=\sup_g\left\{-\iint\varphi(g)-1-\int_{-1}^2\varphi(1-T_Qg)\right\}
 \end{aligned}
$$
with the same uniform marginals as in (1), zero extension in the first variable and $T_Qg\le1$ almost everywhere. Then
$$
                    \lim_{k\to\infty} k^{-1}\log L(S)=V(Q).
\tag{261}
$$
The variable $t$ is the rank of the selected value on a unit scale. The label coordinate is $Q(t)-x$. Substituting $x=Q(t)-s$ at fixed $t$ gives the pushforward identity, so $T_Q$ does not depend up to null sets on the choice of a density version.

Any sequence has a subsequence with such a limit. To see this extract a diagonal subsequence converging at every rational interior point of $[0,1]$. On these points the gap inequality passes to the limit by the bound $Q_k(t')-Q_k(t)\ge t'-t-1/k$. Extend by limits from the left in the interior and use endpoint values 0 and 2. The gap inequality still holds, including at the endpoints since $l\le j_l\le k+l$. The extended function has the same values except possibly at jumps. A bounded monotone function has only countably many jumps since the sum of the jumps over any finite set is at most its total range. At all interior continuity points squeezing by two rational points gives convergence. This implies $L^1$ convergence by boundedness, or directly by enclosing the values on a fine partition with interior endpoints at continuity points. The sum of interval lengths times the ranges there is at most twice the mesh, and the two end intervals have vanishing lengths. Uniqueness in $L^1$ gives the claimed choice whenever a limit is specified.

Write $\eta_Q$ for the distribution of $Q(t)$ with $t$ uniform. By the gap inequality, an interval of length $\delta$ has preimage of length at most $\delta$. This gives $\eta_Q(E)\le |E|$ for every measurable set by covering with intervals and taking the infimum of their length sums. In particular $\int R(Q(t))\,dt\le\int R$ for nonnegative integrable $R$, first for simple functions and then by approximation from below.

**PROVED · Upper bound.** Use a $k$ by $k$ board with columns in rank order and label $j_l-i$ at $(i,l)$. It has the $3k$ available label indices $-k,\ldots,2k-1$, and is injective in both coordinates separately. Decreasing order gives at least one valid assignment. Apply the exposure proof of (4) to its uniform valid order. Along any subsequence where $k^{-1}\log L(S)$ is bounded below, the board costs are bounded by the first inequality of Section 2.1. Thus (3) holds with a fixed larger numerator if necessary and (4) holds.

Spread the mean board measure uniformly over its $k^2$ unit-square cells as in Section 2.3, with densities $k p_{il}$. Spread the vacancy in label $a$ over $[a/k,(a+1)/k)$ with density $h_a$. Their masses are 1 and 2, and their costs are exactly those in (4). The simultaneous compactness argument of Section B.4 gives on a subsequence weak limits with densities $g,h$ and total cost at most the lower limit. Apply this on a subsequence attaining the upper limit of the normalized log probability, which may be assumed finite. Both marginals of $g$ are uniform by convergence of continuous tests.

For a Lipschitz test of the occupied score the exact argument $(j_l-i)/k$ on cell $(i,l)$ can be replaced by $Q(t)-x$ at cost at most the Lipschitz constant times $1/k+\|Q_k-Q\|_1$, by the uniform $t$ marginal. To pass to the limit, replace $Q$ by a continuous linear interpolant on a mesh of width $\delta$. Its $L^1$ error is at most $2\delta$ by monotonicity. This error estimate applies both before and after taking the weak limit, so one may then let $\delta$ decrease to zero. The vacancy integral has error at most the Lipschitz constant divided by $k$ from spreading. Occupancy plus vacancy gives Lebesgue measure in the limit. Hence $h=1-T_Qg$ almost everywhere by the separation argument of Section B.4. This proves the upper bound in (261).

**PROVED · Targets with slack.** At $g=1$, $T_Q1(s)=\eta_Q([s,s+1])$ is continuous with Lipschitz constant at most two. If its maximum is 1 then $\eta_Q$ is Lebesgue measure on some interval of length one by domination and equality of total masses. This gives $Q(t)=c+t$ almost everywhere for some $c\in[0,1]$. Indeed the preimages of all half-lines with rational endpoints agree in length, and these preimages are initial intervals, so they agree outside a common null set. In this case use the strict interior target $g_0$ of Section 13.1 for $(1,1)$, since the score has just been translated by $c$. Otherwise the uniform density itself has strict slack.

Mix an arbitrarily small positive weight of this target into any feasible finite-cost density. Next truncate and repair the two marginals as in Section 3. If the mass lost in truncation is $m$, the repair $R(x)+C(t)-m$ raises any section integral by at most $2m$, since $\int R(Q(t)-s)\,dt\le m$ and $\int C=m$. Thus the positive density bound, slack and entropy estimates of Section 3 hold, using $2m$ in the slack estimate. We need only Lipschitz regularity in $x$. Average under wrapped translations in $x$ over $[0,\epsilon]$, leaving $t$ fixed. Both marginals are preserved. For density bounded by $B$ the two strips affected by wrapping a translate $g(x-a,t)$ have section contribution at most $2Ba$, by domination of $\eta_Q$. The unwrapped section at $s$ is the old one at $s+a$. As in Section 3 Jensen's inequality improves the board entropy and the vacancy cost changes upwards by at most the length of the enlarged interval times the modulus of continuity of $\varphi$ at $2B\epsilon$. Here vacancy is taken as 1 off the score interval. For each $t$ the average is Lipschitz in $x$ with constant at most $2B/\epsilon$, by the change in the integration interval. One may assign a constant density one on exceptional null sets of $t$. Consequently targets with a uniform positive lower bound, a finite upper bound, strict score slack and this one-coordinate Lipschitz property suffice for the supremum.

**PROVED · Discretization for the lower bound.** Fix such a target $g$, with bounds $b,B$ and Lipschitz constant $J$ in $x$ on $[0,1]$. Its actual score density is continuous since shifting the section by $a$ costs at most $J|a|$ on the overlap and $2B|a|$ from the moving endpoints. Use the weights
$$
                w_{il}=k\int_{I_i\times I_l}g(x,t)\,dx\,dt .
$$
These have both sums exactly one and $b/k\le w_{il}\le B/k$. For label $a$ and $t\in I_l$, the eligible row is $i=j_l-a$ if in range. Thus the section sum is an integral in $t$ of the average of $g(\cdot,t)$ over the interval of length $1/k$ with left endpoint $Q_k(t)-a/k$, extended by zero. Let $r=k^{-1}+\|Q_k-Q\|_1^{1/2}$. The set where $|Q_k-Q|>r$ has length at most $\|Q_k-Q\|_1/r$. The set where $Q(t)-a/k$ lies within $r$ of 0 or 1 has length at most $4r$. Off their union the integrands differ from $g(Q(t)-a/k,t)$ by at most $J(r+1/k)$, and on it by at most $2B$. This proves uniformly in $a$ that
$$
                 \lambda_a=T_Q g(a/k)+o(1).
$$
The vacancy cost therefore converges by ordinary integration of continuous functions. The board cost is bounded above by $\iint\varphi(g)$ by convexity on every cell. Apply (8) with the persisting slack and subtract $\log(k!)$. This gives the lower bound in (261) for each target, completing the proof by the approximation above.

**PROVED · Examples and stress test.** If $Q(t)=2t$ the operator is exactly $T$ of (1) by substitution. Thus any macroscopically uniform sequence, including the even values alone, has $V(Q)=V$. For $k$ consecutive values the rate is $V_{1,1}<V$ by Section 13.4, independently of the offset, which simply translates all scores. The two cases show why rank alone cannot replace the actual value in the score. The delicate point for arbitrary $Q$ is that it can have jumps, and no uniform cellwise estimate of $Q_k-Q$ need be available. The length bound on bad columns above works uniformly over the score lines. It also avoids any regularity assumption on the target in the rank coordinate.

### 37.2. A uniform estimate for all the summands

**PROVED · Theorem.** Use the limiting factors of Section 7 and define
$$
 \begin{aligned}
 x_i&=(i+1/2)/k,\qquad y_j=(j+1/2)/(2k),\qquad b_j=\log B(y_j),\\
 \delta_j&=2{\bf1}_{j\in S}-1,\qquad
 v_l=k^{-1}\sum_{0\le j<l}\delta_j\quad(0\le l\le 2k),\\
 W&=\sum_{l=0}^{2k}v_l^2,\quad D=\max_l |v_l|,\quad
 U=\tfrac12\sum_{j=0}^{2k-1}\delta_j b_j .
 \end{aligned}
$$
Here $v_0=v_{2k}=0$. There exist constants $c,K>0$, independent of both $k$ and $S$, such that
$$
         c\,e^{-K W}\ \le\
       \frac{e^U L(S)}{\rho^k}\ \le\ K e^{-cW}.
\tag{262}
$$
Complementation negates $U$ and preserves $W$. In particular, on adjusting the constants,
$$
         c\,e^{-K W}\ \le\
       \frac{L(S)L(S^c)}{\rho^{2k}}\ \le\ K e^{-cW}.
\tag{263}
$$
Thus a single block has a potentially large signed term in its log, while the product is uniformly bounded after division by $\rho^{2k}$. The constants in this section are existence bounds.

**PROVED · The discrepancy measured by the score sums.** Set $A_i=A(x_i)$, $B_j=B(y_j)$ and $H_s=H(s/k)$, writing $g_{ij}=g_*(x_i,y_j)=A_i B_j H_{j-i}$. Include every integer label $-k\le s<2k$. Put
$$
 q_s=\frac1{2k}\sum_{j-i=s}g_{ij}\delta_j ,
 \qquad 0\le i<k,\quad 0\le j<2k .
$$
We claim that for some positive constants, with $K$ here and below allowed to increase,
$$
     \max_s |q_s|\le K D,\qquad
        cW\le \sum_s q_s^2\le K W,\qquad W\ge k D^3/8 .
\tag{264}
$$
For the last inequality start at an index attaining $D$ and go towards 0 for $\lfloor kD/2\rfloor$ steps. There are enough indices since a step changes the value by $1/k$. Every such absolute value is at least $D/2$, and the starting point counts too.

For the first two estimates use the identity
$$
 \sum_{j=l}^{r-1}c_j(v_{j+1}-v_j)
   =c_{r-1}v_r-c_l v_l+\sum_{j=l+1}^{r-1}(c_{j-1}-c_j)v_j
 \qquad (l<r).
$$
For the nonempty section $s$, use $l=\max(0,s)$, $r=\min(2k,k+s)$, $c_j=g_{j-s,j}/2$. The coefficients are bounded with successive differences $O(1/k)$ by Lipschitz continuity. Thus $|q_s|\le K(|v_l|+|v_r|+k^{-1}\sum_j|v_j|)$. The only repeated endpoints are 0 and $2k$, with zero $v$. The bound by $K D$ and the upper sum of squares follow using $(\sum|v_j|)^2\le 2k W$.

For the reverse put $u_r=k^{-1}\sum_{j<r}B_j\delta_j$ for $0\le r\le2k$, with summation starting at 0. Use the same identity with $u$ in place of $v$ on section $s=r-k$, $1\le r\le2k$. The coefficients are now $H_s A_{j-s}/2$, whose last value is bounded below by a positive constant. Writing $m_r=|q_{r-k}|$ gives
$$
 |u_r|\le K\left(m_r+|u_{r-k}|+ k^{-1}\sum_{0\le j<r}|u_j|\right)
$$
where negative indices are zero. Substitute the same bound once at $r-k$ if positive, noting $u_{r-2k}=0$. Then with $d_r=K'(m_r+m_{r-k})$ and $m_i=0$ for $i\le0$,
$$
 |u_r|\le d_r+(K'/k)\sum_{j<r}|u_j|
          \le d_r+(K'/k)e^{2K'}\sum_{j<r}d_j .
$$
The second inequality follows by iterating the bound for successive partial sums, multiplying each earlier contribution by at most $(1+K'/k)^{2k}$. Squaring and summing as above gives $\sum u_r^2\le K\sum q_s^2$. Finally apply the identity on $[0,r)$ with $u$ and coefficients $1/B_j$ to get $|v_r|\le K(|u_r|+k^{-1}\sum|u_j|)$. This proves (264).

**PROVED · A discrete trial.** On the $k$ by $k$ board with columns in $S$ let $\mathcal J_S$ denote $k$ times the reduced dual (20), with coordinate weights $1/k$, label weights $1/k$ and score $j-i$. Write its argument as the vector of increments in the log factors from $A_i,B_j$. At zero
$$
 \begin{aligned}
 c_s&=\frac1k\sum_{j-i=s,\,j\in S} A_i B_j ,\\
 \mathcal J_S(0)&=-k-\sum_i\log A_i-\sum_{j\in S} b_j
                                          +\sum_s\log(1+c_s).
 \end{aligned}
$$
At these grid points $2y_j-x_i=(j-i)/k$ exactly. The section using all $2k$ values with weight $1/(2k)$ is a midpoint rule for $T(AB)(s/k)$. Its clipped $x$ endpoints are multiples of $1/k$, and it has error $O(k^{-2})$ by Section 16.1. Hence
$$
        H_s(1+c_s)=1+q_s+O(k^{-2}).
$$
The left side is bounded above and uniformly away from zero, for all $S$. By the same midpoint estimate for column sums of $g_*$,
$$
  \sum_s q_s=\tfrac12\sum_j\delta_j\left(\frac1k\sum_i g_{ij}-1\right)
              =O(k^{-1}).
$$
The errors are uniform since there are a bounded number of pieces, with common Lipschitz and piecewise second derivative bounds. The log factors in $\mathcal J_S(0)$ have summed errors $O(1/k)$ from the corresponding integrals times $k$, after removing $U$ in the column sum. For $\log H_s$ this uses the trapezoidal rule, identical to the left sum since both endpoint logs vanish. On each smooth cell the error is $O(k^{-3})$ by integrating the Taylor bound for the linear interpolant, and the breakpoints 0 and 1 are grid points. By (20),
$$
 \mathcal J_S(0)=kV-U+\sum_s\log\!\left(H_s(1+c_s)\right)+O(1/k).
$$
The difference $z-1-\log z$ is bounded above and below by positive constant multiples of $(z-1)^2$ on this compact positive range, by integrating its second derivative $1/z^2$. Also $\sum_s |(H_s(1+c_s)-1)^2-q_s^2|=O(1/k)$ by boundedness. Consequently
$$
 -K W-O(1/k)\le\mathcal J_S(0)-kV+U\le -cW+O(1/k).
\tag{265}
$$

**PROVED · Uniform upper bound away from the uniform profile.** Equations (244)–(247) hold with $k$ as the board size, $\nu_{ij}=A_i B_j$, and this score. Every label still has distinct rows and columns. Take $z=1$ and omit $L_k$ in (246), using a different index for the reveal rank. The terms in $B_k(1)$ in the notation there are bounded by a common constant since all factors are bounded, there are $3k$ labels and $0\le F_s\le1$. The $r_k$ factors sum to $O(\log(k+1))$ by the harmonic sum. For clarity, with $t$ the fraction of other rows still to come, the terms involving one label in the main sum are
$$
 F_s\log(1+t c_s)+\frac{c_s(1-F_s+t F_s)}{1+t c_s}
      =\frac{c_s}{1+t c_s}
                 -F_s\frac{d}{dt}\{(1-t)\log(1+t c_s)\}.
$$
These have uniformly bounded derivatives. Their averages over the equally spaced ranks differ from the integrals by $O(1/k)$ by comparing the first $k-1$ terms with the left sums and then adding the last term. The integrals equal $\log(1+c_s)$. The mean of $\log\nu$ uses just the two uniform marginals. Thus for $k\ge3$
$$
                  \log L(S)\le\mathcal J_S(0)+O(\log(k+1)).
\tag{266}
$$
For any fixed $\epsilon>0$, if $D\ge\epsilon$ then $W\ge k\epsilon^3/8$. Therefore (265) and (266) give the upper bound in (262) in this range after reducing $c$. For the lower bound, $k^{-1}\log L(S)\ge-2$ uniformly for all sufficiently large $k$. Otherwise take a violating subsequence with convergent quantiles by Section 37.1. The uniform target in (261) has value at least $-1$, since $T_Q1\le1$ and $\varphi$ is nonpositive on $[0,1]$. This contradicts the violation. Since $|U|\le k\max|\log B|$, increasing $K$ gives the lower bound whenever $D\ge\epsilon$.

**PROVED · Optimizing near the uniform profile.** We now work along any sequence with $D\to0$. Write $d_0=D+1/k$, and use Euclidean norms with no normalizing weights. The gradient $r$ of $\mathcal J_S$ at zero consists of the row and column sums minus one of the entries
$$
       p^0_{ij}=\frac{A_i B_j}{k(1+c_{j-i})}
               =\frac{g_{ij}/k}{1+q_{j-i}+O(k^{-2})},
                         \qquad j\in S.
$$
We have
$$
             \|r\|_\infty=O(d_0),\qquad
             \|r\|_2^2=O(W+1/k).
\tag{267}
$$
First omit the denominator in the rightmost expression. The column errors are $O(k^{-2})$ by the midpoint rule. In row $i$ the error is
$$
   O(k^{-2})+\frac1{2k}\sum_{j=0}^{2k-1}\delta_j g_{ij}.
$$
The last sum including its factor is bounded by $Kk^{-1}\sum_l|v_l|$ by the summation identity above with endpoints zero. This is both $O(D)$ and $O(\sqrt{W/k})$. Restoring the denominator in either coordinate costs at most $K(k^{-2}+k^{-1}\sum_s|q_s|)$ since each label occurs at most once in that coordinate. This proves (267) by (264).

We give details that allow a sup error much larger than $1/k$ in this step. Use increments $w=(u,v)$ with the two sums equal, in the real subspace $\mathcal U$ of Section 10.1. For general increments define $p(w)$ by the first formula for $p^0$, using the perturbed factors $A_i e^{u_i},B_j e^{v_j}$ in both numerator and $c_s$. The gradient is again the two marginal errors and lies in $\mathcal U$. Let $R(w)$ be the matrix with $2k$ rows and one column for each score, containing the sums of $p(w)$ of that score at a row or column. Write $M(w)$ for the Hessian. By (22) it is
$$
 M(w)=\begin{pmatrix}
 \operatorname{diag}(p(w){\bf1})& p(w)\\
 p(w)^\top &\operatorname{diag}(p(w)^\top{\bf1})
 \end{pmatrix}-R(w)R(w)^\top .
\tag{268}
$$
On $\|w\|_\infty\le1$ all entries of $p(w)$ lie between two fixed positive multiples of $1/k$. Each score sum is bounded away from one since $1+c_s(w)$ is bounded above. Its bound need not be $1/2$ on this whole ball. Applying the section Cauchy–Schwarz estimate of (23) gives a uniform positive lower eigenvalue on $\mathcal U$ since
$$
 k^{-1}\sum_{i=0}^{k-1}\sum_{j\in S}(u'_i+v'_j)^2
   =\|w'\|_2^2+2k^{-1}(\sum_i u'_i)^2\quad(w'\in\mathcal U).
$$
Here the sum runs over all rows and selected columns. The diagonal entries of (268) are bounded below, since the subtracted entries are $O(1/k)$ and the marginal sums are bounded below. Each off-diagonal entry is $O(1/k)$. Hence $M(0)$ has a uniformly bounded inverse in sup norm on $\mathcal U$ by bounding each component of $M(0)w$ as in Section 10.1. In detail, for $y=M(0)w$ we have $\|w\|_\infty\le K(\|y\|_\infty+k^{-1/2}\|w\|_2)$ and $\|w\|_2\le K\|y\|_2\le K\sqrt{2k}\|y\|_\infty$.

Each entry of $p(w)$ changes from its initial value by $O(\|w\|_\infty/k)$, by the exponential derivative bound and the reciprocal formula. Thus $M(w)-M(0)$ has absolute row and column sums $O(\|w\|_\infty)$ by (268). The contraction in Section 10.1, here $w\mapsto w-M(0)^{-1}\nabla\mathcal J_S(w)$, gives a solution $w_*$ with $\|w_*\|_\infty=O(d_0)$. The inverse is on $\mathcal U$. The map takes the ball of radius $2\|M(0)^{-1}\|_{\infty\to\infty}\|r\|_\infty$ there into itself and has derivative of norm at most $1/2$ for sufficiently small $d_0$. If $r=0$ take $w_*=0$. Integrating the positive lower bound along the segment to $w_*$ gives $\|w_*\|_2\le K\|r\|_2$ by taking the inner product of the gradient difference with $w_*$. The Hessian is positive semidefinite for arbitrary finite increments by (23). Hence $\mathcal J_S(w_*)$ is the minimum and
$$
         0\le\mathcal J_S(0)-\mathcal J_S(w_*)\le K(W+1/k)
\tag{269}
$$
by the tangent inequality at zero and (267).

**PROVED · The counting factor stays bounded in both directions.** We justify use of (48) despite the gaps in the selected columns. At $w_*$ both marginal sums are one,
$$
 p_{ij}=p(w_*)_{ij}=\{g_{ij}+O(d_0)\}/k,\qquad
 \sum_{j-i=s,\,j\in S}p_{ij}=1-H_s+O(d_0).
$$
The estimates follow from (264), the formula for $p^0$ and the sup bound on $w_*$. Thus the gap in (25) gives a fixed upper bound $\alpha<1/2$ on all score sums for sufficiently large $k$. The finite product identity (34) applies with $k$ rows, the $k$ selected columns, $3k$ labels, and $kV_k$ there replaced by $\mathcal J_S(w_*)$. Its proof uses the two marginal sums and the score factors $1/(1+c_s(w_*))$.

Here are the other checks for Sections 8–10. The positive lower and upper bounds on $k p_{ij}$ give (33) by the same subtraction of a constant matrix. Uniform approximation of $k p$ by any fixed tolerance with a bounded number of rectangles uses a partition in the actual coordinates $x_i,y_j$, retaining only the columns in $S$ in each rectangle. The label matrix $(\xi_{j-i})$ is a restriction of the circulant on $3k$ indices, since the row indices and the selected column indices are separately distinct modulo $3k$. The bound on its norm in (37) and the Fourier sum bound for rectangles in Section 9.3 use precisely orthogonality on these two lists and the fact that each rectangle has at most $k$ indices on either side. The concentration of sums in a row or column uses distinctness of its labels. For Section 10 the incidence columns have at most $2k$ entries of order $1/k$, the number of labels is $3k$, and the estimate for a section uses its sum at most $\alpha$. Thus (48) gives
$$
 L(S)=\exp(\mathcal J_S(w_*))\{C_S+o(1)\},\qquad
  C_S=\exp(-\|p\|_F^2/2)
    \sqrt{\frac{2}{\det(M(w_*)+zz^\top)}} ,
\tag{270}
$$
where $z=({\bf1},-{\bf1})/\sqrt{2k}$. The second formula follows from (52) since (268) has unit marginal sums at the optimum. Its log is bounded uniformly along all such sequences. Indeed in (48) the two subtracted matrices have norms uniformly below 1 and traces bounded by a common constant, by the entry bounds and the uniform inverse estimate of Section 10. The log series are therefore bounded in absolute value by geometric sums and $\|p\|_F^2=O(1)$. This step requires no limit of $C_S$ along arbitrary sets.

There are $\epsilon>0$ and $k_0$ such that the counting factor in braces is bounded above and below by fixed positive constants for all $D\le\epsilon$, $k\ge k_0$. Otherwise use the common bounds on $C_S$ enlarged by a factor two in both directions, and for each $l$ take a violation with $D\le1/l$, $k\ge l$. This contradicts (270) along that sequence. The same choice after decreasing $\epsilon$ and increasing $k_0$ gives the preceding uniform estimates (267)–(269). Combining (265), (269) and (270) proves (262) for these sets. Apply the argument after (266) to the others. The finitely many remaining cases can be included by changing constants since $F(S)\ge1$. This completes the proof.

**PROVED · Stress test.** A tempting simplification would be to assume convergence of the trace limits in Section 11 just from convergence of the column distribution. Two row incidences involving the same score can test membership of two values in $S$ at a prescribed difference. The empirical distribution does not control all such correlations. In (270) only the spectral gaps, total traces and conditional estimate (48) were needed. The lower estimate in (264) also matters. Bounding every score error by the largest prefix deviation alone gives an upper estimate on the cost and would not imply the decay on the right of (262).

### 37.3. Typical sets and the size of a single factor

**PROVED · Comparison of probabilities.** Let $\mathbb U$ denote the uniform choice of $S$ with $k$ values from $\{0,\ldots,2k-1\}$, and let $\mathbb V$ denote the distribution of these values in the even zero-based positions of a uniformly chosen valid permutation. Then
$$
 c\,e^{-K W}\le \frac{\mathbb V(S)}{\mathbb U(S)}
            \le K e^{-cW},\qquad
 c'\,\mathbb U(E)^{K'}\le\mathbb V(E)\le K\mathbb U(E)
\tag{271}
$$
for every event $E$ on the subsets, for some fixed positive constants. In particular a sequence of events has probability tending to zero under either law exactly when this holds under the other, including events concerning individual values. The comparison also holds for $2k-1$ values, taking $S$ of size $k$ from the first $2k-1$ values and defining $W$ by appending $\delta_{2k-1}=-1$.

In the even case the likelihood ratio is $L(S)L(S^c)/P_{2k}$ by (260), so use (49) and (263). Under $\mathbb U$ the path $k v_l$ has $k$ steps of each sign. For an integer $1\le a\le k$, reflecting all steps after the first visit to $a$ maps paths ending at zero that visit $a$ bijectively onto paths ending at $2a$. The inverse exists since these latter paths must visit $a$. Thus
$$
 \mathbb U(kD\ge a)\le
  2\frac{\binom{2k}{k+a}}{\binom{2k}{k}}
  =2\prod_{j=1}^a\left(1-\frac{2j-1}{k+j}\right)
  \le2e^{-a^2/(2k)}
$$
by $1-x\le e^{-x}$ and $\sum_{j=1}^a(2j-1)=a^2$. This includes the lower barrier by sign symmetry. For a real threshold use the ceiling, with probability zero above $k$. Since $W\le 2kD^2$,
$$
              \mathbb U(W>t)\le 2e^{-t/4}\qquad(t\ge0).
\tag{272}
$$
Conditioning the walk on a last negative step gives the odd case of $\mathbb U$, with at most twice this upper bound. For any event with $p=\mathbb U(E)>0$ take $t=4\log(8/p)$. In either case $\mathbb U(E\cap\{W\le t\})\ge p/2$, so the first bound of (271) implies $\mathbb V(E)\ge c(p/2)(p/8)^{4K}$, proving the second comparison.

For the first comparison at odd sizes put $T=S^c$ in the full set of $2k$ values, $m=2k-1$ and $T'=T\setminus\{m\}$. The desired likelihood ratio is $L(S)L(T')/P_{2k-1}$. There is an exact identity
$$
           \frac{L(T')}{L(T)}
       = k\,\Pr_T\{b_0=m\},
$$
where $\Pr_T$ uses the uniform valid order of $T$. Indeed the difference $m$ cannot recur, and deleting the first position shifts all remaining differences by the same amount. Along any sequence $D\to0$ this last ratio tends to $g_*(0,1)=1/\rho$. Use the single-cell argument of Section B.1 on the board of $T$. The checks for (48) were given in (270), deletion requires only uniform bounds on $kp_{ij}$ and the norm gap there, and the inserted single score has diagonal variance $O(1/k)$ in (94) because its incidence column has squared norm $O(1/k)$. The denominator $C_T$ is bounded away from zero by (270), which suffices in the division in that argument. The prescribed cell's $kp_{0m}$ tends to $g_*(0,1)$ by the sup bound in Section 37.2. Therefore for all sufficiently small fixed $D$ and large $k$ the ratio lies between fixed positive constants by the same subsequence test as in (270). Now use (263) and (49).

If $D$ is bounded below by a fixed positive threshold, then $W$ is at least a positive multiple of $k$. The extra factor is at most $k$, which is absorbed in the upper bound of (271) by decreasing $c$. For the lower bound the argument following (266) gives $L(S)\ge e^{-2k}$ and $L(T')\ge e^{-2(k-1)}$ for large $k$. To verify the latter, the $k-1$ values belong to a range of width $2(k-1)+1$. For a block size $h$ with width $2h+1$, the subsequence proof of Section 37.1 is unchanged since $l\le j_l\le h+1+l$ and the limiting range is still $[0,2]$. Only the lower bound of (261) is needed. Use the additional label $2h$ in the weight construction, whose summed weight is $O(1/h)$ since it comes only from row 0. The same approximation for the other labels holds using $Q_h$ on $[0,2]$, and the one extra vacancy term divided by $h$ tends to zero. The limiting uniform target still gives at least $-1$. Thus the lower bound of (271) follows by increasing $K$. Positive counts cover the finitely many smaller sizes, with $F(\varnothing)=1$.

**PROVED · Logarithmic fluctuations for one set.** For $S$ uniform of size $k$ from $2k$ values, put
$$
    b(y)=\log B(y),\qquad
    \sigma_b^2=\frac12\left(\int_0^1 b^2-\left(\int_0^1 b\right)^2\right)>0 .
$$
Positivity follows from the strict increase on the half interval in Section 13.4. Then
$$
 \left(\frac{\log L(S)-kV}{\sqrt k},
       \frac{\log L(S^c)-kV}{\sqrt k}\right)
                 \ \longrightarrow\ (-Z,Z)
           \quad\text{in distribution},\qquad Z\sim N(0,\sigma_b^2).
\tag{273}
$$
In particular neither single factor divided by $\rho^k$ stays bounded in probability. For any fixed positive cutoff, the probability that the normalized single factor exceeds it tends to $1/2$. In contrast (263) and (272) keep the product divided by $\rho^{2k}$ bounded above deterministically and away from zero with arbitrarily high probability.

By (262) the errors after replacing the two log deviations by $-U,U$ are bounded by $K(1+W)$, whose second moment is bounded by (272), for example by summing the bounds on successive intervals of unit length. Choose a uniform random ordering of the $2k$ values, group consecutive entries into ordered pairs $(r_i,s_i)$ and choose one in each pair by independent fair signs $\epsilon_i$. This gives uniform $S$ by symmetry under every relabeling and
$$
             U=\frac12\sum_{i=1}^k \epsilon_i (b_{r_i}-b_{s_i}).
$$
Conditionally on the pairs, the log exponential moment of $U/\sqrt k$ at real $t$ is
$$
             \frac{t^2}{8k}\sum_i (b_{r_i}-b_{s_i})^2+O_t(k^{-1}).
$$
Indeed sum $\log\cosh(t(b_{r_i}-b_{s_i})/(2\sqrt k))$ and use the Taylor bound $\log\cosh x=x^2/2+O(x^4)$ on a fixed neighborhood of zero. The average squared difference tends in mean square to $4\sigma_b^2$. Its expectation is $2\cdot(2k)/(2k-1)$ times the variance of $b_j$ under uniform $j$, by summing over distinct ordered pairs. The grid variance converges by continuity. The variance of the average is $O(1/k)$, since each term is bounded and each pair of distinct terms has covariance $O(1/k)$. In detail, after fixing one ordered pair the next pair has the unrestricted law conditioned to avoid two values. A hit has probability at most $4/(2k)$ by a union bound. The change in the conditional mean of a bounded term is at most its range times that probability, by decomposing the unconditional mean on the two events.

The conditional log moments are bounded uniformly for fixed $t$, so exponentiating and averaging gives convergence to $e^{t^2\sigma_b^2/2}$ by the bounded derivative of the exponential on that range. The argument in Section B.2 for convergence from exponential moments now gives the normal limit for $U/\sqrt k$. For the joint statement, test any bounded continuous function of the two coordinates. Outside a large fixed square the probability is arbitrarily small by the bounded second moments. Inside the square the function is uniformly continuous, and the error divided by $\sqrt k$ tends to zero in probability by (272). The expectation on the line $(-x,x)$ converges by the scalar limit, as is also seen by partitioning any bounded interval into short subintervals and bounding the remaining tails. This proves (273). The cutoff assertion follows by squeezing the log threshold divided by $\sqrt k$ between fixed numbers tending to zero from either side.

**PROVED · A variance check.** The same estimates give
$$
  k^{-1}\operatorname{Var}_{\mathbb U}(\log L(S))\longrightarrow\sigma_b^2,\qquad
  \mathbb E_{\mathbb U}\log L(S)=kV+O(1).
$$
Indeed $U$ has mean zero and its variance divided by $k$ tends to $\sigma_b^2$ by the pair calculation. The covariance with the bounded-second-moment error is $O(\sqrt k)$ by Cauchy–Schwarz. The proof of (273) concerns the uniform choice of the set. Bounded likelihood ratios alone would not imply the same variance for a set chosen from a valid permutation.

### 37.4. Exhaustive comparisons and a variance certificate

**NUMERICAL.** The interval check in `code/block_variance.py` gives
$$
  0.0051565480470536630280257
   <\sigma_b^2<
  0.0051565480470536630280258 .
\tag{274}
$$
The longer endpoints are in `data/block-variance.txt`. The input is the column polynomial in `data/edge.json`, checked in Sections 6.6 and 21.1.

**PROVED · How to verify (274).** The argument of the column polynomial is $t=2\min(y,1-y)$, uniform on $[0,1]$ for uniform $y$. Use the basis $\mathsf T_j(2t-1)=\cos(j\arccos(2t-1))$. Divide the polynomial by its constant cosine coefficient. This removes only a constant from its log, of no effect on the variance. The result is $1+X$ where the sum of absolute coefficients of $X$ is checked to be below $0.21$. This sum bounds the sup norm and is submultiplicative, by $2\mathsf T_i\mathsf T_j=\mathsf T_{i+j}+\mathsf T_{|i-j|}$. Compute the first 112 powers successively, starting with 1, retaining degree 160 and rounding each coefficient down to a multiple of $10^{-85}$. A bound on the previous coefficient error sum is multiplied by $0.21$, then increased by the sum of absolute discarded coefficients and $161\cdot10^{-85}$. For the alternating log series add the power errors divided by their indices and another $161\cdot10^{-85}$ per division, with tail at most $0.21^{113}/(113(1-0.21))$ by the geometric series. Include the difference of true and trial logs after gauge normalization. This costs at most $2\cdot208036\cdot2\cdot10^{-134}$ by the sup bound of Section 21.1 applied with the smaller residual, since both normalized factors are at least $1/2$.

The polynomial and the true log after removing the same gauge constants then have sup norms below one. For a sup error $e$ the change in each of the second moment and squared mean is at most $2e$ by factoring the difference of squares, so the error for half the variance is at most $2e$. Square the computed polynomial exactly by the product identity. Integrate each basis term using 0 for odd $j$ and $1/(1-j^2)$ for even $j$. Indeed the integral is $\tfrac12\int_0^\pi\cos(j\theta)\sin\theta\,d\theta$, by substitution, and expanding the product as the half sum of the two sines of frequencies $1\pm j$ gives the stated values.

**NUMERICAL · Subset calculations.** Put $X=\log L(S)-kV$, $Y=\log L(S^c)-kV$ and use $\mathbb U$. The first three numerical columns give variances divided by $k$. The last two give the correlation of $X,Y$ and the total variation distance $\tfrac12\sum_S|\mathbb V(S)-\mathbb U(S)|$. Every set of the specified size was included. The theoretically predicted limits of the variance columns are $\sigma_b^2,\sigma_b^2,0$ respectively, and the correlation is predicted to tend to $-1$.

| $k$ | $X$ | $U$ | $X+U$ | Correlation | Distance |
|--:|--:|--:|--:|--:|--:|
| 4 | 0.0118529 | 0.0054803 | 0.0056029 | $-0.0952153$ | 0.1087316 |
| 8 | 0.0086886 | 0.0054037 | 0.0028682 | $-0.3427878$ | 0.0976055 |
| 12 | 0.0075524 | 0.0053387 | 0.0019617 | $-0.4816968$ | 0.0976697 |
| 14 | 0.0072243 | 0.0053169 | 0.0016965 | $-0.5312252$ | 0.0977631 |
| 16 | 0.0069753 | 0.0052995 | 0.0014944 | $-0.5722068$ | 0.0978492 |
| 18 | 0.0067798 | 0.0052855 | 0.0013353 | $-0.6066478$ | 0.0979137 |

**PROVED · Procedure and checks.** The variance limits follow from the bounded second moments of the log errors in (273), and the covariance divided by $k$ tends to $-\sigma_b^2$ by the same Cauchy–Schwarz estimate. For each complementary pair evaluate the mask containing 0, using the lookup of Section 12. Give the two orientations equal weight. For the raw moments of $X$ take the pair mean of the two powers, and for $U X$ use $U(X-Y)/2$ since $U$ changes sign. For the likelihood relative to the uniform set law use $\binom{2k}{k} F(S)F(S^c)/a(2k)$. In addition to the analytic formula for the variance of $U$, one check is $\mathbb E_{\mathbb U} W=(2k+1)/(3k)$. Indeed each pair of distinct steps has mean product $-1/(2k-1)$ by squaring the zero total. Hence $\mathbb E(kv_l)^2=l(2k-l)/(2k-1)$. Sum over $l$ using $\sum_{l=1}^m l=m(m+1)/2$ and $\sum_{l=1}^m l^2=m(m+1)(2m+1)/6$, both verified by subtracting their formulas at $m-1$.

**NUMERICAL · Integer checks.** The C and Python files `code/block_stats.c` and `code/block_stats.py` use two 64-bit limbs for each accumulated integer in a fixed high-bit group. The code checks $2^{k+1}(k!)^2<2^{128}$ through $k=18$, bounding even the two sums of squares in that group together. Only the distribution diagnostics use binary64. The raw sums, extrema, witness masks and moments are in `data/block-stats.txt`. The product sums reproduce all $a(2k)$ for $4\le k\le18$. At 4 and 5 the sums of single counts, squares and both extreme products also agreed with direct enumeration of all ordered subsets. In an initial run at 16 an empty group had high word zero, smaller than the high word of every actual product, and selection of a low word failed. The code now discards empty groups before choosing either word. The full run passed the stated checks.

For every $4\le k\le18$ the maximum product is attained by alternating values and the minimum by the first and last halves. At 18 the maximum is $16294780090773082200808454400$ and the minimum $25066245133661186816347009$, among $9075135300$ subsets. The maximum likelihood ratio is $1.5598664012$ to ten places. The checks in `code/block_check.py` compare these entries to the independent single counts including the structured CPU examples at $12\le k\le18$. See `data/block-check.txt`. These finite comparisons alone do not prove the extremizers at other sizes.
