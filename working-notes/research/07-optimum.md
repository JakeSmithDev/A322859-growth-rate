## 7. The optimizer and its finite versions

**PROVED · Purpose.** The proof of the exponential rate did not require a maximizer. We now establish the regularity and strict slack needed to study the multiplicative constant. The proofs in Sections 7 to 11 use the identities of Section 6.1 and no computational inputs.

### 7.1. Convexity with a quantitative lower bound

**PROVED.** Write $\nu(x,y)=A(x)B(y)=\exp(a(x)+b(y))$, $H=(1+T\nu)^{-1}$ and $G=\nu H(2y-x)$. Thus $TG=1-H$. Fix the normalization $\int a=0$ by adding and subtracting a constant from $a,b$. Let $F=(R_G-1,C_G-1)$ where $R_G,C_G$ denote marginals. This is the derivative of (20) in the sense that the derivative in direction $w=(u,v)$ is $\langle F,w\rangle=\int(R_G-1)u+\int(C_G-1)v$. Indeed $T(\nu z_w)/(1+T\nu)=T(Gz_w)$ at $z_w(x,y)=u(x)+v(y)$. We use $\|w\|_2^2=\int u^2+\int v^2$. For bounded continuous functions the scalar Taylor remainders of the exponential and reciprocal are uniform on the compact ranges used, so the differentiations can be integrated. Differentiating $G$ gives
$$
 G'_w=G\{z_w-(T(Gz_w))(2y-x)\}.
\tag{22}
$$
Consequently
$$
 \langle w,F'w\rangle
    =\int G z_w^2-\int (T(Gz_w))^2
    \ge(\inf H)(\inf G)\|w\|_2^2\quad\text{if }\int u=0.
\tag{23}
$$
For this use $(T(Gz_w))^2\le (TG)T(G z_w^2)$ by Cauchy–Schwarz on each section, and $\int z_w^2=\|w\|_2^2$ for the stated normalization. On any set of uniformly bounded $a,b$ the lower bound in (23) has a common positive coefficient, since $T1\le1/2$.

### 7.2. Existence, strict slack and regularity

**PROVED · Cyclic minimization.** Start with $A=B=H=1$. In each round form the new factors $A',B',H'$ successively.
$$
\begin{aligned}
 A'(x)&=\left(\int B(y)H(2y-x)\,dy\right)^{-1},\\
 B'(y)&=\left(\int A'(x)H(2y-x)\,dx\right)^{-1},\\
 H'(s)&=(1+T(A'B')(s))^{-1}.
\end{aligned}
$$
Here primes denote the new factors. At the end of each round divide $A'$ by $\exp(\int\log A')$ and multiply $B'$ by the same number. This preserves the product, (18) and the current marginals. Clipping affine functions gives continuous integration endpoints in $T$. Uniform continuity of the integrands and positivity of the denominators preserve continuity and positivity at each step.

Set $q=1/2$. If $q\le H\le1$ then $\max A'/\min A'\le1/q$. Moreover $\max B'\le1/(q\int A')$. Therefore
$$
 T(A'B')(s)\le \tfrac12\max B'\int A'\le1/(2q)=1.
$$
Thus $q\le H'\le1$. The normalized $A$ lies in $[q,1/q]$ because its geometric mean is 1. The normalized $B$ lies between $1/\int A$ and $1/(q\int A)$, in particular in $[q,1/q^2]$. Before normalization the new $A'$ lies in $[q^2,1/q^2]$ by the old bounds on $B,H$, and $B'$ in $[q^2,1/q^3]$.

Each individual update exactly minimizes (18) in that factor. Pointwise the varying part is $ct-\log t$ with $c>0$, and the minimum is at $t'=1/c$. The decrease is $t/t'-1-\log(t/t')$. On the common compact positive range of ratios, this dominates a fixed positive constant times $(t-t')^2$, since $x-1-\log x$ has value and derivative zero at 1 and second derivative $1/x^2$. Integrate over the factor's domain. As (18) is bounded below by $\Phi(1)$, the sum of all squared $L^2$ changes before normalization is finite. In particular $\|B'-B\|_1+\|H'-H\|_1\to0$ by Cauchy–Schwarz.

Immediately after the $A$ update the row error is zero. The two later updates change each row integral by at most $C(\|B'-B\|_1+\|H'-H\|_1/2)$ by the uniform bounds and substitution in the score variable. Likewise after the $B$ update the column error is zero, and the last update changes each column by at most $C\|H'-H\|_1$. Hence at the end of rounds $\|F\|_\infty\to0$. The relation $H=(1+T(AB))^{-1}$ holds there.

For two normalized end-of-round pairs of logs, let $w$ be their difference. Integrate (23) along the joining segment, on which all logs are uniformly bounded. This gives
$$
 c\|w\|_2^2\le\langle w,F_1-F_2\rangle\le\|w\|_2\|F_1-F_2\|_2
$$
for a fixed $c>0$. It follows that the logs, and hence the factors $A,B$, are Cauchy in $L^2$ and in $L^1$. The score factors are uniformly Cauchy because
$$
 \|T(A_1B_1-A_2B_2)\|_\infty
 \le C(\tfrac12\|A_1-A_2\|_1+\|B_1-B_2\|_1)
$$
by splitting the product and substituting in the second term. Now the denominators in the row and column update formulas evaluated at the ends of rounds are uniformly Cauchy, by the $L^1$ convergence criterion for $A,B$ and the sup norm criterion for $H$. They are bounded below. Since the marginal errors tend to zero uniformly, the factors themselves are uniformly Cauchy. Take the uniform limits. They solve the three equations and are positive and continuous. By (19), $G=g_*$ is the unique maximizing density up to null sets.

**PROVED · Strict slack.** We know $H\ge1/2$. If $H(s_0)=1/2$ then $T(AB)(s_0)=1$. Equality must hold in both bounds
$$
 T(AB)(s_0)\le(\max B)\int A/2\le1.
\tag{24}
$$
Since $A>0$, the full section $0\le x\le1$ must be available, so $s_0\in[0,1]$, and by continuity $B$ must attain its maximum on the whole interval $[s_0/2,(s_0+1)/2]$. For any $y$ in that interval the column equation then forces $\int A(x)(H(2y-x)-1/2)dx=0$. Positivity and continuity give $H=1/2$ on $[2y-1,2y]$. Choose $y\ne1/2$. This interval contains points outside $[0,1]$, where equality in (24) is impossible. Compactness now gives
$$
 \max_s Tg_*(s)<1/2 .
\tag{25}
$$

**PROVED · Regularity.** Put $\omega_U(d)=\sup_{|s-t|\le d}|U(s)-U(t)|$ on the domain of $U$. The column equation gives $\omega_B(d)\le C_0\omega_H(2d)$ with $C_0=\|B\|_\infty^2\|A\|_\infty$. Choose a piecewise linear interpolant $L$ of $A$ with $\|A-L\|_\infty\le\epsilon$, possible by uniform continuity. Then $T(LB)$ is Lipschitz. In the variable $y$ it integrates $L(2y-s)B(y)$ over $[0,1]\cap[s/2,(s+1)/2]$, so both the integrand on the overlap and the changed interval lengths have linear bounds. In $T((A-L)B)$ use the $x$ variable. The clipped endpoints shift by at most $d$ and the change on the overlap is at most $\epsilon\omega_B(d/2)/2$ after integration. Since $x\mapsto1/(1+x)$ is 1-Lipschitz on $[0,\infty)$, this gives
$$
 \omega_H(d)\le C_\epsilon d+\epsilon C_0\omega_H(d)/2 .
$$
Choose $\epsilon C_0<1$ and move the last term to the left. This proves that $H$, then $B$, are Lipschitz. The row equation for $A^{-1}$ gives the same conclusion for $A$, and hence for $g_*$.

### 7.3. The finite optimum

**PROVED.** Give weight $1/n$ to each coordinate point and each score index $k\in S_n=\{-n,\ldots,2n-1\}$, and $1/n^2$ to each cell. Use $x_i=(i+1/2)/n$, $y_j=(j+1/2)/n$, $s_k=(k+1/2)/n$, so $2y_j-x_i=s_{2j-i}$. Define $T_n G(k)=n^{-1}\sum_{2j-i=k}G_{ij}$. Equations (19), (20), (22), (23) hold with these sums and $T_n$ because they use only the pushforward identity and Cauchy–Schwarz within sections. In this subsection the vector norms use the weights just specified.

Sample $\log A,\log B$ at the coordinate midpoints. The grid section sums of $A B$ differ from $T(AB)(s_k)$ by $O(1/n)$ uniformly, by the mesh calculation of (6) because the points satisfy $y_j=(s_k+x_i)/2$ in the required parity class and the mesh is still $2/n$. Hence the grid $H$, $G$ and their marginals at this center have uniform errors $O(1/n)$. In particular the gradient $F$ of the reduced grid dual at the center has norm $O(1/n)$.

Minimize (20) on the closed sup ball of radius $n^{-1/4}$ around the sampled logs, requiring that the *increment* in the first log have mean zero. A minimizer exists by finite-dimensional compactness. The Hessian lower bound (23) holds throughout the ball with a constant independent of $n$ since both logs are bounded and $T_n1\le1$. Thus integration on a segment of increment $w$ bounds the change in value below by
$$
 -C n^{-1}\|w\|_2+(c/2)\|w\|_2^2 .
$$
On the boundary $\|w\|_2\ge n^{-3/4}$, so the change is strictly positive for large $n$. The minimum is interior and its increment has $\|w\|_2=O(1/n)$ by the same bound. Its column errors vanish since all second-log increments are allowed. Its row errors are constant since their inner product with every mean-zero increment vanishes. The row and column errors have the same sum, so the row errors also vanish.

The changes in $A,B$ have $L^1$ norm $O(1/n)$ by boundedness of the exponential derivative on the log ranges. Each section visits distinct rows and columns, so the change in $T_n(AB)$ is $O(1/n)$ in sup norm by splitting the product and bounding each partial sum by the corresponding full absolute sum. This also controls the change in $H$. Both equations have denominators bounded below that change by $O(1/n)$. Together with the old marginal errors of order $O(1/n)$ this gives uniform $O(1/n)$ changes in $A,B$. Denote the corrected factors by $A_i,B_j,h_k$. In particular
$$
 p_{ij}=\frac{A_i B_j h_{2j-i}}n
       =\frac{g_*(x_i,y_j)}n+O(n^{-2}),\qquad
 f_k=\sum_{2j-i=k}p_{ij}=1-h_k\le\alpha<1/2
\tag{26}
$$
with a fixed $\alpha$ for all sufficiently large $n$, by (25). Both sums of $p$ along each coordinate are exactly one. Here $p$ denotes these fractional weights, independently of the marginals in Section 2.
