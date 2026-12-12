## 14. The remaining primitive pair

**PROVED · Extension with finite rational checks.** For $(u,v)=(1,1)$, formula (54) holds too. We give the details because the condition $\max f<1/2$ fails. The exponential rate for this pair already follows from Section 13 without the extra checks. The argument here uses two finite polynomial inequalities. All inputs and arithmetic for those inequalities are given below. Neither check enters the rate or prefactor for A322859. Section 41 uses them to compare individual summands.

### 14.1. A bound on the score density

**PROVED · Trial functions.** Here $T=T_{1,1}$, and the score is $s=y-x$. Use the following two columns as degree-16 Bernstein coefficients, divided by $10^{10}$, for $U$ and $L$ on $[0,1]$.

~~~text
12351768990   2667324156
13489416811   2735164796
14680059402   2826221073
15884777995   2944184688
17047345787   3093594548
18093943559   3280042073
18938899877   3510402687
19492863946   3792998294
19690225346   4138004723
19492863946   4556657865
18938899877   5062707310
18093943559   5666913064
17047345787   6380696262
15884777995   7199093521
14680059402   8099533687
13489416811   9046461254
12351768990  10000000000
~~~

Take $A=B=U$, $H(s)=L(|s|)$. The coefficient bounds give $1.23<U<1.97$ and $0.266<L\le1$. Write $Q=[L,U]$ using Section 6.4. The marginal and the score sum $H+TG$ on $s\ge0$ are
$$
 R=U(Q+Q^*),\qquad S=L(1+[U,U]).
$$
For $y\ge x$ substitute $t=y-x$ in the row integral to get $Q(x)$. For $y<x$ substitute $t=x-y$ and use $U(x-t)=U(1-x+t)$ to get $Q(1-x)$. The column is identical by symmetry. For $s\ge0$ the section uses $0\le x\le1-s$ and $y=x+s$, proving the formula for $S$. Negative scores give its reflection.

For the finite comparison, use the product rule and (A.1) with $d=16$. Subtract 1 from each of the 50 coefficients in each of $R,S$, take absolute values, multiply by $10^{12}$ and round the two maxima upwards to integers. The results are $4492,5053$. Thus both errors are below $6\cdot10^{-9}$ on the whole interval.

**NUMERICAL · Check and value.** The exact arithmetic in `code/check_diagonal.py` gives these maxima in `data/check-diagonal.txt`. The trial coefficients in `data/diagonal.txt` came from `code/diagonal.py` with output `data/diagonal-run.txt`. The same rational checks give
$$
 0.655453185868344815\ \le e^{V_{1,1}}\le\ 0.655453185868347410 .
$$

**PROVED · How to check the interval.** The dual (18) has $-2$ in place of its final $-3$. Apply the repair of Section 6.3. Here $\|T\|_{\infty\to\infty}\le1$, $G>1/3$ and $H>1/4$, so the two perturbations are at most $3\epsilon$ and $4\epsilon$ for $\epsilon=5053\cdot10^{-12}$. The gap bound becomes $(27+2\cdot16\cdot4)\epsilon^2=155\epsilon^2$. The integral of a degree-$d$ Bernstein polynomial is the mean of its coefficients by the factorial integral in Appendix A. The constant and mass part of $D$ is $\int R+2\int L-3$. Subtract twice each of $\int\log U$ and $\int\log L$, using the series of Section 6.4 with centers $8/5,16/25$ and degree 112. Conversion to ordinary powers for a coefficient list $p_i$ uses the coefficient $\binom dk\sum_{i\le k}(-1)^{k-i}\binom ki p_i$ at power $k$, by the binomial theorem. Use the exponential tail of Section 6.4 on the resulting interval.

**PROVED · From the trial to a quantitative bound on the optimizer.** Section 13.4 proves existence. Here we need the optimizer inside a small neighborhood of the trial. Let $a$ be continuous, $A=B=e^a$, $H_a=(1+T(AB))^{-1}$ and $F(a)=R_G-1$ for these factors. The two marginals agree by symmetry. Let $a_0=\log U$. Correcting $L$ to $H_{a_0}$ changes it by at most $6\cdot10^{-9}$ since the score equation divides the residual by $1+T(UU)\ge1$. Thus $\|F(a_0)\|_\infty\le3\cdot10^{-8}$.

Work on the closed ball $\|a-a_0\|_\infty\le0.01$. On this ball $1.2\le A\le2$ by the coefficient bounds and $e^{0.01}\le1/(1-0.01)$. Thus $H_a\ge1/5$, $G\ge1/5$, $G\le4$. For a real increment $w$ use $(w,w)$ in (22) and divide the quadratic form by two. Since $\int(w(x)+w(y))^2=2\|w\|_2^2+2(\int w)^2$, the proof of (23) gives
$$
 \langle w,F'(a)w\rangle\ge\|w\|_2^2/25,\qquad
 \|F'(a)w\|_2\le8\|w\|_2 .
$$
Indeed the form is symmetric by (22), and dropping its subtracted term bounds the form above by $8\|w\|_2^2$. Applying the nonnegativity of the form to $w+t v$ for all real $t$ gives the corresponding Cauchy–Schwarz inequality by the discriminant. Taking $v=F'(a)w$ proves the operator bound.

Use the iteration $a_{j+1}=\mathcal C(a_j-t F(a_j))$ with $t=1/2000$, where $\mathcal C$ clips pointwise to $[a_0-0.01,a_0+0.01]$. It is nonexpanding in $L^2$ because each scalar clipping is 1-Lipschitz. For two inputs in the ball integrate the two derivative bounds above along their joining segment. Expanding the squared distance before clipping gives a contraction factor in squared distance at most $1-2t/25+64t^2<1$. Thus successive $L^2$ distances decrease geometrically and the iterates are Cauchy in $L^2$ by summation.

For uniform convergence, write $K_j(x)=\int e^{a_j(y)}H_{a_j}(y-x)\,dy$. The exponentials are Cauchy in $L^1$ by the bound on their derivative and Cauchy–Schwarz. Splitting the product in $T$ gives
$$
 \|H_{a_j}-H_{a_k}\|_\infty
 \le 4\|e^{a_j}-e^{a_k}\|_1 .
$$
It follows directly from the integral that $K_j$ is uniformly Cauchy. For fixed $K_j$, the scalar update at $x$ before clipping has derivative $1-t e^a K_j(x)$ in $a$, between 0 and $1-t/5$ by the bounds on $A,H$. Therefore
$$
 \|a_{j+1}-a_{k+1}\|_\infty\le
 (1-t/5)\|a_j-a_k\|_\infty+2t\|K_j-K_k\|_\infty .
$$
The decreasing tail suprema of the pairwise distances have a limit. Taking the tail supremum then the limit in this inequality forces that limit to be zero. We obtain a continuous fixed point $a$ of the clipped iteration.

At the fixed point $(a-a_0)F(a)\le0$ pointwise, since the only possible nonzero residuals are nonpositive at an upper endpoint and nonnegative at a lower endpoint. The integrated derivative lower bound now gives
$$
 \|a-a_0\|_2^2/25\le\langle a-a_0,F(a)-F(a_0)\rangle
  \le3\cdot10^{-8}\|a-a_0\|_2.
$$
Thus $\|e^a-U\|_1\le1.5\cdot10^{-6}$ and $\|H_a-H_{a_0}\|_\infty\le6\cdot10^{-6}$. With $K$ denoting the limit of the $K_j$, we have $\|K-K_0\|_\infty\le1.5\cdot10^{-6}+2\cdot10^{-6}\cdot6$. Hence $|U K-1|\le3\cdot10^{-8}+2(13.5\cdot10^{-6})<0.00003$. At an upper endpoint $e^a K=e^{0.01}U K>1$, at a lower endpoint $e^a K=e^{-0.01}U K<1$, both impossible by the endpoint signs. Thus $F(a)=0$ and (19) gives an optimizer. We have
$$
 \max Tg_*=1-\min H_a<0.734 .
\tag{57}
$$
Indeed $H_a\ge0.2667324156-6\cdot10^{-9}-6\cdot10^{-6}$. Also $Tg_*$ vanishes at the two endpoints, is continuous and integrates to 1 on an interval of length 2. Its maximum must exceed $1/2$.

The Lipschitz argument of Section 13.2 uses only bounded positive continuous factors and works with $u=v=1$. The finite construction and exponent comparison in the same section now apply, yielding (26) with $\alpha=0.735$ in place of the half-occupancy condition. With $k=j-i$ the midpoint score is $k/n$, exactly as prescribed by Section 13.2. The new issue is to justify (40) and (46)–(47) at this larger value of $\alpha$.
