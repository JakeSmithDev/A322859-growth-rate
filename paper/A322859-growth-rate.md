# The exponential growth rate of OEIS A322859

**Jacob Oakwood**

12 December 2026

## Abstract

Let $a(n)$ be the number of permutations $p$ of $0,\ldots,n-1$ for which the numbers $2p(i)-i$ are pairwise distinct (OEIS A322859). We prove that the limit $\rho=\lim_{n\to\infty}(a(n)/n!)^{1/n}$ exists and equals $e^V$, where $V$ is the supremum of an explicit concave functional over a convex set of densities on the unit square with uniform marginals. A computer-assisted certificate in exact rational arithmetic gives $0.784690054561067457641304236\le\rho\le0.784690054561067457641304330$. The theorem determines only this limit: the error terms are ineffective, no bound for a particular $n$ is claimed, and no asymptotic formula of the form $a(n)\sim c\thinspace n!\thinspace\rho^n$ is claimed. That $a(n)/n!$ decays exponentially was known before this work. The proof and the computations were produced with AI systems. The limit statement has been formalized and machine-checked in Lean 4 with Mathlib; the numerical enclosure has not. At the time of writing the argument has not been refereed by a human specialist.

## 1. Introduction

### 1.1. The problem

Sequence A322859 of the On-Line Encyclopedia of Integer Sequences [1] counts the permutations $p$ of $0,\ldots,n-1$ for which the $n$ numbers $2p(i)-i$ are pairwise distinct. We write $a(n)$ for this count and call $2p(i)-i$ the *score* of row $i$. In geometric terms, $a(n)$ is the number of ways to place $n$ points on an $n$ by $n$ board, one in each row and one in each column, so that no two of them lie on a common line $2y-x=\mathrm{const}$. The first values are $1,1,2,4,14,52,256,1396$; Appendix B lists $a(0),\ldots,a(22)$.

The formula section of the OEIS entry records two conjectures:

- $n!\sim n^{1+o(1)}a(n)$;
- $(n-2)a(n-1)\le a(n)\le(n-1)a(n-1)$.

Neither holds; Section 1.4 says who showed this. The subject of this paper is the exponential rate at which $P_n=a(n)/n!$ decays.

### 1.2. Results

**Theorem 1.1 (main theorem).** Let $a(n)$ count permutations of $0,\ldots,n-1$ with all $2p(i)-i$ distinct. Changing to $1,\ldots,n$ translates every score by one. Write $P_n=a(n)/n!$. Then

$$
\lim_{n\to\infty}\frac{\log P_n}{n}
 = V := \sup_g \left\lbrace-\int_{[0,1]^2}g\log g-1
                       -\int_{-1}^2 (1-Tg)\log(1-Tg)\right\rbrace.
\qquad (1)
$$

Here and below logs are natural, $0\log 0=0$, and the supremum is over nonnegative densities with both coordinate marginals equal to 1 and $Tg\leq 1$ almost everywhere. Extend a density by zero outside the unit square and set

$$
(Tg)(s)=\frac12\int_0^1 g(x,(s+x)/2)\thinspace dx.
$$

We call $f=Tg$ the score density and $h=1-f$ the vacancy density on $[-1,2]$. Write $\Phi(g)$ for the expression in braces. If $\int g\log g=+\infty$, set $\Phi(g)=-\infty$. The proof of (1) uses no external enumeration theorem.

In terms of $a(n)$ itself: the limit

$$
\rho:=\lim_{n\to\infty}\left(\frac{a(n)}{n!}\right)^{1/n}
$$

exists, and $\rho=e^V$.

**Theorem 1.2 (numerical value; computer-assisted).** The constants $V$ and $\rho=e^V$ of Theorem 1.1 satisfy

$$
\begin{aligned}
 -0.242466474121626914440943029 &\le V\cr
 &\le -0.242466474121626914440942909,\cr
 0.784690054561067457641304236 &\le \rho\cr
 &\le 0.784690054561067457641304330.
\end{aligned}
$$

In particular $\rho=0.784690054561067457641304\ldots$ and $\rho<1$.

The derivation is in Section 7. It combines statements that are proved in full (Lemmas 7.1, 7.3, 7.4 and 7.5) with the execution of an exact-arithmetic verifier on a rational witness (Computation 7.7); this is the sense in which Theorem 1.2 is computer-assisted.

**Conventions.** Statements called Theorem, Proposition or Lemma are proved in full in this paper, except that Theorem 1.2 is computer-assisted in the sense just described. Short lemmas are often stated together with their reasons; where a lemma is not followed by a separate proof, the justification is contained in its statement. A *Remark* is commentary and is not used in any proof. A *Computation* reports what a program did and what it printed. The *Checks* of Appendix A are consistency checks on which no proof depends. Equation numbers run from (1) to (21) through the whole paper.

### 1.3. Scope

Theorem 1.1 gives only the limit $\rho=\lim_{n\to\infty}(a(n)/n!)^{1/n}$; equivalently, $\log P_n=Vn+o(n)$. Every $o(n)$ and $o(1)$ in the proof is ineffective: no rate of convergence is stated or claimed, and no bound for any particular finite $n$ is claimed. In particular, no formula of the form $a(n)\sim c\thinspace n!\thinspace\rho^n$ is claimed, and nothing is claimed about a possible polynomial factor.

The exact values in Appendix B show a parity oscillation. The ratio $a(n)/(n\thinspace a(n-1))$ equals $0.77760$, $0.79259$, $0.77822$ and $0.79179$ for $n=19,20,21,22$, on alternating sides of $\rho=0.78469\ldots$. The data are also still far from the limit: $(1/n)\log P_n=-0.22197$ at $n=22$, while $V=-0.24247\ldots$.

Finally, $V$ is identified as the value of a variational problem. No closed form for $V$ or $\rho$ is given.

**Remark 1.3 (other scoring rules; not proved in this paper).** The argument is not specific to the score $2p(i)-i$. For coprime positive integers $u$ and $v$, let $P_n(u,v)$ be the fraction of permutations for which the numbers $up(i)-vi$ are pairwise distinct, and define $T_{u,v}$, $\Phi_{u,v}$ and $V_{u,v}$ as in Theorem 1.1, with the score interval $[-1,2]$ replaced by $[-v,u]$ and with

$$
(T_{u,v}g)(s)=\frac1u\int_0^1 g(x,(s+vx)/u)\thinspace dx,\qquad -v\le s\le u.
$$

A written account of the changes needed to prove $\lim_{n\to\infty}n^{-1}\log P_n(u,v)=V_{u,v}$ is part of the archive named in the Acknowledgments (folder `slopes/`). It has been read by two AI referees, but it is not included in this paper and nothing here relies on it. For $u=v=1$, the scores $p(i)-i$ of OEIS A099152 (non-attacking semi-queens on an ordinary board), the limit statement has also been formalized in Lean 4 (`main_theorem11` in the same archive), and an exact-arithmetic certificate similar to the one of Section 7 gives $e^{V_{1,1}}=0.655453185868347409\ldots$; that value is not formalized. In this case the first step of Section 4 has to be changed: mixing with the uniform density gives no slack, because the uniform density already fills the central score line, and a different interior profile is used.

### 1.4. Prior work and credit

**Exponential decay is not new.** That $a(n)/n!$ decays exponentially, which already refutes the conjecture $n!\sim n^{1+o(1)}a(n)$ of the OEIS entry, is not new. The description of a pull request by jatin6 to the Left to Solve project [9], merged on 28 Nov 2026, contains a written argument using the Azuma–Hoeffding inequality that gives $a(n)/n!\le\exp(-n/2048)$ for even $n\ge4$, and it draws that conclusion explicitly. Exponential decay also appears to follow from the counting theorem for rainbow perfect matchings of Perarnau and Serra [5] (2013) after a short reduction; that reduction is not written out here and we have not checked it in detail. A further written proof dated 10 Dec 2026 has been reported to us, but we have not been able to identify a citable source for it. This paper does not claim the first disproof of that conjecture.

**The second conjecture.** The counterexample $a(4)=14>3\thinspace a(3)=12$ to the second conjecture of the entry was recorded on 28 Nov 2026 in the Left to Solve project, in the pull requests of jatin6 [9] and pmcao [10]; the latter contains a proof checked in Lean. From the values in Appendix B the lower inequality of that conjecture also fails at $n=9$ and for $11\le n\le22$.

**Method precedents.** The entropy upper bound of Section 3 has a precedent in Luria's random-order entropy bound [3]. The overall scheme has a precedent in Simkin's variational scheme for the $n$-queens problem [2], whose closing remarks suggest that the method could plausibly apply to the semi-queens variant. The present paper carries the scheme out for score lines of slope 2, where it is simpler because fewer than half of the score lines are occupied. Further work on the $n$-queens problem includes [6], [7] and [8]. The toroidal semiqueens count of Eberhard, Manners and Mrazović [4] is used only in a consistency check (Appendix A.2).

**What is new.** What is claimed as new is the existence of the limit and its identification as the value of a variational problem (Theorem 1.1), and its numerical value (Theorem 1.2).

### 1.5. Outline

Section 2 fixes notation and proves three elementary facts. Section 3 proves $\limsup n^{-1}\log P_n\le V$ by an entropy argument in which the rows of a uniform valid permutation, together with $2n$ auxiliary rows that record the vacant scores, are exposed in random order. Section 4 shows that the supremum $V$ is approached by Lipschitz densities that stay strictly inside the constraints, and turns such a density into fractional weights on the $n$ by $n$ board. Section 5 states a counting lemma for boards carrying such weights and analyses a weighted random greedy process. Section 6 completes the partial matchings produced by the process to permutations, counts them, and deduces $\liminf n^{-1}\log P_n\ge V$ and Theorem 1.1. Section 7 evaluates $V$ by means of a dual formulation, a floating-point computation that proposes a nearly optimal dual point, and an exact rational certificate. Appendix A records consistency checks that the proof does not use, and Appendix B lists exact values of $a(n)$.

## 2. Setup and elementary facts

Throughout, $a(n)$, $P_n$, $T$, $\Phi$ and $V$ are as in Theorem 1.1. A density is called *feasible* if it is admitted in the supremum (1), that is, if it is nonnegative, both of its coordinate marginals equal 1, and $Tg\le1$ almost everywhere.

### 2.1. Geometry and strict concavity

**Lemma 2.1 (geometry and strict concavity).** For a bounded test function $b$, changing variables $s=2y-x$ gives $\int b(s)Tg(s)\thinspace ds=\int b(2y-x)g(x,y)\thinspace dx\thinspace dy$. In particular $\int f=1$, $\int h=2$. Also $\Vert Tu\Vert_1\leq\Vert u\Vert_1$ by applying the identity to $|u|$, and $\Vert Tu\Vert_\infty\leq\Vert u\Vert_\infty/2$. Write $\varphi(w)=w\log w$. Its second derivative is $1/w$ on $(0,\infty)$, and continuity at zero together with $\varphi(tw)=t\varphi(w)+tw\log t<t\varphi(w)$ for $w>0$ and $0<t<1$ gives strict convexity on $[0,\infty)$. The feasible set is convex. Thus $\Phi$ is strictly concave on finite-entropy densities that differ on a set of positive area. The inequality $\varphi(w)\ge w-1$ follows from the tangent at 1.

### 2.2. The factorial estimate

**Lemma 2.2 (factorial estimate).** For $m\geq 1$, monotonicity puts $\int_1^m\log x\thinspace dx$ between $\log((m-1)!)$ and $\log(m!)$. Thus $\log(m!)=m\log m-m+O(\log(m+1))$. Changing the constant makes the estimate valid at $m=0$ as well.

### 2.3. The uniform density

**Lemma 2.3 (uniform density).** For $g=1$, the density $K=T1$ is $(1+s)/2$ on $[-1,0]$, $1/2$ on $[0,1]$, $(2-s)/2$ on $[1,2]$, and zero elsewhere. This follows by measuring $[0,1]\cap[-s,2-s]$. Thus

$$
\int_{-1}^2\varphi(1-K)=4\int_{1/2}^1w\log w\thinspace dw+\tfrac12\log(\tfrac12)=-\tfrac34,
$$

using the antiderivative $w^2(\log w/2-1/4)$. Consequently $\Phi(1)=-1/4$. Since the uniform density is feasible, this gives $V\ge-1/4$, which is used in Section 3.1; the function $K$ is used again in Section 3.3.

### 2.4. Notation by section

No symbol has been renamed in the proofs, and several letters are reused with different meanings in different sections. The main reuses are listed here; each meaning is local to the place indicated.

- $m$: an integer in Lemma 2.2 and in Appendix A.1; in Section 3, $m_i=\max_j p_{ij}$, and in Section 3.2 also the mass $m$ in the integral $\int_0^1\log(u^d+m)\thinspace du$; in Sections 5 and 6, $m=n-r$ is the number of steps of the process; in Section 7.3, $m=\int G$.
- $d$: in Section 3.2, the exponent $d\in\lbrace1,2\rbrace$; in Section 4, $d=\int(g-p)$; in Lemma 5.3, the bounds $d_j$; in Section 6, $d=1-C_1/n$; in Section 7, the function $d(u,v)=u\log(u/v)-u+v$ (Section 7.1) and a polynomial degree $d$ (Section 7.2).
- $B$: in Sections 4 to 6, an upper bound for a density or, divided by $n$, for the weights; in Section 7, the function $B(y)$, one of the three functions $A$, $B$, $H$.
- $C$: in Sections 5 and 6, $C$, $C_0$ and $C_1$ denote constants; in the truncation step of Section 4, $C(y)$ is the column integral of $g-p$; in Sections 7.3 and 7.4, $C(y)$ is the column integral of $G$.
- $L$: in Section 5, $L=\log n$; in Section 7.4, the polynomial that gives $H$ on the first score panel.
- $r$: in Sections 5 and 6, $r=\lceil n/L^2\rceil$; in Section 7.2, the index $r\in\lbrace-1,0,1\rbrace$ of a score panel; in Section 7.4, a bound for a sup norm.
- $b$: in Section 2.1, a bounded test function; in Sections 4 to 6, the lower bound in $b\le g\le B$ and $b/n\le w_e\le B/n$; in Sections 7.1 and 7.2, the function $b=\log B$; in Section 7.4, a rational series center, and the numbers $b_i$ of the range enclosure.
- $h$: in Sections 1 and 2, the vacancy density $h=1-f$; in Section 3, $h_k$ is the probability that label $k$ is vacant under the uniform valid permutation; in Section 4.1, $h_s=1-\lambda_s$ is the vacancy of label $s$ under the target weights; in Section 7.3, $h_0$ is a lower bound for $H$.

## 3. Upper bound

**Proposition 3.1 (upper bound).** $\limsup n^{-1}\log P_n\leq V$.

*Proof.* The argument runs to the end of Section 3.3. Fix $n\ge2$. Take a uniform valid permutation. There is one, since the reverse permutation gives a strictly decreasing score. Use the $3n$ score labels $S_n=\lbrace-n,\ldots,2n-1\rbrace$, including unused endpoints. Add $2n$ distinct auxiliary rows. Assign them a uniformly random bijection onto the vacant labels. Each real row records its chosen column, which also specifies its score. Each auxiliary row records only its score. The resulting vector $X$ is uniform on $a(n)(2n)!$ outcomes.

Let $p_{ij}=\Pr(p(i)=j)$, $\sigma(i,j)=2j-i$, and

$$
h_k=1-\sum_{\sigma(i,j)=k}p_{ij}.
$$

The summands describe disjoint events, so $h_k$ is the probability that label $k$ is vacant. Each auxiliary row has distribution $(h_k/(2n)) _ k$. Define

$$
D_n=\frac1n\sum_{ij}p_{ij}\log(np_{ij}).
$$

### 3.1. A weighted exposure inequality

**Lemma 3.2 (weighted exposure inequality).** For a discrete law $q$, put $H(q)=-\sum_z q_z\log q_z$. Suppose $q$ is supported on an available set $E$ and $w_z>0$ on its support, $w_z\geq0$ elsewhere. Then

$$
H(q)\leq \log\sum_{z\in E}w_z-\sum_z q_z\log w_z .
\qquad (2)
$$

*Proof.* Indeed, apply concavity of $\log$ to $w_z/q_z$ with weights $q_z$ on the support. The average of these ratios is at most $\sum_Ew_z$. Zero-probability terms are omitted throughout. $\square$

For any fixed row order, the probability of a vector is the product of successive conditional probabilities. Taking negative logs and expectations expresses $H(X)$ as the sum of the mean conditional entropies. In particular conditioning gives an upper bound of the sum of unconditional entropies by using (2) with each marginal as $w$ and all choices available.

Apply the last observation first to the real permutation. It gives $\log a(n)\le n\log n-nD_n$. When $D_n>2$, we have $n^{-1}\log P_n\le -1+o(1)$, sufficient since $V\ge -1/4$. Hence consider the indices with $D_n\le2$. Put $m_i=\max_j p_{ij}$. Splitting off an atom of mass $m_i$ gives

$$
H(p_{i\cdot})\le\log 2+(1-m_i)\log n.
$$

The binary entropy is at most $\log 2$ and the conditional entropy of the other choices at most $\log n$, both by (2) with unit weights. Therefore

$$
\frac1n\sum_i m_i\leq\frac{2+\log 2}{\log n}.
\qquad (3)
$$

### 3.2. Independent clocks, including the auxiliary rows

Assign independent uniform times in $[0,1]$ to all $3n$ rows, independently of $X$. Ties have probability zero. For each fixed time vector apply (2) conditionally in increasing time order, with each row's unconditional marginal as weights. Take $E$ to be all choices whose necessary resources have not appeared before. These resources are a column and a score for a real row, only a score for an auxiliary row. Conditional support is a subset of $E$. Averaging the last term of (2) over the preceding observations gives precisely that row's marginal entropy.

To bound the first term, fix the entire completed vector and the given row's time $t$. Its actual choice is always available. For a different choice $j$ of a real row $i$, the owner of column $j$ and the owner of score $2j-i$ are both other rows. They are distinct, since an owner of both would have to be a real row $i'$ with $2j-i'=2j-i$, forcing $i'=i$. This is impossible for a different choice. Thus both owners occur later with probability $(1-t)^2$. For an auxiliary row every different label has one other owner, later with probability $1-t$. By concavity of $\log$, the mean log available weight is at most

$$
\int_0^1\log(u^d+m)\thinspace du,
$$

where $u=1-t$, $d=2$ and $m=m_i$ for a real row, or $d=1$ and $m=1/(2n)$ for an auxiliary row. Indeed, if the actual choice has weight $w$, the conditional expected weight available is $w+(1-w)u^d\leq m+u^d$. We conditioned on the completion only for this expectation over clocks, after applying the entropy inequality.

This integral is at most $-d+(3+\log 2)\sqrt m$. Subtract $\int_0^1d\log u\thinspace du=-d$ and bound the difference by $\int_0^1\log(1+m/u^2)\thinspace du$. For $d=1$ the difference is $\int_0^1\log(1+m/u)\thinspace du$, which is at most the same integral because $\log(1+m/u)\le\log(1+m/u^2)$ on $(0,1]$; the estimate also uses $m\le1$. On $[0,\sqrt m]$ integrate $\log(2m/u^2)$, obtaining $(2+\log 2)\sqrt m$. On $[\sqrt m,1]$ integrate $m/u^2$, obtaining at most $\sqrt m$. By (3) and $(\sum_i\sqrt{m_i})^2\le n\sum_i m_i$, the total error is $o(n)$. Consequently

$$
\begin{aligned}
\log a(n)+\log((2n)!)
&\leq n\log n-nD_n +2n\log(2n)\cr
&\quad-\sum_{k\in S_n}h_k\log h_k-4n+o(n).
\end{aligned}
$$

Subtracting both factorial logs gives

$$
\frac1n\log P_n\leq -D_n-1-\frac1n\sum_{k\in S_n}\varphi(h_k)+o(1).
\qquad (4)
$$

### 3.3. An exact comparison with the continuum

Give the cell $[i/n,(i+1)/n)\times[j/n,(j+1)/n)$ constant density $g_n=np_{ij}$. Its marginals are uniform because each row and column sum of $p$ is 1. Also $\int\varphi(g_n)=D_n$. Conditional on this cell, the score has the law of $(2j-i+2U-W)/n$ with independent uniform $U,W$ on $[0,1]$. The cell has mass $p_{ij}/n$. Therefore

$$
Tg_n(s)=\sum_{k\in S_n}(1-h_k)K(ns-k).
$$

For each real $z$ we have $\sum_{k\in\mathbb Z}K(z-k)=1$ almost everywhere. To see this, condition on $U$ in $2U-W$. Its conditional density is the indicator of a unit interval whose integer translates tile the line up to endpoints. Extend $h_k$ as 1 outside $S_n$. Now $1-Tg_n(s)=\sum_k h_k K(ns-k)\ge0$, so $g_n$ is feasible, including the capacity constraint. Convexity and integration give

$$
\int_{-1}^2\varphi(1-Tg_n)\leq
  \int_{\mathbb R}\sum_k K(ns-k)\varphi(h_k)\thinspace ds
  =\frac1n\sum_{k\in S_n}\varphi(h_k).
$$

The left integrand extended to the line vanishes off the score interval, and the right sum has only finitely many nonzero terms. Substitution in (4) proves the proposition. $\square$

**Remark 3.3 (stress test).** The probability $(1-t)^2$ would be incorrect if a score had no owner, or if a competing cell could share both owners. The auxiliary bijection eliminates the first possibility and row injectivity in a fixed column eliminates the second. The interpolation uses the true score kernel of a cell. No assumption of equal occupation of even and odd score labels enters the argument.

## 4. Approximating a target from the interior

**Lemma 4.1 (approximation from the interior).** In (1) the same supremum is obtained using Lipschitz densities $g$ such that for some constants $b,B,\eta>0$,

$$
 b\le g\le B,\qquad Tg\le 1-\eta.
\qquad (5)
$$

No prior regularity, existence or numerical location of a maximizer is needed.

*Proof.* Take a feasible density of finite entropy. First mix it with weight $\delta\in(0,1)$ of the uniform density. By concavity the new value is at least $(1-\delta)\Phi(g)+\delta\Phi(1)$, and $\delta$ can be arbitrarily small. Rename this mixture $g$. It satisfies $g\ge\delta$ and $Tg\le1-\delta/2$.

*Truncation with exactly uniform marginals.* For $M>1$ put $p=\min(g,M)$. Let $R(x)$ and $C(y)$ be the row and column integrals of $g-p$, and let $d=\int(g-p)$. Then $0\le R,C\le1$ almost everywhere and $\int R=\int C=d$. Define

$$
 u(x,y)=p(x,y)+R(x)+C(y)-d.
$$

Integration along either coordinate gives 1. As $M\to\infty$, $d\to0$ by integrability. For large $M$, $\delta/2\le u\le M+2$. In the formula for $T$, the $R$ term contributes at most $d/2$ and the $C$ term at most $d$ by the substitution $y=(s+x)/2$. Thus $Tu\le1-\delta/2+3d/2\le1-\delta/4$ for large $M$. Explicitly, the bounds $\delta/2\le u\le M+2$ hold once $d\le\delta/2$, and the bound on $Tu$ holds once $d\le\delta/6$ (with $M\ge\max(1,\delta)$ in both cases). Further, $\Vert g-u\Vert_1\le4d$ and $\varphi$ has bounded derivative on $[\delta/4,1]$, so the vacancy integrals converge. For the board integral the truncation error is at most $\int_{\lbrace g>M\rbrace}g\log g$, which tends to zero since the positive part is integrable. The subsequent correction has $L^1$ norm at most $3d$. On $[\delta/2,M+2]$ the derivative of $\varphi$ is bounded by $1+|\log(\delta/2)|+\log(M+2)$. Since $d\log M\le\int_{\lbrace g>M\rbrace}g\log g$, the change from the correction tends to zero too.

*Smoothing at the boundary.* Fix this $u$, with upper bound $B$. Let $v$ be the mean of $u((x-a)\bmod 1,(y-c)\bmod 1)$ over $0\le a,c\le\epsilon$, for $\epsilon<1/2$. All translates have uniform marginals, so the same is true of $v$. The moving averaging square has symmetric difference in area at most $2\epsilon(|\Delta x|+|\Delta y|)$ under a shift, by comparing the two coordinate intervals separately. This gives a Lipschitz representative of $v$. It has the same pointwise bounds, and convexity yields $\int\varphi(v)\le\int\varphi(u)$.

Use zero extensions to the plane to compare a wrapped translate on the board with the ordinary translate of $u$. They agree except in the two vertical boundary strips of total width $2a$ and the two horizontal strips of total width $2c$. Their values differ by at most $B$. On a section $y=(s+x)/2$ these strips cover at most $2a+4c$ in the $x$ coordinate. The ordinary translate projects to $Tu(s+a-2c)$ by substitution, with the projection integral here taken over the entire line. Thus, writing $\bar f(s)$ for the mean of $Tu(s+a-2c)$, we have

$$
 |Tv(s)-\bar f(s)|\le3B\epsilon.
$$

In particular $Tv\le1-\delta/8$ for small enough $\epsilon$. The two vacancy integrals for $Tv$ and $\bar f$ differ by $O_{\delta,B}(\epsilon)$, because the vacancies lie in $[\delta/8,1]$ and outside $[-3,4]$ both are 1. By convexity and translation invariance,

$$
\int_{\mathbb R}\varphi(1-\bar f)\le
 \int_{\mathbb R}\varphi(1-Tu).
$$

Hence $\Phi(v)\ge\Phi(u)-O_{\delta,B}(\epsilon)$. Choosing $\delta$, then $M$, then $\epsilon$ proves the lemma. The control of the wrapped strips is essential because a wrapped translation need not preserve score capacities. $\square$

### 4.1. Fractional weights on the finite board

**Lemma 4.2 (fractional weights on the finite board).** Fix $g$ satisfying (5). For each cell $e=(i,j)$ let

$$
 w_e=n\int_{\text{cell }e}g,\qquad
 \lambda_s=\sum_{\sigma(e)=s}w_e,\qquad h_s=1-\lambda_s.
$$

The weights sum to 1 at each row and each column, and $b/n\le w_e\le B/n$. We claim, uniformly in $s\in S_n$,

$$
 \lambda_s=(Tg)(s/n)+O_g(1/n).
\qquad (6)
$$

The Lipschitz property gives $w_{ij}=g(i/n,j/n)/n+O_g(n^{-2})$. On $2j-i=s$, the allowed $i$ lie in one parity class, and $i/n$ is in $[0,1)\cap[-s/n,2-s/n)$. Conversely every such $i$ supplies one legal $j$. These sample points are spaced $2/n$ apart. Multiply their function values by $2/n$ and compare to the integral of $g(x,(s/n+x)/2)$ over that interval. Each full mesh interval has error bounded by a Lipschitz constant times $(2/n)^2$, and at most two endpoint pieces have length at most $2/n$ each. Halving gives (6), including intervals with no sample. The function $Tg$ is Lipschitz because both clipping endpoints move by at most the score increment and the second argument moves by half that increment on the common interval. Thus for all sufficiently large $n$, $\lambda_s\le1-\eta/2$. Finally,

$$
 \frac1n\sum_e w_e\log(nw_e)\longrightarrow\int\varphi(g),
 \qquad
 \frac1n\sum_{s\in S_n}\varphi(h_s)\longrightarrow
                  \int_{-1}^2\varphi(1-Tg).
\qquad (7)
$$

For the first limit $nw_e$ is the cell average and differs from every cell value by $O_g(1/n)$. For the second use (6) and intervals of length $1/n$. In both cases $\varphi$ has bounded derivative on the compact positive range being used.

## 5. The weighted random greedy process

**Lemma 5.1 (counting lemma).** Consider an $n$ by $n$ board whose score labels form a set of size $O(n)$. No label occurs twice in any row or twice in any column. Suppose the cells have weights $b/n\le w_e\le B/n$, each row and column has weight 1, and every label has weight $\lambda_s\le1-\gamma$, for constants $b,B,\gamma>0$ independent of $n$. Let $A_n$ count permutations using distinct labels. Then there is $n_0$, depending only on $b$, $B$, $\gamma$ and the bound on the number of labels divided by $n$ (the label ratio), such that for all $n\ge n_0$

$$
 \log A_n\ \ge\ n\log n-2n-\sum_e w_e\log(nw_e)
          -\sum_s(1-\lambda_s)\log(1-\lambda_s)-o(n).
\qquad (8)
$$

We give the process and concentration estimates here, and finish the proof in Section 6. The error constants may depend on $b,B,\gamma$ and the bound on the number of labels divided by $n$.

**Remark 5.2 (use of the threshold and of the label hypothesis).** The threshold $n_0$ collects the conditions of the form "for all sufficiently large $n$" that occur in the proof, which runs from Section 5.1 to Section 6.2; the $o(n)$ in (8) depends on the same quantities as $n_0$. One such condition is not spelled out in the text: the proof of (11) uses $1/(nq)\le1/2$, which holds as soon as $r\ge2$, because $nq\ge r$ there. The hypothesis that the labels form a set of size $O(n)$ is used in the union bound of Section 5.3, where there is one process $D_v$ for each vertex $v$, and in the proof of (17) in Section 6.2, where an error of size $O(1/n+r/n)$ per label is summed over the labels.

### 5.1. Variables and stopping

*Proof of Lemma 5.1.* Regard a cell $e$ as a triple of vertices, its row, column and score, with the three types disjoint. Any two different vertices belong together to at most one triple. For a row and a column this is the definition of a cell, and for a row or column with a label it follows from the hypothesis. Put $\lambda_v=\sum_{e\ni v}w_e$, equal to 1 on rows and columns. Let

$$
 L=\log n,\quad r=\lceil n/L^2\rceil,\quad m=n-r,\quad
 q(k)=1-k/n,\quad q_v(k)=1-k\lambda_v/n.
$$

Take $n$ large enough that $0<r<n$. At step $k$, after choosing $k$ disjoint triples, $I_v$ indicates that $v$ is free. For a vertex set $U$ write

$$
 Y_U(k)=\prod_{v\in U}\frac{I_v}{q_v(k)},\quad
 D_v(k)=\sum_{e\ni v}w_e Y_{e\setminus\lbrace v\rbrace}(k),\quad
 Z(k)=\sum_e w_e Y_e(k).
$$

Crucially, $D_v$ omits $v$ even if $v$ has been used. Initially $D_v(0)=\lambda_v$. For $k<m$ choose one triple with conditional probability $w_eY_e(k)/Z(k)$, then occupy its vertices. The process is run up to $m$ choices, subject to the following stop.

Let $E_k=\max_v|D_v(k)-\lambda_v|$ and stop at the first $k$ with $E_k>1/2$, or at $m$ if this never happens. Denote the stop by $\tau$. Freeze the tracked variables and their time arguments after $\tau$. Before the stop there are $n-k$ free rows. Summing their contributions gives

$$
 Z(k)=q(k)^{-1}\sum_{i\text{ free row}}D_i(k)
     =n(1+\theta_k),\qquad |\theta_k|\le E_k.
\qquad (9)
$$

In particular there is an available triple at every required step before stopping.

### 5.2. Conditional changes

Let $\mathcal F_k$ be the history through $k$ choices. In this subsection assume $k<\tau$ and abbreviate $q=q(k)$ and $q_v=q_v(k)$. For a free vertex $v$ its conditional probability of being taken next is

$$
 a_v=\frac{D_v(k)}{q_v Z(k)},\qquad
 \left|a_v-\beta_v\right|\le\frac{4 E_k}{n q_v},
 \qquad \beta_v=\frac{\lambda_v}{n q_v}.
\qquad (10)
$$

Indeed the numerator of the error after multiplying by $n q_v$ is $D_v-\lambda_v-\lambda_v\theta_k$ divided by $1+\theta_k$, with absolute value at most $4E_k$. The probability that two specified different vertices are both taken is at most $2B/(n^2 q^3)$, by the one-triple property, (9), and $q_v\ge q$.

For $|U|\le3$ we now obtain

$$
 \left|\mathbb E[\Delta Y_U\mid\mathcal F_k]\right|
 \le C Y_U(k)\left(\frac{E_k}{nq}+\frac{1}{n^2q^3}\right),
\qquad (11)
$$

where $\Delta$ means the next value minus the current one, and $C$ denotes constants independent of $n,k$. If a vertex of $U$ is used, both values vanish. Otherwise the expected next value divided by the current one is the probability that all vertices of $U$ escape divided by $\prod_{v\in U}(1-\beta_v)$. This uses $q_v(k+1)=q_v(1-\beta_v)$. The escape probability differs from $1-\sum_{v\in U}a_v$ by at most the sum of the three or fewer pair probabilities. Indeed if $j$ vertices are hit, the excess of $j$ over the indicator of a hit is between 0 and $\binom j2$. The denominator differs from $1-\sum\beta_v$ by at most $4/(nq)^2$ by expansion and is at least $1/8$ since $nq\ge r\to\infty$. Applying (10) proves (11).

For later use let $(c_e)$ be any deterministic array with $|c_e|\le C_0$ and define

$$
 W_c(k)=\frac1n\sum_e w_e c_e Y_e(k).
$$

Both $U_k=D_v(k)$ and $U_k=W_c(k)$ obey

$$
 \left|\mathbb E[\Delta U_k\mid\mathcal F_k]\right|
 \le C\left(\frac{E_k}{nq}+\frac{1}{n^2q^3}\right),
 \qquad |\Delta U_k|\le\frac{C}{nq^2}.
\qquad (12)
$$

For the first estimate sum (11) with absolute coefficients. These sums of current absolute terms are at most $D_v\le3/2$ and $C_0Z/n\le3C_0/2$, respectively. For the second estimate the change in reciprocal factors for surviving terms is at most a relative $(1-1/(nq))^{-3}-1\le 48/(nq)$, by integrating the derivative on $[0,1/2]$. For $D_v$ each of the three newly used vertices other than $v$ itself kills at most one term, each at most $B/(nq^2)$. For $W_c$ the total absolute weight removed is at most $(C_0/n)\sum_{u\text{ taken}}D_u/q_u\le 9C_0/(2nq)$. These bounds also cover the step entering the stop. Later all increments are zero.

### 5.3. Simultaneous concentration

**Lemma 5.3 (tail inequality).** If successive random differences $X_j$ have conditional mean zero given the past and $|X_j|\le d_j$ with deterministic $d_j$, then for $z>0$,

$$
 \Pr\left(\left|\sum_jX_j\right|\ge z\right)
       \le 2\exp\left(-\frac{z^2}{2\sum_j d_j^2}\right).
\qquad (13)
$$

*Proof.* If every $d_j$ vanishes the sum is zero. Otherwise bound $\exp(tX_j)$ by the chord joining its values at $\pm d_j$. Conditional expectation is at most $\cosh(td_j)\le\exp(t^2d_j^2/2)$, where the series comparison uses $(2k)!\ge2^k k!$. Iterating conditional expectation bounds the exponential moment of the sum by $\exp(t^2\sum d_j^2/2)$. On the upper tail the exponential is at least $\exp(tz)$ for $t>0$. Taking $t=z/\sum d_j^2$ and repeating for the negative sum proves (13). $\square$

*Application (proof of Lemma 5.1, continued).* Track all $D_v$ and any family of at most $n$ deterministic arrays $c$ bounded by a common $C_0$. For each process in (12) subtract the conditional mean from each increment. The centered increments are bounded by $2CL^4/n$, since $q\ge L^{-2}$. By (13) the probability that any one partial sum exceeds $n^{-1/3}$ in absolute value is at most $2\exp(-c_\ast n^{1/3}/L^8)$ for some $c_\ast>0$. There are $O(n^2)$ choices of process and end time, so with probability tending to 1 none exceeds this bound.

On that event, for $k\le\tau$, (12) gives

$$
 E_k\le a+C\sum_{j<k}\frac{E_j}{n-j},\qquad
 a=n^{-1/3}+CL^6/n .
$$

The $L^6/n$ term bounds the sum of $1/(n^2q^3)$ over all steps. Induction gives $E_k\le a\prod_{j<k}(1+C/(n-j))$ because expanding the product by the last factor selected gives 1 plus the sum of each new factor's increment times the preceding product. This is at most $a\exp(C\sum_{i=r+1}^n 1/i)\le a(n/r)^C\le aL^{2C}$, using the integral of $1/x$. For sufficiently large $n$ it is less than $n^{-1/4}$. This excludes a threshold crossing, including on the last step. Summing (12) also for the $W_c$ gives

$$
 \max_{k\le m} E_k\le n^{-1/4},\qquad
 \max_{k\le m,c}|W_c(k)-W_c(0)|=o(1)
\qquad (14)
$$

with probability tending to 1. For the second assertion the error is at most $a+C n^{-1/4}\log(n/r)$. These are uniform deterministic error bounds on the displayed event. Here and below $o(1)$ refers to $n\to\infty$ with the target bounds fixed.

## 6. Completion and counting

### 6.1. A replacement for every pair

*Proof of Lemma 5.1, continued.* Fix a row $i$ and column $j$, whether free or occupied. A chosen cell $(a,b')$ is a candidate for $(i,j)$ if $a\ne i$, $b'\ne j$, and the two labels

$$
 \sigma(i,b'),\qquad \sigma(a,j)
$$

are distinct and both unused. Write $N_{ij}(k)$ for the number of candidates after $k$ choices, frozen from $\tau$ onward. In the switching phase at the end of this subsection, the same definition is applied to the current matching and the current set of used labels. For any fixed new label, at most one existing candidate has that first label, since the chosen columns are distinct and row $i$ has distinct labels. At most one has that second label by the analogous column property. Hence at most two candidates are lost in a step, and at most one is added.

Before stopping, any free label has conditional probability at most $3/(n\gamma)$ of being taken, because $D_s\le3/2$, $Z\ge n/2$ and $q_s\ge\gamma$. Thus the expected loss is at most $6N_{ij}(k)/(n\gamma)$.

There is a positive lower bound on the chance to add a candidate during each of the first $k_0=\lfloor n/10\rfloor$ steps before stopping. Among all $n^2$ possible $(a,b')$ the used rows and columns exclude at most $2kn$ cells, and the used labels exclude at most $kn$ more, since each label occurs at most $n$ times. A previously used first or second cross label excludes at most another $2kn$ cells in total. The equalities $a=i$, $b'=j$ exclude at most $2n$ cells. Finally $\sigma(i,b')=\sigma(a,j)$ excludes at most $n$ cells, since for a fixed $a$ there is at most one such $b'$. Thus at least $n^2-5kn-3n\ge n^2/3$ cells remain for all large $n$. Their own labels differ from both cross labels by injectivity in their column and row. Choosing any of these cells therefore creates a candidate, and each has probability at least $(b/n)/(3n/2)$ by (9). In particular one may take $c_0=2b/9$.

Set $C_1=6/\gamma$ and $N=N_{ij}$. We have proved

$$
 \mathbb E[\Delta N\mid\mathcal F_k]\ge
 c_0\thinspace{\bf1} _ {k<k_0}-(C_1/n)N(k) \quad (k<\tau).
\qquad (15)
$$

Let $\xi_k$ be the actual increment of the stopped process minus its conditional expectation. It has absolute value at most 3. For $n>2C_1$ put $d=1-C_1/n$. Without conditioning on a good run, apply (13) to $\sum_{k<m}d^{m-1-k}\xi_k$. Its absolute value is at most $n^{2/3}$ except with probability at most $2\exp(-n^{1/3}/18)$. Summing over $n^2$ pairs still gives a probability tending to zero. Intersect with (14). On this intersection we can iterate (15) through step $m$, obtaining simultaneously

$$
 N_{ij}(m)\ge c_0 k_0 d^m-n^{2/3}\ge c_2 n
\qquad (16)
$$

for some $c_2>0$ and all large $n$. Indeed $m\ge k_0$ and $\log(1-z)\ge-2z$ for $0\le z\le1/2$ by integration, giving $d^m\ge e^{-2C_1}$.

*Switch and inverse.* For a free row $i$ and free column $j$ choose a candidate $(a,b')$. Remove it and add $(i,b')$ and $(a,j)$. The new cells have different rows and columns, meet no surviving row or column, and use two different unused scores. This increases the matching size by one. For any pair the candidate count drops by at most five, one for the deleted cell and at most two for each new score. Freeing an old score can only help. Since $5r=o(n)$, (16) permits $r$ successive switches. Resolve all choices by fixed orders. This fixes the completion as a deterministic map from partial matchings to full matchings before any preimages are counted, and the count that follows refers to this map. A full matching has at most $n^{2r}$ partial preimages: to undo one switch it suffices to know $(i,j)$, because the current cell in row $i$ identifies $b'$ and the current cell in column $j$ identifies $a$. Reversing the list of $r$ pairs recovers the partial matching. The log multiplicity is at most $2r\log n=o(n)$.

### 6.2. Probability of a typical ordered path

For each $0\le k<m$ define a deterministic array

$$
 c_e^{(k)}=\log(nw_e)-\log(1-k\lambda_{\sigma(e)}/n).
$$

These arrays are uniformly bounded because $nw_e\in[b,B]$ and $1-k\lambda_{\sigma(e)}/n\in[\gamma,1]$. Take precisely this family in (14). For the actually chosen $e_k$ the conditional mean of $c_{e_k}^{(k)}$ before the stop is $nW_{c^{(k)}}(k)/Z(k)$. On (14), (9) shows that this is

$$
 \frac1n\sum_e w_e c_e^{(k)}+o(1)
$$

uniformly in $k$. Apply (13) to the sum of the centered observations, putting observations and means equal to zero after the stop. With probability tending to one the difference between the sum and its conditional-mean sum is at most $n^{2/3}$, since the increments are bounded by a fixed constant. Intersecting with (14) and (16), we obtain

$$
\sum_{k<m}c_{e_k}^{(k)}
 =\sum_e w_e\log(nw_e)
   -\sum_s\int_0^1\lambda_s\log(1-t\lambda_s)\thinspace dt+o(n).
\qquad (17)
$$

For clarity, the first term before replacing $m/n$ by 1 has factor $m/n$, costing $O(r)$. For the score term the sum over cells sharing a label has weight $\lambda_s$. Each integrand has derivative bounded by $1/\gamma$ and absolute value at most $|\log\gamma|$, so the normalized left sum has error $O(1/n+r/n)$ per label. There are $O(n)$ labels. Substitution $u=1-t\lambda_s$ gives the integral $-\lambda_s-(1-\lambda_s)\log(1-\lambda_s)$, also valid for $\lambda_s=0$. The sum of all $\lambda_s$ is $n$.

The probability $\pi$ of any specific ordered path of this good event is the product of its transition probabilities. Its log satisfies

$$
\begin{aligned}
 \log\pi
 &=\sum_{k<m}\big[c_{e_k}^{(k)}-\log n-2\log q(k)-\log Z(k)\big]\cr
 &=-2n\log n+3n+\sum_e w_e\log(nw_e)
               +\sum_s\varphi(1-\lambda_s)+o(n).
\end{aligned}
$$

Indeed $\log Z(k)=\log n+O(n^{-1/4})$ by (9) and (14), and
$\sum_{k<m}\log q(k)=\log(n!)-\log(r!)-m\log n=-n+o(n)$
by the factorial estimate and $r\log n=o(n)$. The remaining $+n$ comes from (17). Each error is uniform over the specified paths.

*From paths to permutations.* The event has probability $1-o(1)$. If $B_n$ denotes the displayed expression for $\log\pi$ without its error, its number of paths is at least $(1-o(1))\exp(-B_n-o(n))$ by the maximum individual probability. A partial matching has at most $m!$ orders. Each full matching has at most $n^{2r}$ partial preimages under completion. Divide by both factors, use $\log(m!)=n\log n-n+o(n)$ since $0\le\log(n!)-\log(m!)\le r\log n$, and obtain exactly (8). $\square$

### 6.3. Conclusion and checks on the proof

*Proof of Theorem 1.1.* The A322859 labels have the required injectivity. Apply (8) to the weights of Section 4 with $\gamma=\eta/2$, subtract $\log(n!)$, divide by $n$ and use (7). This yields $\liminf n^{-1}\log P_n\ge\Phi(g)$ for each fixed target satisfying (5). Section 4 then gives $\liminf n^{-1}\log P_n\ge V$. Together with Section 3 this proves (1), and continuity of $\exp$ gives $\rho=e^V$. $\square$

**Remark 6.1 (stress test).** The weakest part of the completion argument would be extrapolating many early candidates to the end by an independence assumption. Inequality (15) uses a conditional upper bound on the hazard of each of the two required scores. The deterministic contraction factor $d$ in (16) permits a single concentration estimate for their accumulated losses for each pair. No independence among candidates or future leftover pairs is used. In the process estimate the omitted vertex in $D_v$ prevents an order-one jump on occupying $v$. The deterministic arrays in (17) are all fixed before the run, so selecting the array for the current time introduces no assumption of concentration for an adaptively chosen test.

## 7. The numerical value

This section evaluates $V$. Its parts do not all have the same status. Sections 7.1 and 7.3 are proofs. Section 7.2 describes a floating-point computation; it is computer-assisted, and its only role is to propose the weights that are tested afterwards. In Section 7.4 the identities and bounds (Lemmas 7.4 and 7.5) are proved, while the final enclosure (Computation 7.7) is computer-assisted: it is the output of an exact-arithmetic program run on one specific rational witness. Theorem 1.2 rests on that run.

The programs and data are shipped with this paper in the folder `certificate/`. It contains `code/spectral.py`, `code/certify.py`, `data/witness.json`, `data/spectral.txt` and `data/certify.txt`, and the file paths quoted in this section are relative to that folder. The verifier `code/certify.py` was re-run independently on `data/witness.json`, and the re-run reproduced the recorded output `data/certify.txt` exactly, line for line; the log of the re-run is the file `rerun-output.txt` shipped with the certificate.

### 7.1. A primal and dual pair

**Lemma 7.1 (primal and dual pair).** Let $A(x),B(y),H(s)$ be positive bounded functions bounded away from zero. Put

$$
 G(x,y)=A(x)B(y)H(2y-x),\quad
 D=-1-\int\log A-\int\log B-\int\log H+\int G+\int H-3.
\qquad (18)
$$

All one-dimensional row and column integrals are over $[0,1]$, score integrals over $[-1,2]$. For $u\ge0,v>0$ put $d(u,v)=u\log(u/v)-u+v$. Then

$$
 0\le d(u,v)\le (u-v)^2/v,\qquad
 D-\Phi(g)=\int d(g,G)+\int d(1-Tg,H).
\qquad (19)
$$

*Proof.* The first inequality uses $w\log w\ge w-1$, the second uses $\log w\le w-1$ for $w>0$ and continuity at zero. For the identity expand the two $d$ terms. The marginal integrals of $g$ are 1, the coefficient of $\log H$ combines to $Tg+1-Tg=1$, and the two masses total 3. $\square$

Hence $D$ is always an upper bound. A feasible $G$ with $H=1-TG$ attains it and must be the unique maximizer up to null sets.

For fixed $A,B$, write $c=T(AB)$. The part of (18) involving $H$ has integrand $H(1+c)-\log H$, minimized at $H=1/(1+c)$ by differentiation. Set $A=e^a,B=e^b$. The reduced dual is

$$
 D(a,b)=-1-\int a-\int b+\int\log(1+T(e^{a+b})).
\qquad (20)
$$

### 7.2. Galerkin calculation

**Computation 7.2 (Galerkin solve of the reduced dual; computer-assisted).** *Discretization (description of the program).* Fix the gauge $\int a=0$ by shifting a constant between $a,b$. Use shifted Legendre polynomials up to degree $d$ in $x$ for $a$, taking only even degrees above zero. For $b$ use all degrees up to $d$ in $\min(2y,2-2y)$. Reflection $(x,y)\mapsto(1-x,1-y)$ preserves (20) by reflecting the score. For this computation it suffices to search the symmetric family since the certificate below tests all feasible $g$ without a symmetry assumption.

Split the score into three unit intervals. At $s=r+t$, $r=-1,0,1$, split the section at $x=1-t$ when it lies in the board, so $2y=s+x$ does not cross a panel boundary inside a quadrature segment. Use $q$-point Gauss–Legendre quadrature on each outer and inner interval, including the factor $1/2$ in the inner weights. At each outer node let $X_j$ be the vector of basis values for $a+b$ at inner node $j$ and $w_j$ its weight. For the coefficient vector $z$ set

$$
 p_j=\frac{w_j e^{X_j\cdot z}}{1+\sum_l w_l e^{X_l\cdot z}},
 \qquad \mu=\sum_jp_j X_j .
$$

Differentiating the log at this node gives gradient $\mu$ and Hessian $\sum_jp_jX_jX_j^\mathsf{T}-\mu\mu^\mathsf{T}$. The linear term of (20) is minus the constant coefficient of $b$. The code starts each solve at zero and subtracts the linear solve of the Hessian against the gradient at every iteration. This is a polynomial Newton calculation without extrapolation.

*Selected rows of the raw output.* The full run, including gradient norms, is in `data/spectral.txt`. The calculation in `code/spectral.py` used NumPy. The last one or two binary64 digits can vary.

| Degree $d$ | Nodes $q$ | Dual value | Exponential |
|---:|---:|---:|---:|
| 0 | 16 | $-0.237692311106659$ | $0.788445249621890$ |
| 1 | 16 | $-0.241773271730903$ | $0.785234192159819$ |
| 2 | 16 | $-0.242465940693922$ | $0.784690473136594$ |
| 3 | 16 | $-0.242466345805163$ | $0.784690155249727$ |
| 4 | 20 | $-0.242466474096912$ | $0.784690054580461$ |
| 6 | 24 | $-0.242466474121622$ | $0.784690054561071$ |
| 8 | 32 | $-0.242466474121627$ | $0.784690054561067$ |
| 12 | 48 | $-0.242466474121628$ | $0.784690054561067$ |
| 20 | 80 | $-0.242466474121627$ | $0.784690054561067$ |

*Sampled values.* Sampling the last solution gives maximum score density $0.480509135823$ at $s=0.5$ and density range $[0.687745643846,1.274388523453]$. Sampling does not enclose a continuum extremum.

### 7.3. Turning small residuals into a rigorous error bound

**Lemma 7.3 (from small residuals to an error bound).** Suppose row and column integrals of $G$ and the function $H+TG$ differ from 1 in sup norm by at most $\epsilon$. Write $R(x),C(y)$ for the row and column integrals of $G$ and $m=\int G$. Repair it by

$$
 g=G+(1-R)+(1-C)-(1-m).
$$

Integration shows that both marginals now equal 1. Since $|1-m|\le\epsilon$, $|g-G|\le3\epsilon$. Thus

$$
 |1-Tg-H|\le \epsilon+\tfrac12(3\epsilon)=5\epsilon/2.
$$

If $G\ge g_0>3\epsilon$ and $H\ge h_0>5\epsilon/2$, this $g$ is feasible. The score interval has length 3, so (19) proves

$$
 D-\left(9/g_0+75/(4h_0)\right)\epsilon^2\le V\le D.
\qquad (21)
$$

The **square** of the residual is why a modest-degree polynomial suffices. The lower estimate uses an exactly feasible density despite having found the proposed weights with floating point.

### 7.4. Reproducing the certificate using integers

**Lemma 7.4 (polynomial identities).** In this paragraph write $z=2y$ and use $B_0(z)$ on $0\le z\le1$ and $B_0(2-z)$ on $1\le z\le2$ for $B(y)$. The three score panels of $H$ are $L,M,L^\ast$, where $p^\ast(t)=p(1-t)$. The witness has $A=A^\ast$ and $M=M^\ast$. Endpoint values may be chosen from either panel without changing integrals. Define

$$
 [p,q] (t)=\int_0^{1-t}p(x)q(t+x)\thinspace dx,\qquad
 S(p)=(p+p^\ast)/2.
$$

For the first half of the row integral after removing $A/2$, split $z$ at $x$. The part $z<x$ gives $\int_0^x B_0(z)L(1-x+z)\thinspace dz=[B_0,L]^\ast(x)$. The part $z>x$ gives $[M,B_0] (x)$ after substituting $z=x+u$. The second half is the first reflected in $x$, by $z\mapsto 2-z$. Thus

$$
 R=A\thinspace S([B_0,L]^\ast+[M,B_0]).
$$

For $0\le z\le1$, the column integral over $x<z$ is $B_0(z)\int_0^z A(x)M(z-x)\thinspace dx$. For $x>z$ use $x=z+u$. This gives

$$
 C(z/2)=B_0(z)\big([A,M^\ast]^\ast(z)+[L^\ast,A] (z)\big).
$$

For $s=t-1$ substitute $x=1-t+z$, obtaining $c(t-1)=[B_0,A]^\ast(t)/2$. For $s=t$, the part $0\le x\le1-t$ gives $[A,B_0] (t)/2$ and $x\mapsto1-x$ gives $[A,B_0] (1-t)/2$ for the rest. Hence $c(t)=S([A,B_0])(t)$. The last panel reflects the first. The score checks therefore use $L(1+c(t-1))$ and $M(1+c(t))$. As a cross-check the integral of $R$ must equal each of $\int C$ and $\int Hc$.

**Lemma 7.5 (range and series bounds).** The file `data/witness.json` specifies rational coefficients of $T_j(2t-1)$ for each of four polynomials, with $T_0=1,T_1(x)=x,T_{j+1}=2xT_j-T_{j-1}$. The verifier converts to ordinary powers and expands each integral by the binomial theorem. For $p(x)=\sum_j a_j x^j$ and $D_0\ge\deg p$ the range on $[0,1]$ is enclosed by the extreme numbers

$$
 b_i=\sum_{j\le i} a_j\binom ij/\binom{D_0}j,\qquad 0\le i\le D_0.
$$

Indeed the weights $\binom{D_0}i x^i(1-x)^{D_0-i}$ are nonnegative and sum to one. Their weighted mean of $\binom ij/\binom{D_0}j$ is $x^j$, by canceling factorials and expanding $(x+1-x)^{D_0-j}$. The verifier uses $D_0=256$.

For a positive rational center $b$, put $q=(p-b)/b$, $\Vert q\Vert_\infty\le r<1$, and $t=(b-1)/(b+1)$. Integrating the geometric series for $1/(1+q)$ gives the log series. Subtracting the log series for $1-t$ from that for $1+t$ gives the odd series for $\log b$. Truncating both at degree $K$ gives

$$
 \int_0^1\log p =
 2\negthinspace\negthinspace\sum_{\substack{j\le K\cr j\ \mathrm{odd}}}\frac{t^j}{j}
 +\sum_{j=1}^K\frac{(-1)^{j+1}}j\int_0^1 q^j
 +E,\qquad
 |E|\le\frac{r^{K+1}/(1-r)+2|t|^{K+1}/(1-|t|)}{K+1}.
$$

This bounds both tails termwise by geometric sums. The code uses $K=72$, exact moments $\int_0^1 x^j=1/(j+1)$, and rational centers $1,3/2,3/4,1/2$ for $A,B_0,L,M$. The multiplicities in (18) are $1,1,2,1$. Finally, for $|v|<1$ the exponential series beyond degree 36 is bounded in absolute value by $2|v|^{37}/37!$ since consecutive term ratios are below $1/2$. All decimal endpoints are rounded outward by integer division.

**Remark 7.6 (what the verifier checks; how it obtains the two lower bounds and the enclosure).** This remark describes what `code/certify.py` does with the witness. It can be compared with the source file.

*Exact symmetry.* After converting the four coefficient lists to polynomials with exact rational coefficients in ordinary powers, the verifier tests $A=A^\ast$ and $M=M^\ast$ as identities between lists of rational numbers, and stops if either fails. The identities of Lemma 7.4 are therefore applied to a witness that is symmetric exactly, not approximately.

*The two lower bounds.* The verifier computes the range enclosure of Lemma 7.5 for each of $A$, $B_0$, $L$ and $M$ on $[0,1]$ and requires every lower endpoint to be positive. It takes $h_0$ to be the smaller of the lower endpoints for $L$ and $M$; this is a lower bound for $H$ on all of $[-1,2]$ because the third panel is $L^\ast$. It takes $g_0$ to be the product of the lower endpoints for $A$ and for $B_0$ with $h_0$; this is a lower bound for $G(x,y)=A(x)B(y)H(2y-x)$ on the unit square because the three factors are positive. The number $\epsilon$ is the largest absolute value among the endpoints of the range enclosures of the four polynomials $R(x)-1$, $C(z/2)-1$, $L(t)(1+c(t-1))-1$ and $M(t)(1+c(t))-1$ of Lemma 7.4, each for its variable in $[0,1]$. The verifier then tests $3\epsilon<g_0$ and $5\epsilon/2<h_0$, as Lemma 7.3 requires, before it evaluates the repair gap $(9/g_0+75/(4h_0))\epsilon^2$.

*The enclosure of the dual value.* In (18) the terms $\int G$ and $\int H$ are computed exactly as rational numbers: $\int G$ as the integral of the row polynomial $R$, which the verifier also tests for exact equality with $\int C$ and with $\int Hc$, and $\int H$ as $2\int L+\int M$. Each of the four integrals of a logarithm is replaced by its truncated series from Lemma 7.5, evaluated exactly, and the four bounds on $|E|$ are added with the multiplicities $1,1,2,1$. This gives a rational number $\tilde D$ and a rational bound $E_{\mathrm{tot}}$ with $|D-\tilde D|\le E_{\mathrm{tot}}$. By (21),

$$
\tilde D-E_{\mathrm{tot}}-\left(9/g_0+75/(4h_0)\right)\epsilon^2\le V\le\tilde D+E_{\mathrm{tot}}.
$$

The verifier prints the left side rounded down and the right side rounded up, so that the upper bound for $V$ is an upward-rounded upper enclosure of $D$. For $\rho$ it rounds these two endpoints outward once more, applies the exponential series with the tail bound of Lemma 7.5, takes the lower end of the enclosure of the exponential at the lower endpoint and the upper end at the upper endpoint, and prints the results rounded outward.

**Computation 7.7 (exact-arithmetic output; computer-assisted).** The standard-library script `code/certify.py` with the supplied rational witness produced `data/certify.txt`. Its largest absolute residual is below $4.90\cdot10^{-14}$. The upper bound on the repair gap is $1.19154982\cdot10^{-25}$. The enclosed intervals are

$$
\begin{aligned}
 -0.242466474121626914440943029 &\le V\cr
 &\le -0.242466474121626914440942909,\cr
 0.784690054561067457641304236 &\le \rho\cr
 &\le 0.784690054561067457641304330.
\end{aligned}
$$

**Remark 7.8 (stress test).** A small gradient in a finite polynomial basis alone could miss a narrow feature between quadrature nodes. Inequality (21) instead requires uniform residuals for entire panels, checked by the polynomial range calculation. Neither convergence of Newton's method nor an assumed analytic shape of the optimizer is needed for the implication from the rational checks to the interval.

## Appendix A. Sanity checks

The paragraphs in this appendix explain where the formula (1) came from and compare it, and its analogues for two related problems, with known results. They were used to audit the formula before it was proved. They are consistency checks only. No proof in Sections 2 to 7 depends on them; in particular the proof of Theorem 1.1 does not use the results of [4] and [2] that are quoted below.

### A.1. Heuristic derivation of the formula

**Check A.1 (heuristic derivation; not used in the proof).** *An exact count for box densities.* In a fixed rectangular partition with row counts $r_i$, column counts $c_j$ and cell counts $b_{ij}$, the number of unrestricted permutations is

$$
\frac{\prod_i r_i!\prod_j c_j!}{\prod_{ij} b_{ij}!}.
$$

Distribute the distinct rows of each group among the column groups, then biject the rows destined for each column group with its columns. If $b_{ij}/n\to m_{ij}$ and $r_i/n,c_j/n$ tend to positive widths $u_i,v_j$, the factorial estimate after division by $n!$ gives normalized log count $-\sum m_{ij}\log(m_{ij}/(u_i v_j))+o(1)$. This is the negative integral of $\varphi$ of the box density.

*Where the score term comes from (heuristic).* In a short band with $m$ possible scores and $k$ points, model their scores as independent uniform draws in the band. The probability of no repeat in this model is $m!/((m-k)!m^k)$. Its log is

$$
-m\lbrace z+(1-z)\log(1-z)\rbrace+O(\log(m+1)),\qquad z=k/m.
$$

At the continuum scale $m/n$ is the band width and $z$ approximates $f$. Adding the bands and using $\int f=1$ gives the two remaining terms of (1). This reasoning ignores dependence through the permutation and residue classes. Sections 3 to 6 prove the formula without this assumption.

### A.2. The toroidal test

**Check A.2 (toroidal test; not used in the proof).** For toroidal semiqueens the score is $y-x$ modulo 1. A density of mass one bounded by one on a circle of length one is identically one almost everywhere. The candidate therefore has maximum $-1$ relative to $n!$, since $\int\varphi(g)\geq0$ and $g=1$ attains zero. For even $n$ a permutation of differences is impossible. Their sum would be both $0$ and $n(n-1)/2\equiv n/2$ modulo $n$.

*Cited result (odd sizes).* [Eberhard, Manners and Mrazović, Theorem 1.2](https://arxiv.org/pdf/1510.05987#page=2) gives $(e^{-1/2}+o(1))(n!)^3/n^{n-1}$ ordered pairs of bijections whose sum is a bijection for odd $n$.

*Normalization.* Reindex any first bijection to be $x\mapsto -x$. Each fixed first bijection gives the same number of admissible second bijections, so divide by $n!$. Dividing once more by $n!$ for the probability and using the factorial estimate gives log rate $-1$ on odd sizes. The continuum check does not detect the even obstruction.

### A.3. The queens test

**Check A.3 (queens test; not used in the proof).** *Cited result (two diagonal families).* In [Simkin, Definition 2.9, Theorem 2.24 and Claim 2.23](https://arxiv.org/pdf/2107.13460), the board entropy is negative relative entropy, and each diagonal vacancy measure contributes negative relative entropy from the uniform probability on an interval of length two. The constant in that formula is $2\log 2-3$. The maximum lies in $[-1.9449,-1.94]$. [Theorem 1.1](https://arxiv.org/pdf/2107.13460#page=1) gives the associated counting rate.

*The test.* Each vacancy density $h_\pm$ has mass one, so its relative entropy is $\int h_\pm\log h_\pm+\log 2$. The two log terms cancel $2\log 2$. The result is

$$
-\int g\log g -3-\int h_+\log h_+ - \int h_-\log h_-,
$$

precisely two score penalties and the $-1$ for using $n^n$ in place of $n!$. On the centered square the cross sections at sum or difference $s$ have length $1-|s|$ in the first coordinate. At uniform density each vacancy term integrates to $2\int_0^1 w\log w\thinspace dw=-1/2$. The uniform value is $-2$ relative to $n^n$, or $-1$ relative to $n!$. This resolves the normalization in the comparison.

## Appendix B. Exact values

| $n$ | $a(n)$ |
|---:|---:|
| 0 | 1 |
| 1 | 1 |
| 2 | 2 |
| 3 | 4 |
| 4 | 14 |
| 5 | 52 |
| 6 | 256 |
| 7 | 1396 |
| 8 | 9064 |
| 9 | 62420 |
| 10 | 500000 |
| 11 | 4250180 |
| 12 | 40738880 |
| 13 | 410140060 |
| 14 | 4572668112 |
| 15 | 53214384548 |
| 16 | 676739353112 |
| 17 | 8936781587252 |
| 18 | 127651008968880 |
| 19 | 1885965043925824 |
| 20 | 29896026106422368 |
| 21 | 488577692909491312 |
| 22 | 8510681144596334784 |

The values $a(0),\ldots,a(18)$ are taken from the OEIS entry [1]. The values $a(19),\ldots,a(22)$ were computed by several independently written programs.

## Acknowledgments and AI disclosure

The proof and the computations in this paper were produced with AI systems (OpenAI ChatGPT and Anthropic Claude). Two independent AI referee passes found no fatal error; the clarifications they asked for are incorporated in this version. The numerical certificate of Section 7 was re-run independently and reproduced the recorded output exactly. Theorem 1.1 has been formalized in Lean 4 with Mathlib (folder `lean/` of the repository that contains this paper): the statement `main_theorem` compiles with no `sorry` and depends only on the three standard axioms `propext`, `Classical.choice` and `Quot.sound`. The formal proof follows Sections 3 to 6 with some reorganisation, listed in `lean/PROGRESS.md`. The numerical enclosure of Theorem 1.2 is not formalized; only $-1/4\le V\le-0.2376$ is. At the time of writing, no human specialist has refereed the argument or compared the Lean statement with the statement in this paper. The paper, the certificate, the referee reports and the Lean development are archived at Zenodo, doi:10.5281/zenodo.25126322, and maintained at https://github.com/JakeSmithDev/A322859-growth-rate. Corrections are welcome.

## References

1. The On-Line Encyclopedia of Integer Sequences, sequence A322859, https://oeis.org/A322859.
2. Simkin, "The number of $n$-queens configurations", arXiv:2107.13460.
3. Luria, "New bounds on the number of $n$-queens configurations", arXiv:1705.05225.
4. Eberhard, Manners, Mrazović, "Additive triples of bijections, or the toroidal semiqueens problem", J. Eur. Math. Soc. 21 (2019) 441–463, arXiv:1510.05987.
5. Perarnau and Serra, "Rainbow perfect matchings in complete bipartite graphs: existence and counting", Combin. Probab. Comput. 22 (2013) 783–799, arXiv:1104.2702.
6. Bowtell and Keevash, "The $n$-queens problem", arXiv:2109.08083.
7. Luria and Simkin, "A lower bound for the $n$-queens problem", arXiv:2105.11431.
8. Nobel, Agrawal, Boyd, "Computing tighter bounds on the $n$-queens constant via Newton's method", arXiv:2112.03336.
9. jatin6, "oeis-a322859", pull request 37750 to the Left to Solve project, merged 28 Nov 2026, https://github.com/lefttosolve2/open-math-agents/pull/37750.
10. pmcao, refutation of the stated form of the A322859 conjectures (Lean), pull request 41921 to the Left to Solve project, 28 Nov 2026, https://github.com/lefttosolve2/open-math-agents/pull/41921; see also https://lefttosolve.com/p/oeis-a322859.
