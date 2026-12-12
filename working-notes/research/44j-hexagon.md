### 44.10. The cost of an almost blocked next slot

**PROVED · Reduction to a symmetric entropy.** Use rule 1 in (472) at $x=1$ and $z=0$. Necessarily $p_{00}=0$ almost everywhere on the column interval, so $r+b\ge1$ there. The integral of $r$ on it is 1 and the total integral of $b$ is 1. Thus $r+b=1$ on the interval, $b$ vanishes elsewhere, and $p_{11}=0$ there as well. Conversely any board density of unit row sums with this endpoint condition gives the two-bit law by complementation. In (475) the conditional entropy vanishes and the two marginal costs cancel. The objective becomes
$$
                 -2-\iint G\log G.
$$
Necessarily $d=1-t$, $0\le y\le2-d$ up to sets of measure zero since all targets are in the column interval.

Use the two maps of (476) to extend this density to $P(a,b)$ on $\mathcal P$. Write $c=-a-b$ for the third coordinate, using $da\,db$ as area. The marginal density of $a$ is 1 by the row condition, that of $b$ is 1 by the endpoint sum. Under the two maps changing the sign of $a$ reflects $b$ to $-c$. Thus the marginal of $c$ is also 1. The mass is 2 and the original board entropy is $-\tfrac12\int_{\mathcal P}\varphi(P)$. The affine changes associated to all permutations of $a,b,c$ and simultaneous negation preserve the region and have absolute Jacobian one. Indeed interchange of $a,b$ and replacing $b$ by $-a-b$ have this property and generate the permutations.

Suppose $W_*$ is a continuous strictly positive function on $[0,1]$ satisfying
$$
 \begin{aligned}
 Y_W(x)&=\int_0^x W(t)W(x-t)\,dt
                +2\int_0^{1-x}W(t)W(t+x)\,dt,\\
                    W_*(x)Y_{W_*}(x)&=1 .
 \end{aligned}
\tag{480}
$$
The function $P_*(a,b)=W_*(|a|)W_*(|b|)W_*(|c|)$ has all three marginals equal to 1. For $a=x\ge0$ the two outer intervals and the middle interval in the calculation of (476) give exactly (480), and the other marginals follow by symmetry. Restricting to $a>0$ gives a feasible $G$ since its two extensions agree with $P_*$. For any other admissible $P$, the integral of $P\log P_*$ equals that of $P_*\log P_*$ by the marginals. The divergence bound (B.8) therefore proves that $P_*$ is the unique optimizer, even among all densities on the hexagon with the three given marginals.

**PROVED · A boundary identity.** The half entropy $h_*$ of the maximizer satisfies
$$
           h_*=-3\int_0^1\log W_*(x)\,dx
                   =1-3\log W_*(1).
\tag{481}
$$
First $W_*$ is Lipschitz. Extend it evenly to $[-1,1]$ and by zero elsewhere, writing $w$ for this extension. The convolution $\int w(b)w(x-b)\,db$ on $[0,1]$ is $Y_{W_*}(x)$. Approximate the first factor within $\eta$ on $[-1,1]$ by linear interpolation and set the approximant to zero off the interval. Its change under translation by $h$ has integral of absolute value $O_\eta(|h|)$ by its finitely many slopes and two endpoint jumps. In the convolution of the error with $w$ translate the second factor instead. If $\omega(h)$ is the modulus of continuity of $W_*$ on $[0,1]$, the resulting change is at most $\eta(2\omega(|h|)+2|h|\|w\|_\infty)$, splitting off the two boundary strips. The convolution is bounded away from zero by (480) and boundedness of $W_*$. Taking reciprocals therefore yields $\omega(h)\le C_\eta h+C\eta\,\omega(h)$ for positive $h$ with $C$ independent of $\eta$. Choose $C\eta<1/2$ to prove the claim.

For any continuous positive $W$ write $P_W$ for its product and $R_W=W Y_W$. Put $F(r)=\int_{r\mathcal P}P_W$ for $0<r\le1$. Then
$$
       F(1)=2\int_0^1 R_W,\qquad
       F(1)-F(1-h)=6h R_W(1)+o(h).
\tag{482}
$$
Indeed the difference is over the union of the six strips where one signed coordinate lies in $[1-h,1]$. Each gives $hR_W(1)+o(h)$ by continuity. A pair of distinct strips either is disjoint for small $h$ or has intersection area at most $h^2$, using two of $a,b,c$ as coordinates.

For $W_*$ write $L=\log W_*$. Alternatively $F(r)=r^2\int_{\mathcal P} P_*(ra,rb)$. At $r=1-h$ expand the product relative to $P_*$ as 1 plus the sum of $L(r|a|)-L(|a|)$ and its analogues at $b,c$, with uniform error $O(h^2)$ by Lipschitz continuity and the exponential series. Since the marginals are 1, the integral of the linear term is
$$
          6\left(r^{-1}\int_0^r L-\int_0^1 L\right)
                 =6h\left(\int_0^1L-L(1)\right)+o(h).
$$
Comparing the coefficient of $h$ in (482) gives $6=4-6(\int L-L(1))$. This proves (481), including the first equality by expanding $\log P_*$.

**PROVED · Consequences, with existence verified below.** Write $Y_k(\eta)$ for the number of successful injections at $2k$ with $X_k\le\eta k$. For $0<\eta<v_1(1)$ the limit of $(Y_k(\eta))^{1/k}/k$ exists by the tail result following (479) and the total injection rate $M_1$. By continuity at zero,
$$
 \begin{aligned}
 \lim_{\eta\downarrow0}\lim_{k\to\infty}\frac{Y_k(\eta)^{1/k}}{k}
       &=e^{h_*-2}=\frac{1}{e\,W_*(1)^3},\\
 \lim_{\eta\downarrow0}\lim_{k\to\infty}
                 \Pr_1(X_k\le\eta k)^{1/k}
       &=\frac{1}{4\alpha W_*(1)^3}.
 \end{aligned}
\tag{483}
$$
In particular $Y_k(0)$, the pairing count in Section 37.17, has $\limsup Y_k(0)^{1/k}/k\le e^{h_*-2}$. An exact obstruction occurs only in the admissible classes of $k$. The neighborhood lower bound does not give the reverse inequality for exact obstruction.
