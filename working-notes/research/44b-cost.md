### 44.2. Limits and an entropy estimate with two prescribed sets

**PROVED · Compactness.** The possible systems of word measures are sequentially compact before imposing assertions about edges. Take a diagonal subsequence for the cumulative functions on the interval as in Section 37.5, using bounded densities rather than fixing their total masses. Their limits still have densities in $[0,1]$. For each length the sum of the densities is 1 since all interval integrals of that sum converge to the lengths. The mass on each fixed subinterval converges, and interval step approximations give weak convergence. Conversely weak convergence gives interval mass convergence by bounding each endpoint indicator error by the mass of an arbitrarily short strip, at most its length. Stationarity holds in limits of the empirical systems. For the last letter it is exact. For the first it follows by translating the sum by one site, which changes its integral over an interval by at most $2/k$. The countably many consistency relations therefore hold simultaneously outside a null set.

For each $m$, the integral of $H(\pi_m)$ is upper semicontinuous. Replace the densities by averages on successive dyadic subdivisions of the unit intervals. The integrals decrease by concavity and converge to the desired integral by the bounded approximation in Section 37.5 applied to each entry. Each partition value is continuous since the masses converge. Taking the infimum in $m$ preserves upper semicontinuity. The resulting $h$ is also concave by concavity at each length followed by the limit.

The identity
$$
 \mathcal D(g,\pi)=\sum_{ab}\left(
  \iint\varphi(g_{ab})-\int\varphi(A_{ab})-\int\varphi(D_{ab})\right)
\tag{454}
$$
shows that a lower bound on $\mathcal F$ gives an upper bound on the sum of the board costs. By the dyadic proof of Section B.4, after taking subsequences the board measures converge to densities of finite total cost. Here the copies are rectangles partitioned into unit squares, with ordinary area as reference. The proof there uses only fixed total mass over all copies and positive reference masses on the fixed pieces. Relations (451) pass to the limit by testing against continuous functions of $t,y,y-t+c_{ab}$ separately.

**PROVED · The product reference.** We must check semicontinuity of (452) since (454) is a difference of costs. For any collection of bounded real functions $f_{ab}$ constant on dyadic rectangles put
$$
 \mathcal U_f(g,\pi)=
 \sum_{ab}\iint\left(
    e^{f_{ab}(t,y)} A_{ab}(y)D_{ab}(y-t+c_{ab})
       -f_{ab}(t,y)g_{ab}(t,y)\right)\,dt\,dy ,
\tag{455}
$$
integrating on the board rectangles of (451). Then
$$
                   \inf_f\mathcal U_f=s-\mathcal D(g,\pi).
\tag{456}
$$
To see this, let $d\mu=A_{ab}(y)D_{ab}(y-t+c_{ab})\,dt\,dy$ on each copy, and set $p=g_{ab}/(d\mu/dt\,dy)$, zero at denominator zero. The integrand relative to $\mu$ is $e^f-fp$, with infimum $p-\varphi(p)$ at $\log p$ for $p>0$, and infimum 0 at $p=0$. Clip the logarithm to $[-L,L]$, taking $-L$ at zero. As $L$ increases the costs decrease to that infimum and are bounded above by 1, the cost at zero test. The integrable lower bound follows from (452). Thus integral convergence follows by monotone convergence of the differences from 1. For each fixed $L$ the clipped function can be approximated in integral of absolute error for $\mu+G$ by dyadic step functions with the same bounds. First use area measure, rounding the range and approximating each measurable level set by a finite union of boxes as in Section 37.5. Here a countable rectangle cover with arbitrarily small excess area can be truncated with an arbitrarily small loss and the finite list changed to dyadic endpoints. Clip the resulting step function if needed. For any integrable density relative to area, first cut it off at a large fixed height, using the common bound $2L$ for the error on the discarded part. This proves the desired approximation and hence (456), since the exponential is Lipschitz on the bounded range.

The first term in (455) is continuous in the word measures, even though the two marginal functions converge only weakly. Change variables to $y,z=y-t+c_{ab}$, of absolute Jacobian 1. Products of the marginal measures converge on ordinary rectangles by interval mass convergence. The transformed test is constant on regions bounded by finitely many line segments. A square mesh of side $\delta$ leaves only $O(1/\delta)$ squares meeting those boundaries, of total mass $O(\delta)$ because the product densities are at most 1. The other squares give convergence. The second term in (455) converges whenever the board limit has densities, by the piece mass convergence of Section B.4, or by approximating the indicators from both sides with continuous tests in shrinking strips. Thus taking the infimum in (456) proves upper semicontinuity of $-\mathcal D$ along the subsequences considered above. This proves compactness of the superlevel sets. To see that sequential compactness suffices here, a sequentially compact metric space has finite nets of every radius, or successive separated points would have no convergent subsequence. An open cover must contain a member around each point with a common positive radius for the included balls. Otherwise choose points for radii $1/m$ witnessing failure, then a convergent subsequence and an open member around the limit, a contradiction. A finite net of smaller radius now gives a finite subcover.

**PROVED · A discrete version.** For a particular string of marks, give a row $i=ur+a$ the weighted list size
$$
   D_i(f)=\sum_{\substack{j=vl+b\\0\le j<n}}
       {\bf1}_{C_b(l)=a}\,B_{ab}(l-r+c_{ab,k})\ e^{f_{ab}(r/k,l/k)} .
\tag{457}
$$
Use the same test extended by zero outside the board. If the word measures tend to $\pi$, then $\sum_i D_i(f)/k^2$ tends to the sum of the first integrals in (455). Indeed for fixed $a,b$ use the two integer indices $l,q=l-r+c_{ab,k}$. They determine $r$ uniquely. Each one-dimensional empirical measure with atoms of mass $1/k$ at the indicated marked sites has the same limit as the spread-out version. Their products have masses at most $(\delta+2/k)^2$ on squares of side $\delta$. The strip argument applies again because the boundary shifts from $c_{ab,k}/k-c_{ab}$ and changes in the board ends tend to zero. Taking $\delta$ down to zero after $k\to\infty$ proves the claim. This step averages over the whole range of $r$. At a single $r$ the paired indicators in (457) can be strongly dependent.
