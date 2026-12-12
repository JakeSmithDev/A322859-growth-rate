### 44.5. Vacant cross labels and partial matchings

**PROVED · Switching choices that survive the entire partial matching.** For each pair of an original row $i$ and column $j$, including those outside the regular ranges, call an allowed edge $(i',j')$ suitable if $i'\ne i$, $j'\ne j$ and the labels at $(i,j')$ and $(i',j)$ are distinct and both **marked vacant**. With probability tending to one every pair has suitable edges of total weight at least $c_\theta k$, with $c_\theta>0$ independent of $L,M,\epsilon$.

To prove this, fix any one class $a'\in R$ and any column residue $b'$. Use $i'=ur'+a'$, $j'=vl'+b'$ with
$$
        v/4\le r'/k\le 3v/4,\qquad u/4\le l'/k\le3u/4 .
$$
Start with a positive constant times $k^2$ possible edges. Exclude $i'=i$, $j'=j$ and equal cross labels, each costing $O(k)$ possibilities by injectivity. Exclude the same-block case for the two sites of the edge itself, costing $O_L(k)$. A site of its start, its label or either cross label in a remainder strip likewise costs $O_L(k)$ possibilities, since each of the four site indices is a nonconstant affine function of $r',l'$ with at least one coefficient $1$ or $-1$. The own label differs from each cross label by injectivity. We need one $C$ value, one $B$ equal to one and two different $B$ values equal to zero.

In any block involved, its law is a mixture with weight $\theta$ of a block drawn from the averaged product system. In this component first average over the argument in the block, using the product at a fixed argument inside that average. The start requirement has probability $1/u$ there. Each vacancy requirement has probability at least $1/6$. The own label has probability bounded below by a strictly positive constant depending only on $u,v$. Indeed the segment through $(r'/k,l'/k)$ of constant $y-t$ allows both coordinates to move together by at least $\min(u,v)/4$ each way. Changing the score argument by at most $|c_{a'b',k}/k-c_{a'b'}|+L/k$ still leaves a segment of $t$-length at least $\min(u,v)/4$ for large $k$, and the product trial density on it is at least $1/(2uv)$. All requirements are on distinct letter coordinates or distinct sites. They are independent in the product at a fixed argument, even when the start and a cross test are at the very same site. At most four independent blocks are involved. Thus a positive lower bound times $\theta^4$ holds for the probability of suitability, uniformly.

Changing one whole block affects only $O_L(k)$ members of this list for the same affine reason as above. Equation (13) with threshold half the lower bound on the mean count gives failure probability at most $2e^{-c_{\theta,L} k}$. This estimate holds for each of $O(k^2)$ pairs. Weighting the resulting counts by at least $\kappa/k$ proves the assertion. In every matching of allowed edges the two cross labels of any suitable edge remain vacant, because those labels were omitted from the graph.

**PROVED · Enforcing the capacities.** Fix a string with all the preceding properties. For each edge multiply its weight by the product over its three vertices of $\min(1,1/\lambda_w)$, using factor 1 at degree zero. Write $b_e$ for the new weights, $\lambda'_w$ for the new degrees and $\nu=\sum b_e$. Then $\lambda'_w\le1$ and
$$
     0\le\sum_e(w_e-b_e)\le\sum_w(\lambda_w-1)_+
                               \le 3\epsilon k+o(k).
$$
This follows from $1-\prod(1-x_i)\le\sum x_i$ on $[0,1]$ and summation at each vertex. Consequently $(s-5\epsilon)k\le\nu\le sk$ for large $k$. For sufficiently small $\epsilon$ the suitable weight at each pair is at least $c_\theta k/2$. Also $k b_e$ stays in a fixed positive compact interval for fixed parameters, since the initial degrees are at most a constant times $M$ by counting incidences.

For every bounded test in (462) the normalized total changes by at most $4\epsilon$. For the log cost we need just
$$
          k^{-1}\sum b_e\log(k b_e)
             \le\mathcal D(g,\pi)+O(\epsilon|\log\epsilon|)+o(1)
\tag{463}
$$
with the big-$O$ constant independent of $M$. In fact $\varphi(x+y)\ge\varphi(x)+\varphi(y)$ for nonnegative $x,y$ by expanding and comparing the logarithms. Apply it to $k b_e$ and $k(w_e-b_e)$. The sum of the latter arguments is at most $4\epsilon k^2$, over at most $C k^2$ edges. Pad by zeros to $C k^2$ entries for a fixed positive integer $C$. Convexity bounds the sum of their $\varphi$ values below by $k^2 t\log(t/C)$ with $t=\sum(w_e-b_e)/k\le4\epsilon$, which proves (463). For later use the normalized cost on the left is bounded below by $-C/e$.

**PROVED · Running the process.** Let $0<\delta<s/2$, take $\epsilon<\delta/20$ and plan for $m=\lfloor(s-\delta)k\rfloor$ edges. For $0\le j\le m$ put $q_w(j)=1-j\lambda'_w/\nu$. These are at least $1-m/\nu\ge\delta/(2s)$ for large $k$. Use $I_w$ for a free vertex and set
$$
 Y_U=\prod_{w\in U}I_w/q_w,\quad
 L_w=\sum_{e\ni w}b_eY_{e\setminus\{w\}},\quad
 W_c=\nu^{-1}\sum_e b_e c_e Y_e,\quad Z=\nu W_1.
$$
Choose an edge with probability $b_eY_e/Z$ before occupation as in Section 4. Track every $L_w$, $W_1$ and $W_c$ for the edge tests, $\log(k b_e)$ and the indicator of suitability for every pair. In particular the list may have $O(k^2)$ tests. All are bounded in their coefficients for fixed parameters. With probability tending to one the process reaches $m$, and all these variables differ by $o(1)$ from their initial values uniformly in time.

Here are details for the change of normalization. Stop at the first $j$ where
$$
      E_j=\max\left\{|W_1-1|,\max_w|L_w-\lambda'_w|\right\}>1/2
$$
or at $m$, freezing as in Section 4. Since $W_1$ is tracked directly, $Z\ge\nu/2$ before stopping. A free vertex has conditional inclusion probability $L_w/(q_w Z)$, within $O(E_j/k)$ of $\lambda'_w/(\nu q_w)$. Two specified vertices are chosen together with probability $O(k^{-2})$, since at most one edge contains both, its weight is $O(1/k)$ and the $q_w$ have a positive lower bound. The one-edge property for a column and label follows from (450), and that for a row and label follows in the same way. By the escape comparison of (11), the expected change in each $Y_U$ for $|U|\le3$ is bounded in absolute value by $C' Y_U(E_j/k+k^{-2})$. Indeed the denominator of the relative change is the product of $1-\lambda'_w/(\nu q_w)$, at least $1/8$ for large $k$.

Summing with absolute coefficients as in (12) gives conditional means of increments bounded by $C''(E_j/k+k^{-2})$ for all tracked quantities. Each increment is $O(1/k)$ in magnitude. The reciprocal factors on surviving terms change relatively by $O(1/k)$, at most three terms are removed from $L_w$, and the removed weight in $W_c$ is bounded by a constant times $\nu^{-1}\sum_{w\text{ chosen}}L_w/q_w$. Thus (13) at threshold $k^{-1/3}$ for centered partial sums, summed over $O(k^3)$ choices of variable and end time, gives probability $1-o(1)$ of staying below this threshold. Until the stop we have $E_j\le k^{-1/3}+O(1/k)+\sum_{i<j} C'' E_i/k$. Iteration bounds it by $(k^{-1/3}+O(1/k))(1+C''/k)^m=o(1)$. This excludes the stop before completion, and summing the same drift bound proves the assertion about all the other variables.

The conditional mean of a chosen coefficient is $W_c/W_1$. Applying (13) to the differences between actual and conditional sums at threshold $k^{2/3}$ and summing over the tests gives, on an event of probability tending to 1,
$$
             \sum_{e\ {\rm chosen}} c_e
                 =\frac m\nu\sum_e b_e c_e+o(k)
\tag{464}
$$
simultaneously. Here too take the observations to be zero after a stop, then intersect the events. In particular the partial matching has at least $c_\theta k/5$ suitable chosen edges for **every** original pair, for sufficiently large $k$, since $m/\nu\ge 1/2-o(1)$. All probability and error bounds can be taken uniform over the good strings because the constants above use only the fixed parameters.
