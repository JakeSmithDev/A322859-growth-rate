### 37.15. Averaging the correction over choices

**PROVED · Factorial moments.** In the following two cases write
$$
  (Z,w_k,\theta_k)=(X_i,v_k,\chi_k)
     \quad\text{or}\quad
  (Y_i,1-v_k,1-2v_k+\chi_k).
$$
Both $w_k$ are bounded away from zero by the bounds on $A$ and Section 37.13. We will prove for integers $l=o(k)$ that
$$
 \log\frac{\mathbb E(Z)_l}{(k w_k)^l}
       =-\frac{l^2\theta_k}{2k w_k^2}+o(1+l^2/k).
\tag{274aj}
$$
Errors are uniform in $i$ and in any range $0\le l\le l_0(k)=o(k)$. We prove this along every sequence in the stated range, which gives uniformity since any failure would supply a violating sequence.

**PROVED · Rewriting (274aa).** In a compatible list of $l$ choices as in the proof of (274ae), take the actual dummy rows, and for $Y_i$ also the real cells. The prescribed rows and columns have indicator vector $u\in\mathbb R^{4k}$ and the set $D$ of prescribed scores has indicator vector $b\in\mathbb R^{3k}$. In either case the labels in $D$ are the $l$ distinct values $j-i$ associated to the chosen unused columns. They must be vacant on the remaining board. Define
$$
 \begin{aligned}
   \mathcal Q(u,b)&=\tfrac12\left\{\|u\|_2^2
             -(u-E_0b)^\top T^{-1}(u-E_0b)\right\},\\
   R&=\sum_{\substack{r\in I\ {\rm real},\ j\in J\\j-r\in D}}p_{rj}.
 \end{aligned}
$$
Then
$$
   \log(P_*/B_0)=\mathcal Q(u,b)-R+O(l^3/k^2)+o(1).
\tag{274ak}
$$

To check this, write $L_0=M_0-I_{4k}+E_0E_0^\top$ for the off-diagonal block matrix of $P$. The first term of (274aa) is $u^\top L_0 u/2$. The vector $E_0^\top u$ counts a removed real entry twice if both lines are removed. Hence $\sum_{s\in D}\tau_s=b^\top E_0^\top u-R$. In $\sum_{s\notin D}\tau_s^2$ one may first include $D$ at cost $O(l^3/k^2)$ since $\tau_s=O(l/k)$. Replacing $\tau$ by $E_0^\top u$ costs the same since their difference has absolute sum $O(l^2/k)$, the mass on the removed intersections, and both have sup norm $O(l/k)$.

For the inverse term, pad the gradient $e$ of (274aa) by zeros on removed lines and put
$$
             e_1=(I_{4k}-M_0)u-E_0 b .
$$
We have
$$
 \|e\|_\infty+\|e_1\|_\infty=O(l/k),\qquad
                        \|e-e_1\|_1=O(l^2/k).
\tag{274al}
$$
Indeed $I_{4k}-M_0=-L_0+E_0E_0^\top$ has entries $O(1/k)$, as does $E_0$. For a retained line the complementary line deletions give $-L_0 u$ there. Then excluding $D$ gives $-E_0 b$ except for overlaps with already removed cells of these scores. The total omitted mass over both sets of lines is $O(l^2/k)$ since each of $O(l)$ deleted lines meets each of $l$ scores at most once. On remaining real entries off $D$ the change from $p_{rj}$ is $p_{rj}\tau_{j-r}/(1-\tau_{j-r})$. Replacing this fraction of $p_{rj}$ by $\tau_{j-r}$ costs $O(k(l/k)^2)$ over all entries. Extending to the full square of real entries, including the missed scores, also costs $O(l^2/k)$, as the omitted mass is $O(l)$ and $\max\tau_s=O(l/k)$. This gives $E_0\tau$. Replacing it by $E_0 E_0^\top u$ has absolute sum cost $O(l^2/k)$ since the absolute column sums of $E_0$ are at most 2. Finally the removed gradient coordinates of $e_1$ have total magnitude $O(l^2/k)$ by the sup bound. This proves (274al).

Complete the reduced $M$ of (274aa) by identity on omitted lines and add the projection on its unit gauge difference on the remaining indices, padded by zeros. Denote this matrix by $\widetilde T$. Both $\widetilde T^{-1},T^{-1}$ have uniformly bounded sup operator norms by the proof of Section 37.12 on the equal-sum spaces, since the projections used to split off the complementary directions have bounded absolute row sums. On all entries together
$$
                \sum_{a,c}|(\widetilde T-T)_{ac}|=O(l).
$$
In the off-diagonal marginal and incidence matrices the total absolute mass changed is $O(l)$ by the line estimates of Section 37.12, including missing lines. In incidence products expand the difference into two terms and use the bounded absolute column sums of each incidence matrix. The marginal diagonals change by $O(l/k)$ per retained line. For the projections the removed strips have $O(kl)$ entries of order $1/k$ and the other entries change by $O(l/k^2)$. This proves the bound. Apply the inverse difference identity between $e$ on both sides. Each inverse applied to $e$ has sup norm $O(l/k)$, so the cost is $O(l^3/k^2)$. Then replace $e$ by $e_1$ using (274al) with the same cost. In all, $e^\top M^{-1}e$ in the reduced space equals $e_1^\top T^{-1}e_1+O(l^3/k^2)$.

Since $u$ has equal sums we have $e_1=u-E_0b-Tu$. Inserting this in the quadratic expression gives
$$
 \begin{aligned}
 &\tfrac12 u^\top(M_0-I_{4k})u+b^\top E_0^\top u
                       -\tfrac12 e_1^\top T^{-1}e_1\\
 &\qquad=\tfrac12\|u\|_2^2-\tfrac12(u-E_0b)^\top T^{-1}(u-E_0b).
 \end{aligned}
$$
This proves (274ak), including the subtraction of $R$.

**PROVED · Drawing individual choices.** For $X_i$ a choice is a dummy assignment $(d,j)$ of weight $(B_j/k)H_{j-i}$. For $Y_i$ it consists of $(d,j)$ and a real assignment $(r,q)$ with $q-r=j-i$ and $q\ne j$, of weight $(B_j/k)p_{rq}$. The two entries distinguish the unused column and the occupied score. We drop $q=j$ even for one choice because a single column cannot serve two rows. The total weight $W$ in the first case is $k w_k$. In the second it is $k w_k+O(1)$, because the removed terms require $r=i$, and their weights summed over $d,j$ are at most $\sum_j B_jp_{ij}=O(1)$ if that real row exists. In both cases $W/(kw_k)=1+O(1/k)$.

Draw $l$ choices independently with probabilities given by their weights divided by $W$, writing $u_a,b_a$ for the two indicator vectors of draw $a$. Compatibility is the event $\mathcal C_l$ that no row or column is shared across draws. This suffices for distinctness of the prescribed scores since $j-i$ determines $j$. Each compatible ordered list contributes to $\mathbb E(Z)_l$ its prescription probability exactly once. Indeed a successful outcome and an ordered selection of $l$ counted columns determine the dummy rows and, in the second case, the unique real assignments. The product of the raw weights equals $B_0$ of that prescription. Consequently
$$
    \mathbb E(Z)_l
       =W^l\,\mathbb E_{\rm draws}
                [\,{\bf1}_{\mathcal C_l} P_*/B_0\,],
\tag{274am}
$$
with the integrand defined as zero on incompatible lists.

Put $\bar u=\mathbb E_{\rm draws}u_1,\bar b=\mathbb E_{\rm draws}b_1$. Both have bounded absolute sum and sup norm $O(1/k)$. In fact $d$ is independently uniform among dummy rows. For $X_i$ each $j$ has probability $O(1/k)$. For $Y_i$ each pair $(j,r)$ has probability $O(1/k^2)$ by the weight and the sum over $d$, with $q=j-i+r$ determined. Any two of $j,r,q$ determine the third, so each pair of these positions has this same bound for prescribed values, and any one has probability $O(1/k)$. Thus the probability that a new draw meets any fixed line is $O(1/k)$ and the probability of meeting any two fixed distinct lines is $O(1/k^2)$, allowing the two possible roles of a column.

**PROVED · Cost of compatibility.** We have
$$
    \log\Pr(\mathcal C_l)=-\tbinom l2\|\bar u\|_2^2+O(l^3/k^2).
\tag{274an}
$$
For $a<l$ compatible past choices the chance that the next draw meets a used line is
$$
       \sum_{j=1}^a u_j^\top\bar u+O(a^2/k^2).
$$
The error follows by bounding multiple counts by the sum over pairs of distinct lines using the two-line bound. Under conditioning on $\mathcal C_a$ any individual past draw has average line cost $\|\bar u\|_2^2+O(a/k^2)$. Indeed fix all the other draws. The remaining draw is conditioned to avoid at most $4a$ lines, an exclusion of probability $O(a/k)$ by the one-line bound. For a function bounded by $O(1/k)$, such as $u_j^\top\bar u$, the change in mean is $O(a/k^2)$ by subtracting the excluded part and dividing by $1-O(a/k)$. This also proves by induction that the compatibility probabilities are positive in this range. Taking the logs of the successive conditional probabilities with $\log(1-x)=-x+O(x^2)$ proves (274an).

**PROVED · Concentration in the average.** On all draws use $u=\sum_a u_a$, $b=\sum_a b_a$, allowing multiplicity. In $R$ keep only membership in the three sets of real rows, columns and scores, so that on compatible draws it agrees with (274ak). Then
$$
 \mathbb E_{\rm draws}\{\mathcal Q(u,b)-R\}
    =l^2\mathcal Q(\bar u,\bar b)+O(l/k+l^3/k^2).
\tag{274ao}
$$
To see this, all coefficients of the quadratic form $\mathcal Q$ are $O(1/k)$. The entries of $A'=T-I_{4k}$ are $O(1/k)$ and its rows have Euclidean norm $O(k^{-1/2})$. Therefore the entries of $T^{-1}-I_{4k}=-A'+A'T^{-1}A'$ are $O(1/k)$ by the bounded inverse. For the products with $E_0$ use its entry and column sum bounds. The mixed terms between independent draws give the quadratic form of their means, and each of $l$ diagonal terms differs from this by $O(1/k)$. For $R$ bound by the sum over triples of draws supplying a real row, a column and a label respectively. With all three from a single draw the contribution is $O(1/k)$ per draw by the entry bound. Otherwise some one position comes from a draw distinct from both others. The other two positions determine its necessary value by the score equation, giving probability $O(1/k)$ besides the entry bound. This proves (274ao).

Changing any one draw changes $\mathcal Q$ by $O(l/k)$ by the coefficient bound. The same holds for $R$ since each changed row or column meets at most $2l$ chosen complementary lines and each changed label meets at most $2l$ chosen real rows. Let $F=\mathcal Q-R$ and take $D_1$ a fixed sufficiently large constant. Thus $|F|\le D_1l^2/k$ and the conditional expectations of $F$ after revealing successive draws have increments of absolute value at most $D_1 l/k$, as averaging over unchanged future draws preserves the bound. For an increment with mean zero given the past and absolute value at most $b'$ its conditional exponential moment at real $\lambda$ is at most $\cosh(\lambda b')\le e^{\lambda^2 b'^2/2}$. Use the line joining the endpoint values of the convex exponential, then the series inequality $(2j)!\ge 2^j j!$. Multiplying the conditional estimates, using each sign and optimizing the exponential bound at $\lambda=\epsilon k/(D_1^2 l)$ gives
$$
     \Pr\{|F-\mathbb EF|>\epsilon l^2/k\}
               \le 2\exp(-\epsilon^2 l/(2D_1^2)),\qquad l>0 .
$$
For $l\to\infty$, $l=o(k)$, and fixed $\epsilon>0$, this exceptional part remains negligible after restricting to $\mathcal C_l$ and weighting by $e^F$. Indeed (274an) gives $\Pr(\mathcal C_l)\ge e^{-O(l^2/k)}$ and the ratio of largest to smallest exponential weight is at most $e^{2D_1l^2/k}$, with $l^2/k=o(l)$. On the remaining event use the two bounds $\mathbb EF\pm\epsilon l^2/k$ in the exponent and then let $\epsilon\downarrow0$. For bounded $l$ the bound on $|F|$ suffices. Thus (274ak), (274am), (274an) and (274ao) give
$$
 \begin{aligned}
 \log\frac{\mathbb E(Z)_l}{(kw_k)^l}
 &=l^2\mathcal Q(\bar u,\bar b)
           -\tfrac12 l^2\|\bar u\|_2^2+o(1+l^2/k)\\
 &=-\tfrac12l^2(\bar u-E_0\bar b)^\top T^{-1}
                 (\bar u-E_0\bar b)+o(1+l^2/k).
 \end{aligned}
\tag{274ap}
$$
Here $l\log(W/(kw_k))=O(l/k)$, and $l^3/k^2=o(1+l^2/k)$.

**PROVED · Evaluation for both tails.** For $X_i$ the vectors $kw_k\bar u,kw_k\bar b$ are exactly $h,a^*$ by summing the individual weights. For $Y_i$ first restore the internally incompatible $q=j$ terms when summing single-draw weights, recording a doubly used column twice for them. The omitted terms have total weight $O(1)$, so after also changing the normalization from $W$ to $kw_k$ the resulting two vectors differ from $kw_k\bar u,kw_k\bar b$ in absolute sum by $O(1)$. Each coordinate is bounded and $\|T^{-1}\|_{\infty\to\infty}$ is bounded. As both absolute line sums of $E_0$ are bounded, this change costs $O(1)$ in the unnormalized quadratic expression and $O(l^2/k^2)$ in (274ap).

With $c_s=B_{s+i}$ on the extended column list and with $\mathbf d$ equal to 1 on the dummy rows and zero elsewhere, the restored row and column vector and the restored score vector for $Y_i$ are
$$
 \left(0,(1-v_k){\bf1},(B_j f_{j-i})_j\right)+E_0 c,
             \qquad (c_s f_s)_s .
$$
The first three parts count the dummy assignments. Each real assignment has coefficient $B_{s+i}$ times its entry by the sum over dummy choices, giving the incidence term. Subtract $E_0$ times the restored score vector. Since $c_s(1-f_s)=a^*_s$ and $M_0\mathbf d=(0,{\bf1},B)$, this difference is $M_0\mathbf d-g$. Now $T^{-1}M_0=I_{4k}-z_0z_0^\top$, $g\perp z_0$, $\mathbf d^\top M_0\mathbf d=k$ and $\mathbf d^\top g=kv_k$. Thus
$$
     k^{-1}(M_0\mathbf d-g)^\top T^{-1}(M_0\mathbf d-g)
                               =1-2v_k+\chi_k.
$$
Substituting the two cases in (274ap) proves (274aj).

**PROVED · Stress test.** There are two different corrections from compatibility. In (274an) the repeated score $j-i$ coincides exactly with a repeated unused column $j$, so counting it separately would double a first-order loss. In (274ak) an intersection of a removed real row and column may also lie on a removed score. That overlap cannot simply be bounded by $O(l^3/k^2)$ for arbitrary lists. We subtracted $R$ before averaging and used independence of the draws only before conditioning on compatibility.
