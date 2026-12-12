### 43.4. Exponential moments up to quadratic order

**PROVED · Single components.** For either choice of $Z$ draw a size-one component at random with probabilities $B(A)/W_1$. We call such components singletons. In the blocked case a singleton prescribes two cells. Write $\bar u,\bar b$ for the means of its two indicator vectors in (425). Let $\kappa_n$ be the probability that two independent such draws are incompatible, and put
$$
               J_n=\mathcal Q(\bar u,\bar b)-\kappa_n/2 .
$$
These quantities and $W_m$ refer to the chosen $Z$. We have $J_n=O(1/n)$. Indeed (428)–(429) and $0<w<1$ give $O(1/n)$ probability for any fixed row, column or score to be used, and a singleton uses a bounded number of them. Thus $\kappa_n=O(1/n)$ even as an upper bound with one draw fixed. The mean vectors have bounded absolute sums, so the coefficient bound in (425) applies.

Consider $l=o(n)$ independent singletons, let $\mathcal C_l$ denote compatibility, and let $F$ be as in (426). Then
$$
  \log\mathbb E_{\rm draws}[{\bf1}_{\mathcal C_l}e^F]
                    =l^2 J_n+o(1+l^2/n) .
\tag{430}
$$
We justify the use of the averaging calculation in Section 37.15 here. For $a$ compatible past draws the probability that a new draw conflicts with any one of them is at most $C a/n$ by a union bound. Let $f(A)$ be the chance of a conflict with $A$ alone, so $0\le f\le C/n$ and its single-draw mean is $\kappa_n$. Under $\mathcal C_a$, fixing the other $a-1$ draws conditions the remaining one on an event of probability at least $1-Ca/n$. Thus its mean $f$ differs from $\kappa_n$ by $O(a/n^2)$ as in (274an). The expected chance of conflicting with two particular past draws, under the same conditioning on compatibility, is $O(1/n^2)$. To see this, fix all but these two past draws. Before imposing the remaining compatibility conditions, fix also the new draw. Each of the two independent draws conflicts with that new one with probability at most $C/n$. The additional conditioning costs division by at least $1-O(a/n)$, by the union bound including their possible conflict with each other. This proves the estimate, even if the forbidden lines from two particular past realizations happen to agree.

Subtracting the pair error from the sum of individual conflict probabilities and using the sum as upper bound gives $\Pr(\mathcal C_{a+1}\mid\mathcal C_a)=1-a\kappa_n+O(a^2/n^2)$. Taking logs and summing gives
$$
               \log\Pr(\mathcal C_l)
                 =-\tbinom l2\kappa_n+O(l^3/n^2).
$$
For the rest of (430) take $u,b$ with multiplicities on all draws and use membership only in $R$, as in (274ao). The same proof gives
$$
        \mathbb E_{\rm draws} F
                    =l^2\mathcal Q(\bar u,\bar b)+O(l/n+l^3/n^2).
$$
In detail, only the $l$ diagonal terms of the quadratic average need an $O(1/n)$ error each. In $R$, when the supplying draws for a row, column and score are not all the same, some one of them is independent of the other two. Fixing those two coordinates leaves at most one possible value for the third, since $2j-i=s$ determines each coordinate from the other two. Its chance is $O(1/n)$ and each entry costs $O(1/n)$. The same-draw terms cost $O(l/n)$. Replacing one draw changes $F$ by $O(l/n)$ because each changed line or label meets at most $O(l)$ relevant cells in the intersection defining $R$, and all quadratic coefficients are $O(1/n)$. Consequently the bounded-increment proof following (274ao) applies with $n$ in place of $k$. Its exceptional probability $\le2e^{-c\epsilon^2 l}$ is negligible even after restriction to $\mathcal C_l$ and multiplication by $e^F$, since both effects together cost at most $\exp(O(l^2/n))$ and $l^2/n=o(l)$. For bounded $l$ use $|F|=O(l^2/n)$. This proves (430).

**PROVED · Assembly.** Let $\sqrt n\le b_n=o(n)$ and write $s_n=b_n^2/n$. For a fixed $\lambda>0$ set $t=\lambda b_n/n$ and $x=e^t-1$. We claim
$$
    \log\mathbb E_n e^{t Z}
                 =xW_1+x^2W_2+(xW_1)^2J_n+o(s_n).
\tag{431}
$$
Below $nx$ is between fixed positive multiples of $b_n$, $n x^2=O(s_n)$, $n x^3=o(s_n)$ and $1\le s_n=o(b_n)$.

First discard collections of total size greater than $D b_n$ for a fixed sufficiently large $D$. In the exact sum (427) their contribution is bounded by
$$
           e^{-D b_n}(1+e x)^n\le e^{-D b_n+enx},
$$
since $Z\le n$ and inserting $e$ per selection bounds the tail. Take $D$ large enough for this to be at most $e^{-b_n}$ and to have $xW_1+2b_n<D b_n$. On the remaining collections the number of prescribed cells and vacancies is at most $3D b_n$, so (426) gives a uniform error $o(s_n)$ in the exponent. Thus each summand is its product weight times the selection weights and $\exp(F+o(s_n))$, with $|F|\le C_D s_n$.

For any nonnegative component weights $y(A)$ the sum of their products over unordered compatible collections is at most $\exp(\sum_A y(A))$. Expand the exponential and omit tuples with repetitions or incompatibilities. A collection of $l$ distinct components has $l!$ orders, which cancels the factorial in the series. In particular the sum of the products of $x^{|A|}B(A)$ over collections of larger components, meaning those of size at least 2, is bounded by
$$
      \exp\left(\sum_{m\ge2}x^m W_m\right)
              =\exp\{x^2W_2+O(nx^3)\}
$$
by (428). Restricting to larger components whose total size exceeds $\epsilon b_n$, the bound becomes $\exp(-\epsilon b_n+O(s_n))$ by replacing $x$ with $ex$ and multiplying by $e^{-\epsilon b_n}$. Here $0<\epsilon<1$ is fixed.

For the singletons put $\nu=x W_1$. The product sum with $l$ singletons before requiring compatibility, including repetitions with the factorial denominator, is $\nu^l/l!$. As in Section 37.16, the portion with $|l-\nu|>\epsilon b_n$ is at most $2\exp(\nu-c_\epsilon b_n)$ by the exponential moment of a Poisson variable. Combining the last two bounds shows that the contribution from either exceptional range inside the total cut is at most $\exp(\nu-c'_\epsilon b_n+O(s_n))$ for a fixed $c'_\epsilon>0$ and large $n$. This is negligible relative to $\exp(\nu-O(s_n))$, a lower bound obtained by using only singletons with $|l-\nu|\le\epsilon b_n$ in (430). All comparisons here concern nonnegative sums.

It remains to combine $|l-\nu|\le\epsilon b_n$ singletons with at most $\epsilon b_n$ selections in larger components. Removing the latter changes $F$ by at most $O_D(\epsilon s_n)$. Indeed the changed vector entries have total absolute change $O(\epsilon b_n)$ and each coefficient in $\mathcal Q$ is $O(1/n)$. The same estimate for $R$ follows by counting $O_D(b_n)$ possible intersections with each changed line or label. Thus (430) gives the singleton factor
$$
             \exp\{\nu+\nu^2J_n+O_D(\epsilon s_n)+o(s_n)\}.
$$
Here $|l^2-\nu^2|\,|J_n|=O_D(\epsilon s_n)$, the Poisson mass of the central interval tends to one, and all errors in (430) are uniform for $l\le D b_n$ by applying that proof to any chosen sequence in this range.

For the upper bound on the remaining factor use the unrestricted exponential estimate above. For the lower bound retain just components of size 2 besides the singletons. Given any compatible singleton list in the indicated range, choose these extra components in order. At each choice up to $\lfloor\epsilon b_n/2\rfloor$ the total available weight is at least
$$
                 W_*=\max\{0,W_2-C'_D b_n\}
$$
by (428), summing over the at most $O_D(b_n)$ already used lines and labels. Thus after dividing by the factorial of the number of added components their total weighted sum is at least
$$
        \sum_{j\le\epsilon b_n/2}\frac{(x^2 W_*)^j}{j!}
                    =\exp\{x^2 W_2+o(s_n)\}.
$$
Indeed the mean $x^2W_*=O(s_n)=o(b_n)$ gives omitted Poisson probability tending to zero by dividing the mean by the cutoff. The exponent lost is at most $O_D(x^2 b_n)=o(s_n)$. All these collections are within the total cut. This lower bound is uniform in the compatible singleton list. Combining the bounds, dividing the log error by $s_n$ and sending $\epsilon$ to zero proves (431).

**PROVED · Stress test.** A small expected number of longer components relative to the number of singletons would justify dropping them in a first-order estimate only. Equation (431) needs the entire size-two weight in the exponent. The lower bound keeps those components with an exclusion cost of only $O_D(x^2 b_n)$, controlling both the choices of witnesses and the loss from their possible intersections.
