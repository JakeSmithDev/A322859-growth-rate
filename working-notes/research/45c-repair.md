### 45.4. Exact fractional degrees on a board with holes

**PROVED · A uniform inverse on the balanced subspace.** Let $A$ be the vertex-by-edge matrix of (492) on the main placement set, with a 1 for membership and a 0 otherwise. Thus we use all triples remaining after deleting $o(k)$ vertices. Let $z$ equal $-2$ on lengths and 1 on positions. For large $k$ there is an absolute $c>0$ such that
$$
                 v^\top (AA^\top/k)v\ge c\|v\|_2^2
                          \qquad(v\perp z).
\tag{495}
$$
We first prove this on the whole set. Give the lengths arbitrary real numbers $h_d$ and positions numbers $f_x$. Define
$$
      E_{d,x}=h_d+f_x+f_{x+d},\qquad
      Q=\frac1k\sum_{d,x} E_{d,x}^2.
$$
Let $p=\lfloor k/4\rfloor$, $C=\{p,\ldots,2k-1-p\}$ and let $a$ be the mean of $f$ on $C$. For $t\in C$ and $1\le d\le p$ the three indicated edges exist and
$$
            E_{d,t-d}+E_{d,t}-E_{2d,t-d}
                       =2 f_t+2h_d-h_{2d}.
$$
For fixed $d$ the sum of squares on the right over $t$ is at least $4\sum_C(f_t-a)^2$, by subtracting its mean. On the left use the square bound by three times the sum of the three squares. Each of the three index maps from $(t,d)$ to an edge is injective. Summing over $d$ therefore gives
$$
               4p\sum_{t\in C}(f_t-a)^2\le 9kQ .
$$
In particular the sum on the left without $4p$ is $O(Q)$.

For each $1\le d\le k$ at least $|C|-d\ge k/2$ pairs at that distance lie inside $C$. On these pairs
$$
       (h_d+2a)^2\le3\big(E_{d,x}^2+(f_x-a)^2+(f_{x+d}-a)^2\big).
$$
Sum and divide by $k/2$. Any position occurs in at most $2k$ edges, so $\sum_d(h_d+2a)^2=O(Q)$. For any position outside $C$, move inward by any $d$ from $p$ to $2p$, landing inside $C$. For an edge from this position $x$ to an inside position $y$, express $f_x-a$ as its edge sum minus $h_d+2a$ and $f_y-a$. Squaring and summing these estimates over the outside positions and allowed distances gives
$$
       (p+1)\sum_{x\notin C}(f_x-a)^2
          \le3\left(kQ+2k\sum_d(h_d+2a)^2
                          +2k\sum_{y\in C}(f_y-a)^2\right).
$$
The multiplicity bounds follow again from the maximum degree, and the crossing edges cannot be counted twice since only one position is outside. This proves
$$
                \|(h,f)-a z\|_2^2=O(Q).
$$
If $(h,f)\perp z$ the left side is at least $\|(h,f)\|_2^2$, proving (495) on the whole board.

For a vector on the remaining set extend by zero to deleted vertices. This preserves orthogonality. If $D$ vertices were deleted, each surviving vertex lost at most $2D$ incident triples by the two-vertex bound. The lost part of $Q$ is therefore at most $(6D/k)\|v\|_2^2$ by bounding a square by three times the sum of squares. Since $D=o(k)$, decreasing the absolute lower bound by a factor of two proves (495).

**PROVED · Uniform correction.** For any $b\perp z$ on this set we can solve
$$
        (AA^\top/k)u=b,\qquad
        \|u\|_\infty\le C_0\|b\|_\infty
\tag{496}
$$
with $C_0$ absolute. Indeed $A^\top z=0$, so the symmetric matrix sends the orthogonal complement to itself. It is one-to-one there by (495), hence onto by finite dimension. The solution on that complement satisfies $\|u\|_2\le c^{-1}\|b\|_2$ by taking the scalar product with $u$. Each diagonal entry of the matrix is the surviving degree divided by $k$, at least $1-2D/k\ge1/2$. Each other entry is at most $2/k$. Thus for each coordinate
$$
       |u_i|\le 2\left(\|b\|_\infty+
               (2/k)\sqrt{3k}\,\|u\|_2\right)
             \le 2(1+6/c)\|b\|_\infty .
$$
This proves (496). On the balanced main placement set, any weight vector $w$ has deficit $b={\bf1}-Aw$ orthogonal to $z$. Adding $A^\top u/k$ to $w$ makes all its degrees exactly 1 and changes each edge by at most $3C_0\|b\|_\infty/k$.

**PROVED · Stress test.** An $L^2$ inverse bound by itself would allow errors too large on a few edges, including errors making the weights negative. The off-diagonal entry bound in (496) removes this loss. The sign in the three-edge identity is also important. We add the two short-edge sums before subtracting the long one. The middle position then has coefficient two, so even rapidly alternating errors are controlled.
