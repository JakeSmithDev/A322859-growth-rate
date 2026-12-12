## 42. Comparing the leading constants across slopes

**PROVED · Theorem.** For positive primitive pairs $u\ge v$ the four smallest constants $C_{u,v}$, in increasing order, occur at
$$
                         (2,1),\quad(1,1),\quad(3,1),\quad(3,2).
$$
In particular A322859 minimizes the prefactor in this family, although it has the second smallest exponential rate. For every pair
$$
             \frac{1}{30u}<\frac12-\log C_{u,v}<\frac{1}{8u} .
\tag{398}
$$
The supremum of the constants is $\sqrt e$, approached strictly from below. More precisely, uniformly for $t=v/u$,
$$
       \log C_{u,v}=\frac12-\frac{2+t-t^2}{24u}+O(u^{-2}).
\tag{399}
$$
The order comparison and (398) use finite rational checks through $u=10$. The proof of (399) does not use the checks. The coefficients in this theorem always refer to positive coprime pairs, after removing symmetries as in Section 13.2.

### 42.1. Separating the contributions of the residue classes

**PROVED.** Write $g$ for the optimizer at this pair. In this section use
$$
 h=1/u,\quad q=g-1,\quad \delta=\|q\|_2,\quad Q=\int g^2=1+\delta^2,
 \quad f=T_{u,v}g,\quad b=\int f^2 .
$$
Use $S_x,S_y$ as in Section 22, with kernels
$$
 S_x(x,s)=h g(x,(s+vx)/u),\qquad
 S_y(y,s)=v^{-1}g((uy-s)/v,y)
$$
on the row-score and column-score rectangles, with $g$ zero off the board. A product of kernels integrates over their common variable. A transpose interchanges arguments. Use the following three products and two block kernels.
$$
 \begin{aligned}
 X&=S_x S_x^\top,\quad Y=S_y S_y^\top,\quad Z=S_x S_y^\top,\\
 R&=\begin{pmatrix}X&Z\\ Z^\top&Y\end{pmatrix},
 &K&=\begin{pmatrix}0&q\\ q^\top&0\end{pmatrix}.
 \end{aligned}
\tag{400}
$$
For the common block let $w=({\bf1},{\bf1})/\sqrt2$ in the two unit intervals, put $W=I-(1-1/\sqrt2)ww^\top$, and set $J=W(R-K)W$. Then $W^2=I-ww^\top/2$ and $Kw=0$.

All norm and trace calculations below can be read on finite quadrature matrices followed by a limit. More explicitly, give the row, column and score intervals meshes tending to zero, using an entry $\sqrt{a_i a_j}$ times a kernel sample for point weights $a_i,a_j$, and $\sqrt{a_i}$ times the sample for a vector. The notation $\|M\|_F$ on kernels means the square root of the sum of the integrals of squared entries, one integral per block. This is the limiting Frobenius norm. Each fixed product and each trace used below is a sum of integrals with piecewise continuous bounded integrands. For these kernels the mesh sums converge by the affine boundary argument in Section 11.1, also for squared norms. In particular all traces of the products $X,Y,R$ can be taken before passing to the limit. No trace of the identity itself will be required.

We specify the matrices that yield these rules in (63). Take $n$ a multiple of $2uv$, with $n/(2uv)\to\infty$. Group consecutive rows in $u$'s, columns in $v$'s and scores in $uv$'s. Replace the coordinates by their group centers. Keep all congruence tests and use $g$ for the scaled entries, with the membership convention in Section 15.3. The perturbation is trace zero with Frobenius norm $o(1)$ by Section 13.2 and the same boundary argument. For the analytic estimates below we use $u\ge11$. Then $\delta<1/3$ as shown independently in Section 42.2. For the checked smaller pairs Section 42.4 verifies $\delta<1/3$ as well. These and the common occupancy bound $\alpha=0.735$ ensure that the inverse norm is bounded in the perturbation argument, as verified below in Section 42.4. Thus the log determinant changes by $o(1)$ by the proof of (64). A group of scores may have its center displaced by $O(1/n)$ from the midpoint of its interval by the shift of Section 13.2. Recenter as part of this perturbation.

Within one score group index each slot by the unique row residue modulo $u$ and column residue modulo $v$ that it permits. Indeed at label $s'$ the first must satisfy $vi\equiv-s'\pmod u$ and the second $uj\equiv s'\pmod v$. Both coefficients in these tests are invertible in their respective moduli. Two slots with the same pair would be congruent modulo both $u$ and $v$, hence modulo $uv$ by coprimality, so all pairs occur. Use an orthonormal basis starting with the unit constant vector in each residue space and their product basis in the score space. The row-score incidence at a fixed pair of group centers is $g/n$ times the row-residue identity tensored with the sum on the $v$ column residues. This sum vanishes off constants and has value $\sqrt v$ on the unit constant vector. Thus the entry between corresponding modes is $\sqrt v\,g/n$, exactly $\sqrt{(u/n)(uv/n)}\,g/u$. The column-score calculation gives $\sqrt u\,g/n$. The row-column and gauge blocks use only constant modes, since they no longer see residues.

It follows that the augmented perturbation from identity has the following independent blocks, with the indicated weights in the quadrature rule.

* There is one common block, with $K_{RR}'=K_{CC}'=1/2$, $K_{RC}'=g-1/2$, $K_{RS}'=S_x$, $K_{CS}'=S_y$, $K_{SS}'=0$, and transposes. Primes here distinguish this augmented kernel from $K$ of (400).
* There are $u-1$ blocks with just $S_x$ and its transpose, and $v-1$ with just $S_y$ and its transpose. All remaining blocks are zero.

Eliminating the identity on scores as in (63) gives $I+ww^\top+K-R$ in the common block and $I-X,I-Y$ in the others. Multiplying the first on each side by $W$ gives $I-J$ and divides its determinant by two, since $W$ has eigenvalue $1/\sqrt2$ on $w$ and 1 on its orthogonal complement. The factor two cancels the numerator in (52).

**PROVED · Norm bounds for $u\ge11$.** Put $m=h+(1-h)\delta$. The bounds below on eigenvalues of the finite matrices allow $o(1)$ errors as the mesh tends to zero.
$$
       0\le X,Y\le h I,\qquad -\delta I\le J\le m I .
\tag{401}
$$
Indeed $S_x,S_y$ have row sums one and score sums $f\le h$ by Section 13.2, so Cauchy–Schwarz in a row followed by integration bounds each squared operator norm by $h$. For the common part apply section Cauchy–Schwarz as in (23) to the two test functions $a(x),c(y)$, using $f\le h$. This gives
$$
 (a,c)^\top R(a,c)\le h\int g(x,y)|a(x)+c(y)|^2\,dx\,dy
 \le h(a,c)^\top(I+ww^\top+K)(a,c).
$$
For the last inequality expansion of the square gives the right-hand form with the extra subtraction of $zz^\top$ for $z=({\bf1},-{\bf1})/\sqrt2$. The finite bounds follow either by section sums on the original incidence matrices and orthogonal decomposition, or by identifying step functions with vectors via the square roots of cell lengths. For the latter, replacing the kernels by their step samples changes their squared-integral norms by $o(1)$ by the boundary estimate. This controls the operator norm by Cauchy–Schwarz, and the products by telescoping. Now $R\ge0$, $\|K\|\le\delta$ by Cauchy–Schwarz on the two blocks and $WKW=K$. Hence $J\ge-K$ and $J\le hI-(1-h)K$, proving (401).

For $\|M\|<1$ let $\mathcal L(M)=\sum_{l\ge2}\operatorname{tr}(M^l)/l$ for the symmetric matrices in (401). In taking the limits the tail is bounded by $\|M\|_F^2$ times the tail of $\sum_{l\ge2}\|M\|^{l-2}/l$ using an orthonormal eigenbasis. The bounds are uniform for each fixed pair. The traces of $X,Y$ are $Q/u,Q/v$ by squaring the incidence kernels and changing variables. Also $w^\top Rw=2b$ since each of $S_x^\top{\bf1},S_y^\top{\bf1}$ is $f$. Thus the total trace in the three negative perturbations $J,X,Y$ with their multiplicities is $2Q-b$. Indeed $K$ has trace zero, $Kw=0$, and $W^2=I-ww^\top/2$. Expanding the log determinants now gives
$$
 \begin{aligned}
 \mathcal E&=2\log C_{u,v}-1=\delta^2-b+\mathcal T ,\\
 \mathcal T&=(u-1)\mathcal L(X)+(v-1)\mathcal L(Y)+\mathcal L(J).
 \end{aligned}
\tag{402}
$$
