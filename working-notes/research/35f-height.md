### 35.24. Why precision in the rate constrains recurrences

**PROVED · Height test.** Suppose the counts satisfy an eventual relation
$$
                   \sum_{i=0}^k q_i(n)\,a(n+i)=0
$$
with rational polynomials, not all zero. Form the polynomials $q_i(n)(n+1)\cdots(n+i)$ with the empty product 1, let $D$ be their largest degree, and take their respective coefficients of $n^D$. Clear denominators, divide by the common gcd and call the resulting integers $Q_0,\ldots,Q_k$. Write
$$
                    Q(x)=\sum_{i=0}^k Q_i x^i,\qquad
                         H=\max_i|Q_i| .
$$
This measures only the leading coefficients at the maximal shifted degree. In particular a lower bound on $H$ for integer $q_i$ bounds at least one of their original coefficients from below in absolute value. There is no bound assumed on the degrees in $n$. For a relation on $P_n$ use $q_i(n)$ directly, omitting the rising products.

For a nonzero polynomial $A(x)=a\prod_{l=1}^e(x-\alpha_l)$ define its measure by
$$
           \mathcal M(A)=|a|\prod_{l=1}^e\max(1,|\alpha_l|).
$$
The product is 1 when empty. For each $b\mid24$ let
$$
 B_b=\left|\mu_{\operatorname{lcm}(6,b)}
                    \cup\mu_{\operatorname{lcm}(8,b)}\right|.
$$
Here $\mu_d$ is the set of all $d$-th roots of unity. Then for **at least one** of the following eight cases the number $\rho^b$ has a nonconstant integer minimal polynomial $A$ with
$$
         \deg A\le\lfloor k/B_b\rfloor,\qquad
         \mathcal M(A)^{B_b/b}\le\sqrt{k+1}\,H .
\tag{242aa}
$$

| $b$ | 1 | 2 | 3 | 4 | 6 | 8 | 12 | 24 |
|--:|--:|--:|--:|--:|--:|--:|--:|--:|
| $B_b$ | 12 | 12 | 24 | 16 | 24 | 24 | 24 | 24 |
| $B_b/b$ | 12 | 6 | 8 | 4 | 4 | 3 | 2 | 1 |

In particular, a recurrence of order at most 15 would force $\rho^2$ rational. Through order 23 it would force $\rho^4$ rational. These two implications apply even if the $q_i$ are allowed to be complex. Indeed fix the degrees and the starting index of any such recurrence. The equations on its coefficients are linear with rational entries. Choose successively independent equations until they span all equations, a finite process since the number of unknowns is finite. Because a nonzero solution exists, elimination with rational pivots leaves a free variable. Setting one free variable to 1 and the others to 0 gives a nonzero rational solution. This does not give a height bound on any particular complex vector of coefficients.

**PROVED · Elementary polynomial facts.** For completeness a nonconstant complex polynomial has a root. Its absolute value tends to infinity outside growing disks by the leading term, so it has a minimum at some $z$. If the value there were nonzero, divide by it and expand at $z$, giving $1+c t^m+O(t^{m+1})$ for $c\ne0$ and $m\ge1$. Choose the direction of $t$ so $c t^m$ is negative real. The triangle inequality gives modulus below 1 for small nonzero $t$, a contradiction. Division by the linear factor and induction give the factorization used above.

The measure is multiplicative by definition, and is at least 1 for a nonzero integer polynomial. We use
$$
  |[x^j]A|\le\binom ej\mathcal M(A),\qquad
  \mathcal M(A)^2\le\sum_j|[x^j]A|^2.
\tag{242ab}
$$
The first inequality follows by expanding the factors and bounding each term by the measure. For the second, replace each $x-\alpha$ with $|\alpha|>1$ by $|\alpha|(x-1/\bar\alpha)$. The moduli agree on $|x|=1$ by squaring. The new leading coefficient has modulus $\mathcal M(A)$. Integrating the squared modulus around the unit circle with total measure 1 gives the sum of squares of coefficients, since all nonconstant integer powers of $e^{\mathrm i\theta}$ have integral zero. The old sum therefore dominates this new leading square.

A primitive integer polynomial is one whose coefficients have gcd 1. A product of two primitive polynomials is primitive, since modulo each prime the product of the two highest surviving terms survives. If a primitive integer polynomial divides an integer polynomial over the rationals, the quotient has integer coefficients. Indeed write the quotient as a reduced rational scalar times a primitive integer polynomial by clearing denominators. The denominator would have to divide every coefficient of a primitive product. This proves the assertion and also shows that the quotient is primitive when the dividend is.

**PROVED · Counting all the forced roots.** Sections 35.8 and 35.17 give $Q(\rho\lambda)=0$ for every $\lambda\in S=\mu_6\cup\mu_8$. In particular $\rho$ is algebraic under the recurrence hypothesis. Over either of the fields used below, the monic polynomial of smallest positive degree vanishing at a given algebraic number divides every polynomial vanishing there by division with remainder. It is irreducible since a factorization would give a smaller degree. Over the rationals we also use the primitive integer version with positive leading coefficient.

If $z$ is any root of the rational minimal polynomial of $\rho$, then $Q(z\lambda)=0$ for all $\lambda\in S$. To see this take $s=6$ and then 8. For each residue $j\bmod s$ average $Q(\rho\lambda)\lambda^{-j}$ over $\lambda\in\mu_s$. The geometric sum shows that the part of $Q$ with indices $i\equiv j\bmod s$ vanishes at $\rho$. The minimal polynomial divides each part, so they all vanish at $z$. Recombination gives the claim.

Let $F=\mathbb Q(\rho^{24})\subset\mathbb R$, and let $b$ be the degree of $\rho$ over $F$. Its monic minimal polynomial over $F$ divides $x^{24}-\rho^{24}$. All its roots have modulus $\rho$. Its constant coefficient is real and has absolute value $\rho^b$, so $\rho^b\in F$. Thus the minimal polynomial over $F$ is exactly $x^b-\rho^b$, since this polynomial of the same degree vanishes at $\rho$. The root $\rho e^{2\pi\mathrm i/b}$ gives $b\mid24$. It follows that $F=\mathbb Q(\beta)$ for $\beta=\rho^b$.

Write $A$ for the primitive integer minimal polynomial of $\beta$, with degree $e$. The minimal polynomial of $\rho$ over the rationals has degree $be$ and is a scalar multiple of $A(x^b)$. Indeed $1,\rho,\ldots,\rho^{b-1}$ form a basis over $F$, and $1,\beta,\ldots,\beta^{e-1}$ a basis of $F$ over the rationals. In each case independence is minimality and higher powers reduce by division. To see that polynomials in the given element include inverses of nonzero elements, multiplication by such an element on their finite-dimensional span is an injective linear map into itself, hence onto. The products of the two bases span by substitution and are independent by first using independence over $F$ and then over the rationals. They are just the powers of $\rho$ of exponents zero through $be-1$.

The $e$ roots $\beta_l$ of $A$ are distinct and nonzero. Indeed the derivative is a nonzero polynomial of smaller degree and is relatively prime to $A$, so the Euclidean algorithm expresses 1 as a polynomial combination and the two have no common root. Also zero cannot be a root by irreducibility and $\beta>0$. The numbers $\beta_l^{24/b}$ are pairwise distinct as well. Since $\beta\in F$, by the same basis argument $\beta=P(\rho^{24})$ for some rational polynomial $P$. Then $A$ divides $P(x^{24/b})-x$. Equal powers at two roots would imply equal roots by applying $P$.

Put $W=\{\lambda^b:\lambda\in S\}$. It is the union of the roots of unity of orders dividing $6/\gcd(6,b)$ or $8/\gcd(8,b)$, by writing the roots as complex exponentials. Each element has exactly $b$ preimages in $\mu_b S$, and $\mu_b\mu_s=\mu_{\operatorname{lcm}(b,s)}$ since integer combinations of $1/b$ and $1/s$ give all multiples of $1/\operatorname{lcm}(b,s)$ by the Euclidean algorithm. Hence $|W|=B_b/b$, with the displayed table obtained by subtracting the size of the intersection. Consider
$$
               J(x)=\prod_{\lambda\in W}\lambda^e A(x^b/\lambda).
\tag{242ac}
$$
All its roots are distinct. Equality $\lambda\beta_i=\lambda'\beta_j$ forces equal $(24/b)$-th powers and hence $i=j$, then $\lambda=\lambda'$. Each nonzero value has $b$ distinct $b$-th roots. Every root of $J$ is a root of $Q$, since dividing it by a suitable member of $S$ gives a root of $A(x^b)$.

**PROVED · Integer divisibility.** First take a product as in (242ac) over one whole set $\mu_l$. Write $A(x)=\sum a_jx^j$ and let $T$ be the cyclic permutation matrix of order $l$. This product is
$$
                  \det\left(\sum_{j=0}^e a_j x^{bj} T^{e-j}\right),
$$
by diagonalizing $T$ on the Fourier vectors of Section 9.2, so has integer coefficients. It is primitive. For each prime take the highest $j$ with $a_j$ nonzero modulo the prime. The leading term of the reduced determinant has coefficient $a_j^l\det(T)^{e-j}$ modulo the prime, nonzero since $\det(T)=\pm1$. For a union of two sets use the product for each divided by the one for their intersection. This is an exact division over the complex numbers, hence over the rationals by uniqueness of polynomial division, and gives a primitive integer polynomial by the facts above. This proves that $J$ is primitive. Its distinct roots occur in $Q$, so it divides $Q$ with integer quotient by the same reasoning.

The degree of $J$ is $B_b e$. Each factor in (242ac) has measure $\mathcal M(A)$ since its leading coefficient is unchanged and the $b$ roots for a fixed $\beta_l$ have magnitude $|\beta_l|^{1/b}$. Thus $\mathcal M(A)^{B_b/b}=\mathcal M(J)\le\mathcal M(Q)\le\sqrt{k+1}H$ by (242ab), proving (242aa).

**PROVED · Stress test.** Multiplying all the rotated minimal polynomials without checking their common roots could count the same root several times, and using only a monic rational divisor could lose the leading coefficient bound. Passing to $F$ and taking $b$ as its extension degree for $\rho$ accounts for the overlaps. The cyclic determinant proves primitivity before any measure comparison is made.

### 35.25. Verifiable short integer relations test

**PROVED · Excluding a relation.** Given the interval for $\rho$ from a corner trial, fix $b,d\ge1$. Choose a power of two $S$ and integers $R_j$ for $0\le j\le d$ satisfying
$$
        R_0=S,\qquad |R_j-S\rho^{bj}|\le1 .
$$
For a possible nonzero integer relation $\sum_{j=0}^d c_j \rho^{bj}=0$ set
$$
 V=\left(\sum_{j=0}^d R_jc_j,c_1,\ldots,c_d\right).
$$
It is a nonzero integer vector since $S\ne0$. Use weights $w_j=1$ to bound the coefficient height, or $w_j=\binom dj$ to bound the measure by (242ab). These binomial weights still apply to a polynomial of degree below $d$ since the binomial coefficients for each fixed $j$ are nondecreasing with the upper index. If the chosen size is at most $M$, then $|V_0|\le M\sum_{j=1}^d w_j$ by the cancellation in the relation, and $|V_j|\le M w_j$ for $j\ge1$.

For any integer $z$ make the row $Y(z)$ with first entry $z$, and the entry at $j>0$ equal to the representative of $-zR_j$ modulo $S$ in $[-S/2,S/2)$. Then $Y(z)\cdot V$ is zero modulo $S$, since $R_0=S$. Given $d+1$ such rows forming a nonsingular matrix, at least one of these scalar products is nonzero. Its magnitude is at least $S$. Thus the chosen size of the polynomial is at least
$$
         S/W,\qquad
          W=\max_z\sum_{j=1}^d w_j\big(|z|+|Y(z)_j|\big).
\tag{242ad}
$$
This proof needs only the integers $z$ and the interval. In particular there is no assumption that a lattice search found a shortest vector.

**PROVED · Exact verification.** The program `code/height_check.py` starts with a displayed interval $[l/F,h/F]$ with power-of-ten denominator. Starting with both endpoints 1, form successive powers by multiplying by this positive interval, rounding the lower numerator down and upper numerator up at denominator $F$. Explicitly these updates are $a\mapsto\lfloor al/F\rfloor$, $b'\mapsto\lceil b'h/F\rceil$. Induction gives enclosures. At each selected power $bj$, round $S$ times the midpoint to a nearest integer and check that the whole scaled interval lies within one of this integer. For the rank check use ordinary elimination modulo 65537, swapping to a pivot coprime to 65537, multiplying its row by its modular inverse and subtracting multiples to clear the column below it. Each step is invertible modulo 65537. A triangular result with unit diagonal has determinant 1. Therefore the original integer determinant cannot vanish. This implication does not require proving primality.

For a bound on recurrence order at most $k$, use the measure check at each $b$ with $B_b\le k$ and $d=\lfloor k/B_b\rfloor$. Formula (242aa) and (242ad) yield
$$
       H\ \ge\
       \min_{b:B_b\le k}
       \left\lfloor\sqrt{\frac{S^{2B_b/b}}{(k+1)W^{2B_b/b}}}\right\rfloor ,
\tag{242ae}
$$
where the witness depends on the case. The program applies integer division before the integer square root. This is valid as the inequality for a trial nonnegative integer square is unchanged by flooring the radicand.

**NUMERICAL · Making witnesses.** To locate useful $z$ values, `code/height.py` uses integer lattice basis reduction in python-flint. The square input matrix has first column $R$ and other columns supported on their respective diagonal positions $j>0$, with values $\max(1,\lfloor(\sum_{i>0}w_i)/w_j\rfloor)$. The program increases the number of significant binary digits of the first column by blocks, applying the accumulated integer row operations to the next input. For the final matrix of row operations $U$ it takes as $z$ values the entries in the first row of $U^{-1}$. The inverse is requested over the integers. The chosen weights and precision steps are search choices only.

**NUMERICAL · First certificate.** With 512 places and $S=2^{1700}$, `data/height512-check.txt` verifies 32 matrices from `data/height512.json`. Here are the lower bounds $H\ge 2^h$ from its last lines.

| Maximum order $k$ | 15 | 23 | 63 | 127 | 255 |
|--:|--:|--:|--:|--:|--:|
| $h$ | 5096 | 3394 | 560 | 275 | 142 |

The same run applied the coefficient test directly to $\rho$. Every nonzero integer polynomial vanishing there with degree at most $2,4,8,16,32$ would have maximum coefficient in absolute value at least $2^h$ with $h=565,338,186,97,46$ respectively.

**PROVED · Limits of the conclusion.** The finite certificates rule out bounded-height relations even with arbitrarily large starting index or polynomial degree in $n$ in the recurrence test. They neither establish irrationality of $\rho$ nor exclude all recurrences. Their source is the interval for $\rho$ together with the proved frequencies, independent of how many permutation counts were computed. Even exact agreement of a recurrence on the entire count table would not imply it holds eventually.
