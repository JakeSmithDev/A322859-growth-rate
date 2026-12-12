### 43.3. Lists of legal or blocked moves

**PROVED · Local comparison used in the proof.** Write $P=(p_{ij})$ for the fitted matrix. In formulas involving the incidence matrix $E$ of Section 10.3 keep the label set $S_n$ and append an extra zero column for $2n$. Use
$$
 \begin{gathered}
  z_0=({\bf1},-{\bf1})/\sqrt{2n},\qquad
  M_0=\begin{pmatrix}I&P\\P^\top&I\end{pmatrix}-EE^\top,\qquad
  L=M_0+z_0z_0^\top,\\
  \mathcal Q(u,b)=\tfrac12
          \{\|u\|_2^2-(u-E b)^\top L^{-1}(u-E b)\}.
 \end{gathered}
\tag{425}
$$
Prescribe compatible cells, meaning distinct rows, columns and labels, and distinct additional vacancies avoiding the cell labels. Let $I,J$ be the used rows and columns, $D$ the union of all involved labels, and $u,b$ the indicators of these lines and labels respectively. Let $B$ be the product of $p_{ij}$ for prescribed cells and $h_s$ for prescribed vacancies. With $l$ the number of prescribed cells plus the number of additional vacancies and $l=o(n)$,
$$
 \begin{aligned}
    \log\frac{\Pr_n(\text{prescriptions})}{B}
       &= F+O(l^3/n^2)+o(1),\\
    F&=\mathcal Q(u,b)-R,\qquad
       R=\sum_{\substack{i\in I,\,j\in J\\2j-i\in D}}p_{ij}.
 \end{aligned}
\tag{426}
$$
The constants are uniform and $|F|\le C l^2/n$.

Here is the application of the earlier results. Use (B.27) with no required occupations beyond the cells. The impossible score $2n$ may be dropped from the tests, and its column in (425) makes no contribution. To pass to (426) use the calculation of (274ak) with every row real, $k$ there replaced in the estimates by $n$, and $j-r$ replaced by $2j-r$. Indeed the sum of removed mass on a score is again its component of $E^\top u$ minus the mass in the intersections of the removed rows and columns. The marginal gradient on retained lines uses the entry $p_{ij}/(1-\tau_s)$ off $D$ and zero on $D$ by Section B.8, exactly the input to (274al). Any line meets each label at most once, so the bounds on the overlaps, the quadratic replacement of $\tau$ and the absolute sum error in that gradient are unchanged. The inverse comparisons there use the same absolute mass and sup inverse bounds proved in Section B.8. Finally $M_0u=Lu$ by equal line counts on both sides. Thus the expansion and completion of the square give (426). As in Section 37.15, all entries in the quadratic form $\mathcal Q$ are $O(1/n)$. Indeed $L-I$ has entries $O(1/n)$ and row norms $O(n^{-1/2})$, the inverse is bounded, and $L^{-1}-I=-(L-I)+(L-I)L^{-1}(L-I)$. Use also the bounded absolute column sums of $E$. This proves the size bound including $R$.

**PROVED · Decomposition of a selection.** Work first with the $n$ exchange moves only. Take $Z=X$ or $Z=n-X$ and $x\ge0$. For a fixed valid permutation, $(1+x)^Z$ counts all subsets of the $Z$ moves with weight $x$ per selection. We describe how to sum this expansion under $\Pr_n$. A selected move specifies the cell $e=(i,j)$ of the permutation, with $j=p(i)$.

* For $Z=X$, the selection also specifies the two vacancies $\alpha_i,\beta_j$. It makes a component of size one.
* For $Z=n-X$, give the selection type 1 if $\alpha_i$ is occupied. Otherwise give it type 2. Type 1 requires the unique cell whose score is $\alpha_i$. Type 2 requires the vacancy of $\alpha_i$ and the unique cell whose score is $\beta_j$. Draw an arrow to that required cell. No condition on $\beta_j$ is imposed in type 1.

All selected cells in a permutation have different rows and columns. The demanded occupied scores in the second case are distinct because the two score lists are disjoint and each is injective. Consequently each selected cell has one outgoing arrow, and any cell has at most one incoming arrow. An unselected cell appearing in the diagram has no outgoing arrow and exactly one incoming arrow. There are no self arrows by (416). Starting from any cell and following arrows, the chain must therefore stop or close into a cycle. In the latter case the cycle cannot have an incoming path from outside. The components are directed paths of selected cells with a single unselected terminal cell, or cycles of selected cells of length at least two. The size of a component is the number of its selected cells.

A component specifies all its cells including the terminal cell if present, and all its required vacancies. Retain only assignments that are compatible, including the demanded score equalities along arrows. A demanded occupation is recorded just by the cell at the head of the arrow. Two components must have disjoint sets of prescribed rows, columns and labels, including the vacancies in the last set. This is necessary since different components in a realized diagram share no cells, the vacancy tests have distinct labels and an occupied label cannot be vacant. It is sufficient as a description of the joint prescription. In fact in any permutation satisfying all these tests the choices of types and witnesses for the selected moves agree with the diagram. A terminal cell is unselected because the selections are the specified list, regardless of other moves being legal or blocked.

Call the product $B$ of the prescriptions in component $A$ its weight $B(A)$ and put
$$
            W_m=\sum_{A:\,|A|=m} B(A).
$$
Include each actual directed diagram once, without distinguishing a starting vertex of a cycle. By the uniqueness just proved,
$$
 \mathbb E_n(1+x)^Z=
 \sum_{\mathcal S} x^{\sum_{A\in\mathcal S}|A|}
             \Pr_n(\text{all prescriptions of }\mathcal S),
\tag{427}
$$
summed over unordered compatible collections. Their products $B$ factor exactly. Their joint probabilities will be compared with these products by (426).

**PROVED · Weight bounds.** With a fixed constant $K$ we have
$$
 \begin{aligned}
 W_m&\le n K^m,\\
 \sum_{\substack{|A|=m\\A\text{ uses a specified row, column or label}}}
                                     B(A)&\le K^m.
 \end{aligned}
\tag{428}
$$
For the second inequality fix a single resource, counting a label also when required vacant. For legal selections the assertions follow from the row, column and score sums at most one, since a fixed vacancy identifies its row or column. For blocked selections first sum the weight of a chosen starting cell, at most $n$ without restrictions. Given a cell and a type, the possible following cells have one specified label so their entries sum to at most 1. Conversely, given a following cell its label determines the possible preceding row for type 1 or preceding column for type 2. Either set has entry sum at most 1. Thus we can also start anywhere in a path and sum in both directions. For a cycle drop one arrow constraint for an upper bound. With a specified resource choose its location, at most $m+1$ choices, and start there. The sum at that location is at most 1 per possible role since a row, column or score has been fixed, or a prescribed vacancy fixes a row. Ignoring factors $h_s\le1$ can only increase the weight. The choices of path or cycle, roles, location and types are absorbed by a fixed $K^m$ since there are at most $2^m$ type lists. This proves (428).

For legal moves $W_1=nw_n$ and $W_m=0$ for $m>1$. For blocked moves,
$$
                       W_1=n(1-w_n)+O(1).
\tag{429}
$$
Indeed for a fixed selected cell, summing the unrestricted weight of its witness gives
$f_{\alpha_i}+h_{\alpha_i} f_{\beta_j}=1-h_{\alpha_i}h_{\beta_j}$
where $f_s=1-h_s$. The witness score differs from the selected cell label, and in type 2 differs also from the required vacancy. A cell on the demanded label in the selected row or column must be omitted, costing at most two entries of size $O(1/n)$. Summing with weights $p_{ij}$ proves (429).

**PROVED · Stress test.** Two blocked movements can use one of the selected cells itself as a witness for the other. Treating each witness as an additional new cell would omit this case. Even a two-selection component has total possible weight of order at most $n$ by (428), which need not be negligible when multiplied by $x^2$ on the scale $x\asymp n^{-1/2}$. The proof keeps all such components through second order.
