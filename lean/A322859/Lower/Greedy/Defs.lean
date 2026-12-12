import A322859.Lower.Basic
import A322859.Lower.Process

/-!
Definitions for the weighted random greedy process (notes, Section 4.1) on the A322859 board.

A *cell* is a pair `(i, j)` (row, column); its *label* is the score `2j - i`.  A history is a
list of chosen cells, most recent first; `k = h.length` is the number of steps taken.

* `rowFree h i`, `colFree h j`, `lblFree h s`: the row / column / label has not been used.
* `q n k = 1 - k/n` and `ql w s k = 1 - k λ_s / n` (the `q(k)` and `q_s(k)` of the notes).
* `Y w h e = I_row I_col I_label / (q² q_s)`: the normalised availability of the cell `e`.
* `Z w h = ∑_e w_e Y_e`, and the tracked degrees `Drow`, `Dcol`, `Dlbl` (the `D_v` of the
  notes: the vertex `v` itself is omitted from the product) and `Wc` (the `W_c` of the notes).
* `Good w h θ`: every tracked degree is within `θ` of its initial value.
* `greedy`: the process, choosing `e` with probability `w_e Y_e / Z`.
* `IsMatching`, `IsCand`, `candCount`: matchings and the switch candidates of Section 5.1.
* `WeightHyp`: the hypotheses of the counting lemma on the weights.
-/

namespace A322859

namespace Greedy

open Finset

/-- The hypotheses of the counting lemma (8) on the weights `w`. -/
structure WeightHyp (n : ℕ) (w : Fin n → Fin n → ℝ) (b B γ : ℝ) : Prop where
  b_pos : 0 < b
  γ_pos : 0 < γ
  lower : ∀ i j, b / n ≤ w i j
  upper : ∀ i j, w i j ≤ B / n
  row : ∀ i, ∑ j, w i j = 1
  col : ∀ j, ∑ i, w i j = 1
  cap : ∀ k : ℤ, labelWeight w k ≤ 1 - γ

/-- A cell of the `n × n` board: (row, column). -/
abbrev Cell (n : ℕ) : Type := Fin n × Fin n

variable {n : ℕ}

/-- The label (score) `2j - i` of the cell `(i, j)`. -/
def lbl (e : Cell n) : ℤ := 2 * ((e.2 : ℕ) : ℤ) - ((e.1 : ℕ) : ℤ)

/-- The row `i` is not used by the history `h`. -/
def rowFree (h : List (Cell n)) (i : Fin n) : Prop := ∀ e ∈ h, e.1 ≠ i

/-- The column `j` is not used by the history `h`. -/
def colFree (h : List (Cell n)) (j : Fin n) : Prop := ∀ e ∈ h, e.2 ≠ j

/-- The label `s` is not used by the history `h`. -/
def lblFree (h : List (Cell n)) (s : ℤ) : Prop := ∀ e ∈ h, lbl e ≠ s

/-- The indicator of a proposition, as a real number. -/
noncomputable def ind (p : Prop) : ℝ := by
  classical exact if p then 1 else 0

theorem ind_of {p : Prop} (hp : p) : ind p = 1 := by
  classical
  simp [ind, hp]

theorem ind_of_not {p : Prop} (hp : ¬p) : ind p = 0 := by
  classical
  simp [ind, hp]

/-- `q(k) = 1 - k/n`. -/
noncomputable def q (n k : ℕ) : ℝ := 1 - (k : ℝ) / n

/-- `q_s(k) = 1 - k λ_s / n`, where `λ_s` is the weight of the label `s`. -/
noncomputable def ql (w : Fin n → Fin n → ℝ) (s : ℤ) (k : ℕ) : ℝ :=
  1 - (k : ℝ) * labelWeight w s / n

/-- `Y_e(h)`: the availability indicator of the cell `e`, divided by `q(k)² q_s(k)`. -/
noncomputable def Y (w : Fin n → Fin n → ℝ) (h : List (Cell n)) (e : Cell n) : ℝ :=
  ind (rowFree h e.1) * ind (colFree h e.2) * ind (lblFree h (lbl e)) /
    (q n h.length ^ 2 * ql w (lbl e) h.length)

/-- `Z(h) = ∑_e w_e Y_e(h)`. -/
noncomputable def Z (w : Fin n → Fin n → ℝ) (h : List (Cell n)) : ℝ :=
  ∑ e : Cell n, w e.1 e.2 * Y w h e

/-- `D_i(h)` for a row `i`: `∑_j w_ij I_col(j) I_label(2j-i) / (q q_s)`. -/
noncomputable def Drow (w : Fin n → Fin n → ℝ) (h : List (Cell n)) (i : Fin n) : ℝ :=
  ∑ j : Fin n, w i j *
    (ind (colFree h j) * ind (lblFree h (lbl (i, j))) / (q n h.length * ql w (lbl (i, j)) h.length))

/-- `D_j(h)` for a column `j`: `∑_i w_ij I_row(i) I_label(2j-i) / (q q_s)`. -/
noncomputable def Dcol (w : Fin n → Fin n → ℝ) (h : List (Cell n)) (j : Fin n) : ℝ :=
  ∑ i : Fin n, w i j *
    (ind (rowFree h i) * ind (lblFree h (lbl (i, j))) / (q n h.length * ql w (lbl (i, j)) h.length))

/-- `D_s(h)` for a label `s`: `∑_{2j-i=s} w_ij I_row(i) I_col(j) / q²`. -/
noncomputable def Dlbl (w : Fin n → Fin n → ℝ) (h : List (Cell n)) (s : ℤ) : ℝ :=
  ∑ i : Fin n, ∑ j : Fin n,
    if lbl (i, j) = s then w i j * (ind (rowFree h i) * ind (colFree h j) / q n h.length ^ 2)
    else 0

/-- `W_c(h) = (1/n) ∑_e w_e c_e Y_e(h)` for a deterministic array `c`. -/
noncomputable def Wc (w : Fin n → Fin n → ℝ) (c : Cell n → ℝ) (h : List (Cell n)) : ℝ :=
  (1 / (n : ℝ)) * ∑ e : Cell n, w e.1 e.2 * c e * Y w h e

/-- Every tracked degree is within `θ` of its initial value (`1` for rows and columns, `λ_s`
for labels). -/
def Good (w : Fin n → Fin n → ℝ) (h : List (Cell n)) (θ : ℝ) : Prop :=
  (∀ i, |Drow w h i - 1| ≤ θ) ∧ (∀ j, |Dcol w h j - 1| ≤ θ) ∧
    ∀ s : ℤ, |Dlbl w h s - labelWeight w s| ≤ θ

/-- The history is a partial matching: its cells use pairwise distinct rows, columns and
labels. -/
def IsMatching (h : List (Cell n)) : Prop :=
  (h.map Prod.fst).Nodup ∧ (h.map Prod.snd).Nodup ∧ (h.map lbl).Nodup

/-- The state is *regular*: `Z > 0` and all the weights `w_e Y_e` are nonnegative, so that
`w_e Y_e / Z` is a probability vector. -/
def Regular (w : Fin n → Fin n → ℝ) (h : List (Cell n)) : Prop :=
  0 < Z w h ∧ ∀ e : Cell n, 0 ≤ w e.1 e.2 * Y w h e

/-- The transition probabilities of the greedy process: `w_e Y_e / Z` in a regular state, and
the uniform distribution otherwise (irregular states are never reached in the analysis). -/
noncomputable def greedyP (w : Fin n → Fin n → ℝ) (h : List (Cell n)) (e : Cell n) : ℝ := by
  classical exact if Regular w h then w e.1 e.2 * Y w h e / Z w h else 1 / (n : ℝ) ^ 2

theorem greedyP_of_regular {w : Fin n → Fin n → ℝ} {h : List (Cell n)} (hr : Regular w h)
    (e : Cell n) : greedyP w h e = w e.1 e.2 * Y w h e / Z w h := by
  classical
  simp [greedyP, hr]

theorem greedyP_of_not_regular {w : Fin n → Fin n → ℝ} {h : List (Cell n)} (hr : ¬Regular w h)
    (e : Cell n) : greedyP w h e = 1 / (n : ℝ) ^ 2 := by
  classical
  simp [greedyP, hr]

theorem greedyP_nonneg (w : Fin n → Fin n → ℝ) (h : List (Cell n)) (e : Cell n) :
    0 ≤ greedyP w h e := by
  by_cases hr : Regular w h
  · rw [greedyP_of_regular hr]
    exact div_nonneg (hr.2 e) hr.1.le
  · rw [greedyP_of_not_regular hr]
    positivity

theorem greedyP_sum_one (hn : 0 < n) (w : Fin n → Fin n → ℝ) (h : List (Cell n)) :
    ∑ e : Cell n, greedyP w h e = 1 := by
  by_cases hr : Regular w h
  · simp_rw [greedyP_of_regular hr]
    rw [← Finset.sum_div]
    exact div_self hr.1.ne'
  · simp_rw [greedyP_of_not_regular hr]
    have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
      nsmul_eq_mul]
    push_cast
    field_simp

/-- The weighted random greedy process. -/
noncomputable def greedy (hn : 0 < n) (w : Fin n → Fin n → ℝ) : TreeProcess (Cell n) where
  p := greedyP w
  nonneg := greedyP_nonneg w
  sum_one := greedyP_sum_one hn w

/-- The cell `e` of the matching is a *candidate* for the pair (row `i`, column `j`)
(notes, Section 5.1): `e = (a, b')` with `a ≠ i`, `b' ≠ j`, and the two labels of the cells
`(i, b')` and `(a, j)` are distinct and both unused. -/
def IsCand (h : List (Cell n)) (i j : Fin n) (e : Cell n) : Prop :=
  e.1 ≠ i ∧ e.2 ≠ j ∧ lbl (i, e.2) ≠ lbl (e.1, j) ∧
    lblFree h (lbl (i, e.2)) ∧ lblFree h (lbl (e.1, j))

/-- The number of candidates for the pair `(i, j)` among the cells of `h`. -/
noncomputable def candCount (h : List (Cell n)) (i j : Fin n) : ℕ := by
  classical exact (h.toFinset.filter fun e => IsCand h i j e).card

/-- The number of cells left unmatched by the greedy phase: `r = ⌈n / log² n⌉`. -/
noncomputable def rr (n : ℕ) : ℕ := ⌈(n : ℝ) / Real.log n ^ 2⌉₊

/-- The number of greedy steps: `m = n - r`. -/
noncomputable def mm (n : ℕ) : ℕ := n - rr n

/-- The array `c^{(k)}_e = log (n w_e) - log q_{σ(e)}(k)` of Section 5.2. -/
noncomputable def cfun (w : Fin n → Fin n → ℝ) (k : ℕ) (e : Cell n) : ℝ :=
  Real.log ((n : ℝ) * w e.1 e.2) - Real.log (ql w (lbl e) k)

/-- `∑_k c^{(k)}_{e_k}` along the path `l` (`e_k` is the cell chosen at step `k`). -/
noncomputable def pathC (w : Fin n → Fin n → ℝ) : List (Cell n) → ℝ
  | [] => 0
  | e :: h => cfun w h.length e + pathC w h

/-- The reference value `∑_{k<m} (1/n) ∑_e w_e c^{(k)}_e`. -/
noncomputable def refC (w : Fin n → Fin n → ℝ) (m : ℕ) : ℝ :=
  ∑ k ∈ Finset.range m, (1 / (n : ℝ)) * ∑ e : Cell n, w e.1 e.2 * cfun w k e

end Greedy

end A322859
