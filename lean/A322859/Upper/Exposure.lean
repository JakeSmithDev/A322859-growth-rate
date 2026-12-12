import A322859.Upper.Basic

/-!
The abstract exposure inequality (notes, Sections 2.1 and 2.2), in a finite form.

`X` is a nonempty finite set of functions `R → Z` ("each row `r` records a choice `x r`"), with
the uniform distribution.  `marginal X r` is the law of the coordinate `r` and `rowEntropy X r`
its entropy.

* `subadditivity`: `log |X| ≤ ∑_r H(X_r)`.
* `exposure_inequality`: if every alternative choice `z ≠ x r` of a row `r` is *blocked* by
  each of `d r` other rows (a row `o` blocks `z` when every `x' ∈ X` that agrees with `x` at
  `o` has `x' r ≠ z`), then for every grid size `M ≥ 1`

      log |X| ≤ ∑_r H(X_r) + ∑_r (1/M) ∑_{t<M} log (m_r + ((M-t)/M)^(d r)),

  where `m_r` bounds the marginal of row `r`.

The proof exposes the rows in the order of independent uniform clocks `τ : R → Fin M` (ties
broken by a fixed order on `R`), uses the chain rule and the weighted Gibbs inequality (2) of
the notes with each row's marginal as weights, and averages over the clocks.
-/

namespace A322859

open Finset

variable {R Z : Type*} [Fintype R] [Fintype Z] [DecidableEq Z]

/-- The marginal law of the coordinate `r` under the uniform distribution on `X`. -/
noncomputable def marginal (X : Finset (R → Z)) (r : R) (z : Z) : ℝ :=
  ((X.filter fun x => x r = z).card : ℝ) / (X.card : ℝ)

/-- The entropy of the marginal law of the coordinate `r`. -/
noncomputable def rowEntropy (X : Finset (R → Z)) (r : R) : ℝ :=
  -∑ z : Z, xlogx (marginal X r z)

/-! ## Marginals -/

omit [Fintype R] [Fintype Z] in
theorem marginal_nonneg (X : Finset (R → Z)) (r : R) (z : Z) : 0 ≤ marginal X r z := by
  unfold marginal
  positivity

omit [Fintype R] [Fintype Z] in
theorem marginal_pos_of_mem {X : Finset (R → Z)} {x : R → Z} (hx : x ∈ X) (r : R) :
    0 < marginal X r (x r) := by
  unfold marginal
  have h1 : 0 < (X.filter fun x' => x' r = x r).card :=
    Finset.card_pos.mpr ⟨x, mem_filter.2 ⟨hx, rfl⟩⟩
  have h2 : 0 < X.card := Finset.card_pos.mpr ⟨x, hx⟩
  exact div_pos (by exact_mod_cast h1) (by exact_mod_cast h2)

omit [Fintype R] in
theorem sum_marginal (X : Finset (R → Z)) (hX : X.Nonempty) (r : R) :
    ∑ z, marginal X r z = 1 := by
  have hc : (X.card : ℝ) ≠ 0 := by exact_mod_cast hX.card_pos.ne'
  have h : ∑ z : Z, ((X.filter fun x => x r = z).card : ℝ) = X.card := by
    rw [← Nat.cast_sum]
    exact_mod_cast (card_eq_sum_card_fiberwise (f := fun x : R → Z => x r) (s := X) (t := univ)
      (fun _ _ => mem_univ _)).symm
  unfold marginal
  rw [← sum_div, h, div_self hc]

omit [Fintype R] in
/-- Averaging `-log` of the marginal of row `r` over `X` gives the entropy of row `r`. -/
theorem sum_log_marginal (X : Finset (R → Z)) (hX : X.Nonempty) (r : R) :
    ∑ x ∈ X, Real.log (marginal X r (x r)) = -((X.card : ℝ) * rowEntropy X r) := by
  have hc : (X.card : ℝ) ≠ 0 := by exact_mod_cast hX.card_pos.ne'
  unfold rowEntropy
  rw [← Finset.sum_fiberwise' X (fun x => x r) (fun z => Real.log (marginal X r z)),
    mul_neg, neg_neg, Finset.mul_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  have h : (X.card : ℝ) * marginal X r z = ((X.filter fun x => x r = z).card : ℝ) := by
    unfold marginal
    field_simp
  rw [xlogx, ← mul_assoc, h]

/-! ## Agreement classes -/

/-- The elements of `X` that agree with `x` on the set of rows `B`. -/
def cls (X : Finset (R → Z)) (B : Finset R) (x : R → Z) : Finset (R → Z) :=
  X.filter fun x' => ∀ r' ∈ B, x' r' = x r'

omit [Fintype R] [Fintype Z] in
theorem mem_cls {X : Finset (R → Z)} {B : Finset R} {x x' : R → Z} :
    x' ∈ cls X B x ↔ x' ∈ X ∧ ∀ r' ∈ B, x' r' = x r' := by
  unfold cls
  exact mem_filter

omit [Fintype R] [Fintype Z] in
theorem self_mem_cls {X : Finset (R → Z)} {B : Finset R} {x : R → Z} (hx : x ∈ X) :
    x ∈ cls X B x :=
  mem_cls.2 ⟨hx, fun _ _ => rfl⟩

omit [Fintype R] [Fintype Z] in
theorem cls_card_pos {X : Finset (R → Z)} {B : Finset R} {x : R → Z} (hx : x ∈ X) :
    0 < (cls X B x).card :=
  card_pos.2 ⟨x, self_mem_cls hx⟩

omit [Fintype R] [Fintype Z] in
theorem cls_eq_of_mem {X : Finset (R → Z)} {B : Finset R} {x x' : R → Z}
    (h : x' ∈ cls X B x) : cls X B x' = cls X B x := by
  ext y
  rw [mem_cls] at h
  rw [mem_cls, mem_cls]
  constructor
  · rintro ⟨hy, hy'⟩
    exact ⟨hy, fun r' hr' => (hy' r' hr').trans (h.2 r' hr')⟩
  · rintro ⟨hy, hy'⟩
    exact ⟨hy, fun r' hr' => (hy' r' hr').trans (h.2 r' hr').symm⟩

omit [Fintype R] [Fintype Z] in
theorem cls_empty (X : Finset (R → Z)) (x : R → Z) : cls X ∅ x = X := by
  unfold cls
  exact filter_true_of_mem fun _ _ r' hr' => absurd hr' (notMem_empty r')

omit [Fintype Z] in
theorem cls_univ {X : Finset (R → Z)} {x : R → Z} (hx : x ∈ X) : cls X univ x = {x} := by
  ext y
  rw [mem_cls, mem_singleton]
  constructor
  · rintro ⟨_, h⟩
    exact funext fun r' => h r' (mem_univ r')
  · rintro rfl
    exact ⟨hx, fun _ _ => rfl⟩

omit [Fintype R] [Fintype Z] in
/-- Averaging over agreement classes does not change a sum over `X`. -/
theorem sum_cls_avg (X : Finset (R → Z)) (B : Finset R) (G : (R → Z) → ℝ) :
    ∑ x ∈ X, G x = ∑ x ∈ X, (1 / ((cls X B x).card : ℝ)) * ∑ x' ∈ cls X B x, G x' := by
  symm
  calc ∑ x ∈ X, (1 / ((cls X B x).card : ℝ)) * ∑ x' ∈ cls X B x, G x'
      = ∑ x ∈ X, ∑ x' ∈ cls X B x, G x' / ((cls X B x').card : ℝ) := by
        refine sum_congr rfl fun x _ => ?_
        rw [mul_sum]
        refine sum_congr rfl fun x' hx' => ?_
        rw [cls_eq_of_mem hx']
        ring
    _ = ∑ x' ∈ X, ∑ x ∈ cls X B x', G x' / ((cls X B x').card : ℝ) := by
        refine sum_comm' fun x x' => ?_
        rw [mem_cls, mem_cls]
        constructor
        · rintro ⟨hx, hx', h⟩
          exact ⟨⟨hx, fun r' hr' => (h r' hr').symm⟩, hx'⟩
        · rintro ⟨⟨hx, h⟩, hx'⟩
          exact ⟨hx, hx', fun r' hr' => (h r' hr').symm⟩
    _ = ∑ x' ∈ X, G x' := by
        refine sum_congr rfl fun x' hx' => ?_
        rw [sum_const, nsmul_eq_mul]
        have h : ((cls X B x').card : ℝ) ≠ 0 := by exact_mod_cast (cls_card_pos hx').ne'
        field_simp

/-! ## Conditional supports and the weighted Gibbs inequality -/

/-- The conditional support of row `r` given the rows in `A`: the values `x' r` of the
`x' ∈ X` that agree with `x` on `A`. -/
def csupp (X : Finset (R → Z)) (A : Finset R) (r : R) (x : R → Z) : Finset Z :=
  (cls X A x).image fun x' => x' r

/-- The total marginal weight of the conditional support. -/
noncomputable def cW (X : Finset (R → Z)) (A : Finset R) (r : R) (x : R → Z) : ℝ :=
  ∑ z ∈ csupp X A r x, marginal X r z

omit [Fintype R] [Fintype Z] in
theorem cW_pos {X : Finset (R → Z)} {A : Finset R} {r : R} {x : R → Z} (hx : x ∈ X) :
    0 < cW X A r x := by
  unfold cW
  refine sum_pos' (fun z _ => marginal_nonneg X r z) ⟨x r, ?_, marginal_pos_of_mem hx r⟩
  exact mem_image.2 ⟨x, self_mem_cls hx, rfl⟩

omit [Fintype R] in
theorem cW_le_one (X : Finset (R → Z)) (hX : X.Nonempty) (A : Finset R) (r : R) (x : R → Z) :
    cW X A r x ≤ 1 := by
  rw [← sum_marginal X hX r]
  unfold cW
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun z _ _ => marginal_nonneg X r z

omit [Fintype R] [Fintype Z] in
/-- Grouping a class of agreement on `A` by the value at `r`. -/
theorem sum_cls_fiber (X : Finset (R → Z)) (A B : Finset R) (r : R)
    (hB : ∀ r', r' ∈ B ↔ r' ∈ A ∨ r' = r) (x : R → Z) :
    ∑ x' ∈ cls X A x, marginal X r (x' r) / ((cls X B x').card : ℝ) = cW X A r x := by
  have hfib : ∑ x' ∈ cls X A x, marginal X r (x' r) / ((cls X B x').card : ℝ)
      = ∑ z ∈ (cls X A x).image (fun x' => x' r),
          ∑ x' ∈ (cls X A x).filter (fun x' => x' r = z),
            marginal X r (x' r) / ((cls X B x').card : ℝ) :=
    (sum_fiberwise_of_maps_to (g := fun x' : R → Z => x' r)
      (fun x' hx' => mem_image_of_mem _ hx') _).symm
  rw [hfib]
  unfold cW csupp
  refine sum_congr rfl fun z hz => ?_
  have hF : ∀ x' ∈ (cls X A x).filter (fun x' => x' r = z),
      marginal X r (x' r) / ((cls X B x').card : ℝ)
        = marginal X r z / (((cls X A x).filter (fun x' => x' r = z)).card : ℝ) := by
    intro x' hx'
    rw [mem_filter, mem_cls] at hx'
    have hcl : cls X B x' = (cls X A x).filter (fun x' => x' r = z) := by
      ext y
      rw [mem_cls, mem_filter, mem_cls]
      constructor
      · rintro ⟨hy, h⟩
        exact ⟨⟨hy, fun r' hr' => (h r' ((hB r').2 (Or.inl hr'))).trans (hx'.1.2 r' hr')⟩,
          (h r ((hB r).2 (Or.inr rfl))).trans hx'.2⟩
      · rintro ⟨⟨hy, h⟩, hyz⟩
        refine ⟨hy, fun r' hr' => ?_⟩
        rcases (hB r').1 hr' with hr' | hr'
        · exact (h r' hr').trans (hx'.1.2 r' hr').symm
        · rw [hr']
          exact hyz.trans hx'.2.symm
    rw [hcl, hx'.2]
  have hne : (0 : ℝ) < (((cls X A x).filter (fun x' => x' r = z)).card : ℝ) := by
    obtain ⟨x', hx', rfl⟩ := mem_image.1 hz
    have hmem : x' ∈ (cls X A x).filter (fun y => y r = x' r) := mem_filter.2 ⟨hx', rfl⟩
    have hpos : 0 < ((cls X A x).filter (fun y => y r = x' r)).card := card_pos.2 ⟨x', hmem⟩
    exact_mod_cast hpos
  rw [sum_congr rfl hF, sum_const, nsmul_eq_mul]
  field_simp

omit [Fintype R] [Fintype Z] in
/-- The weighted Gibbs inequality for one row: the mean conditional entropy of row `r` given
the rows in `A` is at most the mean of `log W - log w_r`. -/
theorem gibbs_row (X : Finset (R → Z)) (A B : Finset R) (r : R)
    (hB : ∀ r', r' ∈ B ↔ r' ∈ A ∨ r' = r) :
    ∑ x ∈ X, (Real.log ((cls X A x).card : ℝ) - Real.log ((cls X B x).card : ℝ))
      ≤ ∑ x ∈ X, (Real.log (cW X A r x) - Real.log (marginal X r (x r))) := by
  obtain ⟨Y, hY⟩ : ∃ Y : (R → Z) → ℝ, ∀ x, Y x =
      marginal X r (x r) * ((cls X A x).card : ℝ) / (((cls X B x).card : ℝ) * cW X A r x) :=
    ⟨_, fun _ => rfl⟩
  have hNA : ∀ x ∈ X, (0 : ℝ) < ((cls X A x).card : ℝ) := fun x hx => by
    exact_mod_cast cls_card_pos hx
  have hNB : ∀ x ∈ X, (0 : ℝ) < ((cls X B x).card : ℝ) := fun x hx => by
    exact_mod_cast cls_card_pos hx
  have hYpos : ∀ x ∈ X, 0 < Y x := by
    intro x hx
    rw [hY]
    exact div_pos (mul_pos (marginal_pos_of_mem hx r) (hNA x hx))
      (mul_pos (hNB x hx) (cW_pos hx))
  have hYsum : ∑ x ∈ X, Y x = (X.card : ℝ) := by
    rw [sum_cls_avg X A Y]
    have h1 : ∀ x ∈ X, (1 / ((cls X A x).card : ℝ)) * ∑ x' ∈ cls X A x, Y x' = 1 := by
      intro x hx
      have h2 : ∀ x' ∈ cls X A x, Y x' = ((cls X A x).card : ℝ) / cW X A r x *
          (marginal X r (x' r) / ((cls X B x').card : ℝ)) := by
        intro x' hx'
        have e1 : cls X A x' = cls X A x := cls_eq_of_mem hx'
        have e2 : cW X A r x' = cW X A r x := by
          unfold cW csupp
          rw [e1]
        have hb := (hNB x' (mem_cls.1 hx').1).ne'
        have hw := (cW_pos (A := A) (r := r) hx).ne'
        rw [hY, e1, e2]
        field_simp
      rw [sum_congr rfl h2, ← mul_sum, sum_cls_fiber X A B r hB x]
      have hw := (cW_pos (A := A) (r := r) hx).ne'
      have ha := (hNA x hx).ne'
      field_simp
    rw [sum_congr rfl h1, sum_const, nsmul_eq_mul, mul_one]
  have key : ∀ x ∈ X, Real.log (marginal X r (x r)) + Real.log ((cls X A x).card : ℝ)
      - Real.log ((cls X B x).card : ℝ) - Real.log (cW X A r x) ≤ Y x - 1 := by
    intro x hx
    have h := Real.log_le_sub_one_of_pos (hYpos x hx)
    have hw := marginal_pos_of_mem hx r
    have hW := cW_pos (A := A) (r := r) hx
    have hlog : Real.log (Y x) = Real.log (marginal X r (x r))
        + Real.log ((cls X A x).card : ℝ)
        - (Real.log ((cls X B x).card : ℝ) + Real.log (cW X A r x)) := by
      rw [hY, Real.log_div (mul_pos hw (hNA x hx)).ne' (mul_pos (hNB x hx) hW).ne',
        Real.log_mul hw.ne' (hNA x hx).ne', Real.log_mul (hNB x hx).ne' hW.ne']
    linarith
  have hsum : ∑ x ∈ X, (Real.log (marginal X r (x r)) + Real.log ((cls X A x).card : ℝ)
      - Real.log ((cls X B x).card : ℝ) - Real.log (cW X A r x)) ≤ 0 := by
    calc _ ≤ ∑ x ∈ X, (Y x - 1) := sum_le_sum key
      _ = 0 := by rw [sum_sub_distrib, hYsum, sum_const, nsmul_eq_mul, mul_one, sub_self]
  have hrew : ∑ x ∈ X, (Real.log (cW X A r x) - Real.log (marginal X r (x r)))
      - ∑ x ∈ X, (Real.log ((cls X A x).card : ℝ) - Real.log ((cls X B x).card : ℝ))
      = -∑ x ∈ X, (Real.log (marginal X r (x r)) + Real.log ((cls X A x).card : ℝ)
      - Real.log ((cls X B x).card : ℝ) - Real.log (cW X A r x)) := by
    rw [← sum_sub_distrib, ← sum_neg_distrib]
    exact sum_congr rfl fun x _ => by ring
  linarith

/-! ## The chain rule along an injective key -/

omit [Fintype R] in
/-- Telescoping along the order induced by an injective key. -/
theorem telescope {α : Type*} [LinearOrder α] (κ : R → α) (hκ : Function.Injective κ)
    (f : Finset R → ℝ) (s : Finset R) :
    ∑ r ∈ s, (f (s.filter fun r' => κ r' ≤ κ r) - f (s.filter fun r' => κ r' < κ r))
      = f s - f ∅ := by
  classical
  induction s using Finset.induction_on_max_value κ with
  | empty => simp
  | insert a s has hmax ih =>
    have hlt : ∀ x ∈ s, κ x < κ a := fun x hx =>
      lt_of_le_of_ne (hmax x hx) fun h => has (hκ h ▸ hx)
    have e1 : (insert a s).filter (fun r' => κ r' ≤ κ a) = insert a s :=
      filter_true_of_mem fun x hx => by
        rcases mem_insert.1 hx with hx | hx
        · rw [hx]
        · exact hmax x hx
    have e2 : (insert a s).filter (fun r' => κ r' < κ a) = s := by
      rw [filter_insert, ite_eq_right (lt_irrefl _)]
      exact filter_true_of_mem hlt
    have e3 : ∀ r ∈ s, (insert a s).filter (fun r' => κ r' ≤ κ r)
        = s.filter (fun r' => κ r' ≤ κ r) :=
      fun r hr => by rw [filter_insert, ite_eq_right (not_le.2 (hlt r hr))]
    have e4 : ∀ r ∈ s, (insert a s).filter (fun r' => κ r' < κ r)
        = s.filter (fun r' => κ r' < κ r) :=
      fun r hr => by rw [filter_insert, ite_eq_right (not_lt.2 (hmax r hr))]
    have e5 : ∑ r ∈ s, (f ((insert a s).filter fun r' => κ r' ≤ κ r)
          - f ((insert a s).filter fun r' => κ r' < κ r))
        = ∑ r ∈ s, (f (s.filter fun r' => κ r' ≤ κ r) - f (s.filter fun r' => κ r' < κ r)) :=
      sum_congr rfl fun r hr => by rw [e3 r hr, e4 r hr]
    rw [sum_insert has, e1, e2, e5, ih]
    ring

/-- The rows exposed strictly before `r` under the key `κ`. -/
def below {α : Type*} [LinearOrder α] (κ : R → α) (r : R) : Finset R :=
  univ.filter fun r' => κ r' < κ r

omit [Fintype Z] in
/-- The chain rule: `log |X|` is the sum of the conditional log-class-size increments. -/
theorem chain_rule {α : Type*} [LinearOrder α] (κ : R → α) (hκ : Function.Injective κ)
    (X : Finset (R → Z)) {x : R → Z} (hx : x ∈ X) :
    ∑ r, (Real.log ((cls X (below κ r) x).card : ℝ)
        - Real.log ((cls X (univ.filter fun r' => κ r' ≤ κ r) x).card : ℝ))
      = Real.log (X.card : ℝ) := by
  have h := telescope κ hκ (fun B => -Real.log ((cls X B x).card : ℝ)) univ
  simp only [cls_empty, cls_univ hx, card_singleton, Nat.cast_one, Real.log_one, neg_zero,
    zero_sub, neg_neg] at h
  rw [← h]
  refine sum_congr rfl fun r _ => ?_
  unfold below
  ring

/-- The exposure inequality for a fixed injective key. -/
theorem master {α : Type*} [LinearOrder α] (X : Finset (R → Z)) (hX : X.Nonempty)
    (κ : R → α) (hκ : Function.Injective κ) :
    (X.card : ℝ) * Real.log (X.card : ℝ) ≤
      ∑ r, ∑ x ∈ X, Real.log (cW X (below κ r) r x)
        + (X.card : ℝ) * ∑ r, rowEntropy X r := by
  have hB : ∀ r r', r' ∈ (univ.filter fun r' => κ r' ≤ κ r) ↔ r' ∈ below κ r ∨ r' = r := by
    intro r r'
    unfold below
    rw [mem_filter, mem_filter, le_iff_lt_or_eq, hκ.eq_iff]
    simp only [mem_univ, true_and]
  calc (X.card : ℝ) * Real.log (X.card : ℝ)
      = ∑ x ∈ X, Real.log (X.card : ℝ) := by rw [sum_const, nsmul_eq_mul]
    _ = ∑ x ∈ X, ∑ r, (Real.log ((cls X (below κ r) x).card : ℝ)
          - Real.log ((cls X (univ.filter fun r' => κ r' ≤ κ r) x).card : ℝ)) :=
        sum_congr rfl fun x hx => (chain_rule κ hκ X hx).symm
    _ = ∑ r, ∑ x ∈ X, (Real.log ((cls X (below κ r) x).card : ℝ)
          - Real.log ((cls X (univ.filter fun r' => κ r' ≤ κ r) x).card : ℝ)) := sum_comm
    _ ≤ ∑ r, ∑ x ∈ X, (Real.log (cW X (below κ r) r x) - Real.log (marginal X r (x r))) :=
        sum_le_sum fun r _ => gibbs_row X _ _ r (hB r)
    _ = ∑ r, (∑ x ∈ X, Real.log (cW X (below κ r) r x) + (X.card : ℝ) * rowEntropy X r) := by
        refine sum_congr rfl fun r _ => ?_
        rw [sum_sub_distrib, sum_log_marginal X hX r]
        ring
    _ = _ := by rw [sum_add_distrib, mul_sum]

/-! ## Clocks -/

/-- Jensen's inequality for `log` and a uniform average. -/
theorem sum_log_le_card_mul_log_avg {ι : Type*} (s : Finset ι) (f : ι → ℝ) (hs : s.Nonempty)
    (hf : ∀ i ∈ s, 0 < f i) :
    ∑ i ∈ s, Real.log (f i) ≤ (s.card : ℝ) * Real.log ((∑ i ∈ s, f i) / (s.card : ℝ)) := by
  have hcard : (0 : ℝ) < (s.card : ℝ) := by exact_mod_cast hs.card_pos
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = (∑ i ∈ s, f i) / (s.card : ℝ) := ⟨_, rfl⟩
  have hapos : 0 < a := by
    rw [ha]
    exact div_pos (sum_pos hf hs) hcard
  have h1 : ∀ i ∈ s, Real.log (f i) ≤ Real.log a + (f i / a - 1) := by
    intro i hi
    have h := Real.log_le_sub_one_of_pos (div_pos (hf i hi) hapos)
    rw [Real.log_div (hf i hi).ne' hapos.ne'] at h
    linarith
  have h2 : (∑ i ∈ s, f i) / a = (s.card : ℝ) := by
    rw [ha]
    have hne : (∑ i ∈ s, f i) ≠ 0 := (sum_pos hf hs).ne'
    field_simp
  rw [← ha]
  calc ∑ i ∈ s, Real.log (f i) ≤ ∑ i ∈ s, (Real.log a + (f i / a - 1)) := sum_le_sum h1
    _ = (s.card : ℝ) * Real.log a + ((∑ i ∈ s, f i) / a - (s.card : ℝ)) := by
        rw [sum_add_distrib, sum_sub_distrib, sum_const, sum_const, ← sum_div, nsmul_eq_mul,
          nsmul_eq_mul, mul_one]
    _ = (s.card : ℝ) * Real.log a := by rw [h2]; ring

/-- The number of clock vectors with `τ r = t` and all clocks on `O` at least `t`. -/
theorem card_clock_set [DecidableEq R] (M : ℕ) (r : R) (t : Fin M) (O : Finset R)
    (hr : r ∉ O) :
    (univ.filter fun τ : R → Fin M => τ r = t ∧ ∀ o ∈ O, t ≤ τ o).card
      = ∏ i : R, if i = r then 1 else if i ∈ O then (M - (t : ℕ)) else M := by
  have hset : (univ.filter fun τ : R → Fin M => τ r = t ∧ ∀ o ∈ O, t ≤ τ o)
      = Fintype.piFinset (fun i : R =>
          if i = r then ({t} : Finset (Fin M)) else if i ∈ O then Finset.Ici t else univ) := by
    ext τ
    rw [mem_filter, Fintype.mem_piFinset]
    constructor
    · rintro ⟨-, h1, h2⟩ i
      by_cases hi : i = r
      · rw [ite_eq_left hi, hi, mem_singleton]
        exact h1
      · rw [ite_eq_right hi]
        by_cases hiO : i ∈ O
        · rw [ite_eq_left hiO, mem_Ici]
          exact h2 i hiO
        · rw [ite_eq_right hiO]
          exact mem_univ _
    · intro h
      refine ⟨mem_univ _, ?_, fun o ho => ?_⟩
      · have h' := h r
        rw [ite_eq_left rfl, mem_singleton] at h'
        exact h'
      · have hor : o ≠ r := fun h' => hr (h' ▸ ho)
        have h' := h o
        rw [ite_eq_right hor, ite_eq_left ho, mem_Ici] at h'
        exact h'
  rw [hset, Fintype.card_piFinset]
  refine prod_congr rfl fun i _ => ?_
  by_cases hi : i = r
  · rw [ite_eq_left hi, ite_eq_left hi, card_singleton]
  · rw [ite_eq_right hi, ite_eq_right hi]
    by_cases hiO : i ∈ O
    · rw [ite_eq_left hiO, ite_eq_left hiO, Fin.card_Ici]
    · rw [ite_eq_right hiO, ite_eq_right hiO, card_univ, Fintype.card_fin]

theorem card_clock_fiber [DecidableEq R] (M : ℕ) (r : R) (t : Fin M) :
    (univ.filter fun τ : R → Fin M => τ r = t).card = ∏ i : R, if i = r then 1 else M := by
  have h := card_clock_set M r t ∅ (notMem_empty r)
  have hset : (univ.filter fun τ : R → Fin M => τ r = t ∧ ∀ o ∈ (∅ : Finset R), t ≤ τ o)
      = univ.filter fun τ : R → Fin M => τ r = t := by
    ext τ
    rw [mem_filter, mem_filter]
    exact ⟨fun h => ⟨h.1, h.2.1⟩, fun h => ⟨h.1, h.2, fun o ho => absurd ho (notMem_empty o)⟩⟩
  rw [hset] at h
  rw [h]
  refine prod_congr rfl fun i _ => ?_
  rw [ite_eq_right (notMem_empty i)]

theorem card_clock_fiber_mul [DecidableEq R] (M : ℕ) (r : R) (t : Fin M) :
    ((univ.filter fun τ : R → Fin M => τ r = t).card : ℝ) * (M : ℝ)
      = (M : ℝ) ^ Fintype.card R := by
  have h2 : (∏ i : R, if i = r then 1 else M) * M = M ^ Fintype.card R := by
    calc (∏ i : R, if i = r then 1 else M) * M
        = (∏ i : R, if i = r then 1 else M) * ∏ i : R, (if i = r then M else 1) := by
          rw [Finset.prod_ite_eq' univ r (fun _ => M), ite_eq_left (mem_univ r)]
      _ = ∏ _i : R, M := by
          rw [← prod_mul_distrib]
          refine prod_congr rfl fun i _ => ?_
          by_cases hi : i = r
          · rw [ite_eq_left hi, ite_eq_left hi, one_mul]
          · rw [ite_eq_right hi, ite_eq_right hi, mul_one]
      _ = M ^ Fintype.card R := by rw [prod_const, card_univ]
  rw [card_clock_fiber M r t]
  exact_mod_cast h2

theorem card_clock_fiber_ge [DecidableEq R] (M : ℕ) (hM : 0 < M) (r : R) (t : Fin M) (O : Finset R)
    (hr : r ∉ O) :
    ((univ.filter fun τ : R → Fin M => τ r = t ∧ ∀ o ∈ O, t ≤ τ o).card : ℝ)
      = ((univ.filter fun τ : R → Fin M => τ r = t).card : ℝ)
        * (((M - (t : ℕ) : ℕ) : ℝ) / (M : ℝ)) ^ O.card := by
  have hMne : (M : ℝ) ≠ 0 := by exact_mod_cast hM.ne'
  have hpow : (((M - (t : ℕ) : ℕ) : ℝ) / (M : ℝ)) ^ O.card
      = ∏ i : R, if i ∈ O then (((M - (t : ℕ) : ℕ) : ℝ) / (M : ℝ)) else 1 := by
    rw [Fintype.prod_ite_mem O (fun _ => ((M - (t : ℕ) : ℕ) : ℝ) / (M : ℝ)), prod_const]
  rw [card_clock_set M r t O hr, card_clock_fiber M r t, hpow, Nat.cast_prod, Nat.cast_prod,
    ← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  by_cases hi : i = r
  · have hiO : i ∉ O := fun h => hr (hi ▸ h)
    rw [ite_eq_left hi, ite_eq_left hi, ite_eq_right hiO, mul_one]
  · rw [ite_eq_right hi, ite_eq_right hi]
    by_cases hiO : i ∈ O
    · rw [ite_eq_left hiO, ite_eq_left hiO]
      field_simp
    · rw [ite_eq_right hiO, ite_eq_right hiO, mul_one]

omit [DecidableEq Z] in
/-- The average over the clocks of the log of the available weight of one row. -/
theorem clock_average [DecidableEq R] (M : ℕ) (hM : 0 < M) (r : R) (c m : ℝ) (hc : 0 < c) (hcm : c ≤ m)
    (v : Z → ℝ) (hv : ∀ z, 0 ≤ v z) (hv1 : ∑ z, v z ≤ 1) (dd : ℕ) (O : Z → Finset R)
    (hO : ∀ z, v z ≠ 0 → (O z).card = dd ∧ r ∉ O z) :
    ∑ τ : R → Fin M, Real.log (c + ∑ z, if (∀ o ∈ O z, τ r ≤ τ o) then v z else 0)
      ≤ (M : ℝ) ^ Fintype.card R * expSum M m dd := by
  obtain ⟨F, hF⟩ : ∃ F : (R → Fin M) → ℝ, ∀ τ, F τ =
      c + ∑ z, if (∀ o ∈ O z, τ r ≤ τ o) then v z else 0 := ⟨_, fun _ => rfl⟩
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  have hML : (0 : ℝ) < (M : ℝ) ^ Fintype.card R := by positivity
  have hFpos : ∀ τ, 0 < F τ := by
    intro τ
    have h : 0 ≤ ∑ z, if (∀ o ∈ O z, τ r ≤ τ o) then v z else 0 :=
      sum_nonneg fun z _ => by
        split_ifs
        · exact hv z
        · exact le_rfl
    rw [hF]
    linarith
  have hfib : ∀ t : Fin M,
      ∑ τ ∈ univ.filter (fun τ : R → Fin M => τ r = t), Real.log (F τ)
        ≤ ((M : ℝ) ^ Fintype.card R / (M : ℝ))
          * Real.log (m + (((M - (t : ℕ) : ℕ) : ℝ) / (M : ℝ)) ^ dd) := by
    intro t
    obtain ⟨T, hT⟩ : ∃ T : Finset (R → Fin M), T = univ.filter (fun τ : R → Fin M => τ r = t) :=
      ⟨_, rfl⟩
    obtain ⟨u, hu⟩ : ∃ u : ℝ, u = (((M - (t : ℕ) : ℕ) : ℝ) / (M : ℝ)) ^ dd := ⟨_, rfl⟩
    rw [← hT, ← hu]
    have hTM : (T.card : ℝ) * (M : ℝ) = (M : ℝ) ^ Fintype.card R := by
      rw [hT]
      exact card_clock_fiber_mul M r t
    have hTeq : (T.card : ℝ) = (M : ℝ) ^ Fintype.card R / (M : ℝ) := by
      rw [← hTM]
      field_simp
    have hTpos : (0 : ℝ) < (T.card : ℝ) := by
      rw [hTeq]
      positivity
    have hTne : T.Nonempty := by
      rw [← card_pos]
      exact_mod_cast hTpos
    have hu0 : 0 ≤ u := by
      rw [hu]
      positivity
    have hsum : ∑ τ ∈ T, F τ = (T.card : ℝ) * (c + u * ∑ z, v z) := by
      have h1 : ∑ τ ∈ T, F τ
          = ∑ τ ∈ T, (c + ∑ z, if (∀ o ∈ O z, τ r ≤ τ o) then v z else 0) :=
        sum_congr rfl fun τ _ => hF τ
      rw [h1, sum_add_distrib, sum_const, nsmul_eq_mul, sum_comm, mul_add, mul_sum, mul_sum]
      congr 1
      refine sum_congr rfl fun z _ => ?_
      by_cases hz : v z = 0
      · rw [hz]
        simp
      · obtain ⟨hcard, hrO⟩ := hO z hz
        have hset : T.filter (fun τ => ∀ o ∈ O z, τ r ≤ τ o)
            = univ.filter (fun τ : R → Fin M => τ r = t ∧ ∀ o ∈ O z, t ≤ τ o) := by
          ext τ
          rw [hT, mem_filter, mem_filter, mem_filter]
          constructor
          · rintro ⟨⟨h0, h1⟩, h2⟩
            exact ⟨h0, h1, fun o ho => h1 ▸ h2 o ho⟩
          · rintro ⟨h0, h1, h2⟩
            exact ⟨⟨h0, h1⟩, fun o ho => h1 ▸ h2 o ho⟩
        rw [← sum_filter, sum_const, nsmul_eq_mul, hset, card_clock_fiber_ge M hM r t (O z) hrO,
          hcard, ← hT, ← hu]
        ring
    have havg : (∑ τ ∈ T, F τ) / (T.card : ℝ) = c + u * ∑ z, v z := by
      rw [hsum]
      field_simp
    have hjen := sum_log_le_card_mul_log_avg T F hTne (fun τ _ => hFpos τ)
    rw [havg] at hjen
    have hle : c + u * ∑ z, v z ≤ m + u := by
      have h := mul_le_mul_of_nonneg_left hv1 hu0
      linarith
    have hpos : 0 < c + u * ∑ z, v z := by
      have h := mul_nonneg hu0 (sum_nonneg fun z (_ : z ∈ (univ : Finset Z)) => hv z)
      linarith
    have hlog := Real.log_le_log hpos hle
    calc ∑ τ ∈ T, Real.log (F τ) ≤ (T.card : ℝ) * Real.log (c + u * ∑ z, v z) := hjen
      _ ≤ (T.card : ℝ) * Real.log (m + u) := mul_le_mul_of_nonneg_left hlog hTpos.le
      _ = _ := by rw [hTeq]
  calc ∑ τ : R → Fin M, Real.log (c + ∑ z, if (∀ o ∈ O z, τ r ≤ τ o) then v z else 0)
      = ∑ τ : R → Fin M, Real.log (F τ) := sum_congr rfl fun τ _ => by rw [hF]
    _ = ∑ t : Fin M, ∑ τ ∈ univ.filter (fun τ : R → Fin M => τ r = t), Real.log (F τ) :=
        (sum_fiberwise univ (fun τ : R → Fin M => τ r) (fun τ => Real.log (F τ))).symm
    _ ≤ ∑ t : Fin M, ((M : ℝ) ^ Fintype.card R / (M : ℝ))
          * Real.log (m + (((M - (t : ℕ) : ℕ) : ℝ) / (M : ℝ)) ^ dd) :=
        sum_le_sum fun t _ => hfib t
    _ = (M : ℝ) ^ Fintype.card R * expSum M m dd := by
        unfold expSum
        rw [← mul_sum, Fin.sum_univ_eq_sum_range
          (fun t => Real.log (m + (((M - t : ℕ) : ℝ) / (M : ℝ)) ^ dd)) M]
        ring

/-- The exposure key of a clock vector: clock value first, ties broken by a fixed enumeration
of the rows. -/
noncomputable def clockKey {M : ℕ} (τ : R → Fin M) (r : R) :
    Lex (Fin M × Fin (Fintype.card R)) :=
  toLex (τ r, Fintype.equivFin R r)

theorem clockKey_injective {M : ℕ} (τ : R → Fin M) : Function.Injective (clockKey τ) := by
  intro r r' h
  unfold clockKey at h
  exact (Fintype.equivFin R).injective (Prod.mk.inj (toLex.injective h)).2

theorem clockKey_lt {M : ℕ} {τ : R → Fin M} {r r' : R} (h : τ r' < τ r) :
    clockKey τ r' < clockKey τ r :=
  Prod.Lex.toLex_lt_toLex.2 (Or.inl h)

/-- The clock average of the log available weight of row `r`, for a fixed `x ∈ X`. -/
theorem clock_row [DecidableEq R] (X : Finset (R → Z)) (hX : X.Nonempty)
    (d : R → ℕ) (m : R → ℝ)
    (hm : ∀ r z, marginal X r z ≤ m r)
    (hblock : ∀ x ∈ X, ∀ r z, z ≠ x r → 0 < marginal X r z →
      ∃ O : Finset R, O.card = d r ∧ r ∉ O ∧
        ∀ o ∈ O, ∀ x' ∈ X, x' o = x o → x' r ≠ z)
    (M : ℕ) (hM : 0 < M) (r : R) (x : R → Z) (hx : x ∈ X) :
    ∑ τ : R → Fin M, Real.log (cW X (below (clockKey τ) r) r x)
      ≤ (M : ℝ) ^ Fintype.card R * expSum M (m r) (d r) := by
  have hex : ∀ z, ∃ O : Finset R, z ≠ x r → 0 < marginal X r z →
      (O.card = d r ∧ r ∉ O ∧ ∀ o ∈ O, ∀ x' ∈ X, x' o = x o → x' r ≠ z) := by
    intro z
    by_cases h : z ≠ x r ∧ 0 < marginal X r z
    · obtain ⟨O, hO⟩ := hblock x hx r z h.1 h.2
      exact ⟨O, fun _ _ => hO⟩
    · exact ⟨∅, fun h1 h2 => absurd ⟨h1, h2⟩ h⟩
  choose O hO using hex
  obtain ⟨v, hv⟩ : ∃ v : Z → ℝ, ∀ z, v z = if z = x r then 0 else marginal X r z :=
    ⟨_, fun _ => rfl⟩
  have hv0 : ∀ z, 0 ≤ v z := by
    intro z
    rw [hv]
    split_ifs
    · exact le_rfl
    · exact marginal_nonneg X r z
  have hvle : ∀ z, v z ≤ marginal X r z := by
    intro z
    rw [hv]
    split_ifs
    · exact marginal_nonneg X r z
    · exact le_rfl
  have hv1 : ∑ z, v z ≤ 1 := by
    rw [← sum_marginal X hX r]
    exact sum_le_sum fun z _ => hvle z
  have hvO : ∀ z, v z ≠ 0 → (O z).card = d r ∧ r ∉ O z := by
    intro z hz
    have hzx : z ≠ x r := by
      intro h
      apply hz
      rw [hv, ite_eq_left h]
    rw [hv, ite_eq_right hzx] at hz
    have hpos : 0 < marginal X r z := lt_of_le_of_ne (marginal_nonneg X r z) (Ne.symm hz)
    exact ⟨(hO z hzx hpos).1, (hO z hzx hpos).2.1⟩
  have hbound : ∀ τ : R → Fin M, cW X (below (clockKey τ) r) r x
      ≤ marginal X r (x r) + ∑ z, if (∀ o ∈ O z, τ r ≤ τ o) then v z else 0 := by
    intro τ
    have hterm : ∀ z ∈ csupp X (below (clockKey τ) r) r x,
        marginal X r z ≤ (if z = x r then marginal X r (x r) else 0)
          + (if (∀ o ∈ O z, τ r ≤ τ o) then v z else 0) := by
      intro z hz
      have h0 : 0 ≤ (if (∀ o ∈ O z, τ r ≤ τ o) then v z else 0) := by
        split_ifs
        · exact hv0 z
        · exact le_rfl
      by_cases hzx : z = x r
      · rw [ite_eq_left hzx, hzx]
        rw [hzx] at h0
        linarith
      · unfold csupp at hz
        obtain ⟨x', hx', hx'z⟩ := mem_image.1 hz
        have hx'X := (mem_cls.1 hx').1
        have hpos : 0 < marginal X r z := by
          rw [← hx'z]
          exact marginal_pos_of_mem hx'X r
        have hP : ∀ o ∈ O z, τ r ≤ τ o := by
          intro o ho
          by_contra hlt
          rw [not_le] at hlt
          have hob : o ∈ below (clockKey τ) r := by
            unfold below
            exact mem_filter.2 ⟨mem_univ _, clockKey_lt hlt⟩
          exact (hO z hzx hpos).2.2 o ho x' hx'X ((mem_cls.1 hx').2 o hob) hx'z
        rw [ite_eq_right hzx, ite_eq_left hP, zero_add, hv, ite_eq_right hzx]
    have hnn : ∀ z, 0 ≤ (if z = x r then marginal X r (x r) else 0)
          + (if (∀ o ∈ O z, τ r ≤ τ o) then v z else 0) := by
      intro z
      refine add_nonneg ?_ ?_
      · split_ifs
        · exact marginal_nonneg X r (x r)
        · exact le_rfl
      · split_ifs
        · exact hv0 z
        · exact le_rfl
    unfold cW
    calc ∑ z ∈ csupp X (below (clockKey τ) r) r x, marginal X r z
        ≤ ∑ z ∈ csupp X (below (clockKey τ) r) r x,
            ((if z = x r then marginal X r (x r) else 0)
              + (if (∀ o ∈ O z, τ r ≤ τ o) then v z else 0)) := sum_le_sum hterm
      _ ≤ ∑ z, ((if z = x r then marginal X r (x r) else 0)
              + (if (∀ o ∈ O z, τ r ≤ τ o) then v z else 0)) :=
          sum_le_sum_of_subset_of_nonneg (subset_univ _) fun z _ _ => hnn z
      _ = marginal X r (x r) + ∑ z, if (∀ o ∈ O z, τ r ≤ τ o) then v z else 0 := by
          rw [sum_add_distrib, Finset.sum_ite_eq' univ (x r) (fun _ => marginal X r (x r)),
            ite_eq_left (mem_univ _)]
  calc ∑ τ : R → Fin M, Real.log (cW X (below (clockKey τ) r) r x)
      ≤ ∑ τ : R → Fin M, Real.log (marginal X r (x r)
          + ∑ z, if (∀ o ∈ O z, τ r ≤ τ o) then v z else 0) :=
        sum_le_sum fun τ _ => Real.log_le_log (cW_pos hx) (hbound τ)
    _ ≤ (M : ℝ) ^ Fintype.card R * expSum M (m r) (d r) :=
        clock_average M hM r _ (m r) (marginal_pos_of_mem hx r) (hm r (x r)) v hv0 hv1 (d r) O
          hvO

/-! ## The two main statements -/

/-- Subadditivity of entropy for the uniform distribution on `X`. -/
theorem subadditivity (X : Finset (R → Z)) (hX : X.Nonempty) :
    Real.log (X.card : ℝ) ≤ ∑ r : R, rowEntropy X r := by
  have hc : (0 : ℝ) < (X.card : ℝ) := by exact_mod_cast hX.card_pos
  have h := master X hX (fun r => Fintype.equivFin R r) (Fintype.equivFin R).injective
  have h2 : ∑ r, ∑ x ∈ X,
      Real.log (cW X (below (fun r => Fintype.equivFin R r) r) r x) ≤ 0 :=
    sum_nonpos fun r _ => sum_nonpos fun x hx =>
      Real.log_nonpos (cW_pos hx).le (cW_le_one X hX _ r x)
  have h3 : (X.card : ℝ) * Real.log (X.card : ℝ) ≤ (X.card : ℝ) * ∑ r, rowEntropy X r := by
    linarith
  exact le_of_mul_le_mul_left h3 hc

/-- The exposure inequality with clocks on a grid of size `M`. -/
theorem exposure_inequality (X : Finset (R → Z)) (hX : X.Nonempty)
    (d : R → ℕ) (m : R → ℝ)
    (hm : ∀ r z, marginal X r z ≤ m r)
    (hblock : ∀ x ∈ X, ∀ r z, z ≠ x r → 0 < marginal X r z →
      ∃ O : Finset R, O.card = d r ∧ r ∉ O ∧
        ∀ o ∈ O, ∀ x' ∈ X, x' o = x o → x' r ≠ z)
    (M : ℕ) (hM : 0 < M) :
    Real.log (X.card : ℝ) ≤
      ∑ r : R, rowEntropy X r + ∑ r : R, expSum M (m r) (d r) := by
  classical
  have hc : (0 : ℝ) < (X.card : ℝ) := by exact_mod_cast hX.card_pos
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  have hML : (0 : ℝ) < (M : ℝ) ^ Fintype.card R := by positivity
  have hcard : ((univ : Finset (R → Fin M)).card : ℝ) = (M : ℝ) ^ Fintype.card R := by
    rw [card_univ, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
  -- the exposure inequality for the key of each clock vector
  have h1 : ∀ τ : R → Fin M, (X.card : ℝ) * Real.log (X.card : ℝ) ≤
      ∑ r, ∑ x ∈ X, Real.log (cW X (below (clockKey τ) r) r x)
        + (X.card : ℝ) * ∑ r, rowEntropy X r :=
    fun τ => master X hX (clockKey τ) (clockKey_injective τ)
  -- sum over the clock vectors
  have h3 : (M : ℝ) ^ Fintype.card R * ((X.card : ℝ) * Real.log (X.card : ℝ)) ≤
      ∑ τ : R → Fin M, ∑ r, ∑ x ∈ X, Real.log (cW X (below (clockKey τ) r) r x)
        + (M : ℝ) ^ Fintype.card R * ((X.card : ℝ) * ∑ r, rowEntropy X r) := by
    have h := sum_le_sum (fun τ (_ : τ ∈ (univ : Finset (R → Fin M))) => h1 τ)
    rw [sum_const, nsmul_eq_mul, sum_add_distrib, sum_const, nsmul_eq_mul, hcard] at h
    exact h
  -- the clock average of the available weights
  have h4 : ∑ τ : R → Fin M, ∑ r, ∑ x ∈ X, Real.log (cW X (below (clockKey τ) r) r x)
      ≤ (M : ℝ) ^ Fintype.card R * ((X.card : ℝ) * ∑ r, expSum M (m r) (d r)) := by
    calc ∑ τ : R → Fin M, ∑ r, ∑ x ∈ X, Real.log (cW X (below (clockKey τ) r) r x)
        = ∑ r, ∑ τ : R → Fin M, ∑ x ∈ X, Real.log (cW X (below (clockKey τ) r) r x) :=
          sum_comm
      _ = ∑ r, ∑ x ∈ X, ∑ τ : R → Fin M, Real.log (cW X (below (clockKey τ) r) r x) :=
          sum_congr rfl fun r _ => sum_comm
      _ ≤ ∑ r, ∑ x ∈ X, (M : ℝ) ^ Fintype.card R * expSum M (m r) (d r) :=
          sum_le_sum fun r _ => sum_le_sum fun x hx =>
            clock_row X hX d m hm hblock M hM r x hx
      _ = (M : ℝ) ^ Fintype.card R * ((X.card : ℝ) * ∑ r, expSum M (m r) (d r)) := by
          rw [mul_sum, mul_sum]
          refine sum_congr rfl fun r _ => ?_
          rw [sum_const, nsmul_eq_mul]
          ring
  have h5 : (M : ℝ) ^ Fintype.card R * ((X.card : ℝ) * Real.log (X.card : ℝ)) ≤
      (M : ℝ) ^ Fintype.card R * ((X.card : ℝ) *
        (∑ r : R, rowEntropy X r + ∑ r : R, expSum M (m r) (d r))) := by
    have h6 : (M : ℝ) ^ Fintype.card R * ((X.card : ℝ) *
        (∑ r : R, rowEntropy X r + ∑ r : R, expSum M (m r) (d r)))
        = (M : ℝ) ^ Fintype.card R * ((X.card : ℝ) * ∑ r, expSum M (m r) (d r))
          + (M : ℝ) ^ Fintype.card R * ((X.card : ℝ) * ∑ r, rowEntropy X r) := by
      ring
    rw [h6]
    linarith
  exact le_of_mul_le_mul_left (le_of_mul_le_mul_left h5 hML) hc

end A322859
