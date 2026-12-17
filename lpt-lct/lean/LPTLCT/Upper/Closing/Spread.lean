module

public import LPTLCT.Upper.Closing.Lines
public import LPTLCT.Upper.Closing.SeparationCount

@[expose] public section

section

noncomputable section

/-!
# The second table is dispersed

The separator for one row bounds the sum of the degrees of its terminals.
On averaging over all rows, the sum of squares prevents a large class
of columns from concentrating again.
-/

namespace LargeTransversals.Upper.Cube
open SimpleGraph Finset Physical Search Physical.Rate Filter
open scoped Classical

variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : Set (Finset V)} {D X P : Finset V} {m s k j : ℕ}
    {ξ : ℝ} {R : Field G F D m s (logK k)}
    {A : LineFamily R (s/10) (width ξ k)} {C : Class A}

theorem row_fraction (g : Large ξ k) (lev : Level ξ k m s R)
    (pr : C.Pruned m (classLoss k)) :
    m ≤ 2*classLoss k*C.rows.card := by
  have rows : C.entries.card ≤ C.rows.card*(s/10) := by
    rw [← Table.sum_terms]
    exact (sum_le_sum (s := C.rows) (fun i _ => C.row_le i)).trans_eq
      (by rw [sum_const,smul_eq_mul])
  apply Nat.le_of_mul_le_mul_right _ ((supply_tenth g lev).pos g)
  rw [mul_assoc (2*classLoss k)]
  exact pr.mass.trans (Nat.mul_le_mul_left _ rows)

theorem shareSmall (g : Large ξ k) (lev : Level ξ k m s R)
    {rows : Finset (Fin m)} (f : ∀ i : ↥rows, Fan R i.val (width ξ k))
    (hi : ∀ i, (f i).ends.card ≤ k)
    (wall : ∀ i, ∃ B, UB k B (2-ξ/2) ∧
      Nonempty (Shield R rows i.val (f i).ends B)) (i : ↥rows) :
    UB k (∑ j : ↥rows, ((f i).ends ∩ (f j).ends).card) (2-ξ/3) := by
  obtain ⟨B,small,⟨shield⟩⟩ := wall i
  have mh : UB k m (2-ξ+η ξ) := lev.mhi
  have left : UB k (2*k+m) (2-ξ/2) := by
    apply ((g.constant 2 (by decide)).mul g.own.1 g).add mh g
    · unfold sl η
      linarith only [g.small]
    · unfold sl η
      linarith only [g.pos]
  refine UB.shrink ?_ (shared_bound_strong rows f i shield hi)
  apply left.add ((g.constant 2 (by decide)).mul small g) g <;>
    unfold sl η <;> linarith only [g.pos]

theorem dyadicFibre (g : Large ξ k) (lev : Level ξ k m s R)
    {rows : Finset (Fin m)} (nonempty : rows.Nonempty)
    (f : ∀ i : ↥rows, Fan R i.val (width ξ k))
    (many : ∀ i, LB k (f i).ends.card (1-η ξ/8)) :
    ∃ (d : ℕ) (E : Table V m), E ⊆ Fan.incidences f ∧
      (Fan.incidences f).card ≤ 4*logK k*E.card ∧
      (∀ y ∈ Table.gates E, d ≤ (Table.parents (Fan.incidences f) y).card) ∧
      E.card ≤ (Table.gates E).card*(2*d) := by
  let base := Fan.incidences f
  let deg := fun e : Fin m × V => (Table.parents base e.2).card
  have live : base.Nonempty := by
    obtain ⟨i,hi⟩ := nonempty
    obtain ⟨y,hy⟩ := card_pos.mp ((many ⟨i,hi⟩).pos g)
    exact ⟨(i,y),(Fan.hit f).mpr ⟨hi,hy⟩⟩
  have ok : ∀ e ∈ base, 0 < deg e ∧ deg e < 2^(4*logK k) := by
    intro e he
    exact ⟨card_pos.mpr ⟨e.1,Table.mem_parents.mpr he⟩,
      lt_of_le_of_lt ((card_le_univ _).trans_eq (Fintype.card_fin _)) (index_size g lev)⟩
  obtain ⟨j,_,_,mass⟩ := binary_class base deg live ok
  let E := base.filter fun e => Nat.log 2 (deg e) = j
  have sub : E ⊆ base := filter_subset _ _
  have bound (y : V) (hy : y ∈ Table.gates E) :
      2^j ≤ (Table.parents base y).card ∧ (Table.parents base y).card < 2*(2^j) := by
    obtain ⟨i,hi⟩ := Table.mem_gates.mp hy
    exact order_interval (ok _ (sub hi)).1 (mem_filter.mp hi).2
  exact ⟨_,E,sub,mass,(fun y h => (bound y h).1),Table.columns_le _ _
    (fun y h => (card_le_card (Table.parents_mono sub y)).trans ((bound y h).2.le))⟩

theorem table_weight {rows : Finset (Fin m)}
    (f : ∀ i : ↥rows, Fan R i.val (width ξ k))
    (many : ∀ i, LB k (f i).ends.card (1-η ξ/8)) :
    (rows.card : ℝ)*(k : ℝ)^(1-η ξ/8) ≤ (Fan.incidences f).card := by
  rw [Fan.mass,Nat.cast_sum]
  refine le_trans ?_ (sum_le_sum (s:=univ) (fun i _ => (many i).val))
  rw [sum_const,card_univ,Fintype.card_coe,nsmul_eq_mul]

theorem degreeBound (g : Large ξ k) (lev : Level ξ k m s R)
    {rows : Finset (Fin m)} (nonempty : rows.Nonempty)
    (f : ∀ i : ↥rows, Fan R i.val (width ξ k))
    (many : ∀ i, LB k (f i).ends.card (1-η ξ/8))
    (hi : ∀ i, (f i).ends.card ≤ k)
    (wall : ∀ i, ∃ B, UB k B (2-ξ/2) ∧
      Nonempty (Shield R rows i.val (f i).ends B))
    {d : ℕ} {E : Table V m} (sub : E ⊆ Fan.incidences f)
    (mass : (Fan.incidences f).card ≤ 4*logK k*E.card)
    (pop : ∀ y ∈ Table.gates E, d ≤ (Table.parents (Fan.incidences f) y).card) :
    UB k d (1-2*gain ξ) := by
  let w (i : ↥rows) := ∑ j : ↥rows, ((f i).ends ∩ (f j).ends).card
  obtain ⟨i,_,top⟩ := exists_max_image univ w
    (show (univ : Finset ↥rows).Nonempty from by
      obtain ⟨i,h⟩ := nonempty
      exact ⟨⟨i,h⟩,mem_univ _⟩)
  have total := Fan.weighted f E sub d pop (fun j => top j (mem_univ _))
  have bill : (Fan.incidences f).card*d ≤ rows.card*(4*logK k*w i) := calc
    _ ≤ 4*logK k*E.card*d := Nat.mul_le_mul_right _ mass
    _ = 4*logK k*(E.card*d) := by ring
    _ ≤ 4*logK k*(rows.card*w i) := Nat.mul_le_mul_left _ total
    _ = _ := by ring
  have bound : UB k (4*logK k*w i) ((1-2*gain ξ)+(1-η ξ/8)) := by
    apply (((g.constant 4 (by decide)).mul g.log_le g).mul
      (shareSmall g lev f hi wall i) g).mono g
    unfold sl η gain
    linarith only [g.pos]
  have rp : (0:ℝ) < rows.card := by exact_mod_cast card_pos.mpr nonempty
  apply le_of_mul_le_mul_left _ (mul_pos rp (Real.rpow_pos_of_pos g.kpos (1-η ξ/8)))
  calc
    _ ≤ ((Fan.incidences f).card:ℝ)*d :=
      mul_le_mul_of_nonneg_right (table_weight f many) (Nat.cast_nonneg d)
    _ ≤ (rows.card:ℝ)*↑(4*logK k*w i : ℕ) := by exact_mod_cast bill
    _ ≤ _ := (mul_le_mul_of_nonneg_left bound.val rp.le).trans_eq (by
      rw [Real.rpow_add g.kpos]; ring)

end LargeTransversals.Upper.Cube

end

end

section

noncomputable section

/-!
# A new set of exits from the redirected table

Take a dyadic range of column degrees, and retain equally many rows
per column. The previous overlap estimate bounds this degree from above,
leaving many distinct endpoints.
-/

namespace LargeTransversals.Upper.Cube
open SimpleGraph Finset Physical Search Physical.Rate Filter
open scoped Classical

variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : Set (Finset V)} {D X P : Finset V} {m s k j : ℕ}
    {ξ : ℝ} {R : Field G F D m s (logK k)}
    {A : LineFamily R (s/10) (width ξ k)} {C : Class A}

private theorem log_cost (g : Large ξ k) :
    UB k (2*classLoss k*(4*logK k)*2) (4*sl ξ) := by
  rw [show 2*classLoss k*(4*logK k)*2 = 16*classLoss k*logK k by ring]
  exact ((class_cost g).mul g.log_le g).mono g (by linarith)

private theorem project (g : Large ξ k) {S H d E M : ℕ}
    (rows : m ≤ 2*classLoss k*S)
    (initial : (S:ℝ)*(k:ℝ)^(1-η ξ/8) ≤ M)
    (loss : M ≤ 4*logK k*E) (bound : E ≤ H*(2*d)) :
    (m:ℝ)*(k:ℝ)^(1-η ξ/4) ≤ (d:ℝ)*H := by
  let a := 2*classLoss k
  let v := a*(4*logK k)*2
  have h : a * M ≤ v * (d*H) := calc
    _ ≤ a * (4*logK k*(H*(2*d))) :=
      Nat.mul_le_mul_left a (loss.trans (Nat.mul_le_mul_left _ bound))
    _ = _ := by unfold v; ring
  have start : (m:ℝ)*(k:ℝ)^(1-η ξ/8) ≤ (v:ℝ)*(d*H:ℝ) := calc
    _ ≤ ((a*S:ℕ):ℝ) * (k:ℝ)^(1-η ξ/8) :=
      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr rows) (Real.rpow_pos_of_pos g.kpos _).le
    _ = (a:ℝ) * ((S:ℝ)*(k:ℝ)^(1-η ξ/8)) := by push_cast;ring
    _ ≤ (a:ℝ)*M := mul_le_mul_of_nonneg_left initial (by positivity)
    _ ≤ _ := by exact_mod_cast h
  have pos : 0 < (v:ℝ) := by unfold v a classLoss logK; positivity
  apply le_of_mul_le_mul_left _ pos
  rw [mul_left_comm]
  refine le_trans ?_ start
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  refine le_trans (mul_le_mul_of_nonneg_right (log_cost g).val (Real.rpow_pos_of_pos g.kpos _).le) ?_
  rw [← Real.rpow_add g.kpos]
  apply Real.rpow_le_rpow_of_exponent_le g.one
  unfold sl
  linarith only [g.ηpos]

theorem redirected (g : Large ξ k) (lev : Level ξ k m s R)
    (pr : C.Pruned m (classLoss k))
    (f : ∀ i : ↥C.rows, Fan R i.val (width ξ k))
    (many : ∀ i, LB k (f i).ends.card (1-η ξ/8))
    (hi : ∀ i, (f i).ends.card ≤ k)
    (wall : ∀ i, ∃ B, UB k B (2-ξ/2) ∧
      Nonempty (Shield R C.rows i.val (f i).ends B)) :
    Advance ξ k R := by
  obtain ⟨d,E,sub,mass,pop,bound⟩ := dyadicFibre g lev C.rows_nonempty f many
  have low := degreeBound g lev C.rows_nonempty f many hi wall sub mass pop
  have product := project g (row_fraction g lev pr) (table_weight f many) mass bound
  exact advance_of_fan f ((Table.gates_mono sub).trans (Fan.pool f)) pop hi
    (spread_count g product low) product

end LargeTransversals.Upper.Cube

end

end
