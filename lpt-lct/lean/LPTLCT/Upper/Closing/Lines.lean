module

public import LPTLCT.Upper.Closing.Interface
public import LPTLCT.Upper.Physical.Pruning

@[expose] public section

section

noncomputable section

/-!
# Terminals shared by different rows

A dispersed family of spokes yields the next search. Each terminal can be
given the same number of parents, even after restricting its incidences.
We do this for the original lines and again for the redirected ones.
-/

namespace LargeTransversals.Upper.Cube
open SimpleGraph Finset Physical Search
open scoped Classical

variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : Set (Finset V)} {D X P : Finset V} {m s L b T k j : ℕ}
    {R : Field G F D m s L} {A : LineFamily R b T} {C : Class A}
    {ξ : ℝ}

namespace Fan

variable {S : Finset (Fin m)} (f : ∀ i : ↥S, Fan R i.val T)

def incidences : Table V m :=
  univ.filter fun e => ∃ h : e.1 ∈ S, e.2 ∈ (f ⟨e.1,h⟩).ends

theorem hit {i : Fin m} {y : V} :
    (i,y) ∈ incidences f ↔ ∃ h : i ∈ S, y ∈ (f ⟨i,h⟩).ends := by
  simp only [incidences,mem_filter,mem_univ,true_and]

theorem onRow (i : ↥S) : Table.terms (incidences f) i.val = (f i).ends := by
  ext y
  rw [Table.mem_terms,hit]
  exact ⟨fun ⟨_,e⟩ => e,fun e => ⟨i.property,e⟩⟩

theorem included : Table.rows (incidences f) ⊆ S := by
  intro i hi
  obtain ⟨_,h⟩ := Table.mem_rows.mp hi
  exact ((hit f).mp h).choose

theorem pool : Table.gates (incidences f) ⊆ R.pool := by
  intro y hy
  obtain ⟨i,h⟩ := Table.mem_gates.mp hy
  obtain ⟨hi,e⟩ := (hit f).mp h
  exact R.sites _ ((f ⟨i,hi⟩).sub e)

theorem total (y : V) :
    (Table.parents (incidences f) y).card = ∑ i : ↥S, if y ∈ (f i).ends then 1 else 0 := by
  rw [← sum_filter,sum_const,smul_eq_mul,mul_one]
  symm
  apply card_bij (fun i _ => i.val)
  · intro i hi
    exact Table.mem_parents.mpr ((hit f).mpr ⟨i.property,(mem_filter.mp hi).2⟩)
  · intro i _ j _ eq
    exact Subtype.ext eq
  · intro i hi
    obtain ⟨hr,h⟩ := (hit f).mp (Table.mem_parents.mp hi)
    exact ⟨⟨i,hr⟩,mem_filter.mpr ⟨mem_univ _,h⟩,rfl⟩

theorem mass :
    (incidences f).card = ∑ i : ↥S, (f i).ends.card := by
  rw [← Table.sum_parents]
  simp_rw [total]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_filter,sum_const,smul_eq_mul,mul_one]
  rw [filter_mem_eq_inter,inter_eq_right.mpr]
  intro y hy
  exact Table.mem_gates.mpr ⟨i.val,(hit f).mpr ⟨i.property,hy⟩⟩

/-- The sum of squares of column degrees is the total pairwise overlap. -/
theorem rowSum (i : ↥S) :
    ∑ y ∈ (f i).ends, (Table.parents (incidences f) y).card =
      ∑ j : ↥S, ((f i).ends ∩ (f j).ends).card := by
  simp_rw [total]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [← sum_filter,sum_const,smul_eq_mul,mul_one,filter_mem_eq_inter]

theorem weighted (M : Table V m) (sub : M ⊆ incidences f)
    (lo : ℕ) (degree : ∀ y ∈ Table.gates M, lo ≤ (Table.parents (incidences f) y).card)
    {B : ℕ} (share : ∀ i, ∑ j : ↥S, ((f i).ends ∩ (f j).ends).card ≤ B) :
    M.card * lo ≤ S.card * B := by
  let d := fun y => (Table.parents (incidences f) y).card
  calc
    _ = ∑ e ∈ M, lo := by rw [sum_const,smul_eq_mul]
    _ ≤ ∑ e ∈ M, d e.2 := sum_le_sum (fun e he => degree e.2 (mem_image_of_mem _ he))
    _ ≤ ∑ e ∈ incidences f, d e.2 := sum_le_sum_of_subset sub
    _ = ∑ y ∈ Table.gates (incidences f), d y * d y := by
      rw [← sum_fiberwise_of_maps_to (f:=fun e : Fin m × V => d e.2)
        (fun e he => mem_image_of_mem Prod.snd he : ∀ e ∈ incidences f,
          e.2 ∈ Table.gates (incidences f))]
      refine sum_congr rfl fun y _ => ?_
      rw [sum_congr rfl (show ∀ e ∈ (incidences f).filter (fun e => e.2=y),
          d e.2 = d y from fun e he => congrArg d (mem_filter.mp he).2),sum_const,smul_eq_mul]
      exact congrArg (· * d y) (Table.parents_card (incidences f) y).symm
    _ = ∑ i : ↥S, ∑ y ∈ (f i).ends, d y := by
      rw [sum_congr rfl (show ∀ y ∈ Table.gates (incidences f),
        d y * d y = ∑ i : ↥S, if y ∈ (f i).ends then d y else 0 by
          intro y _
          rw [show d y = _ from total f y, sum_mul]
          simp),sum_comm]
      refine sum_congr rfl (fun i _ => ?_)
      rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr]
      intro y hy
      exact Table.mem_gates.mpr ⟨i.val,(hit f).mpr ⟨i.property,hy⟩⟩
    _ ≤ ∑ _i : ↥S, B := sum_le_sum fun i _ => (rowSum f i).trans_le (share i)
    _ = _ := by rw [sum_const,card_univ,Fintype.card_coe,smul_eq_mul]

end Fan
end LargeTransversals.Upper.Cube

end

end

section

noncomputable section

/-!
# A family of short spokes with a prescribed number of parents

A column may have too many entries. We use any subset of the requested
size, retaining the same paths and their within-row disjointness.
-/

namespace LargeTransversals.Upper.Cube
open SimpleGraph Finset Physical Search
open scoped Classical

variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : Set (Finset V)} {D X P : Finset V} {m s L b T k j : ℕ}
    {R : Field G F D m s L} {A : LineFamily R b T} {C : Class A}
    {ξ : ℝ}

namespace Fan

variable {S : Finset (Fin m)} (f : ∀ i : ↥S, Fan R i.val T)

def selectedRay (y : V) (i : Fin m) (h : i ∈ Table.parents (incidences f) y) :
    Link G (R.row i).A (R.row i).exits :=
  let a := (hit f).mp (Table.mem_parents.mp h)
  (f ⟨i,a.choose⟩).ray y a.choose_spec

theorem family {H : Finset V} (lo : ℕ) (inPool : H ⊆ R.pool)
    (pop : ∀ y ∈ H, lo ≤ (Table.parents (incidences f) y).card)
    (maxRow : ∀ i, (f i).ends.card ≤ k) :
    ∃ B : Bucket R lo T, B.gates = H ∧
      (∀ y ∈ B.gates, (B.parents y).card = lo) ∧
      (∀ i, (B.gates.filter (fun y => i ∈ B.parents y)).card ≤ k) ∧
      ∀ i y hy hi z hz hj, y ≠ z → Disjoint (B.path y hy i hi).verts (B.path z hz i hj).verts := by
  have sub : ∀ y, ∃ P, P ⊆ Table.parents (incidences f) y ∧ (y ∈ H → P.card = lo) := by
    intro y
    by_cases h : y ∈ H
    · obtain ⟨p,hp,ep⟩ := exists_subset_card_eq (pop y h)
      exact ⟨p,hp,fun _ => ep⟩
    exact ⟨∅,empty_subset _,fun hh => (h hh).elim⟩
  choose P hP eq using sub
  let B : Bucket R lo T :=
    { gates := H
      sub := inPool
      parents := P
      degree := fun y hy => (eq y hy).ge
      path := fun y _ i hi => selectedRay f y i (hP y hi)
      endpoint := by
        intro y _ i hi
        exact (f ⟨i,((hit f).mp (Table.mem_parents.mp (hP y hi))).choose⟩).target y _
      via := by
        intro y _ i hi
        exact (f ⟨i,((hit f).mp (Table.mem_parents.mp (hP y hi))).choose⟩).via y _
      short := by
        intro y _ i hi
        exact (f ⟨i,((hit f).mp (Table.mem_parents.mp (hP y hi))).choose⟩).short y _ }
  refine ⟨B,rfl,eq,?_,?_⟩
  · intro i
    by_cases h : i ∈ S
    · apply le_trans _ (maxRow ⟨i,h⟩)
      apply card_le_card
      intro y hy
      obtain ⟨_,a⟩ := (hit f).mp (Table.mem_parents.mp (hP y (mem_filter.mp hy).2))
      exact a
    · have em : B.gates.filter (fun y => i ∈ B.parents y) = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        exact fun y hy => h (((hit f).mp
          (Table.mem_parents.mp (hP y (mem_filter.mp hy).2))).choose)
      rw [em,card_empty]
      exact Nat.zero_le _
  · intro i y hy hi z hz hj ne
    exact (f ⟨i,((hit f).mp (Table.mem_parents.mp (hP y hi))).choose⟩).apart y _ z _ ne

end Fan

section Advance

variable {R : Field G F D m s (logK k)}
    {A : LineFamily R (s/10) (width ξ k)} {C : Class A}

def classFan (C : Class A) (i : ↥C.rows) : Fan R i.val (width ξ k) where
  ends := C.terms i.val
  sub := fun _ hy => (C.endpoint _ _ (Table.mem_terms.mp hy)) ▸
    (C.path _ _ (Table.mem_terms.mp hy)).hy
  ray := fun y hy => C.path i.val y (Table.mem_terms.mp hy)
  target := fun y hy => C.endpoint i.val y (Table.mem_terms.mp hy)
  via := fun y hy => C.via i.val y (Table.mem_terms.mp hy)
  apart := fun _ hy _ hz h => C.line_disjoint (Table.mem_terms.mp hy) (Table.mem_terms.mp hz) h
  short := fun y hy => C.short i.val y (Table.mem_terms.mp hy)

theorem classFan_inc (C : Class A) : Fan.incidences (classFan C) = C.entries := by
  ext ⟨i,y⟩
  rw [Fan.hit]
  refine ⟨fun ⟨_,h⟩ => Table.mem_terms.mp h, fun h => ⟨C.row_mem h,Table.mem_terms.mpr h⟩⟩

theorem advance_of_fan {S : Finset (Fin m)}
    (f : ∀ i : ↥S, Fan R i.val (width ξ k)) {H : Finset V} {lo : ℕ}
    (inPool : H ⊆ R.pool)
    (pop : ∀ y ∈ H, lo ≤ (Table.parents (Fan.incidences f) y).card)
    (maxRow : ∀ i, (f i).ends.card ≤ k)
    (count : (m:ℝ)*(k:ℝ)^gain ξ ≤ H.card)
    (mass : (m:ℝ)*(k:ℝ)^(1-η ξ/4) ≤ (lo:ℝ)*H.card) : Advance ξ k R := by
  obtain ⟨B,eq,parents,rows,dis⟩ := Fan.family f lo inPool pop maxRow
  exact ⟨lo,B,eq.symm ▸ count,eq.symm ▸ mass,parents,rows,dis⟩

end Advance
end LargeTransversals.Upper.Cube

end

end

section

noncomputable section

/-!
# The first incidence table

We find a large class whose paths are short, whose starts avoid the
terminals, and whose column degrees are comparable. Small column degree
already implies a gain in the number of possible starting points.
-/

namespace LargeTransversals.Upper.Cube
open SimpleGraph Finset Physical Search Physical.Rate Filter
open scoped Classical

variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : Set (Finset V)} {D X P : Finset V} {m s k j : ℕ}
    {ξ : ℝ} {R : Field G F D m s (logK k)}
    {A : LineFamily R (s/10) (width ξ k)} {C : Class A}

theorem s_le (lev : Level ξ k m s R) : s ≤ k :=
  (Nat.le_mul_of_pos_left s (show 0 < logK k by unfold logK; omega)).trans lev.small

theorem supply_tenth (g : Large ξ k) (lev : Level ξ k m s R) :
    LB k (s/10) (1-3*sl ξ) := by
  have supply : LB k s (1-η ξ/1000) := lev.supply
  apply supply.remove g (g.constant 10 (by decide)) (by decide)
  · unfold sl
    linarith only [g.ηpos]
  · unfold sl η
    linarith only [g.small]

theorem class_cost (g : Large ξ k) : UB k (16*classLoss k) (3*sl ξ) := by
  rw [show 16 * classLoss k = 1024 * (logK k)^2 by unfold classLoss; ring]
  apply ((g.constant 1024 (by decide)).mul (g.log_le.power 2) g).mono g
  norm_num
  linarith

theorem index_size (g : Large ξ k) (lev : Level ξ k m s R) :
    m < 2^(4*logK k) := by
  have bound : UB k m (2-ξ+η ξ) := lev.mhi
  refine binary_limit (bound.le (g.own.2.power 4) g ?_)
  norm_num
  unfold η
  linarith only [g.pos]

theorem price_lines (g : Large ξ k) (lev : Level ξ k m s R) :
    ∃ A : LineFamily R (s/10) (width ξ k), ∃ C : Class A,
      C.ClearStarts ∧ C.Pruned m (classLoss k) := by
  have count := supply_tenth g lev
  have pos := count.pos g
  have size : m > 0 := LB.pos (x := 1-η ξ) lev.mlo g
  have volume : ∀ i, (R.row i).C.card + s/2 ≤ (s/2-s/10)*width ξ k := by
    intro i
    have reg : UB k (R.row i).C.card (2-ξ+gain ξ) := lev.volume i
    have small := g.own.1.shrink (show s/2 ≤ k from (Nat.div_le_self _ _).trans (s_le lev))
    have low : LB k (s/2-s/10) (1-3*sl ξ) := count.enlarge (by omega)
    have total : UB k ((R.row i).C.card+s/2) (2-ξ+gain ξ+sl ξ) := by
      apply reg.add small g le_rfl
      unfold gain
      linarith only [g.small,g.pos]
    apply total.le (low.mul (up_lo k (1-ξ+2*gain ξ)) g) g
    unfold sl η gain
    linarith only [g.pos]
  have time : width ξ k ≤ k^4 := by
    apply (g.up_hi (x:=1-ξ+2*gain ξ) (by unfold gain; linarith only [g.small])).le
      (g.own.2.power 4) g
    norm_num
    unfold gain sl η
    linarith only [g.pos]
  obtain ⟨A⟩ := tenth_lines R (by omega) volume
  obtain ⟨C,clear,pr⟩ := A.pruned_all size pos (index_size g lev) (binary_limit time)
  rw [show 4*(4*logK k)*(4*logK k) = classLoss k by unfold classLoss;ring] at pr
  exact ⟨A,C,clear,pr⟩

/-- When the number of parents is small, the lower bound on incidences
alone produces the requisite number of distinct terminals. -/
theorem spread_count (g : Large ξ k) {d H : ℕ}
    (mass : (m:ℝ)*(k:ℝ)^(1-η ξ/4) ≤ (d:ℝ)*H)
    (small : UB k d (1-2*gain ξ)) :
    (m:ℝ)*(k:ℝ)^gain ξ ≤ H := by
  apply le_of_mul_le_mul_left _ (Real.rpow_pos_of_pos g.kpos (1-2*gain ξ))
  calc
    _ = (m:ℝ) * (k:ℝ)^(gain ξ+(1-2*gain ξ)) := by
      rw [Real.rpow_add g.kpos]
      ring
    _ ≤ (m:ℝ) * (k:ℝ)^(1-η ξ/4) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply Real.rpow_le_rpow_of_exponent_le g.one
      unfold gain η
      linarith only [g.pos]
    _ ≤ _ := mass.trans (mul_le_mul_of_nonneg_right small.val (by positivity))

theorem sparse_columns (g : Large ξ k) (lev : Level ξ k m s R)
    (pr : C.Pruned m (classLoss k))
    (low : ¬ LB k C.degree (1-6*gain ξ)) : Advance ξ k R := by
  have low' : UB k C.degree (1-6*gain ξ) := (lt_of_not_ge low).le
  let δ := (C.degree+3)/4
  have tiny : UB k δ (1-2*gain ξ) := by
    have pos := C.degree_pos
    apply (low'.shrink (show δ ≤ C.degree by unfold δ; omega)).mono g
    unfold gain
    linarith only [g.pos]
  have mass : (m:ℝ)*(k:ℝ)^(1-η ξ/4) ≤ (δ:ℝ)*C.gates.card := by
    let f := 16*classLoss k
    have mul : m*(s/10) ≤ f*(δ*C.gates.card) :=
      pr.product.trans (calc
        _ ≤ 4*classLoss k*C.gates.card*(4*δ) :=
          Nat.mul_le_mul_left _ (show C.degree ≤ 4*δ by unfold δ; omega)
        _ = _ := by unfold f; ring)
    have ff : (0:ℝ) < f := by exact_mod_cast (show 0 < f by unfold f classLoss logK; positivity)
    apply le_of_mul_le_mul_left _ ff
    rw [mul_left_comm]
    apply le_trans _ (show (m:ℝ)*((s/10:ℕ):ℝ) ≤ (f:ℝ)*(δ*C.gates.card:ℝ) by exact_mod_cast mul)
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    refine le_trans (mul_le_mul_of_nonneg_right (class_cost g).val
      (Real.rpow_pos_of_pos g.kpos _).le) ?_
    rw [← Real.rpow_add g.kpos]
    apply le_trans _ (supply_tenth g lev).val
    apply Real.rpow_le_rpow_of_exponent_le g.one
    unfold sl
    linarith only [g.ηpos]
  exact advance_of_fan (classFan C) C.sub
    (fun y hy => by rw [classFan_inc]; exact (pr.delta y hy).1)
    (fun i => (C.row_le _).trans ((Nat.div_le_self _ _).trans (s_le lev)))
    (spread_count g mass tiny) mass

theorem first_choice (g : Large ξ k) (lev : Level ξ k m s R) :
    Advance ξ k R ∨ ∃ A : LineFamily R (s/10) (width ξ k), ∃ C : Class A,
      C.ClearStarts ∧ C.Pruned m (classLoss k) ∧
      LB k C.degree (1-6*gain ξ) := by
  obtain ⟨A,C,clear,pr⟩ := price_lines g lev
  by_cases hi : LB k C.degree (1-6*gain ξ)
  · exact Or.inr ⟨A,C,clear,pr,hi⟩
  exact Or.inl (sparse_columns g lev pr hi)

end LargeTransversals.Upper.Cube

end

end
