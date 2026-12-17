module

public import LPTLCT.Upper.Physical.Tile
public import LPTLCT.Upper.Physical.PruneTable

@[expose] public section

section

noncomputable section

namespace LargeTransversals.Upper.Physical
open SimpleGraph Finset

variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : Set (Finset V)} {D H W U Z P J : Finset V} {m s L b T r0 Δ σ : ℕ}
    {R : Search.Field G F D m s L} {A : LineFamily R b T} {C : Class A}

/-! ## Receiving rows and clean incidences -/

namespace Receivers
variable (X : Receivers C H r0 Δ)

/-- A spoke avoiding P. -/
def Free (P : Finset V) (i : Fin m) (y : V) : Prop :=
  ∃ e : (i,y) ∈ X.E, Disjoint (X.spoke e).verts P

/-- Row body without its terminal vertices. -/
abbrev body (R : Search.Field G F D m s L) (i : Fin m) :=
  (R.row i).C ∪ (R.row i).J

theorem body_disjoint {i j : Fin m} (hi : i ≠ j) :
    Disjoint (body R i) (body R j) := by
  refine disjoint_union_left.mpr ⟨R.cells hi,disjoint_union_right.mpr ⟨?_,R.starts hi⟩⟩
  exact (R.cells hi.symm).symm.mono_left subset_union_right

theorem gates_off_body {i : Fin m} (hi : i ∈ Table.rows X.E) :
    Disjoint (Table.gates X.E) (body R i) := by
  have sub : Table.gates X.E ⊆ C.gates := by
    intro v hv
    obtain ⟨j,hj⟩ := Table.mem_gates.mp hv
    exact C.gate_mem (X.sub hj)
  have hrow : i ∈ C.rows := by
    obtain ⟨y,hy⟩ := Table.mem_rows.mp hi
    exact C.row_mem (X.sub hy)
  exact disjoint_union_right.mpr ⟨(R.external i).mono_left (sub.trans C.sub),
    (X.clear _ hrow).mono_left sub⟩

theorem Free.clean {X : Receivers C H r0 Δ} {i : Fin m} {y : V} (h : X.Free P i y)
    (e : (i,y) ∈ X.E) : Disjoint (X.spoke e).verts P := by
  obtain ⟨_,h⟩ := h
  exact h

theorem Free.mem {X : Receivers C H r0 Δ} {i : Fin m} {y : V} (h : X.Free P i y) :
    (i,y) ∈ X.E := h.choose

end Receivers

end LargeTransversals.Upper.Physical

end

end

section

noncomputable section

namespace LargeTransversals.Upper.Physical
open SimpleGraph Finset

variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : Set (Finset V)} {D H W U Z P J : Finset V} {m s L b T r0 Δ σ : ℕ}
    {R : Search.Field G F D m s L} {A : LineFamily R b T} {C : Class A}

/-! ## Covering the dirty spokes by a few rows and columns -/

namespace Table

omit [Fintype V] in
private lemma more {α : Type*} {M : Table V m} {e : Fin m × V} [DecidableEq α] (f : Fin m × V → α)
      (hf : Set.InjOn f (↑M : Set (Fin m × V))) (fresh : f e ∉ M.image f) :
      Set.InjOn f (↑(insert e M) : Set (Fin m × V)) := by
    intro i hi j hj h
    rcases mem_insert.mp hi with rfl | a <;> rcases mem_insert.mp hj with rfl | b
    · rfl
    · exact (fresh (mem_image.mpr ⟨_,b,h.symm⟩)).elim
    · exact (fresh (mem_image.mpr ⟨_,a,h⟩)).elim
    · exact hf a b h

omit [Fintype V] in
theorem matching_cover (E : Table V m) :
    ∃ M ⊆ E, Set.InjOn Prod.fst (↑M : Set (Fin m × V)) ∧
      Set.InjOn Prod.snd (↑M : Set (Fin m × V)) ∧
      ∀ e ∈ E, e.1 ∈ rows M ∨ e.2 ∈ gates M := by
  classical
  let ok (M : Table V m) := Set.InjOn Prod.fst (↑M : Set (Fin m × V)) ∧
    Set.InjOn Prod.snd (↑M : Set (Fin m × V))
  let pool := E.powerset.filter ok
  have em : (∅ : Table V m) ∈ pool := by simp [pool,ok]
  obtain ⟨M,mM,best⟩ := exists_max_image pool Finset.card ⟨∅,em⟩
  obtain ⟨sub,first,last⟩ := mem_filter.mp mM
  have me := mem_powerset.mp sub
  refine ⟨M,me,first,last,?_⟩
  intro e he
  by_contra! no
  have hm : e ∉ M := fun h => no.1 (mem_image_of_mem Prod.fst h)
  have q := best (insert e M) (mem_filter.mpr
    ⟨mem_powerset.mpr (insert_subset he me),more _ first no.1,more _ last no.2⟩)
  rw [card_insert_of_notMem hm] at q
  omega

end Table

namespace Receivers

variable (X : Receivers C H r0 Δ)

theorem rowOf {i : Fin m} {y : V} (e : (i,y) ∈ X.E) : i ∈ Table.rows X.E :=
  Table.mem_rows.mpr ⟨y,e⟩

theorem gateOf {i : Fin m} {y : V} (e : (i,y) ∈ X.E) : y ∈ Table.gates X.E :=
  Table.mem_gates.mpr ⟨i,e⟩

def launch {i : Fin m} {y : V} (e : (i,y) ∈ X.E) :=
  (R.row i).J ∪ (X.spoke e).verts

theorem launch_conn {i : Fin m} {y : V} (e : (i,y) ∈ X.E) :
    ConnectedOn G (X.launch e) := by
  exact (walk_connectedOn (R.row i).path).union (walk_connectedOn (X.spoke e).p)
    (not_disjoint_iff.mpr ⟨_,X.start_mem e,(X.spoke e).x_mem⟩)

theorem launch_disjoint {i j : Fin m} {y z : V} (e : (i,y) ∈ X.E)
    (f : (j,z) ∈ X.E) (ij : i ≠ j) (yz : y ≠ z) :
    Disjoint (X.launch e) (X.launch f) := by
  refine disjoint_union_left.mpr ⟨disjoint_union_right.mpr ⟨R.starts ij,?_⟩,
    disjoint_union_right.mpr ⟨?_,C.disjoint (X.sub e) (X.sub f) yz⟩⟩
  · exact (C.off_other X.clear (X.sub f) (C.row_mem (X.sub e)) ij.symm).symm
  · exact C.off_other X.clear (X.sub e) (C.row_mem (X.sub f)) ij

/-- Any matching of dirty spokes in rows which have touched the block
gives disjoint connections from that block to the missed member. -/
theorem clean_exceptions (cov : X.Cover W U Z P J σ) {S : Finset (Fin m)}
    (hit : ∀ i ∈ S, ¬ Disjoint (R.row i).J J) :
    ∃ Y : Finset (Fin m), ∃ B : Finset V,
      Y.card ≤ dirt P.card (circumference G J) ∧
      B.card ≤ dirt P.card (circumference G J) ∧
      ∀ i ∈ S \ Y, ∀ y ∉ B, (i,y) ∈ X.E → X.Free P i y := by
  classical
  let dirty := X.E.filter (fun e => e.1 ∈ S ∧ ¬ X.Free P e.1 e.2)
  obtain ⟨M,ms,ri,gi,cover⟩ := Table.matching_cover dirty
  have sub : M ⊆ X.E := ms.trans (filter_subset _ _)
  let region (e : ↥M) := X.launch (i := e.val.1) (y := e.val.2) (sub e.property)
  have conn : ∀ e, ConnectedOn G (region e) := fun _ => X.launch_conn _
  have dp : ∀ e, ¬ Disjoint (region e) P := by
    intro e dis
    exact (mem_filter.mp (ms e.property)).2.2
      ⟨sub e.property,dis.mono_left subset_union_right⟩
  have dj : ∀ e, ¬ Disjoint (region e) J := by
    intro e dis
    exact hit _ (mem_filter.mp (ms e.property)).2.1 (dis.mono_left subset_union_left)
  have sep : Pairwise fun e f => Disjoint (region e) (region f) := by
    intro e f ne
    exact X.launch_disjoint _ _
      (fun h => ne (Subtype.ext (ri e.property f.property h)))
      (fun h => ne (Subtype.ext (gi e.property f.property h)))
  have bd := pollution_connected cov.member cov.block cov.long region conn dp dj sep
  rw [Fintype.card_coe] at bd
  have d : M.card ≤ dirt P.card (circumference G J) := by
    apply (Nat.le_div_iff_mul_le (by have := cov.long; omega)).mpr
    rwa [mul_comm]
  refine ⟨Table.rows M,Table.gates M,card_image_le.trans d,card_image_le.trans d,?_⟩
  intro i hi y hy e
  obtain ⟨si,no⟩ := mem_sdiff.mp hi
  by_contra bad
  exact hy ((cover (i,y) (mem_filter.mpr ⟨e,si,bad⟩)).resolve_left no)

end Receivers

end LargeTransversals.Upper.Physical

end

end

section

noncomputable section

namespace LargeTransversals.Upper.Physical
open SimpleGraph Finset

variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : Set (Finset V)} {D H W U Z P J : Finset V} {m s L b T r0 Δ σ : ℕ}
    {R : Search.Field G F D m s L} {A : LineFamily R b T} {C : Class A}

/-! ## Closing a chain through the protected network -/

namespace Receivers
variable {X : Receivers C H r0 Δ}

theorem Free.clean_end {i : Fin m} {y : V} (h : X.Free P i y) : y ∉ P := by
  obtain ⟨e,free⟩ := h
  rw [X.verts_spoke e] at free
  exact Finset.disjoint_left.mp free (mem_insert_self _ _)

theorem joinSpoke_body (X : Receivers C H r0 Δ) {i : Fin m} {y z : V}
    (e : (i,y) ∈ X.E) (f : (i,z) ∈ X.E) :
    (X.joinSpoke e f).support.toFinset ⊆ insert y (insert z (body R i)) := by
  rw [X.joinSpoke_verts,X.verts_spoke e,X.verts_spoke f]
  intro w hw
  simp only [mem_union,mem_insert] at hw ⊢
  rcases hw with ((h | h) | h) | (h | h)
  · exact Or.inl h
  · exact Or.inr (Or.inr (Or.inl (X.private_sub e h)))
  · exact Or.inr (Or.inr (Or.inr (X.span_subset i y z h)))
  · exact Or.inr (Or.inl h)
  exact Or.inr (Or.inr (Or.inl (X.private_sub f h)))

theorem joinSpoke_safe (X : Receivers C H r0 Δ) {i : Fin m} {y z : V}
    (e : (i,y) ∈ X.E) (f : (i,z) ∈ X.E)
    (hJ : Disjoint (R.row i).J P) (a : X.Free P i y) (b : X.Free P i z) :
    Disjoint (X.joinSpoke e f).support.toFinset P := by
  rw [X.joinSpoke_verts,disjoint_union_left,disjoint_union_left]
  exact ⟨⟨a.clean e,hJ.mono_left (X.span_subset _ _ _)⟩,b.clean f⟩

end Receivers

end LargeTransversals.Upper.Physical

end

end

section

noncomputable section

namespace LargeTransversals.Upper.Physical
open SimpleGraph Finset

variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : Set (Finset V)} {D H W U Z P J : Finset V} {m s L b T r0 Δ σ : ℕ}
    {R : Search.Field G F D m s L} {A : LineFamily R b T} {C : Class A}

/-! ## Counting marked rows and the full incidence table -/

namespace Receivers
variable (X : Receivers C H r0 Δ)

/-- Removing a short list of terminals has a cost bounded by their
column degrees, even when the rows are selected after the donor. -/
theorem after_columns {S : Finset (Fin m)} (sub : S ⊆ Table.rows X.E) (Y : Finset V) :
    ∃ E ⊆ X.E, Table.rows E ⊆ S ∧ Disjoint (Table.gates E) Y ∧
      S.card*r0 ≤ E.card + Y.card*(32*Δ) := by
  let all := X.E.filter (fun x => x.1 ∈ S)
  let E := all.filter (fun x => x.2 ∉ Y)
  let lost := all.filter (fun x => x.2 ∈ Y)
  have ce : E ⊆ X.E := (filter_subset _ _).trans (filter_subset _ _)
  have cl : lost ⊆ X.E := (filter_subset _ _).trans (filter_subset _ _)
  refine ⟨E,ce,?_,?_,?_⟩
  · rintro i hi
    obtain ⟨y,hy⟩ := Table.mem_rows.mp hi
    exact (mem_filter.mp (mem_filter.mp hy).1).2
  · apply Finset.disjoint_left.mpr
    intro y hy
    obtain ⟨i,hi⟩ := Table.mem_gates.mp hy
    exact (mem_filter.mp hi).2
  · have tot : S.card * r0 ≤ all.card := by
      calc
        _ = ∑ _i ∈ S, r0 := by rw [sum_const,smul_eq_mul]
        _ ≤ ∑ i ∈ S, (Table.terms X.E i).card := sum_le_sum (fun i hi => X.dense i (sub hi))
        _ = all.card := by
          simp_rw [Table.terms_card]
          exact sum_card_fiberwise_eq_card_filter X.E S Prod.fst
    have cols : Table.gates lost ⊆ Y := by
      intro y hy
      obtain ⟨i,hi⟩ := Table.mem_gates.mp hy
      exact (mem_filter.mp hi).2
    have loss : lost.card ≤ Y.card * (32*Δ) :=
      (Table.columns_le lost _ (fun y hy => (card_le_card (Table.parents_mono cl y)).trans
        (X.max_degree y (Table.gates_mono cl hy)))).trans
        (Nat.mul_le_mul_right _ (card_le_card cols))
    have sum : lost.card + E.card = all.card :=
      card_filter_add_card_filter_not (s := all) (fun x => x.2 ∈ Y)
    omega
end Receivers

end LargeTransversals.Upper.Physical

end

end
