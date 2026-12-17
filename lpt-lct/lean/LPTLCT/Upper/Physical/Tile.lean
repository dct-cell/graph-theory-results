module

public import LPTLCT.Upper.Physical.Geometry
public import LPTLCT.Upper.Clipping
public import Mathlib.Data.Nat.Dist

@[expose] public section

section

noncomputable section

namespace LargeTransversals.Upper.Physical
open SimpleGraph Finset

variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : Set (Finset V)} {D H W U Z P J : Finset V} {m s L b T r0 Δ σ : ℕ}
    {R : Search.Field G F D m s L} {A : LineFamily R b T} {C : Class A}

namespace Receivers

variable (X : Receivers C H r0 Δ) {i j : Fin m} {y z v : V}

/-- The entire spoke except for the shared terminal. -/
def privateSpoke (e : (i,y) ∈ X.E) : Finset V := (X.spoke e).verts.erase y

lemma private_sub (e : (i,y) ∈ X.E) : X.privateSpoke e ⊆ (R.row i).C := by
  intro v hv
  have ⟨ne,h⟩ := mem_erase.mp hv
  exact (mem_union.mp (C.via i y (X.sub e) h)).resolve_right
    (fun he => ne (mem_singleton.mp he))

lemma private_disjoint (e : (i,y) ∈ X.E) (f : (j,z) ∈ X.E) (ne : (i,y) ≠ (j,z)) :
    Disjoint (X.privateSpoke e) (X.privateSpoke f) := by
  by_cases eq : i = j
  · subst j
    exact Disjoint.mono (erase_subset _ _) (erase_subset _ _)
      (C.line_disjoint (X.sub e) (X.sub f) (fun h => ne (by rw [h])))
  exact Disjoint.mono (X.private_sub e) ((X.private_sub f).trans subset_union_left)
    (R.cells eq)

lemma private_meets (e : (i,y) ∈ X.E) (hv : v ∈ X.privateSpoke e)
    (hw : v ∈ (R.row j).J) : i = j ∧ v = (X.spoke e).x := by
  have vi := X.private_sub e hv
  have eq : i = j := by
    by_contra ne
    exact disjoint_left.mp (R.cells ne) vi (mem_union_right _ hw)
  subst j
  have hi := (R.row i).own (mem_inter.mpr ⟨vi,hw⟩)
  exact ⟨rfl,(X.spoke e).left v (mem_inter.mpr ⟨hi,vi⟩)
    (Link.mem_verts.mp (mem_erase.mp hv).2)⟩

lemma gate_row (hi : i ∈ Table.rows X.E) :
    Disjoint (Table.gates X.E) (R.row i).J := by
  obtain ⟨y,e⟩ := Table.mem_rows.mp hi
  apply Disjoint.mono_left _ (X.clear i (Table.mem_rows.mpr ⟨y,X.sub e⟩))
  intro v hv
  obtain ⟨j,f⟩ := Table.mem_gates.mp hv
  exact Table.mem_gates.mpr ⟨j,X.sub f⟩

lemma verts_spoke (e : (i,y) ∈ X.E) :
    (X.spoke e).verts = insert y (X.privateSpoke e) := by
  apply (insert_erase _).symm
  exact Eq.mp (congrArg (fun v => v ∈ (X.spoke e).verts) (C.endpoint i y (X.sub e)))
    (X.spoke e).y_mem

lemma private_protect (cov : X.Cover W U Z P J σ) (e : (i,y) ∈ X.E) :
    Disjoint (X.privateSpoke e) Z :=
  Disjoint.mono_left ((X.private_sub e).trans subset_union_left)
    (cov.rows i (Table.mem_rows.mpr ⟨_,e⟩))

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

namespace Receivers

variable (X : Receivers C H r0 Δ) {i j : Fin m} {y z v : V}

/-- The closed segment of the row between two marked departures. -/
def span (i : Fin m) (y z : V) :=
  walkSpan (R.row i).path (min (X.pos i y) (X.pos i z)) (max (X.pos i y) (X.pos i z))

theorem span_subset (i : Fin m) (y z : V) : X.span i y z ⊆ (R.row i).J :=
  walkSpan_subset _ _ _

theorem span_start (e : (i,y) ∈ X.E) (z : V) : (X.spoke e).x ∈ X.span i y z := by
  rw [← X.get_pos e]
  exact walkSpan_getVert _ (min_le_left _ _) (le_max_left _ _)

theorem span_end (e : (i,z) ∈ X.E) (y : V) : (X.spoke e).x ∈ X.span i y z := by
  rw [← X.get_pos e]
  exact walkSpan_getVert _ (min_le_right _ _) (le_max_right _ _)

theorem span_comm (i : Fin m) (y z : V) : X.span i y z = X.span i z y := by
  simp only [span,min_comm (X.pos i y),max_comm (X.pos i y)]

/-- The row portion of a transfer, in whichever direction is needed. -/
def ride (e : (i,y) ∈ X.E) (f : (i,z) ∈ X.E) :
    G.Walk (X.spoke e).x (X.spoke f).x :=
  if h : X.pos i y ≤ X.pos i z then
    (walkSlice (R.row i).path h).copy (X.get_pos e) (X.get_pos f)
  else
    (walkSlice (R.row i).path (le_of_not_ge h)).reverse.copy (X.get_pos e) (X.get_pos f)

theorem ride_path (e : (i,y) ∈ X.E) (f : (i,z) ∈ X.E) : (X.ride e f).IsPath := by
  rw [Walk.isPath_def,ride]
  split
  · rw [Walk.support_copy]
    exact (walkSlice_path (R.row i).simple _).support_nodup
  · rw [Walk.support_copy]
    exact (walkSlice_path (R.row i).simple _).reverse.support_nodup

theorem ride_verts (e : (i,y) ∈ X.E) (f : (i,z) ∈ X.E) :
    (X.ride e f).support.toFinset = X.span i y z := by
  rw [ride,span]
  split
  · rename_i h
    rw [Walk.support_copy,walkSlice_verts _ _ (X.pos_le f),min_eq_left h,max_eq_right h]
  · rename_i h
    rw [Walk.support_copy,vertices_reverse,walkSlice_verts _ _ (X.pos_le e),
      min_eq_right (le_of_not_ge h),max_eq_left (le_of_not_ge h)]

theorem ride_length (e : (i,y) ∈ X.E) (f : (i,z) ∈ X.E) :
    (X.ride e f).length = Nat.dist (X.pos i y) (X.pos i z) := by
  rw [ride,Nat.dist]
  split
  · rw [Walk.length_copy,walkSlice_length _ _ (X.pos_le f)]
    omega
  · rw [Walk.length_copy,Walk.length_reverse,walkSlice_length _ _ (X.pos_le e)]
    omega

theorem spoke_meets (e : (i,y) ∈ X.E) (hv : v ∈ (X.spoke e).verts)
    (hw : v ∈ (R.row i).J) : v = (X.spoke e).x := by
  rw [X.verts_spoke e,mem_insert] at hv
  rcases hv with rfl | hv
  · exact (disjoint_left.mp (X.gate_row (Table.mem_rows.mpr ⟨_,e⟩))
      (Table.mem_gates.mpr ⟨_,e⟩) hw).elim
  exact (X.private_meets e hv hw).2

/-- From one terminal to another via two spokes and the intervening
segment of the row. -/
def joinSpoke (e : (i,y) ∈ X.E) (f : (i,z) ∈ X.E) : G.Walk y z :=
  ((((X.spoke e).p.reverse.append (X.ride e f)).append (X.spoke f).p)).copy
    (C.endpoint _ _ (X.sub e)) (C.endpoint _ _ (X.sub f))

theorem joinSpoke_verts (e : (i,y) ∈ X.E) (f : (i,z) ∈ X.E) :
    (X.joinSpoke e f).support.toFinset = (X.spoke e).verts ∪ X.span i y z ∪ (X.spoke f).verts := by
  rw [joinSpoke,Walk.support_copy,vertices_append,vertices_append,
    vertices_reverse,X.ride_verts e f]
  rfl

theorem joinSpoke_length (e : (i,y) ∈ X.E) (f : (i,z) ∈ X.E) :
    (X.joinSpoke e f).length = (X.spoke e).p.length +
      Nat.dist (X.pos i y) (X.pos i z) + (X.spoke f).p.length := by
  rw [joinSpoke,Walk.length_copy,Walk.length_append,Walk.length_append,
    Walk.length_reverse,X.ride_length e f]

theorem joinSpoke_path (e : (i,y) ∈ X.E) (f : (i,z) ∈ X.E) (ne : y ≠ z) :
    (X.joinSpoke e f).IsPath := by
  have row : (X.ride e f).support.toFinset ⊆ (R.row i).J := by
    rw [X.ride_verts]
    exact X.span_subset _ _ _
  have left : ((X.spoke e).p.reverse.append (X.ride e f)).IsPath := by
    refine join_path (X.spoke e).isPath.reverse (X.ride_path e f) ?_
    intro v hv hv'
    rw [Walk.support_reverse,List.mem_reverse] at hv
    exact X.spoke_meets e (Link.mem_verts.mpr hv) (row (List.mem_toFinset.mpr hv'))
  rw [Walk.isPath_def,joinSpoke,Walk.support_copy,← Walk.isPath_def]
  refine join_path left (X.spoke f).isPath ?_
  intro v hv hv'
  rcases (Walk.mem_support_append_iff _ _).mp hv with h | h
  · rw [Walk.support_reverse,List.mem_reverse] at h
    exact (disjoint_left.mp (C.line_disjoint (X.sub e) (X.sub f) ne)
      (Link.mem_verts.mpr h) (Link.mem_verts.mpr hv')).elim
  exact X.spoke_meets f (Link.mem_verts.mpr hv') (row (List.mem_toFinset.mpr h))

theorem joinSpoke_ext (cov : X.Cover W U Z P J σ)
    (e : (i,y) ∈ X.E) (f : (i,z) ∈ X.E) (ne : y ≠ z) :
    Exterior Z (X.joinSpoke e f) := by
  refine ⟨X.joinSpoke_path e f ne,?_⟩
  intro v hv hvz
  have h := List.mem_toFinset.mpr hv
  rw [X.joinSpoke_verts,X.verts_spoke e,X.verts_spoke f,
    mem_union,mem_union,mem_insert,mem_insert] at h
  rcases h with ((eq | h) | h) | (eq | h)
  · exact Or.inl eq
  · exact (disjoint_left.mp (X.private_protect cov e) h hvz).elim
  · exact (disjoint_left.mp (cov.rows i (Table.mem_rows.mpr ⟨_,e⟩))
      (mem_union_right _ (X.span_subset _ _ _ h)) hvz).elim
  · exact Or.inr eq
  · exact (disjoint_left.mp (X.private_protect cov f) h hvz).elim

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

namespace Receivers

omit [Fintype V] in
/-- Two disjoint branches of the protected set complete an exterior
path to a path whose ends are on the maximal missed block. -/
private theorem absorbAux {x y u v : V}
    {p : G.Walk x y} {a : G.Walk x u} {d : G.Walk y v}
    (bl : BlockOff G J P) (ext : Exterior Z p)
    (hu : u ∈ J) (hv : v ∈ J) (ha : a.IsPath) (hd : d.IsPath)
    (inA : a.support.toFinset ⊆ Z) (inD : d.support.toFinset ⊆ Z)
    (apart : Disjoint a.support.toFinset d.support.toFinset)
    (protect : Disjoint P Z) (good : Disjoint p.support.toFinset P) :
    p.support.toFinset ⊆ J := by
  have left : (a.reverse.append p).IsPath := by
    refine join_path ha.reverse ext.1 ?_
    intro w hw hw'
    rw [Walk.support_reverse,List.mem_reverse] at hw
    rcases ext.2 _ hw' (inA (List.mem_toFinset.mpr hw)) with eq | rfl
    · exact eq
    · exact (disjoint_left.mp apart (List.mem_toFinset.mpr hw)
        (List.mem_toFinset.mpr d.start_mem_support)).elim
  have both : ((a.reverse.append p).append d).IsPath := by
    refine join_path left hd ?_
    intro w hw hw'
    rcases (Walk.mem_support_append_iff _ _).mp hw with h | h
    · rw [Walk.support_reverse,List.mem_reverse] at h
      exact (disjoint_left.mp apart (List.mem_toFinset.mpr h)
        (List.mem_toFinset.mpr hw')).elim
    rcases ext.2 _ h (inD (List.mem_toFinset.mpr hw')) with rfl | eq
    · exact (disjoint_left.mp apart (List.mem_toFinset.mpr a.start_mem_support)
        (List.mem_toFinset.mpr hw')).elim
    exact eq
  have safe : Disjoint ((a.reverse.append p).append d).support.toFinset P := by
    rw [vertices_append,vertices_append,vertices_reverse,
      disjoint_union_left,disjoint_union_left]
    exact ⟨⟨Disjoint.mono_left inA protect.symm,good⟩,Disjoint.mono_left inD protect.symm⟩
  have sub := bl.contains_path hu hv both safe
  rw [vertices_append,vertices_append] at sub
  exact (subset_union_right.trans subset_union_left).trans sub

variable {X : Receivers C H r0 Δ}

theorem Cover.absorb (cov : X.Cover W U Z P J σ) {y z : V} {p : G.Walk y z}
    (ext : Exterior Z p) (hy : y ∈ U) (hz : z ∈ U) (ne : y ≠ z)
    (good : Disjoint p.support.toFinset P) : p.support.toFinset ⊆ J := by
  let a := cov.tail ⟨y,hy⟩
  let d := cov.tail ⟨z,hz⟩
  have ea : a.x = y := mem_singleton.mp a.hx
  have ed : d.x = z := mem_singleton.mp d.hx
  have apart : Disjoint a.verts d.verts :=
    cov.separate (fun eq => ne (congrArg Subtype.val eq))
  refine absorbAux (a := a.p.copy ea rfl) (d := d.p.copy ed rfl)
    cov.block ext a.hy d.hy ?_ ?_ ?_ ?_ ?_ cov.away good
  · rw [Walk.isPath_def,Walk.support_copy]
    exact a.isPath.support_nodup
  · rw [Walk.isPath_def,Walk.support_copy]
    exact d.isPath.support_nodup
  · rw [Walk.support_copy]
    exact cov.inside _
  · rw [Walk.support_copy]
    exact cov.inside _
  · rw [Walk.support_copy,Walk.support_copy]
    exact apart

end Receivers
end LargeTransversals.Upper.Physical

end

end
namespace LargeTransversals.Upper.Physical.Greedy
open Finset

variable {I V : Type*} [DecidableEq I] [DecidableEq V]

omit [DecidableEq I] in
/-- Count the same incidences by their labels. -/
lemma incidence_flip (marks : I → Finset V) (rows : Finset I) (cols : Finset V) :
    (∑ i ∈ rows, (marks i ∩ cols).card) = ∑ y ∈ cols, #{i ∈ rows | y ∈ marks i} := by
  have as_filter (i : I) : marks i ∩ cols = cols.filter (· ∈ marks i) := by
    ext y
    simp [and_comm]
  simp only [as_filter, card_filter]
  rw [sum_comm]

end LargeTransversals.Upper.Physical.Greedy


section

noncomputable section

namespace LargeTransversals.Upper.Physical
open SimpleGraph Finset

variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : Set (Finset V)} {D H W U Z P J : Finset V} {m s L b T r0 Δ σ : ℕ}
    {R : Search.Field G F D m s L} {A : LineFamily R b T} {C : Class A}

namespace Receivers

variable (X : Receivers C H r0 Δ) {r : ℕ}

/-- Count incidences by columns, even when a label occurs in more
than the prescribed minimum number of rows. -/
lemma mark_mass (many : X.Many W) :
    W.card * Δ ≤ ∑ i ∈ Table.rows X.E, (X.marks W i).card := by
  have flip (y : V) :
      ((Table.rows X.E).filter (fun i => y ∈ Table.terms X.E i)) =
        Table.parents X.E y := by
    ext i
    rw [mem_filter,Table.mem_terms,Table.mem_parents]
    exact and_iff_right_of_imp (fun e => Table.mem_rows.mpr ⟨_,e⟩)
  simp only [marks,inter_comm W,Greedy.incidence_flip,flip]
  simpa only [sum_const,smul_eq_mul] using
    (sum_le_sum many : ∑ _y ∈ W, Δ ≤ ∑ y ∈ W, (Table.parents X.E y).card)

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

namespace Receivers

variable (X : Receivers C H r0 Δ) {i j : Fin m} {x y u v : V}
    {S T' : Finset V}

lemma private_off_span (e : (i,x) ∈ X.E) (hx : (X.spoke e).x ∈ S)
    (dis : Disjoint S (X.span j u v)) :
    Disjoint (X.privateSpoke e) (X.span j u v) := by
  apply Finset.disjoint_left.mpr
  intro w hw hw'
  have eq := (X.private_meets e hw (X.span_subset _ _ _ hw')).2
  exact disjoint_left.mp dis (eq.symm ▸ hx) hw'

lemma launches_distinct (e : (i,x) ∈ X.E) (f : (j,u) ∈ X.E)
    (hx : (X.spoke e).x ∈ S) (hu : (X.spoke f).x ∈ T')
    (dis : Disjoint S T') : (i,x) ≠ (j,u) := by
  rintro eq
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
  exact disjoint_left.mp dis hx hu

/-- The part of the connecting path before adding its two shared ends. -/
def channel (e : (i,x) ∈ X.E) (f : (i,y) ∈ X.E) : Finset V :=
  X.privateSpoke e ∪ X.span i x y ∪ X.privateSpoke f

theorem channel_sub (e : (i,x) ∈ X.E) (f : (i,y) ∈ X.E) (hx : x ∈ Z) (hy : y ∈ Z) :
    (X.joinSpoke e f).support.toFinset \ Z ⊆ X.channel e f := by
  rw [X.joinSpoke_verts,X.verts_spoke e,X.verts_spoke f,channel]
  intro w hw
  simp only [mem_sdiff,mem_union,mem_insert] at hw ⊢
  rcases hw with ⟨((rfl | h) | h) | (rfl | h),hn⟩
  · exact (hn hx).elim
  · exact Or.inl (Or.inl h)
  · exact Or.inl (Or.inr h)
  · exact (hn hy).elim
  · exact Or.inr h

theorem channel_disjoint (e : (i,x) ∈ X.E) (f : (i,y) ∈ X.E)
    (g : (j,u) ∈ X.E) (h : (j,v) ∈ X.E) (dis : Disjoint (X.span i x y) (X.span j u v)) :
    Disjoint (X.channel e f) (X.channel g h) := by
  have left := X.span_start e y
  have right := X.span_end f x
  have left' := X.span_start g v
  have right' := X.span_end h u
  have a := X.private_disjoint e g (X.launches_distinct e g left left' dis)
  have b := X.private_disjoint e h (X.launches_distinct e h left right' dis)
  have c := X.private_disjoint f g (X.launches_distinct f g right left' dis)
  have d := X.private_disjoint f h (X.launches_distinct f h right right' dis)
  simp only [channel,disjoint_union_left]
  simp only [disjoint_union_right]
  exact ⟨⟨⟨⟨a,X.private_off_span e left dis⟩,b⟩,
    ⟨⟨(X.private_off_span g left' dis.symm).symm,dis⟩,(X.private_off_span h right' dis.symm).symm⟩⟩,
    ⟨⟨c,X.private_off_span f right dis⟩,d⟩⟩

end Receivers
end LargeTransversals.Upper.Physical

end

end
