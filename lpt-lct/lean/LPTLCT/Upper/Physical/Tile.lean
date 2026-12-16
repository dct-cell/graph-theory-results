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

lemma gate_sub : Table.gates X.E ⊆ R.pool := by
  intro y hy
  obtain ⟨i,e⟩ := Table.mem_gates.mp hy
  exact C.sub (Table.mem_gates.mpr ⟨i,X.sub e⟩)

lemma gate_row (hi : i ∈ Table.rows X.E) :
    Disjoint (Table.gates X.E) (R.row i).J := by
  obtain ⟨y,e⟩ := Table.mem_rows.mp hi
  apply Disjoint.mono_left _ (X.clear i (Table.mem_rows.mpr ⟨y,X.sub e⟩))
  intro v hv
  obtain ⟨j,f⟩ := Table.mem_gates.mp hv
  exact Table.mem_gates.mpr ⟨j,X.sub f⟩

lemma private_gates (e : (i,y) ∈ X.E) :
    Disjoint (X.privateSpoke e) (Table.gates X.E) :=
  Disjoint.mono (X.private_sub e) X.gate_sub (R.external i).symm

lemma verts_spoke (e : (i,y) ∈ X.E) :
    (X.spoke e).verts = insert y (X.privateSpoke e) := by
  apply (insert_erase _).symm
  exact Eq.mp (congrArg (fun v => v ∈ (X.spoke e).verts) (C.endpoint i y (X.sub e)))
    (X.spoke e).y_mem

lemma private_start (e : (i,y) ∈ X.E) : (X.spoke e).x ∈ X.privateSpoke e := by
  refine mem_erase.mpr ⟨?_,(X.spoke e).x_mem⟩
  intro eq
  have st := X.start_mem e
  rw [eq] at st
  exact disjoint_left.mp (X.gate_row (Table.mem_rows.mpr ⟨_,e⟩))
    (Table.mem_gates.mpr ⟨_,e⟩) st

lemma private_protect (cov : X.Cover W U Z P J σ) (e : (i,y) ∈ X.E) :
    Disjoint (X.privateSpoke e) Z :=
  Disjoint.mono_left ((X.private_sub e).trans subset_union_left)
    (cov.rows i (Table.mem_rows.mpr ⟨_,e⟩))

lemma private_connected (e : (i,y) ∈ X.E) : ConnectedOn G (X.privateSpoke e) := by
  have hy : (X.spoke e).y = y := C.endpoint i y (X.sub e)
  have neq : (X.spoke e).y ≠ (X.spoke e).x :=
    fun h => (mem_erase.mp (X.private_start e)).1 (h.symm.trans hy)
  have eq : X.privateSpoke e = (X.spoke e).p.reverse.tail.support.toFinset := by
    ext v
    rw [List.mem_toFinset,Walk.support_tail_of_not_nil _ (Walk.not_nil_of_ne neq)]
    rw [privateSpoke,mem_erase,Link.mem_verts]
    have mem : v ∈ (X.spoke e).p.support ↔ v ∈ (X.spoke e).p.reverse.support := by
      rw [Walk.support_reverse,List.mem_reverse]
    rw [mem]
    constructor
    · rintro ⟨ne,h⟩
      rw [← (X.spoke e).p.reverse.cons_tail_support,List.mem_cons] at h
      exact h.resolve_left (fun he => ne (he.trans hy))
    intro h
    exact ⟨fun eq => start_notMem_tail (X.spoke e).isPath.reverse
      ((eq.trans hy.symm) ▸ h),List.mem_of_mem_tail h⟩
  rw [eq]
  exact walk_connectedOn _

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

theorem trivial_heavy (many : X.Many W) (few : 4 * (Table.rows X.E).card * r ≤ W.card * Δ) :
    W.card * Δ ≤ 2 * ∑ i ∈ (Table.rows X.E).filter
      (fun i => 2*r ≤ (X.marks W i).card), (X.marks W i).card := by
  let outer := (Table.rows X.E).filter fun i => ¬ 2*r ≤ (X.marks W i).card
  have low : (∑ i ∈ outer, (X.marks W i).card) ≤ (Table.rows X.E).card * (2*r) := calc
    _ ≤ ∑ _i ∈ outer, (2*r) := sum_le_sum fun _ hi =>
      (lt_of_not_ge (mem_filter.mp hi).2).le
    _ = _ := by rw [sum_const,smul_eq_mul]
    _ ≤ _ := Nat.mul_le_mul_right _ (card_filter_le _ _)
  have both : W.card * Δ ≤ (∑ i ∈ (Table.rows X.E).filter
      (fun i => 2*r ≤ (X.marks W i).card), (X.marks W i).card) +
      ∑ i ∈ outer, (X.marks W i).card := by
    unfold outer
    rw [sum_filter_add_sum_filter_not]
    exact X.mark_mass many
  rw [mul_left_comm (Table.rows X.E).card 2] at low
  rw [mul_assoc] at few
  omega

/-- Complete tiles. A final incomplete interval of each row is omitted. -/
def fullTiles (W : Finset V) (r : ℕ) : Finset (Fin m × ℕ) :=
  (Table.rows X.E).biUnion fun i =>
    (range ((X.marks W i).card / r)).image (Prod.mk i)

lemma fullTiles_mem {t : Fin m × ℕ} :
    t ∈ X.fullTiles W r ↔ t.1 ∈ Table.rows X.E ∧ t.2 < (X.marks W t.1).card / r := by
  rcases t with ⟨i,j⟩
  simp [fullTiles]

lemma fullTiles_fits {t : Fin m × ℕ} (ht : t ∈ X.fullTiles W r) :
    t.2*r + r ≤ (X.ordered W t.1).length := by
  rw [X.ordered_len,← Nat.succ_mul]
  exact (Nat.mul_le_mul_right r (X.fullTiles_mem.mp ht).2).trans (Nat.div_mul_le_self _ _)

lemma fullTiles_card (W : Finset V) (r : ℕ) :
    (X.fullTiles W r).card = ∑ i ∈ Table.rows X.E, (X.marks W i).card / r := by
  rw [fullTiles,card_biUnion]
  · refine sum_congr rfl (fun i _ => ?_)
    rw [card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2),card_range]
  intro i _ j _ ne
  exact disjoint_left.mpr fun z hi hj => by
    obtain ⟨a,_,rfl⟩ := mem_image.mp hi
    obtain ⟨b,_,eq⟩ := mem_image.mp hj
    exact ne (Prod.mk.inj eq).1.symm

theorem fullTiles_mass (hr : 0 < r)
    (heavy : W.card * Δ ≤ 2 * ∑ i ∈ (Table.rows X.E).filter
      (fun i => 2*r ≤ (X.marks W i).card), (X.marks W i).card) :
    W.card * Δ ≤ 4 * ((X.fullTiles W r).card * r) := by
  have long (i : Fin m) (hi : 2*r ≤ (X.marks W i).card) :
      (X.marks W i).card ≤ 2 * ((X.marks W i).card / r * r) := by
    have d := Nat.mod_add_div (X.marks W i).card r
    rw [mul_comm r] at d
    have := Nat.mod_lt (X.marks W i).card hr
    omega
  let good := (Table.rows X.E).filter fun i => 2*r ≤ (X.marks W i).card
  have kept : (∑ i ∈ good, (X.marks W i).card) ≤ 2 * ((X.fullTiles W r).card * r) := calc
    _ ≤ ∑ i ∈ good, 2 * ((X.marks W i).card / r * r) :=
      sum_le_sum fun i hi => long i (mem_filter.mp hi).2
    _ ≤ ∑ i ∈ Table.rows X.E, 2 * ((X.marks W i).card / r * r) :=
      sum_le_sum_of_subset (filter_subset _ _)
    _ = _ := by rw [← mul_sum,← sum_mul,X.fullTiles_card]
  change W.card * Δ ≤ 2 * ∑ i ∈ good, (X.marks W i).card at heavy
  omega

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

variable {r B : ℕ}

/-- The physical guarantees left after eliminating contaminated tiles.
Labels can be shared between rows. The private spoke ends and the row
intervals of distinct tiles are separated. -/
structure Clean (X : Receivers C H r0 Δ)
    (Q : Greedy.Grid (Fin m × ℕ) V W U r Δ B) (P J : Finset V) : Prop where
  e : ∀ i ∈ Q.tiles, ∀ y ∈ Q.marks i, (i.1,y) ∈ X.E
  clear : ∀ i (hi : i ∈ Q.tiles), ∀ y (hy : y ∈ Q.marks i),
    Disjoint (X.spoke (e i hi y hy)).verts P
  safe : ∀ i ∈ Q.tiles, ∀ y ∈ Q.marks i, ∀ z ∈ Q.marks i, X.span i.1 y z ⊆ J
  coord : ∀ i y, Q.pos i y = X.pos i.1 y
  separate : ∀ i ∈ Q.tiles, ∀ j ∈ Q.tiles, i ≠ j →
    ∀ a ∈ Q.marks i, ∀ b ∈ Q.marks i, ∀ c ∈ Q.marks j, ∀ d ∈ Q.marks j,
      Disjoint (X.span i.1 a b) (X.span j.1 c d)

namespace Clean
variable {X : Receivers C H r0 Δ} {Q : Greedy.Grid (Fin m × ℕ) V W U r Δ B}
    (h : X.Clean Q P J)

include h in
lemma ordered (i : Fin m × ℕ) (y z : V) :
    Q.pos i y < Q.pos i z ↔ X.pos i.1 y < X.pos i.1 z := by rw [h.coord,h.coord]

include h in
lemma far (i : Fin m × ℕ) (y z : V) :
    Nat.dist (Q.pos i y) (Q.pos i z) ≤ Nat.dist (X.pos i.1 y) (X.pos i.1 z) := by
  rw [h.coord,h.coord]

include h in
lemma incidence_ne {i j} (hi : i ∈ Q.tiles) (hj : j ∈ Q.tiles)
    (ne : i ≠ j) {y z : V} (hy : y ∈ Q.marks i) (hz : z ∈ Q.marks j) :
    (i.1,y) ≠ (j.1,z) := by
  intro eq
  have same := Prod.mk.inj eq
  have ov := h.separate i hi j hj ne y hy y hy z hz z hz
  rw [same.1,same.2] at ov
  have hz' := X.span_start (h.e j hj z hz) z
  exact disjoint_left.mp ov hz' hz'

end Clean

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

/-- A consecutive interval of mark indices. -/
def markInterval (l : List V) (offset len : ℕ) := (l.drop offset).take len

omit [Fintype V] [DecidableEq V] in
lemma interval_infix (l : List V) (a n : ℕ) : markInterval l a n <:+: l :=
  (List.take_prefix n _).isInfix.trans (List.drop_suffix a l).isInfix

omit [Fintype V] [DecidableEq V] in
lemma interval_length {l : List V} {a n : ℕ} (fits : a+n ≤ l.length) :
    (markInterval l a n).length = n := by
  rw [markInterval,List.length_take,List.length_drop]
  omega

omit [Fintype V] [DecidableEq V] in
lemma interval_member {l : List V} {a n : ℕ} {v : V}
    (hv : v ∈ markInterval l a n) :
    ∃ (i : ℕ) (hi : i < l.length), a ≤ i ∧ i < a+n ∧ l[i]'hi = v := by
  obtain ⟨j,hj,eq⟩ := List.mem_iff_getElem.mp hv
  simp only [markInterval,List.getElem_take,List.getElem_drop] at eq
  simp only [markInterval,List.length_take,List.length_drop] at hj
  exact ⟨a+j,by omega,by omega,by omega,eq⟩

omit [Fintype V] [DecidableEq V] in
lemma interval_order {l : List V} {a b n q : ℕ} {u v : V} {f : V → ℕ}
    (hl : l.Pairwise (fun y z => f y < f z))
    (hu : u ∈ markInterval l a n) (hv : v ∈ markInterval l b q)
    (before : a+n ≤ b) : f u < f v := by
  obtain ⟨i,hi,_,lt,rfl⟩ := interval_member hu
  obtain ⟨j,hj,le,_,rfl⟩ := interval_member hv
  exact List.pairwise_iff_getElem.mp hl i j hi hj (by omega)

variable (X : Receivers C H r0 Δ) {r : ℕ} {t : Fin m × ℕ} {y z : V}

/-- Offsets are measured within a complete tile. -/
def panel (W : Finset V) (r : ℕ) (t : Fin m × ℕ) (a n : ℕ) :=
  markInterval (X.ordered W t.1) (t.2*r+a) n

abbrev middle (W : Finset V) (r : ℕ) (t : Fin m × ℕ) : Finset V :=
  (X.panel W r t (r/4) (r/2)).toFinset

lemma panel_infix (W : Finset V) (r : ℕ) (t : Fin m × ℕ) (a n : ℕ) :
    X.panel W r t a n <:+: X.ordered W t.1 := interval_infix _ _ _

lemma panel_mem {a n : ℕ} (hy : y ∈ X.panel W r t a n) :
    y ∈ W ∧ (t.1,y) ∈ X.E := by
  apply X.mem_marks.mp
  rw [← X.ordered_set]
  exact List.mem_toFinset.mpr ((X.panel_infix W r t a n).sublist.subset hy)

lemma middle_mem (hy : y ∈ X.middle W r t) : y ∈ W ∧ (t.1,y) ∈ X.E :=
  X.panel_mem (List.mem_toFinset.mp hy)

lemma panel_order {a a' n n' : ℕ}
    (hy : y ∈ X.panel W r t a n) (hz : z ∈ X.panel W r t a' n')
    (before : a+n ≤ a') : X.pos t.1 y < X.pos t.1 z :=
  interval_order (X.ordered_lt W t.1) hy hz (by omega)

lemma next_order {t' : Fin m × ℕ} {a a' n n' : ℕ}
    (hy : y ∈ X.panel W r t a n) (hz : z ∈ X.panel W r t' a' n')
    (same : t.1 = t'.1) (before : t.2 < t'.2) (small : a+n ≤ r) :
    X.pos t.1 y < X.pos t'.1 z := by
  have d := Nat.mul_le_mul_right r before
  rw [Nat.succ_mul] at d
  rw [panel,same] at hy
  rw [same]
  exact interval_order (X.ordered_lt W t'.1) hy hz (by omega)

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

variable (X : Receivers C H r0 Δ) {r : ℕ} {t t' : Fin m × ℕ} {x y z u v : V}

lemma panel_length (ht : t ∈ X.fullTiles W r) {a n : ℕ} (hn : a+n ≤ r) :
    (X.panel W r t a n).length = n := by
  have fits := X.fullTiles_fits ht
  exact interval_length (by omega)

lemma middle_card (ht : t ∈ X.fullTiles W r) : (X.middle W r t).card = r/2 := by
  have nd := (X.ordered_nodup W t.1).sublist
    (X.panel_infix W r t (r/4) (r/2)).sublist
  rw [middle,List.toFinset_card_of_nodup nd,X.panel_length ht (by omega)]

/-- A label with position inside the specified tile. The alternative
descriptions by offset and width let us use the three panels uniformly. -/
def Holds (W : Finset V) (r : ℕ) (t : Fin m × ℕ) (y : V) : Prop :=
  ∃ a n : ℕ, a+n ≤ r ∧ y ∈ X.panel W r t a n

lemma holds_middle (hy : y ∈ X.middle W r t) : X.Holds W r t y :=
  ⟨r/4,r/2,by omega,List.mem_toFinset.mp hy⟩

namespace Holds
variable {X}

lemma mem (h : X.Holds W r t y) : (t.1,y) ∈ X.E := by
  obtain ⟨_,_,_,hy⟩ := h
  exact (X.panel_mem hy).2

lemma lt (h : X.Holds W r t y) (h' : X.Holds W r t' z)
    (same : t.1 = t'.1) (before : t.2 < t'.2) :
    X.pos t.1 y < X.pos t'.1 z := by
  obtain ⟨_,_,small,hy⟩ := h
  obtain ⟨_,_,_,hz⟩ := h'
  exact X.next_order hy hz same before small

lemma apart (h : X.Holds W r t x) (k : X.Holds W r t y)
    (h' : X.Holds W r t' u) (k' : X.Holds W r t' v)
    (same : t.1 = t'.1) (before : t.2 < t'.2) :
    Disjoint (X.span t.1 x y) (X.span t'.1 u v) := by
  have l := max_lt (lt_min (h.lt h' same before) (h.lt k' same before))
    (lt_min (k.lt h' same before) (k.lt k' same before))
  rw [same] at l ⊢
  exact walkSpan_disjoint (R.row t'.1).simple _ l
    (max_le (X.pos_le h'.mem) (X.pos_le k'.mem))

lemma disjoint (h : X.Holds W r t x) (k : X.Holds W r t y)
    (h' : X.Holds W r t' u) (k' : X.Holds W r t' v) (ne : t ≠ t') :
    Disjoint (X.span t.1 x y) (X.span t'.1 u v) := by
  by_cases same : t.1 = t'.1
  · rcases lt_trichotomy t.2 t'.2 with before | eq | after
    · exact h.apart k h' k' same before
    · exact (ne (Prod.ext same eq)).elim
    · exact (h'.apart k' h k same.symm after).symm
  exact Disjoint.mono (X.span_subset _ _ _) (X.span_subset _ _ _) (R.starts same)

lemma incidence_ne (h : X.Holds W r t x) (k : X.Holds W r t' y) (ne : t ≠ t') :
    (t.1,x) ≠ (t'.1,y) := by
  intro eq
  obtain ⟨same,eq⟩ := Prod.mk.inj eq
  have dis := h.disjoint h k k ne
  rw [same,eq] at dis
  have ov := X.span_start k.mem y
  exact disjoint_left.mp dis ov ov

end Holds

lemma middle_degree (S : Finset (Fin m × ℕ)) (W : Finset V) (r : ℕ) (y : V) :
    #{t ∈ S | y ∈ X.middle W r t} ≤ 32*Δ := by
  by_cases he : y ∈ Table.gates X.E
  · refine le_trans (card_le_card_of_injOn Prod.fst ?_ ?_) (X.max_degree y he)
    · intro t ht
      exact Table.mem_parents.mpr (X.middle_mem (mem_filter.mp ht).2).2
    · intro i hi j hj eq
      by_contra ne
      exact (X.holds_middle (mem_filter.mp hi).2).incidence_ne
        (X.holds_middle (mem_filter.mp hj).2) ne (congrArg (fun t => (t,y)) eq)
  · have nil : (S.filter fun t => y ∈ X.middle W r t) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro t ht
      exact he (Table.mem_gates.mpr ⟨_,(X.middle_mem (mem_filter.mp ht).2).2⟩)
    rw [nil,card_empty]
    exact Nat.zero_le _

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

variable {r : ℕ} {t : Fin m × ℕ} {x y z u v : V} {ρ : ℝ}

/-- Lower estimate for one scale of the preselected sample. -/
def PanelRate (X : Receivers C H r0 Δ) (W U : Finset V) (r : ℕ) (ρ : ℝ) : Prop :=
  ∀ i (l : List V), l <:+: X.ordered W i → r ≤ 1000*l.length →
    ρ * l.length / 2 ≤ ((U ∩ l.toFinset).card : ℝ)

variable (X : Receivers C H r0 Δ)

lemma panel_count (hρ : 100 ≤ ρ * (r : ℝ)) (hs : X.PanelRate W U r ρ)
    (ht : t ∈ X.fullTiles W r) {a n : ℕ} (fits : a+n ≤ r) (size : r ≤ 10*n) :
    ⌊ρ * r / 100⌋₊ ≤ ((X.panel W r t a n).toFinset ∩ U).card := by
  have len := X.panel_length ht fits
  have lower := hs _ _ (X.panel_infix W r t a n) (by omega)
  rw [len] at lower
  have pos : 0 ≤ ρ := by
    by_contra! neg
    linarith [mul_nonpos_of_nonpos_of_nonneg neg.le (Nat.cast_nonneg (α := ℝ) r)]
  have bound : (r : ℝ) ≤ 10*n := by exact_mod_cast size
  have real : (⌊ρ * r / 100⌋₊ : ℝ) ≤ ((U ∩ (X.panel W r t a n).toFinset).card : ℝ) := by
    refine (Nat.floor_le (by positivity : 0 ≤ ρ * r / 100)).trans ?_
    linarith [mul_le_mul_of_nonneg_left bound pos]
  rw [inter_comm]
  exact_mod_cast real

lemma panel_hit (hρ : 100 ≤ ρ * (r : ℝ)) (hs : X.PanelRate W U r ρ)
    (ht : t ∈ X.fullTiles W r) {a n : ℕ} (fits : a+n ≤ r) (size : r ≤ 10*n) :
    ∃ y ∈ X.panel W r t a n, y ∈ U := by
  have pos : 0 < ⌊ρ * r / 100⌋₊ := Nat.floor_pos.mpr (by linarith)
  obtain ⟨y,hy⟩ := card_pos.mp (pos.trans_le (X.panel_count hρ hs ht fits size))
  exact ⟨y,List.mem_toFinset.mp (mem_inter.mp hy).1,(mem_inter.mp hy).2⟩

/-- One sampled terminal in each of the two quarters flanking the
middle half of the tile. -/
structure Bookends (X : Receivers C H r0 Δ) (W U : Finset V) (r : ℕ) (t : Fin m × ℕ) where
  y : V
  z : V
  first : y ∈ X.panel W r t 0 (r/4)
  last : z ∈ X.panel W r t (r/4+r/2) (r/4)
  hy : y ∈ U
  hz : z ∈ U

lemma bookends (hr : 1000 ≤ r) (hρ : 100 ≤ ρ * (r : ℝ)) (hs : X.PanelRate W U r ρ)
    (ht : t ∈ X.fullTiles W r) : Nonempty (X.Bookends W U r t) := by
  obtain ⟨y,h,hy⟩ := X.panel_hit hρ hs ht
    (a := 0) (n := r/4) (by omega) (by omega)
  obtain ⟨z,k,hz⟩ := X.panel_hit hρ hs ht
    (a := r/4+r/2) (n := r/4) (by omega) (by omega)
  exact ⟨⟨y,z,h,k,hy,hz⟩⟩

namespace Bookends
variable {X} (p : X.Bookends W U r t)

lemma left : X.Holds W r t p.y := ⟨0,r/4,by omega,p.first⟩
lemma right : X.Holds W r t p.z := ⟨r/4+r/2,r/4,by omega,p.last⟩

lemma ne : p.y ≠ p.z := by
  have lt := X.panel_order p.first p.last (by omega)
  exact fun eq => lt.ne (congrArg (X.pos t.1) eq)

abbrev route : G.Walk p.y p.z := X.joinSpoke p.left.mem p.right.mem

lemma exterior (cov : X.Cover W U Z P J σ) : Exterior Z p.route :=
  X.joinSpoke_ext cov p.left.mem p.right.mem p.ne

lemma bracket (hu : u ∈ X.middle W r t) :
    X.pos t.1 p.y < X.pos t.1 u ∧ X.pos t.1 u < X.pos t.1 p.z :=
  ⟨X.panel_order p.first (List.mem_toFinset.mp hu) (by omega),
    X.panel_order (List.mem_toFinset.mp hu) p.last (by omega)⟩

lemma between (hu : u ∈ X.middle W r t) (hv : v ∈ X.middle W r t) :
    X.span t.1 u v ⊆ p.route.support.toFinset := by
  have a := p.bracket hu
  have b := p.bracket hv
  rw [route,X.joinSpoke_verts]
  exact (walkSpan_mono (R.row t.1).path (by omega) (by omega) :
      X.span t.1 u v ⊆ X.span t.1 p.y p.z).trans (subset_union_right.trans subset_union_left)

end Bookends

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

variable (X : Receivers C H r0 Δ) {r : ℕ}

/-- Every portion between two central marks lies on the missed block.
Using the same mark twice includes every individual launch. -/
def Central (W J : Finset V) (r : ℕ) (t : Fin m × ℕ) : Prop :=
  ∀ y ∈ X.middle W r t, ∀ z ∈ X.middle W r t, X.span t.1 y z ⊆ J

def Untouched (W P : Finset V) (r : ℕ) (t : Fin m × ℕ) : Prop :=
  ∀ y (hy : y ∈ X.middle W r t), Disjoint (X.spoke (X.middle_mem hy).2).verts P

/-- A dirty central spoke visits the member with its terminal removed,
because the common terminal is protected. -/
lemma dirty_spoke (cov : X.Cover W U Z P J σ) {t : Fin m × ℕ}
    (hit : ¬ X.Untouched W P r t) :
    ∃ y, ∃ hy : y ∈ X.middle W r t, ¬ Disjoint (X.privateSpoke (X.middle_mem hy).2) P := by
  by_contra! no
  apply hit
  intro y hy
  rw [X.verts_spoke]
  exact disjoint_insert_left.mpr
    ⟨disjoint_left.mp cov.safe.symm (X.middle_mem hy).1,no y hy⟩

/-- From each contaminated tile take one private spoke. Distinct tiles
supply disjoint connected regions meeting both J and the missed member. -/
lemma bad_spokes_bound (cov : X.Cover W U Z P J σ) (S : Finset (Fin m × ℕ))
    (central : ∀ t ∈ S, X.Central W J r t)
    (dirty : ∀ t ∈ S, ¬ X.Untouched W P r t) :
    S.card ≤ dirt P.card (circumference G J) := by
  classical
  choose y hy hp using fun t : ↥S => X.dirty_spoke cov (dirty t t.property)
  let spoke (t : ↥S) := X.privateSpoke (X.middle_mem (hy t)).2
  have connected : ∀ t, ConnectedOn G (spoke t) := fun _ => X.private_connected _
  have onJ : ∀ t, ¬ Disjoint (spoke t) J := by
    intro t dis
    exact disjoint_left.mp dis (X.private_start (X.middle_mem (hy t)).2)
      (central t t.property _ (hy t) _ (hy t) (X.span_start _ _))
  have apart : Pairwise fun t t' => Disjoint (spoke t) (spoke t') := by
    intro t t' ne
    exact X.private_disjoint _ _ ((X.holds_middle (hy t)).incidence_ne
      (X.holds_middle (hy t')) (fun eq => ne (Subtype.ext eq)))
  have bound := pollution_connected cov.member cov.block cov.long spoke connected hp onJ apart
  rw [Fintype.card_coe] at bound
  apply (Nat.le_div_iff_mul_le (by have := cov.long; omega)).mpr
  rwa [mul_comm]

lemma exclude_spokes (cov : X.Cover W U Z P J σ) (S : Finset (Fin m × ℕ))
    (central : ∀ t ∈ S, X.Central W J r t) :
    ∃ S' ⊆ S, S.card ≤ S'.card + dirt P.card (circumference G J) ∧
      ∀ t ∈ S', X.Untouched W P r t := by
  classical
  let S' := S.filter (X.Untouched W P r)
  have sub : S' ⊆ S := filter_subset _ _
  refine ⟨S',sub,?_,fun _ h => (mem_filter.mp h).2⟩
  have cap := X.bad_spokes_bound cov (S \ S')
    (fun t ht => central t (mem_sdiff.mp ht).1)
    (fun _ ht h => (mem_sdiff.mp ht).2 (mem_filter.mpr ⟨(mem_sdiff.mp ht).1,h⟩))
  have := card_sdiff_add_card_eq_card sub
  omega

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

variable (X : Receivers C H r0 Δ) {r : ℕ} {ρ : ℝ}

/-- Rounding down the middle half and discarding both exceptional
families together still leaves at least one tenth of the required mass. -/
lemma tile_arithmetic {M r n q d : ℕ} (hr : 1000 ≤ r)
    (mass : M ≤ 4*(n*r)) (few : n ≤ q + 2*d) (small : 100*d*r ≤ M) :
    M ≤ 10*(q*(r/2)) := by
  have rem := Nat.mul_le_mul_right r few
  rw [add_mul,mul_assoc] at rem
  rw [mul_assoc] at small
  have bound := Nat.mul_le_mul_left q (show 9*r ≤ 20*(r/2) by omega)
  rw [mul_left_comm q 9,mul_left_comm q 20] at bound
  omega

/-- Assemble the finite and physical descriptions of the same grid.
Its positions are the actual departure coordinates on the row. -/
theorem grid_of_good (hr : 1000 ≤ r) (hρ : 100 ≤ ρ * (r : ℝ))
    (hs : X.PanelRate W U r ρ)
    (S : Finset (Fin m × ℕ)) (sub : S ⊆ X.fullTiles W r)
    (central : ∀ t ∈ S, X.Central W J r t)
    (clear : ∀ t ∈ S, X.Untouched W P r t)
    (mass : W.card * Δ ≤ 10*(S.card*(r/2))) :
    ∃ Q : Greedy.Grid (Fin m × ℕ) V W U r Δ ⌊ρ*r/100⌋₊, X.Clean Q P J := by
  let Q : Greedy.Grid (Fin m × ℕ) V W U r Δ ⌊ρ*r/100⌋₊ := {
    tiles := S
    marks := X.middle W r
    pos := fun t => X.pos t.1
    hsub := fun _ _ _ hy => (X.middle_mem hy).1
    inj := fun _ _ _ hy _ hz => X.pos_inj (X.middle_mem hy).2 (X.middle_mem hz).2
    bound := fun _ ht => by rw [X.middle_card (sub ht)]; omega
    large := fun _ ht => by rw [X.middle_card (sub ht)]; omega
    density := by
      have eq : ∑ t ∈ S, (X.middle W r t).card = S.card*(r/2) := calc
        _ = ∑ _t ∈ S, r/2 := sum_congr rfl fun _ ht => X.middle_card (sub ht)
        _ = _ := by rw [sum_const,smul_eq_mul]
      rwa [eq]
    degree := fun y _ => X.middle_degree S W r y
    hsample := fun t ht =>
      X.panel_count hρ hs (sub ht) (a := r/4) (n := r/2) (by omega) (by omega)
  }
  refine ⟨Q,⟨fun _ _ _ hy => (X.middle_mem hy).2,clear,central,fun _ _ => rfl,?_⟩⟩
  intro t _ t' _ ne x hx y hy u hu v hv
  exact (X.holds_middle hx).disjoint (X.holds_middle hy) (X.holds_middle hu)
    (X.holds_middle hv) ne

/-- Once the first and last sampled labels have isolated the bad central
sections, the remaining costs are paid by single-spoke contacts. -/
theorem grid_of_central (cov : X.Cover W U Z P J σ)
    (hr : 1000 ≤ r) (hρ : 100 ≤ ρ * (r : ℝ)) (hs : X.PanelRate W U r ρ)
    (heavy : W.card * Δ ≤ 2 * ∑ i ∈ (Table.rows X.E).filter
      (fun i => 2*r ≤ (X.marks W i).card), (X.marks W i).card)
    (small : 100 * dirt P.card (circumference G J) * r ≤ W.card * Δ)
    (S : Finset (Fin m × ℕ)) (sub : S ⊆ X.fullTiles W r)
    (central : ∀ t ∈ S, X.Central W J r t)
    (kept : (X.fullTiles W r).card ≤ S.card + dirt P.card (circumference G J)) :
    ∃ Q : Greedy.Grid (Fin m × ℕ) V W U r Δ ⌊ρ*r/100⌋₊, X.Clean Q P J := by
  obtain ⟨S',sub',kept',clear⟩ := X.exclude_spokes cov S central
  refine X.grid_of_good hr hρ hs S' (sub'.trans sub)
    (fun t ht => central t (sub' ht)) clear ?_
  exact tile_arithmetic hr (X.fullTiles_mass (by omega : 0 < r) heavy) (by omega) small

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

section

noncomputable section

namespace LargeTransversals.Upper.Physical
open SimpleGraph Finset

variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : Set (Finset V)} {D H W U Z P J : Finset V} {m s L b T r0 Δ σ : ℕ}
    {R : Search.Field G F D m s L} {A : LineFamily R b T} {C : Class A}

namespace Receivers

variable {r : ℕ} {ρ : ℝ} {X : Receivers C H r0 Δ}

namespace Bookends
variable {t t' : Fin m × ℕ}

theorem hit (p : X.Bookends W U r t) (cov : X.Cover W U Z P J σ)
    (outside : ¬ X.Central W J r t) :
    ¬ Disjoint p.route.support.toFinset P := by
  intro clear
  have full := cov.absorb (p.exterior cov) p.hy p.hz p.ne clear
  exact outside (fun _ hy _ hz => (p.between hy hz).trans full)

/-- Every tile with a point of its middle interval outside J supplies a
job visiting the missed member. -/
def job (p : X.Bookends W U r t) (cov : X.Cover W U Z P J σ)
    (outside : ¬ X.Central W J r t) : Pollution.Job G P Z U where
  x := p.y
  y := p.z
  hx := p.hy
  hy := p.hz
  ne := p.ne
  p := p.route
  ext := p.exterior cov
  hit := p.hit cov outside

theorem separated (p : X.Bookends W U r t) (q : X.Bookends W U r t')
    (inZ : U ⊆ Z) (ne : t ≠ t') :
    Disjoint (p.route.support.toFinset \ Z) (q.route.support.toFinset \ Z) :=
  Disjoint.mono
    (X.channel_sub p.left.mem p.right.mem (inZ p.hy) (inZ p.hz))
    (X.channel_sub q.left.mem q.right.mem (inZ q.hy) (inZ q.hz))
    (X.channel_disjoint _ _ _ _ (p.left.disjoint p.right q.left q.right ne))

end Bookends

variable (X)

theorem bad_middle_jobs (cov : X.Cover W U Z P J σ)
    (hr : 1000 ≤ r) (hρ : 100 ≤ ρ * (r : ℝ)) (hs : X.PanelRate W U r ρ)
    (S : Finset (Fin m × ℕ)) (sub : S ⊆ X.fullTiles W r)
    (outside : ∀ t ∈ S, ¬ X.Central W J r t) :
    ∃ jobs : ↥S → Pollution.Job G P Z U, Pairwise fun t u =>
      Disjoint ((jobs t).p.support.toFinset \ Z) ((jobs u).p.support.toFinset \ Z) := by
  classical
  let p (t : ↥S) := Classical.choice (X.bookends hr hρ hs (sub t.property))
  exact ⟨fun t => (p t).job cov (outside t t.property),
    fun i j ne => (p i).separated (p j) cov.inside_sample (fun eq => ne (Subtype.ext eq))⟩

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

/-! ## The two exceptional families of tiles

A first exceptional tile has some part of its middle missing from the
block. Its two sampled flanking terminals give a path through the missed
member. A second exceptional tile has a surviving middle with a dirty
spoke. Removing these families leaves the grid needed by the collector.
-/

variable (X : Receivers C H r0 Δ) {ρ : ℝ} {r : ℕ}

/-- The clipped-path bound counts the first family even when several
tiles have chosen the same terminal. -/
theorem bad_middle_bound (cov : X.Cover W U Z P J σ)
    (hr : 1000 ≤ r) (hρ : 100 ≤ ρ * (r : ℝ)) (hs : X.PanelRate W U r ρ)
    (S : Finset (Fin m × ℕ)) (sub : S ⊆ X.fullTiles W r)
    (outside : ∀ t ∈ S, ¬ X.Central W J r t) :
    S.card ≤ dirt P.card (circumference G J) := by
  obtain ⟨jobs,sep⟩ := X.bad_middle_jobs cov hr hρ hs S sub outside
  have bound := pollution_clipped cov.member cov.block cov.inside_sample cov.away cov.long
    cov.tail cov.inside cov.separate jobs sep
  rw [Fintype.card_coe] at bound
  apply (Nat.le_div_iff_mul_le (by have := cov.long; omega)).mpr
  rwa [mul_comm]

/-- The heavy-row condition alone is sufficient once the input width
and the sampling rule have been fixed. -/
theorem clean_grid_of_heavy (cov : X.Cover W U Z P J σ)
    (hr : 1000 ≤ r) (hρ : 100 ≤ ρ * (r : ℝ)) (hs : X.PanelRate W U r ρ)
    (heavy : W.card * Δ ≤ 2 * ∑ i ∈ (Table.rows X.E).filter
      (fun i => 2*r ≤ (X.marks W i).card), (X.marks W i).card)
    (small : 100 * dirt P.card (circumference G J) * r ≤ W.card * Δ) :
    ∃ Q : Greedy.Grid (Fin m × ℕ) V W U r Δ ⌊ρ*r/100⌋₊, X.Clean Q P J := by
  classical
  let S := (X.fullTiles W r).filter (X.Central W J r)
  have sub : S ⊆ X.fullTiles W r := filter_subset _ _
  refine X.grid_of_central cov hr hρ hs heavy small S sub (fun _ h => (mem_filter.mp h).2) ?_
  have cap := X.bad_middle_bound cov hr hρ hs (X.fullTiles W r \ S) sdiff_subset
    (fun _ ht h => (mem_sdiff.mp ht).2 (mem_filter.mpr ⟨(mem_sdiff.mp ht).1,h⟩))
  have := card_sdiff_add_card_eq_card sub
  omega

/-- Section 8, first part. At least one tenth of the incidence mass
survives on clean central row segments. The input also covers the
few-row case by applying `trivial_heavy` to the degree condition. -/
theorem clean_grid (cov : X.Cover W U Z P J σ) (_many : X.Many W)
    {ρ : ℝ} {r : ℕ} (hr : 1000 ≤ r) (hρ : 100 ≤ ρ * (r : ℝ))
    (hs : ∀ i (l : List V), l <:+: X.ordered W i → r ≤ 1000*l.length →
      ρ * l.length / 2 ≤ ((U ∩ l.toFinset).card : ℝ))
    (heavy : W.card * Δ ≤ 2 * ∑ i ∈ (Table.rows X.E).filter
      (fun i => 2*r ≤ (X.marks W i).card), (X.marks W i).card)
    (small : 100 * dirt P.card (circumference G J) * r ≤ W.card * Δ) :
    ∃ Q : Greedy.Grid (Fin m × ℕ) V W U r Δ ⌊ρ*r/100⌋₊, X.Clean Q P J :=
  X.clean_grid_of_heavy cov hr hρ hs heavy small

theorem clean_grid_of_few (cov : X.Cover W U Z P J σ) (many : X.Many W)
    (hr : 1000 ≤ r) (hρ : 100 ≤ ρ * (r : ℝ)) (hs : X.PanelRate W U r ρ)
    (few : 4*(Table.rows X.E).card*r ≤ W.card * Δ)
    (small : 100 * dirt P.card (circumference G J) * r ≤ W.card * Δ) :
    ∃ Q : Greedy.Grid (Fin m × ℕ) V W U r Δ ⌊ρ*r/100⌋₊, X.Clean Q P J :=
  X.clean_grid_of_heavy cov hr hρ hs (X.trivial_heavy many few) small

end Receivers
end LargeTransversals.Upper.Physical

end

end
