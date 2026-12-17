module

public import LPTLCT.Upper.Physical.Tile

@[expose] public section

section

noncomputable section

namespace LargeTransversals.Upper.Physical

open Finset
open SimpleGraph

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V}

variable [Fintype V]
  {F : Set (Finset V)} {D H W U Z P J : Finset V} {m s L b T r0 Δ σ : ℕ}
  {R : Search.Field G F D m s L} {A : LineFamily R b T} {C : Class A}
  {r B h n gap sep Λ : ℕ} {grp : V → Finset V}
  {X : Receivers C H r0 Δ} {Q : Greedy.Grid (Fin m × ℕ) V W U r Δ B}

/-! # Disjoint supports for all transitions offered on a clean tile -/

namespace Receivers

open scoped Classical in
/-- The private part of a tile contains every relevant row segment and
all nonterminal vertices of the corresponding spokes. -/
def tileBody (X : Receivers C H r0 Δ) (Q : Greedy.Grid (Fin m × ℕ) V W U r Δ B)
    (i : Fin m × ℕ) : Finset V := univ.filter fun v =>
  (∃ y ∈ Q.marks i, ∃ z ∈ Q.marks i, v ∈ X.span i.1 y z) ∨
  (∃ y ∈ Q.marks i, ∃ e : (i.1,y) ∈ X.E, v ∈ X.privateSpoke e)

variable {i j : Fin m × ℕ} {v y z : V}

theorem mem_tileBody : v ∈ X.tileBody Q i ↔
    (∃ y ∈ Q.marks i, ∃ z ∈ Q.marks i, v ∈ X.span i.1 y z) ∨
    (∃ y ∈ Q.marks i, ∃ e : (i.1,y) ∈ X.E, v ∈ X.privateSpoke e) := by
  classical
  simp [tileBody]

theorem span_in_tile (hy : y ∈ Q.marks i) (hz : z ∈ Q.marks i) :
    X.span i.1 y z ⊆ X.tileBody Q i :=
  fun _ hv => mem_tileBody.mpr (.inl ⟨y,hy,z,hz,hv⟩)

theorem private_in_tile (hy : y ∈ Q.marks i) (e : (i.1,y) ∈ X.E) :
    X.privateSpoke e ⊆ X.tileBody Q i :=
  fun _ hv => mem_tileBody.mpr (.inr ⟨y,hy,e,hv⟩)

theorem tile_join (hy : y ∈ Q.marks i) (hz : z ∈ Q.marks i)
    (e : (i.1,y) ∈ X.E) (f : (i.1,z) ∈ X.E) :
    (X.joinSpoke e f).support.toFinset ⊆ insert y (insert z (X.tileBody Q i)) := by
  rw [X.joinSpoke_verts,X.verts_spoke e,X.verts_spoke f]
  have sub := (subset_insert z (X.tileBody Q i)).trans (subset_insert y _)
  exact union_subset (union_subset
    (insert_subset (mem_insert_self _ _) ((private_in_tile hy e).trans sub))
    ((span_in_tile hy hz).trans sub))
    (insert_subset (mem_insert_of_mem (mem_insert_self _ _)) ((private_in_tile hz f).trans sub))

/-- One full spoke in the length class and one more nonempty spoke
already account for the lower endpoint of the class, measured in edges. -/
theorem join_lower {i : Fin m} (e : (i,y) ∈ X.E) (f : (i,z) ∈ X.E) :
    C.low ≤ (X.joinSpoke e f).length := by
  have h : C.low ≤ (X.spoke e).verts.card := (C.band _ _ (X.sub e)).1
  rw [Link.card_verts] at h
  have ne : (X.spoke f).x ≠ (X.spoke f).y := fun eq =>
    (mem_erase.mp (X.private_start f)).1 (eq.trans (C.endpoint _ _ (X.sub f)))
  have len := path_length_pos (p := (X.spoke f).p) ne
  rw [X.joinSpoke_length]
  omega

namespace Clean

variable (d : X.Clean Q P J)

include d in
theorem body_disjoint (hi : i ∈ Q.tiles) (hj : j ∈ Q.tiles) (ne : i ≠ j) :
    Disjoint (X.tileBody Q i) (X.tileBody Q j) := by
  apply Finset.disjoint_left.mpr
  intro v hv hw
  rcases mem_tileBody.mp hv with ⟨a,ha,b,hb,h⟩ | ⟨a,ha,e,h⟩ <;>
    rcases mem_tileBody.mp hw with ⟨c,hc,g,hg,m⟩ | ⟨c,hc,f,m⟩
  · exact Finset.disjoint_left.mp (d.separate _ hi _ hj ne _ ha _ hb _ hc _ hg) h m
  · have eq := (X.private_meets f m (X.span_subset _ _ _ h)).2
    have at' : v ∈ X.span j.1 c c := eq.symm ▸ X.span_start f c
    exact Finset.disjoint_left.mp (d.separate _ hi _ hj ne _ ha _ hb _ hc _ hc) h at'
  · have eq := (X.private_meets e h (X.span_subset _ _ _ m)).2
    have at' : v ∈ X.span i.1 a a := eq.symm ▸ X.span_start e a
    exact Finset.disjoint_left.mp (d.separate _ hi _ hj ne _ ha _ ha _ hc _ hg) at' m
  · exact Finset.disjoint_left.mp
      (X.private_disjoint e f (d.incidence_ne hi hj ne ha hc)) h m

include d in
theorem body_gates (hi : i ∈ Q.tiles) :
    Disjoint (X.tileBody Q i) (Table.gates X.E) := by
  apply Finset.disjoint_left.mpr
  intro v hv hw
  rcases mem_tileBody.mp hv with ⟨a,ha,b,_,h⟩ | ⟨a,_,e,h⟩
  · exact Finset.disjoint_left.mp (X.gate_row (Table.mem_rows.mpr ⟨_,d.e i hi a ha⟩))
      hw (X.span_subset _ _ _ h)
  · exact Finset.disjoint_left.mp (X.private_gates e) h hw

include d in
theorem body_free (cov : X.Cover W U Z P J σ) (hi : i ∈ Q.tiles) :
    Disjoint (X.tileBody Q i) Z := by
  apply Finset.disjoint_left.mpr
  intro v hv hw
  rcases mem_tileBody.mp hv with ⟨a,ha,b,_,h⟩ | ⟨a,_,e,h⟩
  · exact Finset.disjoint_left.mp (cov.rows _ (Table.mem_rows.mpr ⟨_,d.e i hi a ha⟩))
      (mem_union_right _ (X.span_subset _ _ _ h)) hw
  · exact Finset.disjoint_left.mp (X.private_protect cov e) h hw

include d in
theorem body_clean (cov : X.Cover W U Z P J σ) (hi : i ∈ Q.tiles) :
    Disjoint (X.tileBody Q i) P := by
  apply Finset.disjoint_left.mpr
  intro v hv hw
  rcases mem_tileBody.mp hv with ⟨a,ha,b,hb,h⟩ | ⟨a,ha,e,h⟩
  · exact Finset.disjoint_left.mp cov.block.dis hw (d.safe i hi a ha b hb h)
  · exact Finset.disjoint_left.mp (d.clear i hi a ha) (mem_erase.mp h).2 hw

/-- Supply the abstract chain construction with genuine graph paths. -/
def geometry (d : X.Clean Q P J) (cov : X.Cover W U Z P J σ) :
    Geometry G Q Z P C.low where
  body := X.tileBody Q
  apart := fun _ hi _ hj ne => d.body_disjoint hi hj ne
  no_mark := fun i hi j hj y hy hv => Finset.disjoint_left.mp (d.body_gates hi)
    hv (Table.mem_gates.mpr ⟨j.1,d.e j hj y hy⟩)
  free := fun _ hi => d.body_free cov hi
  safe := fun _ hi => d.body_clean cov hi
  outside := fun i hi y hy hn => Finset.disjoint_left.mp cov.gates
    (mem_sdiff.mpr ⟨Table.mem_gates.mpr ⟨i.1,d.e i hi y hy⟩,hn⟩)
  clean := cov.safe.symm
  inside := cov.inside_sample
  walk := by
    intro i hi x hx y hy ne
    let e := d.e i hi x hx
    let f := d.e i hi y hy
    refine ⟨X.joinSpoke e f, X.joinSpoke_path e f ne, max_le ?_ (join_lower e f),
      tile_join hx hy e f⟩
    rw [X.joinSpoke_length,d.coord,d.coord]
    omega

end Clean
end Receivers

end LargeTransversals.Upper.Physical

end

end

section

noncomputable section

namespace LargeTransversals.Upper.Physical

open Finset
open SimpleGraph

variable {V : Type} [DecidableEq V] {G : SimpleGraph V}

/-! # A quantitative upper bound on the independent cable system -/

variable {D Z J P : Finset V} {e : Ear G D} {h w : ℕ}
  {gate : Fin h → Fin 3 → V} {c ε : ℝ}

namespace Cables

variable (C : Cables G Z P gate w) (B : Anchors e Z gate)

def detours (inside : D ∪ e.verts ⊆ Z) : Rail.Detours e.interval (Fin h) 3 w where
  contact := B.contact
  inj := B.contacts_inj
  onPath i a := List.mem_toFinset.mp (B.back i a).hy
  outer := C.outer B
  off i := (C.outer_free B inside i).mono_right (e.I_sub.trans subset_union_right)
  apart _ _ ne := C.outer_apart B ne
  route := C.join B

include C B in
/-- The longest path promised by the ordered detour theorem remains in the
maximal missed block after attachment to the two old ends of the ear. -/
theorem bound [Fintype V] (rail : Rail.Three ε c)
    {x : V} (d : G.Walk x x) (cycle : d.IsCycle)
    (base : d.support.toFinset = D) (dj : D ⊆ J) (block : BlockOff G J P)
    (inside : D ∪ e.verts ⊆ Z) (away : Disjoint P Z) :
    c * (w : ℝ) * h ≤ (h : ℝ)^ε * circumference G J := by
  obtain ⟨q,simple,route,long⟩ :=
    rail e.interval_path (show Fintype.card (Fin h) ≤ h by simp) (C.detours B inside)
  rw [Fintype.card_fin] at long
  have parts : q.support.toFinset ⊆ e.I ∪ univ.biUnion (C.outer B) := route
  have private_off : Disjoint (univ.biUnion (C.outer B)) (D ∪ e.verts) := by
    apply Finset.disjoint_left.mpr
    intro v hv hd
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp hv
    exact Finset.disjoint_left.mp (C.outer_free B inside i) hi hd
  have private_clean : Disjoint (univ.biUnion (C.outer B)) P := by
    apply Finset.disjoint_left.mpr
    intro v hv hd
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp hv
    exact Finset.disjoint_left.mp (C.outer_clean B away i) hi hd
  have safe : Disjoint P e.verts := away.mono_right (subset_union_right.trans inside)
  have meet : q.support.toFinset ∩ e.verts ⊆ e.I := by
    intro v hv
    obtain ⟨h₁,h₂⟩ := mem_inter.mp hv
    exact (mem_union.mp (parts h₁)).resolve_right
      (fun h => Finset.disjoint_left.mp private_off h (mem_union_right _ h₂))
  have off : Disjoint q.support.toFinset D := Disjoint.mono_left parts
    (disjoint_union_left.mpr ⟨e.clear,private_off.mono_right subset_union_left⟩)
  have clean : Disjoint q.support.toFinset P := Disjoint.mono_left parts
    (disjoint_union_left.mpr ⟨safe.symm.mono_left e.I_sub,private_clean⟩)
  have upper := e.middle_bound d cycle base dj block safe simple meet off clean
  exact long.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast upper) (by positivity))

end Cables

end LargeTransversals.Upper.Physical

end

end
