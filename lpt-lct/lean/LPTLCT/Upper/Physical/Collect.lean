module

public import LPTLCT.Upper.Physical.Tile
public import LPTLCT.Upper.Physical.SamplePlan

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

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V}

variable {I : Type*} [DecidableEq I] {W U Z P : Finset V}
  {R Δ B h n gap sep w : ℕ} {grp : V → Finset V} {Q : Greedy.Grid I V W U R Δ B}

/-!
# Paths between two selected tiles

Only steps strictly between the two chosen tiles contribute to the
length estimate. The partial steps in the first and last tile will
connect the sampled gate anywhere on its tile to the intervening path.
-/

theorem bridge_three {x y u v : V} {A M B : Finset V}
    {p : G.Walk u x} {q : G.Walk x y} {r : G.Walk y v}
    (hp : p.IsPath) (hq : q.IsPath) (hr : r.IsPath)
    (left : p.support.toFinset ⊆ insert x A) (mid : q.support.toFinset ⊆ M)
    (right : r.support.toFinset ⊆ insert y B)
    (am : Disjoint A M) (bm : Disjoint B M) (ab : Disjoint A B) :
    ((p.append q).append r).IsPath ∧
    ((p.append q).append r).support.toFinset ⊆ A ∪ M ∪ B := by
  have simple : (p.append q).IsPath := by
    apply join_path hp hq
    intro z hx hy
    exact (mem_insert.mp (left (List.mem_toFinset.mpr hx))).resolve_right
      (fun hz => Finset.disjoint_left.mp am hz (mid (List.mem_toFinset.mpr hy)))
  have first : (p.append q).support.toFinset ⊆ A ∪ M := by
    rw [vertices_append]
    have hx := mid (List.mem_toFinset.mpr q.start_mem_support)
    exact union_subset (left.trans (insert_subset (mem_union_right _ hx) subset_union_left))
      (mid.trans subset_union_right)
  constructor
  · apply join_path simple hr
    intro z hz ht
    exact (mem_insert.mp (right (List.mem_toFinset.mpr ht))).resolve_right fun hb =>
      Finset.disjoint_left.mp (disjoint_union_left.mpr ⟨ab,bm.symm⟩)
        (first (List.mem_toFinset.mpr hz)) hb
  · rw [vertices_append]
    have hy := mid (List.mem_toFinset.mpr q.end_mem_support)
    exact union_subset (first.trans subset_union_left) (right.trans
      (insert_subset (mem_union_left _ (mem_union_right _ hy)) subset_union_right))

namespace Geometry

variable (Y : Geometry G Q Z P w) (A : Greedy.Packing Q grp h n gap sep)

def betweenSet (i : Fin h) (l r : Fin n) :=
  Y.inner A i \ (Y.body (A.tile i l) ∪ Y.body (A.tile i r))

theorem middle (i : Fin h) (l r : Fin n) (spacing : l.val + gap + 1 ≤ r.val) :
    ∃ p : G.Walk (A.label i l.succ) (A.label i r.castSucc),
      p.IsPath ∧ gap * max sep w ≤ p.length ∧
      p.support.toFinset ⊆ Y.betweenSet A i l r := by
  let k := r.val - (l.val + 1)
  have hk : l.val + 1 + k = r.val := by unfold k; omega
  have hm : gap ≤ k := by omega
  let pos (a : Fin (k+1)) : Fin (n+1) := ⟨l.val+1+a.val,by omega⟩
  let tile (a : Fin k) : Fin n := ⟨l.val+1+a.val,by omega⟩
  let name (a) := A.label i (pos a)
  let room (a) := Y.body (A.tile i (tile a))
  have inj : Function.Injective name := by
    intro a b e
    have eq : (i,pos a) = (i,pos b) := A.label_inj e
    have he := congrArg Fin.val (Prod.mk.inj eq).2
    change l.val+1+a.val = l.val+1+b.val at he
    exact Fin.ext (by omega)
  have dis : Pairwise (fun a b => Disjoint (room a) (room b)) := by
    intro a b ne
    apply Y.disjoint_bodies A
    intro eq
    have he := congrArg Fin.val (Prod.mk.inj eq).2
    change l.val+1+a.val = l.val+1+b.val at he
    exact ne (Fin.ext (by omega))
  have free (a b) : name b ∉ room a := Y.label_free A i _ _
  have route (a : Fin k) : ∃ q : G.Walk (name a.castSucc) (name a.succ),
      q.IsPath ∧ max sep w ≤ q.length ∧
      q.support.toFinset ⊆ insert (name a.castSucc) (insert (name a.succ) (room a)) := by
    have h₁ : name a.castSucc = A.label i (tile a).castSucc := rfl
    have h₂ : name a.succ = A.label i (tile a).succ := rfl
    rw [h₁,h₂]
    exact Y.step A i (tile a)
  obtain ⟨q,simple,long,sub⟩ := assemble name inj room dis free (fun _ => max sep w) route
  have left : name 0 = A.label i l.succ := rfl
  have right : name (Fin.last k) = A.label i r.castSucc :=
    congrArg (A.label i) (Fin.ext hk)
  refine ⟨q.copy left right,(Walk.isPath_copy _ _ _).mpr simple,?_,?_⟩
  · rw [Walk.length_copy]
    simp only [sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at long
    exact (Nat.mul_le_mul_right _ hm).trans long
  · rw [Walk.support_copy]
    refine sub.trans ?_
    intro z hz
    rcases mem_union.mp hz with hl | hb
    · obtain ⟨a,_,rfl⟩ := mem_image.mp hl
      exact mem_sdiff.mpr ⟨Y.label_sub A i (pos a),fun hh =>
        (mem_union.mp hh).elim (Y.label_free A i (pos a) l) (Y.label_free A i (pos a) r)⟩
    · obtain ⟨a,_,ha⟩ := mem_biUnion.mp hb
      have hl : (i,tile a) ≠ (i,l) := by
        intro eq
        have he := congrArg Fin.val (Prod.mk.inj eq).2
        change l.val+1+a.val = l.val at he
        omega
      have hr : (i,tile a) ≠ (i,r) := by
        intro eq
        have he := congrArg Fin.val (Prod.mk.inj eq).2
        change l.val+1+a.val = r.val at he
        omega
      exact mem_sdiff.mpr ⟨Y.body_sub A i (tile a) ha,Finset.disjoint_left.mp
        (disjoint_union_right.mpr
          ⟨Y.disjoint_bodies A hl,Y.disjoint_bodies A hr⟩) ha⟩

end Geometry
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

section

noncomputable section

namespace LargeTransversals.Upper.Physical

open Finset
open SimpleGraph

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V}

variable {I : Type*} [DecidableEq I] {W U Z P : Finset V}
  {R Δ B h n gap sep w : ℕ} {grp : V → Finset V} {Q : Greedy.Grid I V W U R Δ B}

/-! # Finishing the ends of a chain at two sampled gates -/

namespace Geometry

variable (Y : Geometry G Q Z P w) (A : Greedy.Packing Q grp h n gap sep)

/-- A selected step is a tile with one sampled gate and two ordinary labels.
Switching to the gate need not preserve the length of that particular step. -/
theorem flank (i a) :
    ∃ q : G.Walk (A.gate i a) (A.label i (A.pick i a).succ), q.IsPath ∧
      q.support.toFinset ⊆ insert (A.label i (A.pick i a).succ)
        (insert (A.gate i a) (Y.body (A.tile i (A.pick i a)))) := by
  have ne : A.gate i a ≠ A.label i (A.pick i a).succ :=
    fun eq => (mem_sdiff.mp (A.label_mem i _)).2 (eq ▸ A.gate_mem i a)
  obtain ⟨q,simple,_,sub⟩ := Y.walk _ (A.tile_mem i _) _ (A.marked i a)
    _ (A.exit i _) ne
  exact ⟨q,simple,by rw [insert_comm]; exact sub⟩

theorem end_flank (i b) :
    ∃ q : G.Walk (A.label i (A.pick i b).castSucc) (A.gate i b), q.IsPath ∧
      q.support.toFinset ⊆ insert (A.label i (A.pick i b).castSucc)
        (insert (A.gate i b) (Y.body (A.tile i (A.pick i b)))) := by
  have ne : A.label i (A.pick i b).castSucc ≠ A.gate i b :=
    fun eq => (mem_sdiff.mp (A.label_mem i _)).2 (eq.symm ▸ A.gate_mem i b)
  obtain ⟨q,simple,_,sub⟩ := Y.walk _ (A.tile_mem i _) _ (A.enter i _)
    _ (A.marked i b) ne
  exact ⟨q,simple,sub⟩

def cap (i a) := insert (A.gate i a) (Y.body (A.tile i (A.pick i a)))

theorem caps_disjoint (i) {a b} (ne : a ≠ b) :
    Disjoint (Y.cap A i a) (Y.cap A i b) := by
  have diff : (i,a) ≠ (i,b) := fun eq => ne (congrArg Prod.snd eq)
  have tile_ne : (i,A.pick i a) ≠ (i,A.pick i b) := fun eq =>
    ne ((A.mono i).injective (congrArg Prod.snd eq))
  apply Finset.disjoint_left.mpr
  intro v hv hw
  rcases mem_insert.mp hv with first | h <;> rcases mem_insert.mp hw with last | g
  · exact diff (A.gate_inj (first.symm.trans last))
  · exact Finset.disjoint_left.mp (Y.free _ (A.tile_mem i _)) g
      (first.symm ▸ Y.inside (A.gate_mem i a))
  · exact Finset.disjoint_left.mp (Y.free _ (A.tile_mem i _)) h
      (last.symm ▸ Y.inside (A.gate_mem i b))
  · exact Finset.disjoint_left.mp (Y.disjoint_bodies A tile_ne) h g

theorem cap_between (i a b d) (hd : d = a ∨ d = b) :
    Disjoint (Y.cap A i d) (Y.betweenSet A i (A.pick i a) (A.pick i b)) := by
  apply Finset.disjoint_left.mpr
  intro v hv hw
  obtain ⟨hi,no⟩ := mem_sdiff.mp hw
  rcases mem_insert.mp hv with e | h
  · exact Finset.disjoint_left.mp (Y.inner_free A i) hi
      (e.symm ▸ Y.inside (A.gate_mem i d))
  · exact no (hd.elim (fun ed => mem_union_left _ (ed ▸ h))
      (fun ed => mem_union_right _ (ed ▸ h)))

theorem forward (i) {a b} (lt : a < b) :
    ∃ q : G.Walk (A.gate i a) (A.gate i b), q.IsPath ∧ gap * max sep w ≤ q.length ∧
      q.support.toFinset ⊆ insert (A.gate i a) (insert (A.gate i b) (Y.inner A i)) := by
  obtain ⟨p,hp,sp⟩ := Y.flank A i a
  obtain ⟨r,hr,sr⟩ := Y.end_flank A i b
  obtain ⟨q,hq,long,sq⟩ := Y.middle A i _ _ (A.spacing i a b lt)
  have h := bridge_three hp hq hr sp sq sr (Y.cap_between A i a b a (Or.inl rfl))
    (Y.cap_between A i a b b (Or.inr rfl)) (Y.caps_disjoint A i lt.ne)
  refine ⟨_,h.1,?_,h.2.trans ?_⟩
  · rw [Walk.length_append,Walk.length_append]
    omega
  · have incl := (subset_insert (A.gate i b) (Y.inner A i)).trans (subset_insert (A.gate i a) _)
    exact union_subset (union_subset
      (insert_subset (mem_insert_self _ _) ((Y.body_sub A i _).trans incl))
      (sdiff_subset.trans incl)) (insert_subset (mem_insert_of_mem (mem_insert_self _ _))
        ((Y.body_sub A i _).trans incl))

/-- The selected alternating chains supply all pairwise routes needed by
the three-contact detour theorem. -/
def cables : Cables G Z P A.gate (gap * max sep w) where
  body := Y.inner A
  apart := fun _ _ ne => Y.apart_inner A ne
  off := Y.inner_free A
  clean := Y.inner_clean A
  route := by
    intro i a b ne
    rcases lt_or_gt_of_ne ne with lt | lt
    · exact Y.forward A i lt
    · obtain ⟨q,hq,long,sub⟩ := Y.forward A i lt
      exact ⟨q.reverse,hq.reverse,by rwa [Walk.length_reverse],by
        rw [vertices_reverse,insert_comm]
        exact sub⟩

end Geometry
end LargeTransversals.Upper.Physical

end

end

section

noncomputable section

namespace LargeTransversals.Upper.Physical

open Finset
open SimpleGraph

variable {V : Type} [DecidableEq V] {G : SimpleGraph V}

variable [Fintype V]
  {F : Set (Finset V)} {D H W U Z P J : Finset V} {m s L b T r0 Δ σ : ℕ}
  {R : Search.Field G F D m s L} {A : LineFamily R b T} {C : Class A}
  {r B h n gap sep Λ : ℕ} {grp : V → Finset V}
  {X : Receivers C H r0 Δ} {Q : Greedy.Grid (Fin m × ℕ) V W U r Δ B}

/-!
# Quantitative closing estimate after a packing has been selected

This estimate applies to either a single fully disjoint terminal linkage
or to disjoint groups able to serve any three terminals individually.
-/

variable {e : Ear G D} {x : V} {ε c : ℝ}

/-- The cable produced from each chain has guaranteed length at least
gap times the larger of the mark separation and the length-class bound. -/
theorem collect_bound (cov : X.Cover W U Z P J σ) (clean : X.Clean Q P J)
    (pack : Greedy.Packing Q grp h n gap sep)
    (rail : Rail.Three ε c) (d : G.Walk x x) (cycle : d.IsCycle)
    (base : d.support.toFinset = D) (inside : D ∪ e.verts ⊆ Z) (dj : D ⊆ J)
    (attached : Attached e Z U grp h) :
    c * ((gap * max sep C.low : ℕ) : ℝ) * h ≤ (h : ℝ)^ε * circumference G J := by
  obtain ⟨back⟩ := attached pack.gate pack.gate_inj pack.gate_mem pack.cap
  exact ((clean.geometry cov).cables pack).bound back rail d cycle base dj cov.block inside cov.away

end LargeTransversals.Upper.Physical

end

end

section

noncomputable section

namespace LargeTransversals.Upper.Physical

open Finset
open SimpleGraph

variable {V : Type} [DecidableEq V] {G : SimpleGraph V}

variable [Fintype V]
  {F : Set (Finset V)} {D H W U Z P J : Finset V} {m s L b T r0 Δ σ : ℕ}
  {R : Search.Field G F D m s L} {A : LineFamily R b T} {C : Class A}
  {r B h n gap sep Λ : ℕ} {grp : V → Finset V}
  {X : Receivers C H r0 Δ} {Q : Greedy.Grid (Fin m × ℕ) V W U r Δ B}

/-! # The closing comparison for an arbitrary clean grid -/

variable {e : Ear G D} {x : V} {ε c : ℝ}

/-- The closing comparison uses the same three-contact construction for
the ordinary sample and the grouped sample. -/
theorem collect_grid_false (cov : X.Cover W U Z P J σ) (clean : X.Clean Q P J)
    (rail : Rail.Three ε c) (d : G.Walk x x) (cycle : d.IsCycle)
    (base : d.support.toFinset = D) (inside : D ∪ e.verts ⊆ Z) (dj : D ⊆ J)
    (attached : Attached e Z U grp h) (groups : ∀ y ∈ U, (grp y).card ≤ Λ)
    (classify : ∀ y ∈ U, ∀ z ∈ U, z ∈ grp y → grp y = grp z)
    (self : ∀ y ∈ U, y ∈ grp y)
    (sizes : Greedy.Sizes W.card U.card r Δ B Λ h n gap sep)
    (excess : (h : ℝ)^ε * circumference G J < c * ((gap * max sep C.low : ℕ) : ℝ) * h) :
    False := by
  obtain ⟨pack⟩ := Greedy.pack Q grp groups classify self sizes
  exact excess.not_ge (collect_bound cov clean pack rail d cycle base inside dj attached)

end LargeTransversals.Upper.Physical

end

end

section

noncomputable section

namespace LargeTransversals.Upper.Physical

open Finset
open SimpleGraph

variable {V : Type} [DecidableEq V] {G : SimpleGraph V}

variable [Fintype V]
  {F : Set (Finset V)} {D H W U Z P J : Finset V} {m s L b T r0 Δ σ : ℕ}
  {R : Search.Field G F D m s L} {A : LineFamily R b T} {C : Class A}
  {r B h n gap sep Λ : ℕ} {grp : V → Finset V}
  {X : Receivers C H r0 Δ} {Q : Greedy.Grid (Fin m × ℕ) V W U r Δ B}

/-!
# Collecting disjoint chains in a missed block

The same argument covers the individual and grouped attachments. Only the
geometric attachment condition and its cardinality bound differ.
-/

variable {e : Ear G D} {x : V} {c ε ρ η : ℝ} {k : ℕ}

/-- Quantitative closing alternative for a sample with many marks on
long receiving rows. -/
theorem collect_false (cov : X.Cover W U Z P J σ) (many : X.Many W)
    (rail : Rail.Three ε c) (d : G.Walk x x) (cycle : d.IsCycle)
    (base : d.support.toFinset = D) (inside : D ∪ e.verts ⊆ Z) (dj : D ⊆ J)
    (attached : Attached e Z U grp h) (groups : ∀ y ∈ U, (grp y).card ≤ Λ)
    (classify : ∀ y ∈ U, ∀ z ∈ U, z ∈ grp y → grp y = grp z)
    (self : ∀ y ∈ U, y ∈ grp y)
    (hr : 1000 ≤ r) (hρ : 100 ≤ ρ * (r : ℝ)) (hs : X.PanelRate W U r ρ)
    (heavy : W.card * Δ ≤ 2 * ∑ i ∈ (Table.rows X.E).filter
      (fun i => 2*r ≤ (X.marks W i).card), (X.marks W i).card)
    (small : 100 * dirt P.card (circumference G J) * r ≤ W.card * Δ)
    (sizes : Greedy.Sizes W.card U.card r Δ ⌊ρ*r/100⌋₊ Λ h n gap sep)
    (excess : (h : ℝ)^ε * circumference G J < c * ((gap * max sep C.low : ℕ) : ℝ) * h) :
    False := by
  obtain ⟨Q,clean⟩ := X.clean_grid cov many hr hρ hs heavy small
  exact collect_grid_false cov clean rail d cycle base inside dj attached
    groups classify self sizes excess

/-- A convenient version when the number of rows is small and the
same sample is used for several tile widths. -/
theorem collect_sampled_false (cov : X.Cover W U Z P J σ) (many : X.Many W)
    (rail : Rail.Three ε c) (d : G.Walk x x) (cycle : d.IsCycle)
    (base : d.support.toFinset = D) (inside : D ∪ e.verts ⊆ Z) (dj : D ⊆ J)
    (attached : Attached e Z U grp h) (groups : ∀ y ∈ U, (grp y).card ≤ Λ)
    (classify : ∀ y ∈ U, ∀ z ∈ U, z ∈ grp y → grp y = grp z)
    (self : ∀ y ∈ U, y ∈ grp y)
    (hr : 1000 ≤ r) (sampled : X.Sampled W U k ρ η) (scale : (k : ℝ)^η ≤ ρ * r)
    (few : 4 * (Table.rows X.E).card * r ≤ W.card * Δ)
    (small : 100 * dirt P.card (circumference G J) * r ≤ W.card * Δ)
    (sizes : Greedy.Sizes W.card U.card r Δ ⌊ρ*r/100⌋₊ Λ h n gap sep)
    (excess : (h : ℝ)^ε * circumference G J < c * ((gap * max sep C.low : ℕ) : ℝ) * h) :
    False := by
  have hρ : 100 ≤ ρ * (r : ℝ) := by
    have lower : (4 : ℝ) ≤ ⌊ρ * (r : ℝ) / 100⌋₊ := by exact_mod_cast sizes.samples
    have real := Nat.floor_le (show 0 ≤ ρ * (r : ℝ) / 100 from
      div_nonneg (mul_nonneg sampled.nonneg (by positivity)) (by norm_num))
    linarith only [lower,real]
  exact collect_false cov many rail d cycle base inside dj attached groups classify self
    hr hρ (sampled.scale r scale) (X.trivial_heavy many few) small sizes excess

end LargeTransversals.Upper.Physical

end

end
