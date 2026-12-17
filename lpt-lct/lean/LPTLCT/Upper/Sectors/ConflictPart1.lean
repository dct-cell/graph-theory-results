module

public import LPTLCT.Upper.Sectors.FreshPart1
public import LPTLCT.Upper.Sectors.ArrangePart1

@[expose] public section

section

noncomputable section

/-!
# Three independent direct connections between two groups

All coordinates refer to the search track. The intersection with the old
reservation can be a single exterior vertex of a stopped delivery.
-/

namespace LargeTransversals.Upper.Cube.Conflict
open SimpleGraph Finset Search

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} {P : Finset V} {σ : ℕ}
  {t : Track G P σ}

structure Three (q : Joint.Data t) where
  left : Fin 3 → ℕ
  right : Fin 3 → ℕ
  mask : Fin 3 → Forbid.Mask V
  valid : ∀ i, left i ∈ q.labels ∧ right i ∈ q.labels
  groupL : ∀ i j, q.group (left i) = q.group (left j)
  groupR : ∀ i j, q.group (right i) = q.group (right j)
  distinct : ∀ i j, q.group (left i) ≠ q.group (right j)
  injL : Function.Injective left
  injR : Function.Injective right
  test : ∀ i, Forbid.Test t.p (q.W (left i)) (q.W (right i)) (mask i) q.g q.g
  clear : ∀ i, Disjoint ((mask i).used t.p) q.D ∧ Disjoint (mask i).body q.fixed
  old : ∀ i, (((mask i).used t.p) ∩ q.wall).card ≤ 1
  separate : ∀ i j, i ≠ j → Disjoint ((mask i).used t.p) ((mask j).used t.p)
  avoid : ∀ i j, i ≠ j → Disjoint ((mask i).used t.p) (q.I (left j) ∪ q.I (right j))

def NoThree (q : Joint.Data t) : Prop := Three q → False

end LargeTransversals.Upper.Cube.Conflict

end

end

section

noncomputable section

/-!
# Private-search data still available after a restriction of the labels

A pair from one group can be tested in the frame of that group, since
the stationary endpoints, issuing windows, and time horizon agree. At a
positive level no exposed label has an original link of its own.
-/

namespace LargeTransversals.Upper.Cube.Conflict

open Finset SimpleGraph Search

variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
  {F : Set (Finset V)} {X : Finset V} {a : ArmParams}

def Same (z : Arms G F X 0 a) (M cap j : ℕ) (q : Joint.Data z.t.reverse) : Prop :=
  ∀ i ∈ q.labels, ∀ k ∈ q.labels, q.group i = q.group k →
    ∃ r : Private.Input z M cap j, i ∈ r.labels ∧ k ∈ r.labels ∧
      r.g = q.g ∧ r.wall ⊆ q.wall ∧ r.fixed ⊆ q.fixed ∧
      r.last i = q.last i ∧ r.last k = q.last k ∧
      r.frame.tail (z.t.p.length-i) = ∅ ∧ r.frame.tail (z.t.p.length-k) = ∅

end LargeTransversals.Upper.Cube.Conflict

end

end

section

noncomputable section

/-!
# Disjoint domains witnessing direct connections

Within each fixed pair of groups a domain can meet just one issuing
interval of either group. This follows separately from the two cuts.
-/

namespace LargeTransversals.Upper.Cube

open Finset SimpleGraph Search

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} {P : Finset V} {σ : ℕ}
  {t : Track G P σ} {q : Joint.Data t}

namespace Joint.Data

def restrict (q : Data t) (K : Finset ℕ) : Data t := {q with labels := K}

theorem Valid.restrict (v : q.Valid) {K : Finset ℕ} (sub : K ⊆ q.labels) :
    (q.restrict K).Valid where
  pos := v.pos
  miss := v.miss
  fixed_le := v.fixed_le
  blocks := v.blocks
  window i h := v.window i (sub h)
  disjoint i hi j hj := v.disjoint i (sub hi) j (sub hj)
  pins i hi := v.pins i (sub hi)
  separate i hi j hj := v.separate i (sub hi) j (sub hj)

theorem restrict_groups {K : Finset ℕ} (sub : K ⊆ q.labels) :
    (q.restrict K).groups ⊆ q.groups := image_subset_image sub

theorem restrict_total {K : Finset ℕ} (sub : K ⊆ q.labels) :
    (q.restrict K).total ≤ q.total :=
  sum_le_sum_of_subset (restrict_groups sub)

end Joint.Data

namespace Conflict

theorem NoThree.restrict (no : NoThree q) {K : Finset ℕ} (sub : K ⊆ q.labels) :
    NoThree (q.restrict K) := fun h => no
      ⟨h.left,h.right,h.mask,fun i => ⟨sub (h.valid i).1,sub (h.valid i).2⟩,
        h.groupL,h.groupR,h.distinct,h.injL,h.injR,h.test,h.clear,h.old,h.separate,h.avoid⟩

variable {i j i' j' a b : ℕ} {L R : Finset V}

/-- Only the connected part of the witness is needed here. -/
structure Domain (q : Joint.Data t) (i j : ℕ) where
  left : i ∈ q.labels
  right : j ∈ q.labels
  L : Finset V
  connected : ConnectedOn G L
  free : Disjoint L (q.before i j)
  hitsL : ¬ Disjoint L (q.I i)
  hitsR : ¬ Disjoint L (q.I j)
  mask : Forbid.Mask V
  test : Forbid.Test t.p (q.W i) (q.W j) mask q.g q.g
  sub : mask.used t.p ⊆ L

theorem clear_of_used {m : Forbid.Mask V}
    (free : Disjoint (m.used t.p) q.H) :
    Disjoint (m.used t.p) q.D ∧ Disjoint m.body q.fixed := by
  refine ⟨free.mono_right subset_union_right, Finset.disjoint_left.mpr ?_⟩
  intro x hx fixed
  exact Finset.disjoint_left.mp free
    (mem_union_right _ (mem_image_of_mem _ (mem_union_right _ hx)))
    (mem_union_left _ (mem_union_right _ (mem_image_of_mem _ fixed)))

theorem same_label (valid : q.Valid) (hi : i ∈ q.labels) (hj : j ∈ q.labels)
    (same : q.group i = q.group j) (conn : ConnectedOn G L)
    (free : Disjoint L (q.H ∪ q.cut (q.group i)))
    (li : ¬ Disjoint L (q.I i)) (lj : ¬ Disjoint L (q.I j)) : i = j := by
  obtain ⟨u,hu,ui⟩ := Finset.not_disjoint_iff.mp li
  obtain ⟨v,hv,vj⟩ := Finset.not_disjoint_iff.mp lj
  obtain ⟨p,hp⟩ := conn _ hu _ hv
  exact valid.separate i hi j hj same u ui v vj p (free.mono_left hp)

namespace Domain

variable (w : Domain q i j)
include w

theorem keyL : Disjoint w.L (q.H ∪ q.cut (q.group i)) :=
  w.free.mono_right subset_union_left

theorem keyR : Disjoint w.L (q.H ∪ q.cut (q.group j)) :=
  w.free.mono_right (union_subset (subset_union_left.trans subset_union_left) subset_union_right)

theorem common : Disjoint (w.mask.used t.p) q.H :=
  (w.keyL.mono_left w.sub).mono_right subset_union_left

theorem noOld : ((w.mask.used t.p) ∩ q.wall).card ≤ 1 := by
  have off : Disjoint (w.mask.used t.p) q.wall :=
    w.common.mono_right (subset_union_left.trans subset_union_left)
  rw [disjoint_iff_inter_eq_empty.mp off,card_empty]
  omega

theorem otherL (valid : q.Valid) (hi : i' ∈ q.labels) (g : q.group i = q.group i')
    (ne : i ≠ i') : Disjoint w.L (q.I i') := by
  by_contra ov
  exact ne (same_label valid w.left hi g w.connected w.keyL w.hitsL ov)

theorem otherR (valid : q.Valid) (hj : j' ∈ q.labels) (g : q.group j = q.group j')
    (ne : j ≠ j') : Disjoint w.L (q.I j') := by
  by_contra ov
  exact ne (same_label valid w.right hj g w.connected w.keyR w.hitsR ov)

theorem apart (valid : q.Valid) (w' : Domain q i' j')
    (g : q.group i = q.group i') (ne : i ≠ i') : Disjoint w.L w'.L := by
  by_contra meet
  have free := w'.keyL
  rw [← g] at free
  exact ne (same_label valid w.left w'.left g (w.connected.union w'.connected meet)
    (Finset.disjoint_union_left.mpr ⟨w.keyL,free⟩)
    (fun h => w.hitsL (h.mono_left subset_union_left))
    (fun h => w'.hitsL (h.mono_left subset_union_right)))

end Domain

theorem no_domains (valid : q.Valid) (no : NoThree q)
    (left right : Fin 3 → ℕ) (il : Function.Injective left) (ir : Function.Injective right)
    (gl : ∀ i, q.group (left i) = a) (gr : ∀ i, q.group (right i) = b) (ab : a ≠ b)
    (w : ∀ i, Domain q (left i) (right i)) : False := by
  have first (i j : Fin 3) := (gl i).trans (gl j).symm
  have second (i j : Fin 3) := (gr i).trans (gr j).symm
  refine no ⟨left,right,fun i => (w i).mask,fun i => ⟨(w i).left,(w i).right⟩,
    first,second,fun i j e => ab ((gl i).symm.trans (e.trans (gr j))),il,ir,
    fun i => (w i).test,fun i => clear_of_used (w i).common,fun i => (w i).noOld,?_,?_⟩
  · intro i j ne
    exact ((w i).apart valid (w j) (first i j) (il.ne ne)).mono (w i).sub (w j).sub
  · intro i j ne
    exact (Finset.disjoint_union_right.mpr
      ⟨(w i).otherL valid (w j).left (first i j) (il.ne ne),
       (w i).otherR valid (w j).right (second i j) (ir.ne ne)⟩).mono_left (w i).sub

end Conflict
end LargeTransversals.Upper.Cube

end

end

section

noncomputable section

/-!
# Terminal encounters off the track

Every required point, except for the common stopped vertex, comes from
one of the two actual layers. In particular the previous reservation can
intersect the test only at that single point.
-/

namespace LargeTransversals.Upper.Cube.Conflict
open Finset SimpleGraph Search Grow Forbid Fresh

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} {P : Finset V} {σ : ℕ}
  {t : Track G P σ} {q : Joint.Data t} {front : Finset V}
  {A : State (cfg q front)} {i j k d : ℕ} {v x : V}

/-- A possible collision with a previous reservation. -/
structure StopTest (q : Joint.Data t) (i j : ℕ) (v : V) (m : Mask V) : Prop where
  off : v ∉ P
  miss : v ∉ q.D
  test : Forbid.Test t.p (q.W i) (q.W j) m q.g q.g
  away : ∀ x ∈ m.used t.p, x ∉ q.H ∨ x = v

namespace StopTest
variable {m : Mask V} (s : StopTest q i j v m)
include s

theorem body {p : ℕ} (hp : p ∈ m.body) : t.p.getVert p ∉ q.H :=
  (s.away _ (mem_union_right _ (mem_image_of_mem _ (mem_union_right _ hp)))).resolve_right
    (fun e => s.off (e ▸ t.mem p))

theorem clear :
    Disjoint (m.used t.p) q.D ∧ Disjoint m.body q.fixed := by
  constructor
  · refine Finset.disjoint_left.mpr ?_
    intro x hx hd
    exact (s.away x hx).elim (fun h => h (mem_union_right _ hd))
      (fun e => s.miss (e ▸ hd))
  · exact Finset.disjoint_left.mpr fun _ hp fixed =>
      s.body hp (mem_union_left _ (mem_union_right _ (mem_image_of_mem _ fixed)))

theorem old : (m.used t.p ∩ q.wall).card ≤ 1 := by
  have sub : m.used t.p ∩ q.wall ⊆ {v} := by
    intro u hu
    obtain ⟨hm,hw⟩ := mem_inter.mp hu
    exact mem_singleton.mpr ((s.away _ hm).resolve_left fun h =>
      h (mem_union_left _ (mem_union_left _ hw)))
  exact (card_le_card sub).trans (card_singleton _).le

theorem swap : StopTest q j i v m := ⟨s.off,s.miss,s.test.swap,s.away⟩

end StopTest

/-- The separation and transmission data needed for any exterior test. -/
structure Snapshot (q : Joint.Data t) (front : Finset V) (A : State (cfg q front))
    (d : ℕ) : Prop where
  valid : q.Valid
  terrain : Terrain (cfg q front) (barriers q front) q.W q.g
  record : A.Recorded
  early : d < q.g

def witness (A : State (cfg q front)) (i j : ℕ) (v : V) : Mask V :=
  A.paired i j (pointMask ∅ {v})

namespace Snapshot

variable (s : Snapshot q front A d)

theorem in_witness :
    x ∈ (witness A i j v).used t.p ↔
      x ∈ (A.layer i).used t.p ∨ x ∈ (A.layer j).used t.p ∨ x = v := by
  simp only [witness,State.paired,pointMask,State.layer,Mask.used,union_empty,
    image_union,mem_union,mem_singleton]
  tauto

include s

theorem owner (hi : v ∈ Count.off A i d) : i ∈ q.labels := by
  obtain ⟨_,_,_,e⟩ := Count.mem_off.mp hi
  exact e.label s.record

omit s in
theorem stop_site (hi : v ∈ Count.off A i d) : v ∈ stop q front ∧ v ∉ P ∧ v ∉ q.D := by
  obtain ⟨h,np,_,e⟩ := Count.mem_off.mp hi
  exact ⟨h,np,e.2.2.2.2.1⟩

theorem head (hi : v ∈ Count.off A i d) : ∃ b H, A.AtHead i v b H := by
  obtain ⟨st,_,u,e⟩ := Count.mem_off.mp hi
  have early : A.send u < (cfg q front).T := e.2.2.1.trans_lt s.early
  obtain ⟨H,ready⟩ := e.tight.head s.terrain.toSetup s.record early
    (fun m _ => ((s.record.valid _ m).2.1 st).elim)
  exact ⟨_,H,ready⟩

theorem node (mem : x ∈ (A.layer i).used t.p) :
    x ∉ stop q front ∧ x ∉ q.D := by
  rcases mem_union.mp mem with outside | on
  · have valid := s.record.valid _ (State.mem_exterior.mp outside).1
    exact ⟨valid.2.1,valid.2.2.1.1⟩
  obtain ⟨p,hp,rfl⟩ := mem_image.mp on
  refine ⟨?_,Finset.disjoint_left.mp s.valid.miss (t.mem p)⟩
  rcases mem_union.mp hp with st | zone
  · exact (s.record.issuer st).2
  exact (s.record.regular_zone s.terrain zone).2.1

theorem avoids (mem : x ∈ (A.layer i).used t.p) : x ∉ q.H := by
  intro old
  rcases mem_union.mp old with wall | cycle
  · exact (s.node mem).1 (mem_union_left _ (mem_union_left _ wall))
  exact (s.node mem).2 cycle

theorem stop_test (hi : v ∈ Count.off A i d) (hj : v ∈ Count.off A j d) (ne : i ≠ j) :
    StopTest q i j v (witness A i j v) := by
  obtain ⟨_,np,miss⟩ := stop_site hi
  obtain ⟨_,a,ea⟩ := s.head hi
  obtain ⟨_,b,eb⟩ := s.head hj
  let delta : Mask V := pointMask ∅ {v}
  have good : delta.Valid t.p (q.W i) (q.W j) := by
    refine ⟨s.terrain.bounds _ ea.label,s.terrain.bounds _ eb.label,
      fun _ => s.terrain.distinct ea.label eb.label ne,fun _ h => (notMem_empty _ h).elim,
      Subset.refl _,fun _ h => (notMem_empty _ h).elim,?_⟩
    intro x hx mem
    obtain rfl := mem_singleton.mp hx
    exact np (t.verts.le (List.mem_toFinset.mpr mem))
  refine ⟨np,miss,⟨s.record.paired_valid s.terrain ea.label eb.label ne good,Or.inl ?_⟩,?_⟩
  · exact .meet a b (ea.bounded_pair s.record s.terrain (Or.inl rfl) delta)
      (eb.bounded_pair s.record s.terrain (Or.inr rfl) delta)
      (mem_union_right _ (mem_singleton_self _)) ea.free eb.free
      (ea.apart eb s.record s.terrain ne)
  · intro x hx
    exact (in_witness.mp hx).elim (fun g => Or.inl (s.avoids g))
      (fun g => g.imp_left (fun k => s.avoids k))

end Snapshot
end LargeTransversals.Upper.Cube.Conflict

end

end

section

noncomputable section

/-!
# Extracting a three-way obstruction from stopped offers

The terminal is never assigned. Consequently the only common vertex of
two independent encounters could be the stopped vertex itself. Requiring
distinct vertices in the matching rules out that final possibility.
-/

namespace LargeTransversals.Upper.Cube.Conflict
open Finset SimpleGraph Search Grow Fresh

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} {P : Finset V} {σ : ℕ}
  {t : Track G P σ} {q : Joint.Data t} {front : Finset V}
  {A : State (cfg q front)} {i j k l d : ℕ} {v x y : V}

namespace Snapshot

variable (s : Snapshot q front A d)
include s

theorem core : Count.Core (cfg q front) (barriers q front) q.W q.g where
  toTerrain := s.terrain
  forward _ _ := Nat.lt_succ_self _
  separation := s.valid.disjoint
  prefixStop i hi p a b := by
    have eq : p = i := le_antisymm (Nat.le_of_lt_succ b) a
    subst p
    exact mem_union_left _ (mem_union_left _ (mem_union_right _
      (mem_image_of_mem _ (s.valid.pins i hi (by simp)))))

theorem in_area (hi : i ∈ q.labels) (mem : x ∈ (A.layer i).used t.p) :
    x ∈ Count.area A q.W i := by
  rcases mem_union.mp mem with ext | atPoint
  · exact Count.area_of_outside ext
  obtain ⟨p,hp,rfl⟩ := mem_image.mp atPoint
  rcases mem_union.mp hp with start | zone
  · have bound := (s.record.on_start s.terrain hi start).1
    exact Count.area_of_start (t.mem_span.mpr
      ⟨p,(Nat.le_succ i).trans bound.1,bound.2,rfl⟩)
  obtain ⟨slot,tag⟩ := State.mem_zone.mp zone
  exact Count.area_of_range tag (s.record.regular_zone s.terrain zone).1

theorem disjoint (hi : i ∈ q.labels) (hj : j ∈ q.labels) (ne : i ≠ j) :
    Disjoint ((A.layer i).used t.p) ((A.layer j).used t.p) :=
  (s.core.separate s.record hi hj ne).mono
    (fun _ h => s.in_area hi h) (fun _ h => s.in_area hj h)

theorem avoids_issuer (hi : i ∈ q.labels) (hj : j ∈ q.labels) (ne : i ≠ j) :
    Disjoint ((A.layer i).used t.p) (q.I j) := by
  apply (s.core.separate s.record hi hj ne).mono (fun _ h => s.in_area hi h)
  intro u hu
  obtain ⟨r,a,b,rfl⟩ := t.mem_span.mp hu
  exact Count.area_of_start (t.mem_span.mpr ⟨r,(Nat.le_succ j).trans a,b,rfl⟩)

theorem avoid_test (hi : v ∈ Count.off A i d) (hj : v ∈ Count.off A j d)
    (hk : k ∈ q.labels) (ni : i ≠ k) (nj : j ≠ k) :
    Disjoint ((witness A i j v).used t.p) (q.I k) := by
  apply Finset.disjoint_left.mpr
  intro u hm hu
  rcases in_witness.mp hm with l | r | rfl
  · exact Finset.disjoint_left.mp (s.avoids_issuer (s.owner hi) hk ni) l hu
  · exact Finset.disjoint_left.mp (s.avoids_issuer (s.owner hj) hk nj) r hu
  exact (stop_site hi).2.1 (t.span_subset _ _ hu)

theorem independent (hi : v ∈ Count.off A i d) (hj : v ∈ Count.off A j d)
    (hk : x ∈ Count.off A k d) (hl : x ∈ Count.off A l d)
    (different : v ≠ x) (ik : i ≠ k) (il : i ≠ l) (jk : j ≠ k) (jl : j ≠ l) :
    Disjoint ((witness A i j v).used t.p) ((witness A k l x).used t.p) := by
  apply Finset.disjoint_left.mpr
  intro u h m
  rcases in_witness.mp h with a | a | uv <;> rcases in_witness.mp m with b | b | ux
  · exact Finset.disjoint_left.mp (s.disjoint (s.owner hi) (s.owner hk) ik) a b
  · exact Finset.disjoint_left.mp (s.disjoint (s.owner hi) (s.owner hl) il) a b
  · exact (s.node a).1 (ux.symm ▸ (stop_site hk).1)
  · exact Finset.disjoint_left.mp (s.disjoint (s.owner hj) (s.owner hk) jk) a b
  · exact Finset.disjoint_left.mp (s.disjoint (s.owner hj) (s.owner hl) jl) a b
  · exact (s.node a).1 (ux.symm ▸ (stop_site hk).1)
  · exact (s.node b).1 (uv.symm ▸ (stop_site hi).1)
  · exact (s.node b).1 (uv.symm ▸ (stop_site hi).1)
  exact different (uv.symm.trans ux)

theorem no_matching (no : NoThree q) :
    Bisect.NoMatching (fun x i => x ∈ Count.off A i d) q.group 3 := by
  intro a b ab x i j hx hi hj pair
  have left (k) := (pair k).1
  have right (k) := (pair k).2.1
  have li (k) := s.owner (left k)
  have rj (k) := s.owner (right k)
  have gi (k l) := (pair k).2.2.1.trans (pair l).2.2.1.symm
  have gj (k l) := (pair k).2.2.2.trans (pair l).2.2.2.symm
  have sep (k l) : q.group (i k) ≠ q.group (j l) :=
    fun h => ab ((pair k).2.2.1.symm.trans (h.trans (pair l).2.2.2))
  have diff (k l) : i k ≠ j l := fun e => sep k l (congrArg _ e)
  have event (k) := s.stop_test (left k) (right k) (diff k k)
  refine no ⟨i,j,fun k => witness A (i k) (j k) (x k),
    fun k => ⟨li k,rj k⟩,gi,gj,sep,hi,hj,fun k => (event k).test,
    fun k => (event k).clear,fun k => (event k).old,?_,?_⟩
  · intro k l ne
    exact s.independent (left k) (right k) (left l) (right l) (hx.ne ne)
      (hi.ne ne) (diff k l) (diff l k).symm (hj.ne ne)
  · intro k l ne
    exact Finset.disjoint_union_right.mpr
      ⟨s.avoid_test (left k) (right k) (li l) (hi.ne ne) (diff l k).symm,
       s.avoid_test (left k) (right k) (rj l) (diff k l) (hj.ne ne)⟩

end Snapshot
end LargeTransversals.Upper.Cube.Conflict

end

end

section

noncomputable section

/-!
# A single group cannot meet at an exterior stop

The stop may be on the old wall. Add the stop to the exceptional set
before invoking the tower realization. The selected ancestors then avoid
it. The remainder of the direct history and all its rail positions are
clear of every reserved point.
-/

namespace LargeTransversals.Upper.Cube
open SimpleGraph Finset Search Search.Splice Search.Pattern Search.Forbid Search.Inherit

variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
  {F : Set (Finset V)} {X : Finset V} {a : ArmParams}
  {z : Arms G F X 0 a} {M cap j : ℕ}
  {x y : ℕ} {K : Mask V} {v : V}

namespace Private.Input

variable {r : Input z M cap j} {E coords : Finset ℕ} {sel : Finset Band}
  {pos : Fin 2 → ℕ} {H : Finset V} {u w : V ⊕ ℕ}
  {p : (Over G).Walk u u} {q : (Over G).Walk w w}

theorem stop_guard (hx : x ∈ r.labels) (hy : y ∈ r.labels)
    (off : v ∉ z.P) (include_v : v ∈ H)
    (valid : K.Valid z.t.reverse.p (r.W x) (r.W y))
    (clear : ∀ s ∈ K.used z.t.reverse.p, s ∉ r.wall ∨ s = v) :
    Guard z.t.reverse (region r.frame H)
      (fun i => z.t.reverse.p.getVert i ∈ r.frame.reserve) (r.W x) (r.W y) K := by
  refine ⟨fun _ h m => r.free_at hx h (mem_sdiff.mp m).1,
    fun _ h m => r.free_at hy h (mem_sdiff.mp m).1,?_,?_⟩
  · apply Finset.disjoint_left.mpr
    intro s hs m
    have sub : K.critical z.t.reverse.p ⊆ K.used z.t.reverse.p :=
      union_subset_union (Subset.refl _) (image_mono _ (valid.inside.trans subset_union_right))
    obtain ⟨old,notE⟩ := mem_sdiff.mp m
    rcases clear s (sub hs) with no | eq
    · exact no (r.reserved old)
    exact notE (eq.symm ▸ include_v)
  · intro i hi
    rcases Mask.mem_track.mp hi with h | h | h
    · exact r.free_at hx h
    · exact r.free_at hy h
    have use : z.t.reverse.p.getVert i ∈ K.used z.t.reverse.p :=
      mem_union_right _ (mem_image_of_mem _ (mem_union_right _ h))
    have avoid := (clear _ use).resolve_right (fun eq => off (eq ▸ z.t.reverse.mem i))
    exact fun m => avoid (r.reserved m)

theorem stop_test (r : Input z M cap j) (hx : x ∈ r.labels) (hy : y ∈ r.labels)
    (lt : x < y) (v : V) :
    ∃ (pos : Fin 2 → ℕ) (H : Finset V), v ∈ H ∧ Direct.Pos pos x y ∧
      Inherit.Test z.t z.d.length r.frame (fun i => Pattern.flip true z.t.p.length (pos i))
        (flipSites true z.t.p.length (pair x y)) H := by
  obtain ⟨pos,order,req⟩ := r.pair_test hx hy lt
  let base := edgeSet z.t (flipSites true z.t.p.length (pair x y))
  have size : base.card ≤ 4 := by
    refine (edgeSet_card_le _ _).trans ?_
    rw [flip_length]
    change 2 * 2 ≤ 4
    decide
  refine ⟨pos,insert v base,mem_insert_self _ _,order,?_⟩
  exact ⟨req.arity,req.roots,req.order,req.layout,req.exposed,req.small,req.narrow,
    (card_insert_le _ _).trans (by omega),fun c hc =>
      ⟨mem_insert_of_mem (req.cover c hc).1,mem_insert_of_mem (req.cover c hc).2⟩⟩

theorem stop_loaded
    (trial : Trial z M cap r.frame (fun i => Pattern.flip true z.t.p.length (pos i))
      (flipSites true z.t.p.length (pair x y)) H coords sel p)
    (hx : x ∈ r.labels) (hy : y ∈ r.labels) (lt : x < y)
    (order : Direct.Pos pos x y)
    (tailx : r.frame.tail (z.t.p.length-x) = ∅) (taily : r.frame.tail (z.t.p.length-y) = ∅)
    (valid : K.Valid z.t.reverse.p (r.W x) (r.W y))
    (miss : Disjoint (K.used z.t.reverse.p) z.d.support.toFinset)
    (pins : Disjoint K.body r.fixed)
    (guard : Guard z.t.reverse (region r.frame H)
      (fun i => z.t.reverse.p.getVert i ∈ r.frame.reserve) (r.W x) (r.W y) K) :
    Loaded z.t.reverse (r.W x) (r.W y) K r.g r.g (x+1) (y+1) 1 p := by
  have lay := r.layout hx hy lt
  have ix := (r.window x hx).1
  have iy := (r.window y hy).1
  have sep := r.disjoint x hx y hy lt
  have lx := r.eligible hx
  have ly := r.eligible hy
  have tm := r.time
  have surplus := r.gain
  refine ⟨trial.cycle,?_,Or.inl rfl,Or.inl rfl,?_,?_,?_,?_,?_,?_⟩
  · have e := trial.oriented_gain lay
    rw [pair_loss] at e
    have twice : 12*M*cap = 2*(6*M*cap) := by ring
    omega
  · exact trial.oriented_current (show 0 < 12 by decide)
      (pair_port.mpr (Or.inl ⟨rfl,Or.inl rfl⟩))
  · exact trial.oriented_current (show 0 < 12 by decide)
      (pair_port.mpr (Or.inl ⟨rfl,Or.inr rfl⟩))
  · intro k lo hi
    change x+1 ≤ k at lo
    change k < r.last x at hi
    have bd := hi.trans_le (r.window x hx).2.1
    rw [edge_eq_railEdge]
    exact trial.oriented_rails bd (pair_keep (by omega) (by omega))
      (r.off_edge trial.sites bd (r.free_at hx ⟨lo,hi.le⟩))
  · intro k lo hi
    change y+1 ≤ k at lo
    change k < r.last y at hi
    have bd := hi.trans_le (r.window y hy).2.1
    rw [edge_eq_railEdge]
    exact trial.oriented_rails bd (pair_keep (by omega) (by omega))
      (r.off_edge trial.sites bd (r.free_at hy ⟨lo,hi.le⟩))
  · intro k hm
    have bd := (valid.regular _ hm).1
    rw [show z.t.reverse.p.length = z.t.p.length from Walk.length_reverse _] at bd
    exact trial.oriented_sound lay bd
      (r.pair_clear hx hy (Finset.disjoint_left.mp pins hm))
      (r.reflected (guard.free k (Mask.mem_track.mpr (Or.inr (Or.inr hm)))) trial.sites)
  · intro s hs mem
    have off : s ∉ z.P := fun a => valid.external _ hs
      (List.mem_toFinset.mp (z.t.reverse.verts.ge a))
    rcases trial.outside _ off mem with cycle | ⟨i,h⟩ | old
    · exact Finset.disjoint_left.mp miss (mem_union_left _ hs) (List.mem_toFinset.mpr cycle)
    · change s ∈ r.frame.tail (z.t.p.length - pos i) at h
      rcases order.either i with e | e
      · rw [e,tailx] at h
        exact notMem_empty _ h
      · rw [e,taily] at h
        exact notMem_empty _ h
    · exact Finset.disjoint_left.mp guard.clean (mem_union_left _ hs) old

theorem stopped (r : Input z M cap j)
    (hx : x ∈ r.labels) (hy : y ∈ r.labels) (lt : x < y)
    (tailx : r.frame.tail (z.t.p.length-x) = ∅) (taily : r.frame.tail (z.t.p.length-y) = ∅)
    (test : Forbid.Test z.t.reverse.p (r.W x) (r.W y) K r.g r.g)
    (miss : Disjoint (K.used z.t.reverse.p) z.d.support.toFinset)
    (pins : Disjoint K.body r.fixed)
    (off : v ∉ z.P) (clear : ∀ s ∈ K.used z.t.reverse.p, s ∉ r.wall ∨ s = v) : False := by
  obtain ⟨pos,H,include_v,order,req⟩ := r.stop_test hx hy lt v
  obtain ⟨_,_,provide⟩ := r.tree
  obtain ⟨sel,u,p,trial⟩ := provide req
  have g := stop_guard hx hy off include_v test.valid clear
  have load := stop_loaded trial hx hy lt order tailx taily test.valid miss pins g
  obtain ⟨sites,w,q,act⟩ := test.apply_direct load
  have save := act.saved g (by decide) (by decide) (r.eligible hx) (r.eligible hy) r.time
  apply trial.oriented_exclude (r.layout hx hy lt) (spent := 6*cap) (q := q)
  · have h := r.gain
    have gap := r.time
    rw [pair_loss]
    omega
  apply After.ofOriented true save.cycle _ _ _ _ _ trial.sites.bound _ save.cost
  · exact ⟨save.fixed 0 (Or.inl rfl) _ trial.oriented_ends.1 (Sym2.mem_iff.mpr (Or.inr rfl)),
      save.fixed 0 (Or.inl rfl) _ trial.oriented_ends.2 (Sym2.mem_iff.mpr (Or.inr rfl))⟩
  · intro m mem
    obtain ⟨ne,old⟩ := act.markers _ mem
    by_cases e : m = 0
    · exact Or.inl e
    refine Or.inr ⟨?_,old⟩
    by_contra! le
    obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero e
    obtain ⟨k,h⟩ := trial.oriented_markers (show i < 12 by omega) old
    have := pair_port.mp h
    omega
  · exact fun k hk => save.fixed k (Or.inr (by omega))
  · intro i hi h
    exact save.sound i (hi.trans_eq (Walk.length_reverse _).symm) h
  · intro b hb i hi low high
    exact save.intact i (hi.trans_eq (Walk.length_reverse _).symm)
      (r.on_edge trial.sites hb hi low high)
  · exact fun w hw => save.clear w hw

end Private.Input

namespace Conflict

variable {q : Joint.Data z.t.reverse}

theorem Same.restrict (h : Same z M cap j q) {L : Finset ℕ} (sub : L ⊆ q.labels) :
    Same z M cap j (q.restrict L) := fun i hi k hk => h i (sub hi) k (sub hk)

theorem Same.equal (h : Same z M cap j q) (D : q.D = z.d.support.toFinset)
    (hx : x ∈ q.labels) (hy : y ∈ q.labels) (g : q.group x = q.group y)
    (s : StopTest q x y v K) : x = y := by
  obtain ⟨r,rx,ry,rg,w,f,lx,ly,tx,ty⟩ := h x hx y hy g
  have wx : r.W x = q.W x := by simp [Private.Input.W,Joint.Data.W,lx]
  have wy : r.W y = q.W y := by simp [Private.Input.W,Joint.Data.W,ly]
  have test := s.test
  rw [← wx,← wy,← rg] at test
  have miss := s.clear.1
  rw [D] at miss
  have pins := s.clear.2.mono_right f
  have clear : ∀ u ∈ K.used z.t.reverse.p, u ∉ r.wall ∨ u = v := by
    intro u hu
    rcases s.away u hu with free | same
    · exact Or.inl fun m => free (mem_union_left _ (mem_union_left _ (w m)))
    exact Or.inr same
  rcases lt_trichotomy x y with lt | eq | gt
  · exact (r.stopped rx ry lt tx ty test miss pins s.off clear).elim
  · exact eq
  exact (r.stopped ry rx gt ty tx test.swap miss pins s.off clear).elim

end Conflict
end LargeTransversals.Upper.Cube

end

end

section

noncomputable section

/-!
# Deleting at most four labels per pair of groups

Choose a maximal matching of pairs admitting a direct connection in a
surviving component. It has at most two edges, since three matching edges
supply three independent tests, with no common vertices.
-/

namespace LargeTransversals.Upper.Cube.Conflict
open Finset SimpleGraph Search

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} {P : Finset V} {σ : ℕ}
  {t : Track G P σ} {q : Joint.Data t}

def Pair (q : Joint.Data t) (a b : ℕ) (e : ℕ × ℕ) : Prop :=
  q.group e.1 = a ∧ q.group e.2 = b ∧ Nonempty (Domain q e.1 e.2)

def Matching (R : Finset (ℕ × ℕ)) : Prop :=
  Set.InjOn Prod.fst (R : Set (ℕ × ℕ)) ∧ Set.InjOn Prod.snd (R : Set (ℕ × ℕ))

theorem matching_size (valid : q.Valid) (no : NoThree q)
    {a b : ℕ} {R : Finset (ℕ × ℕ)} (diff : a ≠ b)
    (all : ∀ e ∈ R, Pair q a b e) (inj : Matching R) : R.card ≤ 2 := by
  by_contra! lt
  obtain ⟨x⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin 3) ≤ Fintype.card R by rw [Fintype.card_fin,Fintype.card_coe];omega)
  have pair (k : Fin 3) := all (x k).val (x k).property
  exact no_domains valid no (fun i => (x i).val.1) (fun i => (x i).val.2)
    (fun i j e => x.injective (Subtype.ext (inj.1 (x i).property (x j).property e)))
    (fun i j e => x.injective (Subtype.ext (inj.2 (x i).property (x j).property e)))
    (fun k => (pair k).1) (fun k => (pair k).2.1) diff
    (fun k => Classical.choice (pair k).2.2)

theorem cover_pair (valid : q.Valid) (no : NoThree q) (a b : ℕ) :
    ∃ cut : Finset ℕ, cut.card ≤ 4 ∧
      ∀ i j, q.group i = a → q.group j = b → a ≠ b →
        Domain q i j → i ∈ cut ∨ j ∈ cut := by
  classical
  by_cases diff : a = b
  · exact ⟨∅,by simp,fun _ _ _ _ ne => (ne diff).elim⟩
  let E := (q.labels ×ˢ q.labels).filter (Pair q a b)
  let family := E.powerset.filter Matching
  have ne : family.Nonempty :=
    ⟨∅,mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),by simp [Matching]⟩⟩
  obtain ⟨R,mem,best⟩ := family.exists_max_image card ne
  obtain ⟨sub,inj⟩ := mem_filter.mp mem
  have subset := mem_powerset.mp sub
  have bound := matching_size valid no diff
    (fun e he => (mem_filter.mp (subset he)).2) inj
  refine ⟨R.image Prod.fst ∪ R.image Prod.snd,
    (card_union_le _ _).trans (Nat.add_le_add (card_image_le.trans bound)
      (card_image_le.trans bound)),?_⟩
  intro i j gi gj _ w
  by_contra! out
  have li : i ∉ R.image Prod.fst := fun m => out.1 (mem_union_left _ m)
  have rj : j ∉ R.image Prod.snd := fun m => out.2 (mem_union_right _ m)
  have new : (i,j) ∉ R := fun h => li (mem_image_of_mem _ h)
  have ok : Matching (insert (i,j) R) := by
    rw [Matching,coe_insert,Set.injOn_insert new,Set.injOn_insert new]
    exact ⟨⟨inj.1,fun h => li (mem_image.mpr h)⟩,⟨inj.2,fun h => rj (mem_image.mpr h)⟩⟩
  have edge : (i,j) ∈ E :=
    mem_filter.mpr ⟨mem_product.mpr ⟨w.left,w.right⟩,gi,gj,⟨w⟩⟩
  have le := best (insert (i,j) R)
    (mem_filter.mpr ⟨mem_powerset.mpr (insert_subset edge subset),ok⟩)
  rw [card_insert_of_notMem new] at le
  omega

theorem prune (q : Joint.Data t) (valid : q.Valid) (no : NoThree q) :
    ∃ K ⊆ q.labels, (q.labels \ K).card ≤ 4*q.groups.card^2 ∧
      (q.restrict K).NoDirect := by
  choose block small cover using cover_pair valid no
  let cut := (q.groups ×ˢ q.groups).biUnion fun p => block p.1 p.2
  have count : cut.card ≤ 4*q.groups.card^2 := by
    refine (card_biUnion_le_card_mul (q.groups ×ˢ q.groups)
      (fun p => block p.1 p.2) 4 (fun _ _ => small _ _)).trans ?_
    rw [card_product,pow_two,Nat.mul_comm]
  refine ⟨q.labels \ cut,sdiff_subset,?_,?_⟩
  · apply le_trans _ count
    apply card_le_card
    intro i hi
    obtain ⟨h,ne⟩ := mem_sdiff.mp hi
    exact by_contra fun out => ne (mem_sdiff.mpr ⟨h,out⟩)
  intro i hi j hj diff L region left right m test used
  obtain ⟨li,clear⟩ := mem_sdiff.mp (show i ∈ q.labels \ cut from hi)
  obtain ⟨rj,free⟩ := mem_sdiff.mp (show j ∈ q.labels \ cut from hj)
  have w : Domain q i j := ⟨li,rj,L,region.connected,region.free,left,right,m,test,used⟩
  have both : (q.group i,q.group j) ∈ q.groups ×ˢ q.groups :=
    mem_product.mpr ⟨mem_image_of_mem _ li,mem_image_of_mem _ rj⟩
  rcases cover (q.group i) (q.group j) i j rfl rfl diff w with h | h
  · exact clear (mem_biUnion.mpr ⟨_,both,h⟩)
  exact free (mem_biUnion.mpr ⟨_,both,h⟩)

end LargeTransversals.Upper.Cube.Conflict

end

end

section

noncomputable section

/-! # The bounded matching property of the physical exterior table -/

namespace LargeTransversals.Upper.Cube.Conflict
open Finset SimpleGraph Search Grow

variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
  {F : Set (Finset V)} {X : Finset V} {a : ArmParams}
  {z : Arms G F X 0 a} {M cap j : ℕ}
  {q : Joint.Data z.t.reverse} {front : Finset V}

theorem same_control (r : Fresh.Run q front) (same : Same z M cap j q)
    (cyc : q.D = z.d.support.toFinset) (no : NoThree q) :
    Bisect.Controlled (fun v i => v ∈ Count.off r.A i r.d) q.group 3 := by
  have s : Snapshot q front r.A r.d :=
    ⟨r.valid,r.terrain,r.done.toRecorded,r.dd⟩
  refine ⟨?_,s.no_matching no⟩
  intro v i k hi hk eq
  by_contra ne
  exact ne (same.equal cyc (s.owner hi) (s.owner hk) eq (s.stop_test hi hk ne))

/-- The matching and group names are read in the order of the physical
track. A pair of reflected coordinates is equal only for equal labels. -/
theorem controlled (r : Fresh.Run q front) (same : Same z M cap j q)
    (cyc : q.D = z.d.support.toFinset) (no : NoThree q) :
    Bisect.Controlled (fun v i => (i,v) ∈ r.O) (Fresh.group q) 3 := by
  let N := z.t.reverse.p.length
  have ctrl := same_control r same cyc no
  have reflect {x y : ℕ} {a b : V} (hx : (x,a) ∈ r.O) (hy : (y,b) ∈ r.O)
      (h : N - x = N - y) : x = y := by
    have ax : x ≤ N := ((Fresh.mem_labels r.valid).mp (r.mem_O.mp hx).1).1
    have by' : y ≤ N := ((Fresh.mem_labels r.valid).mp (r.mem_O.mp hy).1).1
    omega
  refine ⟨?_,?_⟩
  · intro v i k hi hk eq
    exact reflect hi hk (ctrl.same _ _ _ (r.mem_O.mp hi).2 (r.mem_O.mp hk).2 eq)
  · intro x y diff v left right hv hl hr hit
    refine ctrl.small x y diff v (fun i => N-left i) (fun i => N-right i) hv ?_ ?_ ?_
    · exact fun i j e => hl (reflect (hit i).1 (hit j).1 e)
    · exact fun i j e => hr (reflect (hit i).2.1 (hit j).2.1 e)
    · exact fun i => ⟨(r.mem_O.mp (hit i).1).2,(r.mem_O.mp (hit i).2.1).2,(hit i).2.2⟩

end LargeTransversals.Upper.Cube.Conflict

end

end

section

noncomputable section

/-! # The top intervals of three direct tests -/

namespace LargeTransversals.Upper.Cube.Conflict.Three
open SimpleGraph Finset Search Hull

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} {P : Finset V} {σ : ℕ}
  {t : Track G P σ} {q : Joint.Data t} (C : Three q)

def pick (b : Bool) (i : Fin 3) := if b then C.right i else C.left i

def location (N : ℕ) (b : Bool) (i : Fin 3) := N - C.pick b i

def gate (N : ℕ) (b : Bool) (i : Fin 3) : Interval :=
  ⟨N - (C.pick b i + 1), C.location N b i, Nat.sub_le_sub_left (Nat.le_succ _) _⟩

theorem pick_mem (b : Bool) (i : Fin 3) : C.pick b i ∈ q.labels := by
  cases b
  · exact (C.valid i).1
  · exact (C.valid i).2

theorem pick_group (b : Bool) (i k : Fin 3) : q.group (C.pick b i) = q.group (C.pick b k) := by
  cases b
  · exact C.groupL i k
  · exact C.groupR i k

theorem pick_ne {b c : Bool} {i k : Fin 3} (ne : b ≠ c ∨ i ≠ k) :
    C.pick b i ≠ C.pick c k := by
  cases b <;> cases c
  · exact C.injL.ne (ne.resolve_left (not_not.mpr rfl))
  · exact fun e => C.distinct i k (congrArg q.group e)
  · exact fun e => C.distinct k i (congrArg q.group e.symm)
  · exact C.injR.ne (ne.resolve_left (not_not.mpr rfl))

variable (valid : q.Valid) (N : ℕ) (hN : t.p.length = N)

include valid hN in
theorem pick_lt (b : Bool) (i : Fin 3) : C.pick b i < N :=
  ((valid.window _ (C.pick_mem b i)).1.trans_le
    (valid.window _ (C.pick_mem b i)).2).trans_eq hN

include valid hN in
theorem gate_apart (b : Bool) (i : Fin 3) (c : Bool) (k : Fin 3)
    (ne : b ≠ c ∨ i ≠ k) : (C.gate N b i).Apart (C.gate N c k) := by
  have left := C.pick_mem b i
  have right := C.pick_mem c k
  have l := valid.window _ left
  have r := valid.window _ right
  unfold Interval.Apart Interval.Before gate location
  rcases lt_or_gt_of_ne (C.pick_ne ne) with lt | gt
  · have h := valid.disjoint _ left _ right lt
    right
    dsimp
    omega
  · have h := valid.disjoint _ right _ left gt
    left
    dsimp
    omega

def top (valid : q.Valid) (N : ℕ) (hN : t.p.length = N) : Arrange.Top 3 where
  has _ := false
  gate := C.gate N
  gap _ := Interval.point 0
  gg := C.gate_apart valid N hN
  gp _ _ _ h := False.elim (Bool.false_ne_true h)
  pp _ _ h := False.elim (Bool.false_ne_true h)

theorem top_fits {n : ℕ} (s : Fin n ↪ Fin 3) (g h : Fin n → ℕ) :
    ((C.top valid N hN).restrict s).Fits N
      (fun b i => C.location N b (s i)) g h := by
  constructor
  · intro b i
    have := C.pick_lt valid N hN b (s i)
    change 0 < N - C.pick b (s i) ∧ N - C.pick b (s i) ≤ N ∧
      N - (C.pick b (s i) + 1) ≤ N - C.pick b (s i) - 1 ∧
      N - C.pick b (s i) ≤ N - C.pick b (s i)
    omega
  · exact fun _ h => (Bool.false_ne_true h).elim

theorem top_mem {o : Interval} (m : o ∈ (C.top valid N hN).obstacles) :
    ∃ b i, o = C.gate N b i := by
  rcases mem_union.mp m with l | r
  · obtain ⟨⟨b,i⟩,_,rfl⟩ := mem_image.mp l
    exact ⟨b,i,rfl⟩
  obtain ⟨_,hi,_⟩ := mem_image.mp r
  exact (Bool.false_ne_true (mem_filter.mp hi).2).elim

theorem top_small {o : Interval} (m : o ∈ (C.top valid N hN).obstacles) :
    o.hi - o.lo ≤ 1 := by
  obtain ⟨b,i,rfl⟩ := C.top_mem valid N hN m
  change N - C.pick b i - (N - (C.pick b i + 1)) ≤ 1
  omega

theorem thin {j R : ℕ} (A : Family j R)
    (away : ∀ i ∈ q.labels, ∀ l b h,
      ¬(Interval.Has ⟨N-(i+1),N-i,Nat.sub_le_sub_left (Nat.le_succ _) _⟩ (A.slots l b h).lo) ∧
      ¬(Interval.Has ⟨N-(i+1),N-i,Nat.sub_le_sub_left (Nat.le_succ _) _⟩ (A.slots l b h).hi)) :
    Hull.Thin A (C.top valid N hN).obstacles := by
  apply thin_of_endpoints
  intro o ho
  obtain ⟨b,i,rfl⟩ := C.top_mem valid N hN ho
  exact away _ (C.pick_mem b i)

/-- Exclude one possible old owner for each exterior encounter. -/
def exceptions := univ.biUnion fun i => (C.mask i).used t.p ∩ q.wall

theorem cover (i : Fin 3) : (C.mask i).used t.p ∩ q.wall ⊆ C.exceptions :=
  fun _ h => mem_biUnion.mpr ⟨i,mem_univ _,h⟩

theorem few : C.exceptions.card ≤ 3 := by
  apply (card_biUnion_le_card_mul _ _ 1 (fun i _ => C.old i)).trans
  simp

end LargeTransversals.Upper.Cube.Conflict.Three

end

end
