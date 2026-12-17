module

public import LPTLCT.Upper.Sectors.Hull
public import LPTLCT.Upper.Sectors.Opening

@[expose] public section

noncomputable section

/-!
# Direct tests and the two sets of ancestral intervals

At each gate the obstacle consists of the base and the one adjacent
issuing point. Both are outside the old reservation. Every endpoint
of an ancestral slot belongs to that reservation. Thus each current
obstacle meets at most one slot of each fixed role in a fixed layer.
-/

namespace LargeTransversals.Upper.Cube.Conflict

open SimpleGraph Finset Search Inherit Hull

variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : Set (Finset V)} {X : Finset V} {a : ArmParams}
    {z : Arms G F X 0 a} {M cap j : ℕ} {fr : Frame z.t} {group : ℕ → ℕ}
    {q : Joint.Data z.t.reverse}

structure Stage (z : Arms G F X 0 a) (fr : Frame z.t) (group : ℕ → ℕ)
    (q : Joint.Data z.t.reverse) (cap : ℕ) : Prop where
  valid : q.Valid
  cycle : q.D = z.d.support.toFinset
  roots : ∀ i ∈ q.labels, z.t.p.length - i ∈ fr.roots
  groups : ∀ i ∈ q.labels, q.group i = group (z.t.p.length-i)
  free : ∀ i ∈ q.labels, Disjoint (q.I i) fr.reserve
  width : ∀ i ∈ q.labels, (q.W i).width ≤ cap
  time : 2*q.g + 10 ≤ cap
  reserved : fr.reserve ⊆ q.wall

namespace Stage

variable (c : Stage z fr group q cap) (L : Ladder z M cap j fr group)
  (C : Three q) (hj : 0 < j)

theorem reflected (z : Arms G F X 0 a) : z.t.reverse.p.length = z.t.p.length :=
  Walk.length_reverse _

def role (C : Three q) (b : Bool) := q.group (C.pick b 0)

def labels (C : Three q) (b : Bool) :=
  univ.image (C.location z.t.p.length b)

theorem top_mem (b : Bool) (i : Fin 3) : C.location z.t.p.length b i ∈ labels C b :=
  mem_image_of_mem _ (mem_univ _)

theorem active (b : Bool) : (labels C b).Nonempty :=
  ⟨_,top_mem C b 0⟩

include c in
theorem covered (b : Bool) : labels C b ⊆ L.fiber 0 (role C b) := by
  rw [L.fiber_top]
  intro y hy
  obtain ⟨i,_,rfl⟩ := mem_image.mp hy
  have m := C.pick_mem b i
  exact mem_filter.mpr ⟨c.roots _ m,(c.groups _ m).symm.trans (C.pick_group b i 0)⟩

include c in
theorem fresh {i : ℕ} (hi : i ∈ q.labels) :
    z.t.p.getVert (z.t.p.length-(i+1)) ∉ fr.reserve ∧
      z.t.p.getVert (z.t.p.length-i) ∉ fr.reserve := by
  have head : z.t.reverse.p.getVert (i+1) ∈ q.I i :=
    z.t.reverse.mem_span.mpr ⟨i+1,le_rfl,(c.valid.window _ hi).1,rfl⟩
  have clear := Finset.disjoint_left.mp (c.free i hi) head
  change z.t.p.reverse.getVert (i+1) ∉ fr.reserve at clear
  rw [Walk.getVert_reverse] at clear
  exact ⟨clear,fr.free _ (c.roots i hi)⟩

include c in
theorem off_obstacle (o : Interval)
    (mem : o ∈ (C.top c.valid z.t.p.length (reflected z)).obstacles)
    (x : ℕ) (old : z.t.p.getVert x ∈ fr.reserve) : ¬o.Has x := by
  obtain ⟨b,i,rfl⟩ := C.top_mem c.valid _ (reflected z) mem
  intro hx
  have site := C.pick_mem b i
  have lim := C.pick_lt c.valid _ (reflected z) b i
  have near := c.fresh site
  change z.t.p.length - (C.pick b i + 1) ≤ x ∧ x ≤ z.t.p.length - C.pick b i at hx
  have opt : x = z.t.p.length - (C.pick b i + 1) ∨ x = z.t.p.length - C.pick b i := by omega
  exact opt.elim (fun e => near.1 (e ▸ old)) (fun e => near.2 (e ▸ old))

theorem in_reserve {l : Fin j} {p : ℕ} (hp : p ∈ (L.layer l).pool) :
    ((L.layer l).band p).span z.t ⊆ fr.reserve := by
  have inc := L.reserve_sub (Nat.zero_le _) l.isLt.le
  rw [L.top] at inc
  exact ((L.layer l).held p hp).trans (((L.layer l).enlarge p hp).trans inc)

def slots (c : Stage z fr group q cap) (L : Ladder z M cap j fr group)
    (C : Three q) (hj : 0 < j) : Family j (slotCount M) :=
  Family.ofLocal L hj (role C) (labels C) (c.covered L C) (active C)

theorem thin :
    Thin (c.slots L C hj) (C.top c.valid z.t.p.length (reflected z)).obstacles := by
  apply thin_of_endpoints
  intro o ho l b i
  have any (p : ℕ) (hp : p ∈ L.localOptions l (labels C b) i) :
      ((L.layer l).band p).span z.t ⊆ fr.reserve :=
    in_reserve L (L.eligible (L.local_sub l (c.covered L C b) _ hp))
  obtain ⟨p,hp,ep⟩ := Family.lo_local L hj (role C) (labels C) (c.covered L C) (active C) l b i
  obtain ⟨u,hu,eu⟩ := Family.hi_local L hj (role C) (labels C) (c.covered L C) (active C) l b i
  have le (b : Band) : b.lo ≤ b.hi := (min_le_left _ _).trans (le_max_left _ _)
  unfold slots
  rw [ep,eu]
  exact ⟨c.off_obstacle C o ho _ (any p hp (z.t.mem_span.mpr ⟨_,le_rfl,le _,rfl⟩)),
    c.off_obstacle C o ho _ (any u hu (z.t.mem_span.mpr ⟨_,le _,le_rfl,rfl⟩))⟩

theorem plan (depth : j ≤ M) :
    ∃ n : ℕ, ∃ s : Fin n ↪ Fin 3,
      Nonempty (Arrange.PairPlan (c.slots L C hj)
        ((C.top c.valid z.t.p.length (reflected z)).restrict s)) := by
  let T := C.top c.valid z.t.p.length (reflected z)
  obtain ⟨p⟩ := Hull.pick depth _ _ T.small (c.thin L C hj)
  exact Arrange.parity T hj p

include c in
theorem gate {n : ℕ} (s : Fin n ↪ Fin 3) (b : Bool) (i : Fin n) :
    z.t.p.getVert (C.location z.t.p.length b (s i) - 1) ∉ region fr C.exceptions ∧
      z.t.p.getVert (C.location z.t.p.length b (s i)) ∉ region fr C.exceptions := by
  have a := c.fresh (C.pick_mem b (s i))
  change z.t.p.getVert (z.t.p.length - C.pick b (s i) - 1) ∉ _ ∧ _
  rw [Nat.sub_sub]
  exact ⟨fun h => a.1 (mem_sdiff.mp h).1,fun h => a.2 (mem_sdiff.mp h).1⟩

end Stage
end LargeTransversals.Upper.Cube.Conflict

end
