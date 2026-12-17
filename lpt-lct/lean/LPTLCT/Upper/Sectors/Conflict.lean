module

public import LPTLCT.Upper.Sectors.Arrange
public import LPTLCT.Upper.Sectors.ReturnPart2

@[expose] public section

section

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

end

section

noncomputable section

/-!
# Excluding three independent encounters in two groups

The cut at each gate is only its first edge. The parity choice is made
before selecting the actual ancestors. It keeps two or three of the
original pairs and introduces no receiver gaps.
-/

namespace LargeTransversals.Upper.Cube.Conflict

open SimpleGraph Finset Search Inherit Hull Arrange

variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : Set (Finset V)} {X : Finset V} {a : ArmParams}
    {z : Arms G F X 0 a} {M cap j : ℕ} {fr : Frame z.t} {group : ℕ → ℕ}
    {q : Joint.Data z.t.reverse}

theorem Stage.prohibit (c : Stage z fr group q cap) (L : Ladder z M cap j fr group)
    (hj : 0 < j) (depth : j ≤ M)
    (charge : 4*((z.hi-z.lo)+12*M*cap+12*cap) < z.d.length) :
    NoThree q := by
  intro C
  obtain ⟨n,s,⟨plan⟩⟩ := c.plan L C hj depth
  have fits := C.top_fits c.valid z.t.p.length (Stage.reflected z) s (fun _ => 0) (fun _ => 0)
  have pos : 0 < cap := by have := c.time; omega
  have limit : C.exceptions.card ≤ 100 := C.few.trans (by decide)
  unfold Stage.slots at plan
  apply plan.exclude depth charge pos fits (fun b i => Stage.top_mem C b (s i)) limit
    (fun _ _ => Nat.zero_le _) (c.gate C s) (fun _ bad => (Bool.false_ne_true bad).elim)
  intro lower upper lo hi R ports v p circuit
  apply Opening.direct circuit (s := s) (C := C) _ ports
  refine ⟨c.valid,c.cycle,c.free,c.width,c.time,c.reserved,C.cover,hj,?_,?_,?_⟩
  · intro i
    rw [plan.has]
    rfl
  · intro b i
    dsimp only [lo]
    rw [Arrange.low_gate hj]
    change z.t.p.length - C.pick b (s i) - 1 = z.t.p.length - (C.pick b (s i) + 1)
    exact Nat.sub_sub _ _ _
  · intro b i
    dsimp only [hi]
    rw [Arrange.high_gate hj]
    rfl

theorem no_three (L : Ladder z M cap j fr group) (hj : 0 < j) (depth : j ≤ M)
    (charge : 4*((z.hi-z.lo)+12*M*cap+12*cap) < z.d.length)
    (valid : q.Valid) (cyc : q.D = z.d.support.toFinset)
    (roots : ∀ i ∈ q.labels, z.t.p.length - i ∈ fr.roots)
    (groups : ∀ i ∈ q.labels, q.group i = group (z.t.p.length-i))
    (free : ∀ i ∈ q.labels, Disjoint (q.I i) fr.reserve)
    (width : ∀ i ∈ q.labels, (q.W i).width ≤ cap)
    (time : 2*q.g + 10 ≤ cap) (reserved : fr.reserve ⊆ q.wall) : NoThree q :=
  Stage.prohibit ⟨valid,cyc,roots,groups,free,width,time,reserved⟩ L hj depth charge

end LargeTransversals.Upper.Cube.Conflict

end

end

section

noncomputable section

/-!
# Direct exclusions in a positive generation

The private and joint data are the same on all surviving labels. Both
the three-pair exclusion and the one-group exclusion pass to arbitrary
restrictions before the fresh search.
-/

namespace LargeTransversals.Upper.Cube.ReturnWindows
open Finset SimpleGraph Search Search.Schedule

variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : Set (Finset V)} {X : Finset V} {b : ArmParams}
    {k s M j : ℕ} {ξ : ℝ} {z : Arms G F X 0 b} {wall : Finset V}
    {labels fixed : Finset ℕ} {cut : ℕ → Finset V}
    {fr : Inherit.Frame z.t} {group : ℕ → ℕ}
    (q : ReturnWindows z wall k labels s)

theorem no_three (t : ReturnScale ξ k M) (std : Standard k (scale M) b)
    (L : Ladder z M (allowance M z.d.length) (j+1) fr group)
    (depth : j+1 ≤ M)
    (valid : (q.joint M fixed group cut).Valid)
    (sub : physical z labels ⊆ fr.roots) (old : fr.reserve ⊆ wall) :
    Conflict.NoThree (q.joint M fixed group cut) := by
  refine Conflict.no_three L (Nat.succ_pos _) depth (t.charge_cap z std)
    valid rfl ?_ (fun _ _ => rfl) ?_ ?_ ?_ old
  · exact fun _ hi => sub (mem_image_of_mem _ hi)
  · intro i hi
    exact (q.free i hi).mono (walkSpan_mono _ (Nat.le_succ i) le_rfl) old
  · intro i hi
    exact (Nat.le_add_left _ _).trans ((Nat.le_add_right _ 2).trans (q.window std hi).2.2.2)
  · change 2*mesh M z.d.length + 10 ≤ allowance M z.d.length
    have := Regime.compare M z.d.length
    have := t.mesh z std
    unfold allowance
    omega

theorem prune_direct (t : ReturnScale ξ k M) (std : Standard k (scale M) b)
    (L : Ladder z M (allowance M z.d.length) (j+1) fr group)
    (depth : j+1 ≤ M)
    (valid : (q.joint M fixed group cut).Valid)
    (sub : physical z labels ⊆ fr.roots) (old : fr.reserve ⊆ wall) :
    ∃ K ⊆ labels, (labels \ K).card ≤ 4*((physical z labels).image group).card^2 ∧
      ((q.joint M fixed group cut).restrict K).NoDirect := by
  obtain ⟨K,subs,count,avoid⟩ := Conflict.prune _ valid (q.no_three t std L depth valid sub old)
  rw [q.joint_groups] at count
  exact ⟨K,subs,count,avoid⟩

theorem off_control {K : Finset ℕ} {front : Finset V}
    (t : ReturnScale ξ k M) (std : Standard k (scale M) b)
    (gl : Global G F z.d.support.toFinset X ξ k)
    (L : Ladder z M (allowance M z.d.length) (j+1) fr group) (depth : j+1 ≤ M)
    (valid : (q.joint M fixed group cut).Valid)
    (sub : physical z labels ⊆ fr.roots) (old : fr.reserve ⊆ wall)
    (sealed : Reserve.Sealed z.t (mesh M z.d.length) wall) (pins : q.pins ⊆ fixed)
    (keep : K ⊆ labels) (r : Fresh.Run ((q.joint M fixed group cut).restrict K) front) :
    Bisect.Controlled (fun v i => (i,v) ∈ r.O)
      (Fresh.group ((q.joint M fixed group cut).restrict K)) 3 := by
  have same := q.same t std gl L depth sub old sealed pins cut
  have no := q.no_three t std L depth valid sub old
  exact Conflict.controlled r (same.restrict keep) rfl (no.restrict keep)

end LargeTransversals.Upper.Cube.ReturnWindows

end

end

section

/-!
# Direct tests in the joint and fresh searches

The earlier search discards at most four labels per ordered pair of
groups. The independent encounters of the fresh search are forbidden by
the same physical argument, even at exterior points of the reservation.
-/

namespace LargeTransversals.Upper.Cube.Conflict

open Finset SimpleGraph Search

variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : Set (Finset V)} {X : Finset V} {b : ArmParams} {z : Arms G F X 0 b}
    {M cap j : ℕ} {q : Joint.Data z.t.reverse}

/-- One deletion, with its two consequences in all subsequent searches. -/
theorem retain (valid : q.Valid) (cyc : q.D = z.d.support.toFinset)
    (same : Same z M cap j q) (no : NoThree q) :
    ∃ K ⊆ q.labels, (q.labels \ K).card ≤ 4*q.groups.card^2 ∧
      (q.restrict K).Valid ∧ (q.restrict K).NoDirect ∧
      ∀ (front : Finset V) (r : Fresh.Run (q.restrict K) front),
        Bisect.Controlled (fun v i => (i,v) ∈ r.O) (Fresh.group (q.restrict K)) 3 := by
  obtain ⟨K,sub,small,h⟩ := prune q valid no
  exact ⟨K,sub,small,valid.restrict sub,h,
    fun _ r => controlled r (same.restrict sub) cyc (no.restrict sub)⟩

end LargeTransversals.Upper.Cube.Conflict

end
