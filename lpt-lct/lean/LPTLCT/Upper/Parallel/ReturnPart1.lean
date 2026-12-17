module

public import LPTLCT.Upper.Parallel.Generation
public import LPTLCT.Upper.Sectors.ReturnPart2
public import LPTLCT.Upper.Parallel.JointPart1

@[expose] public section

section

noncomputable section

/-! # Starting the parallel iteration

All panels duplicate the one class at depth zero. The underlying
search is performed only once, with the original root order on D.
The class charge, unlike the physical objects, counts every copy.
-/

namespace LargeTransversals.Upper.Poly

open Finset SimpleGraph Search Search.Schedule

namespace Back

variable {k m : ℕ}

/-- At depth zero there is no ancestral zone. -/
def initialAtlas (k : ℕ) : Atlas k 0 :=
  fun _ => ⟨fun _ => 0, fun _ i => Fin.elim0 i⟩

theorem no_errors (A : Atlas k 0) (Y : Finset ℕ) (N : ℕ) :
    Atlas.Regular A Y N := by
  classical
  have active (w : Index k) (g : ℕ) : (A w).Active g :=
    fun i => i.elim0
  have good (w : Index k) (a b : ℕ) : (A w).Good a b :=
    ⟨active _ _,active _ _,fun i => i.elim0⟩
  have none (w : Index k) (x y : ℕ) : ¬(A w).Covers x y :=
    fun ⟨l,_⟩ => l.elim0
  refine ⟨?_,?_,?_⟩
  · intro x _ p _
    simp [Atlas.errors,none,Atlas.pointFee]
  · intro x _
    simp [Atlas.errors,active,Atlas.pairFee]
  · intro x _ y _ _
    simp [Atlas.errors,good,Atlas.pairFee]

theorem copies_le (Y : Finset ℕ) :
    Atlas.size (initialAtlas k) Y ≤ panels k := by
  have one (w : Index k) :
      (Y.image ((initialAtlas k w).group)).card ≤ 1 := by
    have sub : Y.image ((initialAtlas k w).group) ⊆ {0} := by
      intro x hx
      obtain ⟨i,_,rfl⟩ := mem_image.mp hx
      exact mem_singleton_self _
    exact (card_le_card sub).trans_eq (card_singleton _)
  exact (sum_le_sum (s:=univ) (fun w _ => one w)).trans (by
    rw [sum_const,smul_eq_mul,Nat.mul_one,card_univ,Fintype.card_fin])

theorem initial_few (reg : Regular k) (Y : Finset ℕ)
    (rows : (k:ℝ)^(1-η (slack k)) ≤ m) :
    (Atlas.size (initialAtlas k) Y : ℝ)*(k:ℝ)^(1-100*η (slack k)) ≤ m := by
  have hk : (1 : ℝ) ≤ k := by exact_mod_cast (by have := reg.big; omega : 1 ≤ k)
  have hL : (1 : ℝ) ≤ logK k := by exact_mod_cast (Nat.succ_pos _ : 1 ≤ logK k)
  have ep : 0 < η (slack k) := div_pos reg.pos (by norm_num)
  have charge : (Atlas.size (initialAtlas k) Y : ℝ) ≤ (k:ℝ)^η (slack k) := by
    rw [reg.power]
    refine (Nat.cast_le.mpr (copies_le Y)).trans ?_
    rw [panels_eq,Nat.cast_pow]
    exact pow_le_pow_right₀ hL (le_trans (by decide : 40 ≤ 10^6) D_ge)
  refine (mul_le_mul_of_nonneg_right charge
    (Real.rpow_nonneg (Nat.cast_nonneg _) (1-100*η (slack k)))).trans ?_
  rw [← Real.rpow_add (zero_lt_one.trans_le hk)]
  exact (Real.rpow_le_rpow_of_exponent_le hk (by linarith only [ep])).trans rows

variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : Set (Finset V)} {X : Finset V} {b : ArmParams} {z : Arms G F X 0 b}

theorem initial_rank (c : Cube.First.Context z (slack k) k (rounds k)) :
    ∀ p ∈ (Inherit.Frame.initial z).roots, (Inherit.Frame.initial z).rank p ≤ k^3 := by
  intro p hp
  obtain ⟨i,_,rfl⟩ := mem_image.mp hp
  rw [Inherit.Frame.initial_rank]
  have size : z.d.length ≤ Fintype.card V :=
    (cycle_card z.cycle).ge.trans (card_le_univ _)
  have mem : (z.links.link i).x ∈ z.d.tail.support :=
    List.mem_toFinset.mp ((cycle_open z.cycle).ge (z.links.link i).hx)
  have h := List.idxOf_lt_length_of_mem mem
  rw [Walk.length_support,Walk.length_tail] at h
  exact (show z.d.tail.support.idxOf (z.links.link i).x ≤ z.d.length by omega).trans
    (size.trans c.global.cube_order)

def at_zero (c : Cube.First.Context z (slack k) k (rounds k)) (reg : Regular k)
    (r : Cube.First.Result z (slack k) k (rounds k)) :
    Generation z (slack k) k (rounds k) 0 :=
  let a := r.generation c
  { fr := Inherit.Frame.initial z
    atlas := initialAtlas k
    ladder := fun _ => Ladder.initial _ _ _ _
    zoned := fun _ => Zoned.zero _ _
    reliable := no_errors _ _ _
    rankCap := initial_rank c
    cap := fun _ _ =>
      (card_le_card (filter_subset _ _)).trans
        (card_image_le.trans (by rw [card_univ,Fintype.card_fin]; exact c.qle))
    m := a.m
    rows := a.rows
    pos := a.pos
    band := a.band
    territory := a.territory
    roots := a.roots
    base_eq := a.base_eq
    cost := a.cost
    within := a.within
    tail := a.tail
    apart := a.apart
    root := a.root
    aligned := a.aligned
    length := a.length
    narrow := a.narrow
    short := a.short
    held := a.held
    links := a.links
    away := a.away
    separate := a.separate
    actual := a.actual
    level := a.level
    sparse := a.sparse
    routes := a.routes
    closed := a.closed
    pinned := a.pinned
    miss := a.miss
    budget := a.budget
    few := initial_few reg _ a.level.mlo
    blocks := a.blocks
    anchors := a.anchors }

end Back

variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : Set (Finset V)} {X : Finset V} {b : ArmParams} {z : Arms G F X 0 b} {k : ℕ}

/-- A single physical search supplies the common frame for every panel. -/
theorem initial (c : Cube.First.Context z (slack k) k (rounds k)) (reg : Regular k) :
    Nonempty (Generation z (slack k) k (rounds k) 0) := by
  obtain ⟨r⟩ := c.initial
  exact ⟨Back.at_zero c reg r⟩

end LargeTransversals.Upper.Poly

end

end

section

noncomputable section

/-! # Private separation for a whole active group

Every window is fixed before choosing the panel. Group membership is
read in physical coordinates. In particular a label that occurs in more
than one active group is a source in every one of those searches.
-/

namespace LargeTransversals.Upper.Poly.Back

open Finset SimpleGraph Search Search.Schedule

variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : Set (Finset V)} {X : Finset V} {b : ArmParams} {z : Arms G F X 0 b}
    {k M j s : ℕ} {ξ δ : ℝ} {fr : Inherit.Frame z.t} {labels fixed : Finset ℕ}

/-- The hypotheses shared by all private searches at one stage. -/
structure Starts (z : Arms G F X 0 b) (fr : Inherit.Frame z.t)
    (k M j : ℕ) (labels fixed : Finset ℕ) where
  windows : Cube.ReturnWindows z fr.reserve k labels b.s
  roots : ∀ i ∈ labels, z.t.p.length-i ∈ fr.roots
  tails : ∀ i ∈ labels, fr.tail (z.t.p.length-i) = ∅
  pins : windows.pins ⊆ fixed
  range : ∀ i ∈ fixed, i ≤ z.t.p.length
  sealed : Reserve.Sealed z.t (mesh M z.d.length) fr.reserve

/-- The complete group at the time of the private separation. -/
def members (N : ℕ) (labels : Finset ℕ) (A : Panel j) (g : ℕ) :=
  labels.filter (fun i => A.group (N-i) = g)

namespace Starts

variable (p : Starts z fr k M j labels fixed)
  (c : Cube.First.Context z ξ k M) {A : Panel j} {g : ℕ}

include p in
theorem in_frame (i : ℕ) (hi : i ∈ members z.t.p.length labels A g) :
    z.t.p.length-i ∈ (groupFrame fr A.group g).roots := by
  obtain ⟨h,e⟩ := mem_filter.mp hi
  exact mem_groupFrame.mpr ⟨p.roots _ h,e⟩

/-- All labels of this group are used, even those with another primary
membership. The inactive groups require no private runs. -/
def input (A : Panel j) (g : ℕ)
    (real : Inherit.Realization z M (allowance M z.d.length) j (groupFrame fr A.group g)) :
    Cube.Private.Input z M (allowance M z.d.length) j :=
  p.windows.toPrivate c.thresholds.ret c.standard c.global (groupFrame fr A.group g) real
    (members z.t.p.length labels A g) fixed fr.reserve (filter_subset _ _) p.in_frame
    (Subset.refl _) (Subset.refl _)
    (fun i hi => (p.tails i (mem_filter.mp hi).1).le.trans (empty_subset _))
    (Cube.ReturnWindows.target p.sealed) p.pins

/-- Properties recorded for each active group. The estimate before
taking powers remains necessary when the mesh is large. -/
structure Cut (A : Panel j) (g : ℕ) (ξ δ : ℝ) (C : Finset V) : Prop where
  small : C.card ≤ ⌊(k:ℝ)^(2-ξ+δ)⌋₊
  exact_bound : C.card ≤ Cube.Private.Input.amount (Fintype.card V) (mesh M z.d.length)
    labels.card fixed.card (Form.factor (bits k) 1)
  fresh : Disjoint C ((fr.reserve ∪ fixed.image z.t.reverse.p.getVert) ∪ z.d.support.toFinset)
  keeps : ∀ i ∈ labels, A.group (z.t.p.length-i) = g →
    Disjoint C (z.t.reverse.span (i+1) (p.windows.last i))
  apart : ∀ i ∈ labels, A.group (z.t.p.length-i) = g →
    ∀ l ∈ labels, A.group (z.t.p.length-l) = g →
      ∀ u ∈ z.t.reverse.span (i+1) (p.windows.last i),
      ∀ v ∈ z.t.reverse.span (l+1) (p.windows.last l), ∀ path : G.Walk u v,
      Disjoint path.support.toFinset
        (((fr.reserve ∪ fixed.image z.t.reverse.p.getVert) ∪ z.d.support.toFinset) ∪ C) →
      i = l

include c in
theorem cut (lim : Cube.Private.Scale ξ δ (Cube.Private.multiplier M) k)
    (few : (fixed.card:ℝ) ≤ (k:ℝ)^(2-ξ+δ/2)) (A : Panel j) (g : ℕ)
    (real : Inherit.Realization z M (allowance M z.d.length) j (groupFrame fr A.group g)) :
    ∃ C, p.Cut A g ξ δ C := by
  let q := p.input c A g real
  obtain ⟨C,ok,small⟩ := q.small_separator lim c.standard c.global.order rfl
    (by change 3*logK k ≤ 4*logK k; omega) few
  refine ⟨C,small,ok.small.trans ?_,ok.fresh,?_,?_⟩
  · change Cube.Private.Input.amount _ _ (members z.t.p.length labels A g).card _ _ ≤ _
    have h : (members z.t.p.length labels A g).card ≤ labels.card := card_filter_le _ _
    unfold Cube.Private.Input.amount
    exact Nat.add_le_add_right (Nat.mul_le_mul_left _
      (Nat.mul_le_mul_right _ (Nat.add_le_add_right h _))) _
  · intro i hi eq
    exact ok.keeps i (mem_filter.mpr ⟨hi,eq⟩)
  · intro i hi ei l hl el
    exact ok.apart i (mem_filter.mpr ⟨hi,ei⟩) l (mem_filter.mpr ⟨hl,el⟩)

include c in
/-- Choose a cut only for a genuine active membership. All other
indices get the empty cut, including unused group names. -/
theorem cuts (lim : Cube.Private.Scale ξ δ (Cube.Private.multiplier M) k)
    (few : (fixed.card:ℝ) ≤ (k:ℝ)^(2-ξ+δ/2)) (atlas : Atlas k j)
    (active : Index k → Finset ℕ)
    (real : ∀ w, ∀ g ∈ active w, Inherit.Realization z M (allowance M z.d.length) j
      (groupFrame fr (atlas w).group g)) :
    ∃ C : Index k → ℕ → Finset V, (∀ w, ∀ g ∈ active w, p.Cut (atlas w) g ξ δ (C w g)) ∧
      ∀ w g, g ∉ active w → C w g = ∅ := by
  classical
  have one (w : Index k) (g : ℕ) : ∃ C,
      (g ∈ active w → p.Cut (atlas w) g ξ δ C) ∧ (g ∉ active w → C = ∅) := by
    by_cases h : g ∈ active w
    · obtain ⟨C,ok⟩ := p.cut c lim few _ _ (real w g h)
      exact ⟨C,fun _ => ok,fun bad => (bad h).elim⟩
    · exact ⟨∅,fun bad => (h bad).elim,fun _ => rfl⟩
  choose C ha he using one
  exact ⟨C,fun w g h => ha w g h,he⟩

end Starts
end LargeTransversals.Upper.Poly.Back

end

end

section

noncomputable section

namespace LargeTransversals.Upper.Poly
open Finset SimpleGraph Search Search.Schedule Search.Inherit

variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : Set (Finset V)} {X : Finset V} {b : ArmParams} {z : Arms G F X 0 b}
    {ξ : ℝ} {k M j : ℕ} {u : Generation z ξ k M j}

structure Renew (u : Generation z ξ k M j)
    (fr : Frame z.t) (atlas : Atlas k (j+1)) (m : ℕ) : Prop where
  budget : Cube.Sampling.WallBudget ξ k m z.t (z.d.length/(100*b.scale)) fr.reserve
  anchors : 3 * fr.anchors.card ≤ m
  few : (Atlas.size atlas fr.roots : ℝ) * (k : ℝ)^(1 - 100*η ξ) ≤ m
  growth : (u.m : ℝ) * (k : ℝ)^(Cube.gain ξ/2) ≤ m
  mlo : (k : ℝ)^(1 - η ξ) ≤ m

structure Ready (u : Generation z ξ k M j) where
  positive : 0 < ξ
  base : 1 ≤ (k : ℝ)
  fr : Frame z.t
  atlas : Atlas k (j+1)
  ladder : ∀ w, Ladder z M (Search.allowance M z.d.length) (j+1) fr (atlas w).group
  zoned : ∀ w, Zoned (atlas w) (ladder w)
  reliable : Atlas.Regular atlas fr.roots z.t.p.length
  plenty : Atlas.Plenty atlas fr.roots
  cap : ∀ w g, (groupFrame fr (atlas w).group g).roots.card ≤ k
  windows : Cube.ReturnWindows z fr.reserve k (Cube.reversed z fr.roots) b.s
  routes : Cube.Routes z fr k (j+1)
  room : GateSet.Room z.t.p.length z.d.length fr.roots
  rank : fr.rank = id
  tails : ∀ p, fr.tail p = ∅
  closed : Reserve.Sealed z.t (z.d.length/(100*b.scale)) fr.reserve
  pinned : Reserve.Anchored fr
  miss : Disjoint fr.reserve z.d.support.toFinset
  mhi : (fr.roots.card : ℝ) ≤ (k : ℝ)^(2-ξ+η ξ)
  renew : ∀ m : ℕ, fr.roots.card / 10 ≤ m → Renew u fr atlas m

namespace Ready
variable (v : Ready u)

abbrev m := v.fr.roots.card
abbrev S := Atlas.size v.atlas v.fr.roots
abbrev labels := Cube.reversed z v.fr.roots
def fixed := v.windows.pins ∪ Reserve.fixed v.fr true

theorem current : Renew u v.fr v.atlas v.m := v.renew _ (Nat.div_le_self _ _)
theorem tenth : Renew u v.fr v.atlas (v.m/10) := v.renew _ le_rfl
theorem size : Cube.Number.Layer ξ k v.m v.S := ⟨v.current.mlo,v.mhi,v.current.few⟩
theorem budget : Cube.Sampling.WallBudget ξ k v.m z.t
    (z.d.length/(100*b.scale)) v.fr.reserve := v.current.budget
theorem label_count : v.labels.card = v.m := GateSet.flip_card _ v.room.range
theorem anchors : 3 * v.fr.anchors.card ≤ v.m := v.current.anchors
theorem fixed_card : v.fixed.card ≤ 4*v.m := by
  have h := v.windows.pins_card
  rw [v.label_count] at h
  have old := (Reserve.fixed_card v.fr true).trans v.anchors
  exact (card_union_le _ _).trans (by omega)

theorem pins : v.windows.pins ⊆ v.fixed := subset_union_left

theorem fixed_range : ∀ i ∈ v.fixed, i ≤ z.t.p.length := by
  intro i hi
  rcases mem_union.mp hi with h | h
  · exact v.windows.pins_bound h
  · exact v.pinned.fixed_bound h

theorem physical : Cube.ReturnWindows.physical z v.labels = v.fr.roots :=
  Cube.ReturnWindows.physical_reversed v.room.range

theorem sealed (c : Cube.First.Context z ξ k M) :
    Reserve.Sealed z.t (mesh M z.d.length) v.fr.reserve := by
  rw [c.mesh_eq]
  exact v.closed

theorem label_root {i : ℕ} (hi : i ∈ v.labels) : z.t.p.length - i ∈ v.fr.roots :=
  v.physical ▸ (show z.t.p.length - i ∈ Cube.ReturnWindows.physical z v.labels from
    mem_image_of_mem _ hi)

end Ready

end LargeTransversals.Upper.Poly

end

end

section

noncomputable section

/-! # The shared input of the private and simultaneous searches

The active memberships are fixed using all roots of the new generation,
before deleting exceptional pairs. The new labels are reverse coordinates.
The parent atlas continues to use the original physical coordinates.
-/

namespace LargeTransversals.Upper.Poly

open Finset SimpleGraph Search Search.Schedule
open scoped Classical

variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : Set (Finset V)} {X : Finset V} {b : ArmParams} {z : Arms G F X 0 b}
    {ξ : ℝ} {k M j : ℕ} {u : Generation z ξ k M j}

namespace Ready

variable (v : Ready u)

def group (w : Index k) (i : ℕ) := (v.atlas w).group (z.t.p.length-i)

def active (w : Index k) :=
  (v.fr.roots.image (v.atlas w).group).filter (v.atlas w).Active

theorem mem_active (w : Index k) {i : ℕ} (hi : i ∈ v.labels) :
    v.group w i ∈ v.active w ↔ (v.atlas w).Active (v.group w i) :=
  ⟨fun h => (mem_filter.mp h).2,fun h =>
    mem_filter.mpr ⟨mem_image_of_mem _ (v.label_root hi),h⟩⟩

theorem active_one (i : ℕ) (hi : i ∈ v.labels) :
    ∃ w, v.group w i ∈ v.active w := by
  by_contra! no
  have notActive (w : Index k) : ¬ (v.atlas w).Active
      ((v.atlas w).group (z.t.p.length-i)) := mt (v.mem_active w hi).mpr (no w)
  have all : Atlas.errors k (fun w =>
      ¬(v.atlas w).Active ((v.atlas w).group (z.t.p.length-i))) = panels k := by
    simp [Atlas.errors,notActive]
  have bound := v.plenty.many _ (v.label_root hi)
  rw [all] at bound
  have := panels_pos k
  omega

/-- A primary copy records the identifier of a single useful membership.
No compatibility between the primary copies is required. -/
def primary (i : ℕ) : Index k :=
  if h : i ∈ v.labels then (v.active_one i h).choose else ⟨0,panels_pos _⟩

theorem cover (i : ℕ) (hi : i ∈ v.labels) :
    v.group (v.primary i) i ∈ v.active (v.primary i) := by
  rw [primary,dite_eq_left hi]
  exact (v.active_one i hi).choose_spec

def sim (cut : Index k → ℕ → Finset V) : Sim.Data z.t.reverse k where
  labels := v.labels
  group := v.group
  cut := cut
  active := v.active
  wall := v.fr.reserve
  fixed := v.fixed
  D := z.d.support.toFinset
  last := v.windows.last
  g := mesh M z.d.length
  primary := v.primary

abbrev data (cut : Index k → ℕ → Finset V) (Y : Finset ℕ) := (v.sim cut).restrict Y

theorem sim_count (cut : Index k → ℕ → Finset V) : (v.sim cut).S ≤ v.S :=
  sum_le_sum fun _ _ => card_filter_le _ _

def starts (c : Cube.First.Context z ξ k M) :
    Back.Starts z v.fr k M (j+1) v.labels v.fixed where
  windows := v.windows
  roots _ h := v.label_root h
  tails _ _ := v.tails _
  pins := v.pins
  range := v.fixed_range
  sealed := v.sealed c

theorem growth_third : (u.m : ℝ) * (k : ℝ)^(Cube.gain ξ/3) ≤ ((v.m/10 : ℕ) : ℝ) :=
  (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le v.base
    (show Cube.gain ξ/3 ≤ Cube.gain ξ/2 by unfold Cube.gain; linarith [v.positive]))
    (Nat.cast_nonneg _)).trans v.tenth.growth

/-- The private budget before enlarging the bound to a power. -/
abbrev amount := Cube.Private.Input.amount (Fintype.card V) (mesh M z.d.length)
  v.m v.fixed.card (Form.factor (bits k) 1)

/-- These estimates apply even to empty groups, whose cuts are empty. -/
structure Cuts (cut : Index k → ℕ → Finset V) : Prop where
  valid : (v.sim cut).Valid
  power : ∀ w g, (cut w g).card ≤ ⌊(k:ℝ)^(2-ξ+100*η ξ)⌋₊
  raw : ∀ w g, (cut w g).card ≤ v.amount
  fresh : ∀ w g, Disjoint (cut w g) ((v.sim cut).atPanel w).H
  keeps : ∀ w, ∀ i ∈ (v.sim cut).members w,
    Disjoint (cut w (v.group w i)) ((v.sim cut).main.I i)

end Ready

/-- A common family of surviving labels, with all recorded physical
incidences furnished by just the final fresh search. -/
structure Screen (v : Ready u) where
  cut : Index k → ℕ → Finset V
  Y : Finset ℕ
  front : Finset V
  sub : Y ⊆ v.labels
  enough : v.m ≤ Y.card + 4*v.S^2
  cuts : v.Cuts cut
  frontBound : (v.data cut Y).Result (Fintype.card V) (bits k) front
  r : Cube.Fresh.Run (v.data cut Y).main front

namespace Screen

variable {v : Ready u} (a : Screen v)

abbrev sim := v.data a.cut a.Y
abbrev q := a.sim.main

theorem labels : a.q.labels.card ≤ v.m := (card_le_card a.sub).trans_eq v.label_count

theorem roots (i : ℕ) (hi : i ∈ a.q.labels) : z.t.p.length-i ∈ v.fr.roots :=
  v.label_root (a.sub hi)

theorem count : a.sim.S ≤ v.S := v.sim_count a.cut

theorem physical : a.Y.image (fun i => z.t.p.length-i) ⊆ v.fr.roots :=
  (image_mono _ a.sub).trans v.physical.le

theorem plenty : Atlas.Plenty v.atlas (a.Y.image (fun i => z.t.p.length-i)) :=
  ⟨fun _ hi => v.plenty.many _ (a.physical hi),
    fun _ hi _ hj => v.plenty.pairs _ (a.physical hi) _ (a.physical hj)⟩

/-- The selected terminal representatives and the simultaneous residue
of all fresh pruning tests. The one extra vertex is the issuing base. -/
structure Pick where
  W : Finset ℕ
  K : Finset ℕ
  sparse : Cube.Terminal.Keeps a.r.E (Cube.Fresh.target a.q) W
  sub : K ⊆ Cube.Fresh.labels a.q
  many : v.m/10 ≤ K.card
  cap : ∀ y ∈ K, (a.r.A.occ (z.t.reverse.p.length-y)).card ≤ Cube.Number.cap ξ k a.q.g
  cost : ∀ y ∈ K, (a.r.cut W y).card ≤ b.s / 10 - 1
  volume : ∀ y ∈ K, (a.r.area y).card ≤ Cube.Number.volume ξ k
  leave : ∀ y ∈ K, ∀ U ∈ F, ¬ U ⊆ a.r.cell y

end Screen
end LargeTransversals.Upper.Poly

end

end
