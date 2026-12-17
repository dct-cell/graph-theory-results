module

public import LPTLCT.Upper.Sectors.BisectPart1

@[expose] public section

section

noncomputable section

/-!
# The common search after the individual cuts

Only one group per label is needed. All positions are in the coordinates
of the search track. A target is an interval of the stationary grid.
Leaves are obtained by cutting further at the individual separators.
-/

namespace LargeTransversals.Upper.Cube.Joint
open Finset SimpleGraph Search

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} {P : Finset V} {σ : ℕ}

/-- A connected component of the complement of H. -/
structure Component (G : SimpleGraph V) (H L : Finset V) : Prop where
  connected : ConnectedOn G L
  free : Disjoint L H
  absorb : ∀ U, ConnectedOn G U → Disjoint U H → ¬ Disjoint L U → U ⊆ L

structure Data (t : Track G P σ) where
  labels : Finset ℕ
  group : ℕ → ℕ
  cut : ℕ → Finset V
  wall : Finset V
  fixed : Finset ℕ
  D : Finset V
  last : ℕ → ℕ
  g : ℕ

variable {t : Track G P σ}

namespace Data
variable (q : Data t)

def groups := q.labels.image q.group

def I (i : ℕ) := t.span (i+1) (q.last i)

def W (i : ℕ) : Forbid.Window := ⟨i+1,q.last i⟩

def H := (q.wall ∪ q.fixed.image t.p.getVert) ∪ q.D

def extra := q.groups.biUnion (Bisect.proj t q.cut)

def allCuts := q.groups.biUnion q.cut

def S₀ := q.H ∪ q.allCuts

def S₁ (front : Finset V) := q.S₀ ∪ front

def before (i j : ℕ) := q.H ∪ q.cut (q.group i) ∪ q.cut (q.group j)

def stop := (q.wall ∪ q.fixed.image t.p.getVert) ∪ q.allCuts

def key (i : ℕ) := q.H ∪ q.cut (q.group i)

def target := Grid.refined t.p.length q.g q.fixed

def leaf := Grid.refined t.p.length q.g (q.fixed ∪ q.extra)

def cfg : Grow.Config t where
  labels := q.labels
  T := q.g
  Z := t.p.length + 1
  D := q.D
  I := q.I
  ban _ := q.stop
  stop := q.stop
  block := q.target
  slot := q.leaf

def barriers : Count.Barriers where
  single := q.fixed
  pref := ∅
  walls := fun i => (q.key i ∩ P).image t.idx

/-- Input supplied by the common windows and the individual searches. -/
structure Valid : Prop where
  pos : 0 < q.g
  miss : Disjoint P q.D
  fixed_le : ∀ x ∈ q.fixed, x ≤ t.p.length
  blocks : ∀ x y, x ≤ t.p.length → y ≤ t.p.length →
    q.target x = q.target y → t.p.getVert x ∈ q.wall → t.p.getVert y ∈ q.wall
  window : ∀ i ∈ q.labels, i < q.last i ∧ q.last i ≤ t.p.length
  disjoint : ∀ i ∈ q.labels, ∀ j ∈ q.labels, i < j → q.last i < j
  pins : ∀ i ∈ q.labels, ({i,i+1,q.last i} : Finset ℕ) ⊆ q.fixed
  separate : Bisect.Separates G q.labels q.group q.I q.H q.cut

/-- Only a genuine test in a single surviving two-group component
is excluded. The records may use any number of receivers there. -/
def NoDirect : Prop :=
  ∀ i ∈ q.labels, ∀ j ∈ q.labels, q.group i ≠ q.group j →
    ∀ L : Finset V, Component G (q.before i j) L →
      ¬ Disjoint L (q.I i) → ¬ Disjoint L (q.I j) →
      ∀ m : Forbid.Mask V, Forbid.Test t.p (q.W i) (q.W j) m q.g q.g →
        m.used t.p ⊆ L → False

def total := ∑ g ∈ q.groups, (q.cut g).card

def budget (n depth : ℕ) :=
  Bisect.amount n q.g depth q.groups.card q.fixed.card q.total

def Separated (front : Finset V) : Prop :=
  ∀ i ∈ q.labels, ∀ j ∈ q.labels, ∀ u ∈ q.I i, ∀ v ∈ q.I j,
    ∀ p : G.Walk u v, Disjoint p.support.toFinset (q.S₁ front) → i = j

structure Result (n depth : ℕ) (front : Finset V) : Prop where
  small : front.card ≤ q.budget n depth
  fresh : Disjoint front q.S₀
  keeps : ∀ i ∈ q.labels, Disjoint front (q.I i)
  apart : q.Separated front

end Data
end LargeTransversals.Upper.Cube.Joint

end

end

section

noncomputable section

/-!
# Two simultaneous partitions

The coarse target is stationary. The cells of the timing rule are
its subdivisions at the cuts of every group. For a comparison only
the individual cuts of the tested labels are private obstacles.
-/

namespace LargeTransversals.Upper.Cube.Joint.Data
open Finset SimpleGraph Search Search.Grow

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} {P : Finset V} {σ : ℕ}
    {t : Track G P σ} {q : Data t} {i x y z u : ℕ} {v : V}

theorem stop_eq (q : Data t) : q.stop ∪ q.D = q.S₀ := by
  ext
  simp only [S₀,H,stop,mem_union]
  tauto

theorem group_mem (hi : i ∈ q.labels) : q.group i ∈ q.groups :=
  mem_image_of_mem _ hi

theorem pin_stop (hx : x ∈ q.fixed) : t.p.getVert x ∈ q.stop :=
  mem_union_left _ (mem_union_right _ (mem_image_of_mem _ hx))

theorem extra_iff :
    x ∈ q.extra ↔ x ≤ t.p.length ∧ t.p.getVert x ∈ q.allCuts := by
  constructor
  · intro hx
    obtain ⟨b,hb,mem⟩ := mem_biUnion.mp hx
    obtain ⟨le,m⟩ := Bisect.mem_proj.mp mem
    exact ⟨le,mem_biUnion.mpr ⟨b,hb,m⟩⟩
  · rintro ⟨le,hx⟩
    obtain ⟨b,hb,mem⟩ := mem_biUnion.mp hx
    exact mem_biUnion.mpr ⟨b,hb,Bisect.mem_proj.mpr ⟨le,mem⟩⟩

theorem extra_stop (hx : x ∈ q.extra) : t.p.getVert x ∈ q.stop :=
  mem_union_right _ (extra_iff.mp hx).2

theorem key_stop (hi : i ∈ q.labels) (hm : v ∈ q.key i) (nd : v ∉ q.D) :
    v ∈ q.stop := by
  rcases mem_union.mp hm with base | cut
  · exact mem_union_left _ ((mem_union.mp base).resolve_right nd)
  · exact mem_union_right _ (mem_biUnion.mpr ⟨q.group i,group_mem hi,cut⟩)

theorem walls_iff :
    x ∈ q.barriers.walls i ↔ x ≤ t.p.length ∧ t.p.getVert x ∈ q.key i := by
  constructor
  · intro hx
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hx
    obtain ⟨a,b⟩ := mem_inter.mp hv
    exact ⟨t.idx_le b,by rwa [t.getVert_idx b]⟩
  · exact fun ⟨bd,hw⟩ => mem_image.mpr
      ⟨_,mem_inter.mpr ⟨hw,t.mem _⟩,t.idx_getVert bd⟩

theorem extra_sub : q.extra ⊆ q.labels.biUnion q.barriers.walls := by
  intro x hx
  obtain ⟨b,hb,m⟩ := mem_biUnion.mp hx
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hb
  obtain ⟨le,mem⟩ := Bisect.mem_proj.mp m
  exact mem_biUnion.mpr ⟨i,hi,walls_iff.mpr ⟨le,mem_union_right _ mem⟩⟩

theorem leaf_target (same : q.leaf x = q.leaf y) : q.target x = q.target y := by
  have le {u v : ℕ} (lt : u < v) (same : q.leaf u = q.leaf v) :
      q.target u = q.target v :=
    Grid.refined_same lt.le (Grid.refined_parts same).1
      (fun _ hc a b => Grid.refined_clear same lt a b (mem_union_left _ hc))
  rcases lt_trichotomy x y with a | a | a
  · exact le a same
  · rw [a]
  · exact (le a same.symm).symm

theorem split (hx : q.cfg.Regular x) (lt : x < y) (same : q.target x = q.target y)
    (ne : q.leaf x ≠ q.leaf y) :
    ∃ c ∈ q.labels.biUnion q.barriers.walls, x < c ∧ c ≤ y := by
  by_contra! missing
  apply ne
  apply Grid.refined_same lt.le (Grid.refined_parts same).1
  intro c hc l r
  rcases mem_union.mp hc with a | a
  · exact Grid.refined_clear same lt l r a
  · rcases l.eq_or_lt with rfl | strict
    · exact hx.2.1 (extra_stop a)
    · exact (missing c (extra_sub a) strict).not_ge r

namespace Valid
variable (h : q.Valid)
include h

theorem pin (hi : i ∈ q.labels) : i ∈ q.fixed ∧ i+1 ∈ q.fixed ∧ q.last i ∈ q.fixed :=
  ⟨h.pins i hi (by simp),h.pins i hi (by simp),h.pins i hi (by simp)⟩

theorem window_block (hi : i ∈ q.labels) (same : q.target x = q.target y)
    (hx : (q.W i).contains x) : (q.W i).contains y :=
  ⟨(Grid.refined_side (h.pin hi).2.1 same).1.mp hx.1,
   (Grid.refined_side (h.pin hi).2.2 same).2.mp hx.2⟩

theorem at_issuer (hi : i ∈ q.labels) (hx : x ≤ t.p.length) :
    t.p.getVert x ∈ q.I i ↔ (q.W i).contains x := by
  rw [I,t.mem_span_iff (h.window i hi).2,t.idx_getVert hx]
  exact and_iff_right (t.mem _)

theorem stable (hx : x ≤ t.p.length) (hy : y ≤ t.p.length) (same : q.target x = q.target y) :
    t.p.getVert x ∈ q.H → t.p.getVert y ∈ q.H := by
  intro m
  rcases mem_union.mp ((mem_union.mp m).resolve_right (Finset.disjoint_left.mp h.miss (t.mem x))) with a | b
  · exact mem_union_left _ (mem_union_left _ (h.blocks _ _ hx hy same a))
  · obtain ⟨w,hw,e⟩ := mem_image.mp b
    have eq := t.hp.getVert_injOn (h.fixed_le w hw) hx e
    have xy := Grid.refined_single (eq ▸ hw : x ∈ q.fixed) same
    exact xy ▸ m

theorem stop_stable (hx : x ≤ t.p.length) (hy : y ≤ t.p.length)
    (same : q.leaf x = q.leaf y) (atx : t.p.getVert x ∈ q.stop) :
    t.p.getVert y ∈ q.stop := by
  rcases mem_union.mp atx with first | second
  · have m := h.stable hx hy (leaf_target same) (mem_union_left _ first)
    exact mem_union_left _ ((mem_union.mp m).resolve_right
      (Finset.disjoint_left.mp h.miss (t.mem y)))
  · have extra := extra_iff.mpr ⟨hx,second⟩
    have eq := Grid.refined_single (mem_union_right q.fixed extra) same
    exact eq ▸ atx

theorem regular (hx : q.cfg.Regular x) (hy : y ≤ t.p.length)
    (same : q.leaf x = q.leaf y) : q.cfg.Regular y := by
  refine ⟨hy,fun e => hx.2.1 (h.stop_stable hy hx.1 same.symm e),?_⟩
  intro bad
  obtain ⟨i,hi,m⟩ := Config.mem_starts.mp bad
  have src := h.window_block hi (leaf_target same.symm) ((h.at_issuer hi hy).mp m)
  exact hx.2.2 (Config.mem_starts.mpr ⟨_,hi,(h.at_issuer hi hx.1).mpr src⟩)

theorem setup : Setup q.cfg where
  inside i _ := t.span_subset (i+1) (q.last i)
  unique i hi j hj v a b := by
    obtain ⟨_,l,r⟩ := (t.mem_span_iff (h.window _ hi).2).mp a
    obtain ⟨_,lo,up⟩ := (t.mem_span_iff (h.window _ hj).2).mp b
    rcases lt_trichotomy i j with lt | e | gt
    · have := h.disjoint i hi j hj lt
      omega
    · exact e
    · have := h.disjoint j hj i hi gt
      omega
  free i _ _ hv hs := ⟨Finset.disjoint_left.mp h.miss (t.span_subset (i+1) (q.last i) hv),hs⟩

theorem wall_stop (hi : i ∈ q.labels) (hx : x ∈ q.barriers.walls i) :
    t.p.getVert x ∈ q.stop :=
  key_stop hi (walls_iff.mp hx).2 (Finset.disjoint_left.mp h.miss (t.mem _))

theorem terrain : Terrain q.cfg q.barriers q.W q.g where
  toSetup := h.setup
  bounds _ hi := h.window _ hi
  start_eq _ _ := rfl
  short _ _ _ _ eq := Grid.refined_width h.pos eq
  convex := Grid.refined_convex _ _ _
  slot x y z hx hz same xy yz := by
    have eq : q.leaf x = q.leaf y :=
      Grid.refined_convex _ _ _ x y z xy yz hz.1 same
    exact ⟨h.regular hx (yz.trans hz.1) eq,eq,leaf_target eq⟩
  own _ hi _ _ _ _ eq := h.window_block hi eq
  ban _ hi _ hx := h.wall_stop hi hx
  stop _ hi _ hx := h.wall_stop hi hx
  outside _ _ := notMem_empty _
  split _ _ hx _ lt same ne := Data.split hx lt same ne

theorem reserve : Reservations q.cfg q.barriers q.W ∅ q.key q.wall q.fixed where
  miss := h.miss
  old _ mem _ := mem_union_left _ (mem_union_left _ mem)
  obstacle _ hi _ mem nd := key_stop hi mem nd
  forbidden _ hi _ mem nd := key_stop hi mem nd
  wall _ _ _ le mem := walls_iff.mpr ⟨le,mem⟩
  fixed_stop _ mem _ := pin_stop mem
  single _ mem _ _ _ e := Grid.refined_single mem e
  prefix_stop _ bad := False.elim (notMem_empty _ bad)
  prefix_ban _ bad := False.elim (notMem_empty _ bad)
  prefix_block _ bad := False.elim (notMem_empty _ bad)
  prefix_unique _ bad := False.elim (notMem_empty _ bad)

theorem core : Count.Core q.cfg q.barriers q.W q.g where
  toTerrain := h.terrain
  forward _ _ := Nat.lt_succ_self _
  separation _ hi _ hj lt := h.disjoint _ hi _ hj lt
  prefixStop i hi x a b := by
    have xi : x = i := le_antisymm (Nat.le_of_lt_succ b) a
    subst x
    exact pin_stop (h.pin hi).1

theorem common : Bisect.Common q.cfg q.group q.groups q.H q.cut q.fixed q.extra q.target q.g where
  labels _ hi := group_mem hi
  tgt := rfl
  leaf := rfl
  horizon := rfl
  positive := h.pos
  covers _ hg := subset_biUnion_of_mem _ hg
  stop _ hx _ := extra_stop hx
  base := by change q.H ⊆ q.stop ∪ q.D; rw [stop_eq]; exact subset_union_left
  stable _ _ l r e := h.stable l r e
  obstacles a ha := by
    change q.cut a ⊆ q.stop ∪ q.D
    rw [stop_eq]
    exact (subset_biUnion_of_mem q.cut ha).trans subset_union_right
  separate := h.separate

end Valid
end LargeTransversals.Upper.Cube.Joint.Data

end

end

section

noncomputable section

/-! # Closing a two-group component under cables and ordinary ranges -/

namespace LargeTransversals.Upper.Cube.Joint
open Finset SimpleGraph Search Search.Forbid Search.Restore

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} {P : Finset V} {σ : ℕ}
    {H L U : Finset V} {u v w : V}

namespace Component

theorem exists_mem [Fintype V] (G : SimpleGraph V) (out : v ∉ H) :
    ∃ L, Component G H L ∧ v ∈ L := by
  classical
  let systems := ((univ : Finset V).powerset).filter fun W =>
    v ∈ W ∧ ConnectedOn G W ∧ Disjoint W H
  have one : ({v} : Finset V) ∈ systems :=
    mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _),mem_singleton_self _,
      ConnectedOn.single _ _,Finset.disjoint_singleton_left.mpr out⟩
  obtain ⟨L,m,top⟩ := systems.exists_max_image Finset.card ⟨_,one⟩
  obtain ⟨a,conn,miss⟩ := (mem_filter.mp m).2
  refine ⟨L,⟨conn,miss,?_⟩,a⟩
  intro U c d meet
  have good : L ∪ U ∈ systems := mem_filter.mpr
    ⟨mem_powerset.mpr (subset_univ _),mem_union_left _ a,conn.union c meet,
      Finset.disjoint_union_left.mpr ⟨miss,d⟩⟩
  have eq : L = L ∪ U := Finset.eq_of_subset_of_card_le subset_union_left (top _ good)
  exact subset_union_right.trans eq.ge

theorem absorb_mem (h : Component G H L) (c : ConnectedOn G U)
    (d : Disjoint U H) (m : v ∈ L) (n : v ∈ U) : U ⊆ L :=
  h.absorb U c d (Finset.not_disjoint_iff.mpr ⟨v,m,n⟩)

theorem walk (h : Component G H L) (p : G.Walk u v)
    (d : Disjoint p.support.toFinset H) (m : v ∈ L) : p.support.toFinset ⊆ L :=
  h.absorb_mem (walk_connectedOn p) d m (List.mem_toFinset.mpr p.end_mem_support)

theorem cable {r : G.Walk u w} (h : Component G H L) (c : Cable r v)
    (source : r.getVert c.pivot ∉ H) (inside : Disjoint c.inside H) (m : v ∈ L) :
    r.getVert c.pivot ∈ L ∧ c.inside ⊆ L := by
  have sub : c.path.support.toFinset ⊆ L := by
    apply h.walk c.path _ m
    refine Finset.disjoint_left.mpr ?_
    intro x hx bad
    have np : x ≠ r.getVert c.pivot := fun e => source (e ▸ bad)
    have nv : x ≠ v := fun e => Finset.disjoint_left.mp h.free m (e ▸ bad)
    exact Finset.disjoint_left.mp inside
      ((c.mem_inside _).mpr ⟨List.mem_toFinset.mp hx,np,nv⟩) bad
  exact ⟨sub (List.mem_toFinset.mpr c.path.start_mem_support),
    fun _ hx => sub (List.mem_toFinset.mpr ((c.mem_inside _).mp hx).1)⟩

variable {t : Track G P σ} {M : Mask V} {a b c d l p r x y : ℕ}

theorem interval (h : Component G H L) (free : Disjoint (M.used t.p) H)
    (body : ∀ z, l ≤ z → z ≤ r → z ∈ M.body)
    (lr : l ≤ r) (br : r ≤ t.p.length) (lx : l ≤ x) (xr : x ≤ r)
    (loc : t.p.getVert x ∈ L) : t.span l r ⊆ L := by
  refine h.absorb_mem (t.span_conn lr br) (free.mono_left ?_) loc
    (t.mem_span.mpr ⟨_,lx,xr,rfl⟩)
  intro v hv
  obtain ⟨z,lo,hi,rfl⟩ := t.mem_span.mp hv
  exact mem_union_right _ (mem_image_of_mem _ (mem_union_right _ (body z lo hi)))

theorem range (h : Component G H L) (free : Disjoint (M.used t.p) H)
    {F : File ℕ t.p} {B : Window} {T s : ℕ} (inside : M.incident ⊆ M.body) (bound : Bounds M B T F)
    (hx : Clock.InRange (F.book.tags s) x)
    (hy : Clock.InRange (F.book.tags s) y) (loc : t.p.getVert x ∈ L) :
    t.p.getVert y ∈ L := by
  have inr : ∀ z, min x y ≤ z → z ≤ max x y → z ∈ M.body := by
    intro z lo hi
    have here := hx.between hy lo hi
    exact inside (bound.ordinary z ⟨s,here⟩)
  have bd (a : ℕ) (e : Clock.InRange (F.book.tags s) a) : a ≤ t.p.length := by
    obtain ⟨_,_,j,hj,_,le⟩ := e
    exact le.trans (F.tag_le _ _ hj)
  have sub := h.interval free inr (min_le_max) (max_le (bd _ hx) (bd _ hy))
    (min_le_left _ _) (le_max_left _ _) loc
  exact sub (t.mem_span.mpr ⟨_,min_le_right _ _,le_max_right _ _,rfl⟩)

end Component

end LargeTransversals.Upper.Cube.Joint

end

end

section

noncomputable section

/-! # Restriction of a recorded history to a single component -/

namespace LargeTransversals.Upper.Cube.Joint
open Finset SimpleGraph Search Search.Forbid Search.Restore

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} {P : Finset V} {σ : ℕ}
    {t : Track G P σ} {H L : Finset V} {u v w : V} {M : Mask V}
    {A B : Window} {T d c x y s : ℕ} {F : File ℕ t.p}

structure Focus (t : Track G P σ) (M : Mask V) (H L : Finset V) : Prop where
  room : Component G H L
  free : Disjoint (M.used t.p) H
  inside : M.incident ⊆ M.body

namespace Focus

variable (h : Focus t M H L)

def mask (t : Track G P σ) (M : Mask V) (L : Finset V) : Mask V where
  starts := M.starts.filter fun x => t.p.getVert x ∈ L
  body := M.body.filter fun x => t.p.getVert x ∈ L
  incident := M.incident.filter fun x => t.p.getVert x ∈ L
  outside := M.outside ∩ L

theorem valid (v : M.Valid t.p A B) : (mask t M L).Valid t.p A B where
  first := v.first
  second := v.second
  separate := v.separate
  issued _ hx := v.issued _ (mem_filter.mp hx).1
  inside := filter_subset_filter _ v.inside
  regular _ hx := v.regular _ (mem_filter.mp hx).1
  external _ hx := v.external _ (mem_inter.mp hx).1

theorem mask_used : (mask t M L).used t.p ⊆ L := by
  intro v hv
  rcases mem_union.mp hv with h | h
  · exact (mem_inter.mp h).2
  · obtain ⟨x,hx,rfl⟩ := mem_image.mp h
    exact (mem_union.mp hx).elim (fun h => (mem_filter.mp h).2) (fun h => (mem_filter.mp h).2)

def book (t : Track G P σ) (L : Finset V) (F : File ℕ t.p) : Clock.Book ℕ where
  tags s := (F.book.tags s).filter fun x => t.p.getVert x ∈ L
  time := F.book.time
  send := F.book.send
  live := F.book.live
  apart _ _ ne _ a b := F.book.apart _ _ ne _
    (a.mono (filter_subset _ _)) (b.mono (filter_subset _ _))

theorem tag_sub (hx : x ∈ (book t L F).tags s) : x ∈ F.book.tags s :=
  (mem_filter.mp hx).1

include h

theorem retained (b : Bounds M A T F) (pos : t.p.getVert x ∈ L)
    (hx : Clock.InRange (F.book.tags s) x) (hy : y ∈ F.book.tags s) :
    y ∈ (book t L F).tags s :=
  mem_filter.mpr ⟨hy,h.room.range h.free h.inside b hx (Clock.inRange_of_mem hy) pos⟩

theorem ticket (b : Bounds M A T F) (pos : t.p.getVert x ∈ L)
    (r : F.book.Ticket s x c d) : (book t L F).Ticket s x c d := by
  refine ⟨r.positive,r.arrive,fun a => r.tagged (tag_sub a),?_⟩
  obtain ⟨l,hl,u,hu,lx,xu,cost⟩ := r.ready
  exact ⟨l,h.retained b pos r.ready.inRange hl,u,h.retained b pos r.ready.inRange hu,lx,xu,cost⟩

theorem used (b : Bounds M A T F) (p : Places F x) : t.p.getVert x ∈ M.used t.p :=
  mem_union_right _ (mem_image_of_mem _ (mem_union.mpr (p.imp (fun a => (b.source _ a).2)
    (fun a => h.inside (b.ordinary x a)))))

theorem carry {c : Cable t.p v} (b : Bounds M A T F)
    (source : Places F c.pivot) (inner : c.inside ⊆ M.outside) (pos : v ∈ L) :
    t.p.getVert c.pivot ∈ L ∧ c.inside ⊆ L :=
  h.room.cable c (Finset.disjoint_left.mp h.free (h.used b source))
    (h.free.mono_left (inner.trans subset_union_left)) pos

theorem link (b : Bounds M A T F) (hy : y ∈ F.book.tags s) (pos : t.p.getVert y ∈ L) :
    t.p.getVert (F.link s y hy).pivot ∈ L ∧ (F.link s y hy).inside ⊆ L := by
  apply h.carry b _ (fun _ e => b.exterior _ ⟨s,y,hy,e⟩) pos
  rcases F.rule s y hy with ⟨m,_⟩ | ⟨j,hj,_⟩
  · exact Or.inl m
  · exact Or.inr ⟨j,Clock.inRange_of_mem hj⟩

def file (b : Bounds M A T F) : File ℕ t.p where
  book := book t L F
  start := F.start.filter (fun x => t.p.getVert x ∈ L)
  horizon := F.horizon
  start_le _ a := F.start_le _ (mem_filter.mp a).1
  tag_le _ _ a := F.tag_le _ _ (tag_sub a)
  early _ _ a := F.early _ _ (tag_sub a)
  link s y a := F.link s y (tag_sub a)
  rule s y hy := by
    have pos := (h.link b (tag_sub hy) (mem_filter.mp hy).2).1
    rcases F.rule s y (tag_sub hy) with ⟨m,l⟩ | ⟨j,m,a⟩
    · exact Or.inl ⟨mem_filter.mpr ⟨m,pos⟩,l⟩
    · exact Or.inr ⟨j,mem_filter.mpr ⟨m,pos⟩,h.ticket b pos a⟩
  separate i y hy j z hz := F.separate i y (tag_sub hy) j z (tag_sub hz)

theorem place_sub {b : Bounds M A T F} (hx : Places (h.file b) x) : Places F x := by
  rcases hx with st | ⟨s,r⟩
  · exact Or.inl (mem_filter.mp st).1
  · exact Or.inr ⟨s,r.mono (filter_subset _ _)⟩

theorem ext_sub {b : Bounds M A T F} (e : Interior (h.file b) w) : Interior F w := by
  obtain ⟨s,y,hy,a⟩ := e
  exact ⟨s,y,tag_sub hy,a⟩

theorem local_bounds (b : Bounds M A T F) : Bounds (mask t M L) A T (h.file b) where
  early := b.early
  source x hx := by
    obtain ⟨a,p⟩ := mem_filter.mp hx
    exact ⟨(b.source x a).1,mem_filter.mpr ⟨(b.source x a).2,p⟩⟩
  ordinary x hx := by
    obtain ⟨s,r⟩ := hx
    have orig := r.mono (show (h.file b).book.tags s ⊆ F.book.tags s from filter_subset _ _)
    obtain ⟨y,hy,_⟩ := r
    have pos : t.p.getVert y ∈ L := (mem_filter.mp hy).2
    exact mem_filter.mpr ⟨b.ordinary x ⟨s,orig⟩,
      h.room.range h.free h.inside b (Clock.inRange_of_mem (tag_sub hy)) orig pos⟩
  exterior w hx := by
    obtain ⟨s,y,hy,a⟩ := hx
    exact mem_inter.mpr ⟨b.exterior w ⟨s,y,tag_sub hy,a⟩,
      (h.link b (tag_sub hy) (mem_filter.mp hy).2).2 a⟩

end Focus
end LargeTransversals.Upper.Cube.Joint

end

end

section

noncomputable section

/-! # The final cable and the temporary pivot after restriction -/

namespace LargeTransversals.Upper.Cube.Joint
open Finset SimpleGraph Search Search.Forbid Search.Restore

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} {P : Finset V} {σ : ℕ}
    {t : Track G P σ} {H L : Finset V} {u v w : V} {M : Mask V}
    {A B : Window} {T g d c x y s : ℕ} {F : File ℕ t.p}

theorem start_of_tag (hy : y ∈ F.book.tags s) : F.start.Nonempty := by
  suffices aux : ∀ d, ∀ s y, y ∈ F.book.tags s → F.book.time y ≤ d → F.start.Nonempty from
    aux _ s y hy le_rfl
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro i z hz bound
    rcases F.rule i z hz with ⟨a,_⟩ | ⟨j,m,pay⟩
    · exact ⟨_,a⟩
    · have low := pay.tagged m
      have pos := pay.positive
      have high := pay.arrive
      exact ih (F.book.time (F.link i z hz).pivot) (by omega) j _ m le_rfl

theorem start_of_ticket (pay : F.book.Ticket s x c d) : F.start.Nonempty := by
  obtain ⟨l,hl,_⟩ := pay.ready
  exact start_of_tag hl

theorem start_of_head (a : Head t.p v) : a.F.start.Nonempty := by
  rcases a.ready.source with ⟨st,_⟩ | ⟨_,pay⟩
  · exact ⟨_,st⟩
  · exact start_of_ticket pay

theorem start_of_pivot (a : Pivot t.p x) : a.F.start.Nonempty := by
  rcases a.source with st | ⟨_,pay⟩
  · exact ⟨_,st⟩
  · exact start_of_ticket pay

theorem pivot_place (a : Pivot t.p x) : Places a.F x :=
  a.source.imp_right (fun ⟨s,p⟩ => ⟨s,p.ready.inRange⟩)

theorem head_place (a : Head t.p v) : Places a.F a.c.pivot :=
  a.ready.source.imp And.left (fun ⟨s,p⟩ => ⟨s,p.ready.inRange⟩)

namespace Focus

variable (h : Focus t M H L)

section Head
variable {a : Head t.p v} (b : a.Bounded M A T) (loc : v ∈ L)

include h b loc in
theorem head_part : t.p.getVert a.c.pivot ∈ L ∧ a.c.inside ⊆ L :=
  h.carry b.toBounds (head_place a) b.last loc

def head (h : Focus t M H L) (b : a.Bounded M A T) (loc : v ∈ L) : Head t.p v where
  F := h.file b.toBounds
  c := a.c
  budget := a.budget
  ready := by
    have p := (h.head_part b loc).1
    refine ⟨?_,fun _ _ hy => a.ready.separate _ _ (tag_sub hy)⟩
    rcases a.ready.source with ⟨s,c⟩ | ⟨j,pay⟩
    · exact Or.inl ⟨mem_filter.mpr ⟨s,p⟩,c⟩
    · exact Or.inr ⟨j,h.ticket b.toBounds p pay⟩

theorem head_bounded : (h.head b loc).Bounded (mask t M L) A T :=
  ⟨h.local_bounds b.toBounds,b.length,subset_inter b.last (h.head_part b loc).2⟩

theorem off_sub (e : (h.head b loc).Off w) : a.Off w :=
  e.imp_right (h.ext_sub (b := b.toBounds))

theorem head_places (e : Places (h.head b loc).F y) : Places a.F y :=
  h.place_sub (b := b.toBounds) e

end Head

section Pivot
variable {a : Pivot t.p x} (b : a.Bounded M A T g) (loc : t.p.getVert x ∈ L)

def pivot (h : Focus t M H L) (b : a.Bounded M A T g) (loc : t.p.getVert x ∈ L) : Pivot t.p x where
  F := h.file b.toBounds
  bound := a.bound
  source := by
    rcases a.source with st | ⟨s,pay⟩
    · exact Or.inl (mem_filter.mpr ⟨st,loc⟩)
    · exact Or.inr ⟨s,h.ticket b.toBounds loc pay⟩

theorem pivot_bounded : (h.pivot b loc).Bounded (mask t M L) A T g :=
  ⟨h.local_bounds b.toBounds,fun n => b.length (fun st => n (mem_filter.mpr ⟨st,loc⟩))⟩

end Pivot

theorem hh_apart {a : Head t.p u} {b : Head t.p v}
    (first : a.Bounded M A T) (second : b.Bounded M B T) (hu : u ∈ L) (hv : v ∈ L)
    (old : Apart a.F b.F a.Off b.Off) :
    Apart (h.head first hu).F (h.head second hv).F
      (h.head first hu).Off (h.head second hv).Off :=
  ⟨fun _ p q => old.1 _ (h.head_places first hu p) (h.head_places second hv q),
   fun _ p q => old.2 _ (h.off_sub first hu p) (h.off_sub second hv q)⟩

theorem hp_apart {a : Head t.p u} {b : Pivot t.p x}
    (first : a.Bounded M A T) (second : b.Bounded M B T g)
    (hu : u ∈ L) (hv : t.p.getVert x ∈ L)
    (old : Apart a.F b.F a.Off (Interior b.F)) :
    Apart (h.head first hu).F (h.pivot second hv).F
      (h.head first hu).Off (Interior (h.pivot second hv).F) :=
  ⟨fun _ p q => old.1 _ (h.head_places first hu p) (h.place_sub (b := second.toBounds) q),
   fun _ p q => old.2 _ (h.off_sub first hu p) (h.ext_sub (b := second.toBounds) q)⟩

end Focus
end LargeTransversals.Upper.Cube.Joint

end

end

section

noncomputable section

/-!
# Localization of the three types of meeting

The two alternatives for a temporary bracket need only lie in the
same component as the middle hit. The bracket belongs to the test
in its entirety, so this follows from the connecting track segment.
-/

namespace LargeTransversals.Upper.Cube.Joint
open Finset SimpleGraph Search Search.Forbid Search.Restore

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} {P : Finset V} {σ : ℕ}
    {t : Track G P σ} {H L : Finset V} {u v w : V} {M : Mask V}
    {A B : Window} {T g x y s : ℕ} {F : File ℕ t.p}

def Starts (t : Track G P σ) (M : Mask V) (A : Window) (L : Finset V) : Prop :=
  ∃ x ∈ M.starts, A.contains x ∧ t.p.getVert x ∈ L

theorem has_start (b : Bounds (Focus.mask t M L) A T F) (active : F.start.Nonempty) :
    Starts t (Focus.mask t M L) A L := by
  obtain ⟨x,hx⟩ := active
  obtain ⟨m,n⟩ := b.source x hx
  exact ⟨x,n,m,(mem_filter.mp n).2⟩

theorem both_starts (c : Conflict t.p A B (Focus.mask t M L) T g) :
    Starts t (Focus.mask t M L) A L ∧ Starts t (Focus.mask t M L) B L := by
  cases c with
  | meet a b l r _ _ _ _ =>
    exact ⟨has_start l.toBounds (start_of_head a),has_start r.toBounds (start_of_head b)⟩
  | direct a b l r _ =>
    exact ⟨has_start l.toBounds (start_of_head a),has_start r.toBounds (start_of_pivot b)⟩
  | bracket a b _ l r _ _ _ _ _ _ _ _ _ _ _ =>
    exact ⟨has_start l.toBounds (start_of_head a),has_start r.toBounds (start_of_head b)⟩

section
variable [Fintype V]

theorem local_conflict (v : M.Valid t.p A B) (free : Disjoint (M.used t.p) H)
    (c : Conflict t.p A B M T g) :
    ∃ L, Component G H L ∧ Conflict t.p A B (Focus.mask t M L) T g := by
  cases c with
  | @meet w a b left right point first second apart =>
    have clear := Finset.disjoint_left.mp free (mem_union_left _ point)
    obtain ⟨L,comp,hit⟩ := Component.exists_mem G clear
    have h : Focus t M H L := ⟨comp,free,v.inside⟩
    exact ⟨L,comp,.meet (h.head left hit) (h.head right hit)
      (h.head_bounded left hit) (h.head_bounded right hit) (mem_inter.mpr ⟨point,hit⟩)
      (fun e => first (h.off_sub left hit e)) (fun e => second (h.off_sub right hit e))
      (h.hh_apart left right hit hit apart)⟩
  | @direct x a b left right apart =>
    have use : t.p.getVert x ∈ M.used t.p := by
      apply mem_union_right
      apply mem_image_of_mem
      exact mem_union.mpr ((pivot_place b).imp (fun e => (right.source x e).2)
        (fun e => v.inside (right.ordinary x e)))
    obtain ⟨L,comp,hit⟩ := Component.exists_mem G (Finset.disjoint_left.mp free use)
    have h : Focus t M H L := ⟨comp,free,v.inside⟩
    exact ⟨L,comp,.direct (h.head left hit) (h.pivot right hit)
      (h.head_bounded left hit) (h.pivot_bounded right hit)
      (h.hp_apart left right hit hit apart)⟩
  | @bracket x y z a b e left mid right xy yz small hits gap west east center sepL sepR =>
    have use : t.p.getVert y ∈ M.used t.p :=
      mem_union_right _ (mem_image_of_mem _ (mem_union_right _ (v.inside hits.2.1)))
    obtain ⟨L,comp,hit⟩ := Component.exists_mem G (Finset.disjoint_left.mp free use)
    have h : Focus t M H L := ⟨comp,free,v.inside⟩
    have inc := comp.interval free gap (xy.trans yz).le
      (v.regular z (v.inside hits.2.2)).1 xy.le yz.le hit
    have lx := inc (t.mem_span.mpr ⟨x,le_rfl,(xy.trans yz).le,rfl⟩)
    have rz := inc (t.mem_span.mpr ⟨z,(xy.trans yz).le,le_rfl,rfl⟩)
    refine ⟨L,comp,.bracket (h.head left lx) (h.head mid hit) (h.head right rz)
      (h.head_bounded left lx) (h.head_bounded mid hit) (h.head_bounded right rz)
      xy yz small ⟨mem_filter.mpr ⟨hits.1,lx⟩,mem_filter.mpr ⟨hits.2.1,hit⟩,
        mem_filter.mpr ⟨hits.2.2,rz⟩⟩ ?_ ?_ ?_ ?_ (h.hh_apart left mid lx hit sepL)
      (h.hh_apart right mid rz hit sepR)⟩
    · exact fun i a b => mem_filter.mpr ⟨gap i a b,inc (t.mem_span.mpr ⟨i,a,b,rfl⟩)⟩
    · exact fun i a b f => west i a b (h.head_places left lx f)
    · exact fun i a b f => east i a b (h.head_places right rz f)
    · exact fun i a b f => center i a b (h.head_places mid hit f)

/-- In any component realizing the meeting we retain the actual cable
path, merely discarding records which the replay cannot reach. -/
theorem local_test (test : Test t.p A B M T g) (free : Disjoint (M.used t.p) H) :
    ∃ L, Component G H L ∧ Starts t (Focus.mask t M L) A L ∧
      Starts t (Focus.mask t M L) B L ∧ Test t.p A B (Focus.mask t M L) T g := by
  rcases test.conflict with c | c
  · obtain ⟨L,r,f⟩ := local_conflict test.valid free c
    obtain ⟨ha,hb⟩ := both_starts f
    exact ⟨L,r,ha,hb,Focus.valid test.valid,Or.inl f⟩
  · obtain ⟨L,r,f⟩ := local_conflict test.valid.swap free c
    obtain ⟨hb,ha⟩ := both_starts f
    exact ⟨L,r,ha,hb,Focus.valid test.valid,Or.inr f⟩

end
end LargeTransversals.Upper.Cube.Joint

end

end

section

noncomputable section

/-! # From local conflicts in two-group components to a global prohibition -/

namespace LargeTransversals.Upper.Cube.Joint.Data
open Finset SimpleGraph Search Search.Forbid

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} {P : Finset V} {σ : ℕ}
    {t : Track G P σ} {q : Data t} {M : Mask V} {i j : ℕ}

theorem before_eq (q : Data t) (i j : ℕ) :
    q.before i j = q.key i ∪ q.key j := by
  ext w
  simp only [before,key,mem_union]
  tauto

theorem starts_touch {L : Finset V} (h : Starts t M (q.W i) L) :
    ¬ Disjoint L (q.I i) := by
  obtain ⟨x,_,a,b⟩ := h
  exact Finset.not_disjoint_iff.mpr ⟨_,b,t.mem_span.mpr ⟨x,a.1,a.2,rfl⟩⟩

namespace Valid

variable [Fintype V] (h : q.Valid)
include h

/-- The two histories need not already be in one component. Restricting
their records supplies a local test whenever a meeting is possible. -/
theorem exclusion_aux (no : q.NoDirect) (hi : i ∈ q.labels) (hj : j ∈ q.labels)
    (test : Test t.p (q.W i) (q.W j) M q.g q.g)
    (free : Disjoint (M.used t.p) (q.before i j)) : i = j := by
  obtain ⟨L,comp,left,right,trial⟩ := local_test test free
  have a := starts_touch (q:=q) (i:=i) left
  have b := starts_touch (q:=q) (i:=j) right
  by_cases g : q.group i = q.group j
  · obtain ⟨u,lu,iu⟩ := Finset.not_disjoint_iff.mp a
    obtain ⟨v,lv,jv⟩ := Finset.not_disjoint_iff.mp b
    obtain ⟨p,sub⟩ := comp.connected _ lu _ lv
    exact h.separate i hi j hj g u iu v jv p
      (comp.free.mono sub subset_union_left)
  · exact False.elim (no i hi j hj g L comp a b _ trial Focus.mask_used)

theorem exclusion (no : q.NoDirect) :
    Exclusion t q.labels q.W ∅ q.key q.D q.wall q.fixed q.target q.g q.g q.cfg.Z 3 := by
  intro i hi j hj ne m test _ free _ _
  apply ne
  apply h.exclusion_aux no hi hj test
  rwa [before_eq]

end Valid
end LargeTransversals.Upper.Cube.Joint.Data

end

end

section

noncomputable section

/-!
# A first tag on each side forces an alternating triple

The transmitting lists use leaves, but the connection test uses the
entire target. The cut of a third group cannot prevent the temporary
bracket made by the outer two hits.
-/

namespace LargeTransversals.Upper.Cube.Joint.Data.Valid
open Finset SimpleGraph Search Search.Grow

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} {P : Finset V} {σ : ℕ}
    {t : Track G P σ} {q : Data t} {A : State q.cfg} {i j x y z : ℕ}
    (h : q.Valid)

include h

theorem regular_free (r : q.cfg.Regular x) : t.p.getVert x ∉ q.H := by
  intro a
  rcases mem_union.mp a with b | d
  · exact r.2.1 (mem_union_left _ b)
  · exact Finset.disjoint_left.mp h.miss (t.mem x) d

theorem same_disjoint (reg : q.cfg.Regular x) (yz : y ≤ t.p.length)
    (same : q.target x = q.target y) :
    Disjoint (Icc x y) (Bisect.proj t q.cut (q.group i) ∪ Bisect.proj t q.cut (q.group j)) →
    Disjoint (Icc x y) (q.barriers.walls i ∪ q.barriers.walls j) := by
  intro dis
  apply Finset.disjoint_left.mpr
  intro w hw bad
  obtain ⟨l,r⟩ := mem_Icc.mp hw
  have le := r.trans yz
  have target : q.target x = q.target w := h.terrain.convex _ _ _ l r yz same
  have clear : t.p.getVert w ∉ q.H := fun e => h.regular_free reg
    (h.stable le reg.1 target.symm e)
  have cut (p : ℕ) (m : w ∈ q.barriers.walls p) :
      w ∈ Bisect.proj t q.cut (q.group p) :=
    Bisect.mem_proj.mpr ⟨le,(mem_union.mp (walls_iff.mp m).2).resolve_left clear⟩
  exact Finset.disjoint_left.mp dis hw (mem_union.mpr ((mem_union.mp bad).imp (cut i) (cut j)))

theorem aba (safe : A.Safe q.barriers.walls)
    (a : (i,x) ∈ A.points) (b : (j,y) ∈ A.points) (c : (i,z) ∈ A.points)
    (ne : q.group i ≠ q.group j) (xy : x < y) (yz : y < z)
    (first : q.target x = q.target y) (last : q.target x = q.target z)
    (dis : Disjoint (Icc x z)
      (Bisect.proj t q.cut (q.group i) ∪ Bisect.proj t q.cut (q.group j))) : False :=
  safe.noTriple i j x y z (fun e => ne (congrArg _ e)) a b c xy yz first
    (first.symm.trans last)
    (h.same_disjoint (safe.toRecorded.regular (State.mem_points.mp a).2)
      (State.mem_coords.mp (State.mem_points.mp c).2).1 last dis)

theorem no_pair (safe : A.Safe q.barriers.walls) :
    Bisect.NoFirstPair A q.group q.target (Bisect.proj t q.cut) := by
  intro i j a b x y ha hb hx hy ne ab ax ay split free
  have mono : Monotone q.cfg.slot := Grid.refined_mono _ _ _
  have xb : x < b := lt_of_not_ge (fun le => (not_le_of_gt split)
    ((min_le_left _ _).trans ((mono le).trans (le_max_right _ _))))
  have aa : a < y := lt_of_not_ge (fun le => (not_le_of_gt split)
    ((min_le_right _ _).trans ((mono le).trans (le_max_left _ _))))
  rcases lt_trichotomy a x with lt | eq | gt
  · exact h.aba safe ha.1 hx.1 hb.1 ne lt xb ax ab
      (free.mono_left (Icc_subset_Icc (min_le_left _ _) (le_max_left _ _)))
  · subst x
    exact ne (congrArg _ (State.points_unique ha.1 hx.1))
  · rw [union_comm] at free
    exact h.aba safe hx.1 ha.1 hy.1 ne.symm gt aa ax.symm (ax.symm.trans ay)
      (free.mono_left (Icc_subset_Icc (min_le_right _ _) (le_max_right _ _)))

theorem safe [Fintype V] (no : q.NoDirect) :
    ∃ A : State q.cfg, A.Safe q.barriers.walls :=
  Grow.screened h.terrain h.reserve (Or.inl le_rfl) (h.exclusion no)

end LargeTransversals.Upper.Cube.Joint.Data.Valid

end

end

section

noncomputable section

/-! # The simultaneous search after the individual separators -/

namespace LargeTransversals.Upper.Cube.Joint.Data
open Finset SimpleGraph Search Search.Grow

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} {P : Finset V} {σ : ℕ}
    {t : Track G P σ} {q : Data t} {A : State q.cfg}
    {i j d n depth : ℕ} {u v : V}

theorem mem_S₀ : v ∈ q.S₀ ↔ v ∈ q.stop ∨ v ∈ q.D := by
  rw [← stop_eq,mem_union]

theorem alive (A : State q.cfg) (hi : i ∈ q.labels) : i ∈ A.active := by
  refine State.mem_active.mpr ⟨hi,card_image_le.trans ?_⟩
  unfold State.coords
  exact (card_filter_le _ _).trans (Nat.card_Iic _).le

theorem sent_at (h : A.Recorded) (hi : i ∈ q.labels) (src : u ∈ q.I i) (free : u ∉ q.S₀) :
    u ∈ A.cell i d := by
  have live : u ∉ q.cfg.stop := fun bad => free (mem_S₀.mpr (Or.inl bad))
  obtain ⟨mem,own,zero⟩ := h.start i hi _ src live
  have st : u ∈ q.cfg.starts := Config.mem_starts.mpr ⟨i,hi,src⟩
  exact State.mem_cell.mpr ⟨mem,own,by rw [A.send_eq_time (Or.inr st),zero]; exact Nat.zero_le _⟩

theorem open_at (miss : v ∉ q.S₁ (Count.boundary A d)) :
    q.cfg.Open i v ∧ v ∉ q.cfg.stop ∧ v ∉ Count.boundary A d := by
  have away : v ∉ q.S₀ := fun mem => miss (mem_union_left _ mem)
  have live : v ∉ q.stop := fun mem => away (mem_S₀.mpr (Or.inl mem))
  exact ⟨⟨fun mem => away (mem_S₀.mpr (Or.inr mem)),live⟩,live,
    fun mem => miss (mem_union_right _ mem)⟩

theorem separated (safe : A.Safe q.barriers.walls) (hd : d < q.g) :
    q.Separated (Count.boundary A d) := by
  intro i hi j hj u hu v hv p free
  apply Frontier.separate safe (alive A hi) hj hd hu hv p
  exact fun _ hw => open_at (Finset.disjoint_left.mp free (List.mem_toFinset.mpr hw))

/-- A selected time, retaining the records underlying the common cut. -/
structure Snapshot (q : Data t) (n depth : ℕ) where
  state : State q.cfg
  safe : state.Safe q.barriers.walls
  time : ℕ
  before : time < q.g
  result : q.Result n depth (Count.boundary state time)

namespace Snapshot
variable (s : Snapshot q n depth)

def front := Count.boundary s.state s.time

def cell (i : ℕ) := s.state.cell i s.time

theorem source (hi : i ∈ q.labels) (start : u ∈ q.I i) (live : u ∉ q.S₀) : u ∈ s.cell i :=
  sent_at s.safe.toRecorded hi start live

theorem closed (hi : i ∈ q.labels) (hu : u ∈ s.cell i) (edge : G.Adj u v)
    (outside : v ∉ q.S₁ s.front) : v ∈ s.cell i := by
  obtain ⟨op,live,still⟩ := open_at (i:=i) (A:=s.state) (d:=s.time) outside
  exact Frontier.stay s.safe (alive s.state hi) s.before hu edge op live still

theorem clear (i : ℕ) : Disjoint (s.cell i) (q.S₁ s.front) := by
  apply Finset.disjoint_left.mpr
  intro u hu hit
  obtain ⟨mem,_,time⟩ := State.mem_cell.mp hu
  obtain ⟨_,ns,off,_⟩ := s.safe.valid _ mem
  rcases mem_union.mp hit with base | cut
  · exact (mem_S₀.mp base).elim ns off.1
  · exact time.not_gt (mem_filter.mp cut).2.2

theorem distinct (ne : i ≠ j) : Disjoint (s.cell i) (s.cell j) :=
  Finset.disjoint_left.mpr fun _ a b =>
    ne ((State.mem_cell.mp a).2.1.symm.trans (State.mem_cell.mp b).2.1)

end Snapshot

theorem Result.one {front : Finset V} (r : q.Result n depth front) {U : Finset V}
    (connected : ConnectedOn G U) (clear : Disjoint U (q.S₁ front))
    (hi : i ∈ q.labels) (hj : j ∈ q.labels)
    (left : ¬ Disjoint U (q.I i)) (right : ¬ Disjoint U (q.I j)) : i = j := by
  obtain ⟨u,mu,iu⟩ := Finset.not_disjoint_iff.mp left
  obtain ⟨v,mv,jv⟩ := Finset.not_disjoint_iff.mp right
  obtain ⟨p,sub⟩ := connected _ mu _ mv
  exact r.apart i hi j hj u iu v jv p (clear.mono_left sub)

variable [Fintype V]

theorem Valid.snapshot (h : q.Valid) (no : q.NoDirect) (depth_ok : t.p.length < 2^depth) :
    Nonempty (Snapshot q (Fintype.card V) depth) := by
  obtain ⟨A,safe⟩ := h.safe no
  have space := (Nat.le_succ t.p.length).trans (t.card.ge.trans (card_le_univ _))
  obtain ⟨d,hd,small,fresh,keeps⟩ := h.common.boundary safe.toRecorded (h.no_pair safe)
    space (card_le_univ _) depth_ok le_rfl le_rfl (Bisect.total_extra _ _ _) le_rfl
  change Disjoint (Count.boundary A d) (q.stop ∪ q.D) at fresh
  rw [stop_eq] at fresh
  exact ⟨⟨A,safe,d,hd,small,fresh,keeps,separated safe hd⟩⟩

/-- Each remaining component meets at most one surviving window.
No new vertex of any issuing interval was deleted to obtain this. -/
theorem Valid.search (h : q.Valid) (no : q.NoDirect) (depth_ok : t.p.length < 2^depth) :
    ∃ front, q.Result (Fintype.card V) depth front := by
  obtain ⟨s⟩ := h.snapshot no depth_ok
  exact ⟨s.front,s.result⟩

end LargeTransversals.Upper.Cube.Joint.Data

end

end
