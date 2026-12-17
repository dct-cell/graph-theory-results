module

public import LPTLCT.Upper.Closing.Interface
public import LPTLCT.Upper.Search.Inherit
public import LPTLCT.Upper.Search.PatternCheckpoint
public import LPTLCT.Upper.Search.Regime

@[expose] public section

section

noncomputable section

/-!
# A separate search for the windows of one group

All new windows are read in reverse coordinates. The old frame, its
ranks and the order test remain in original coordinates. The partition
and the deleted vertices are shared by all groups. Only the chosen
group gives initial assignments.
-/

namespace LargeTransversals.Upper.Cube.Private
open SimpleGraph Finset Search

variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : Set (Finset V)} {X : Finset V} {a : ArmParams}

structure Input (z : Arms G F X 0 a) (M cap j : ℕ) where
  frame : Inherit.Frame z.t
  tree : Inherit.Realization z M cap j frame
  wall : Finset V
  fixed : Finset ℕ
  labels : Finset ℕ
  last : ℕ → ℕ
  g : ℕ
  depth : ℕ
  pos : 0 < g
  depth_ok : z.t.p.length < 2^depth
  limited : 50*g ≤ z.d.length
  time : g+g+10 ≤ cap
  gain : 4*((z.hi-z.lo)+12*M*cap+12*cap) < z.d.length
  roots : ∀ i ∈ labels, z.t.p.length-i ∈ frame.roots
  reserved : frame.reserve ⊆ wall
  tails : ∀ i ∈ labels, frame.tail (z.t.p.length-i) ⊆ wall
  blocks : ∀ x y, x ≤ z.t.p.length → y ≤ z.t.p.length →
    Grid.refined z.t.p.length g fixed x = Grid.refined z.t.p.length g fixed y →
    z.t.reverse.p.getVert x ∈ wall → z.t.reverse.p.getVert y ∈ wall
  window : ∀ i ∈ labels, i < last i ∧ last i ≤ z.t.p.length ∧
    50*(last i-i) ≤ z.d.length ∧ g+(last i-(i+1))+2 ≤ cap
  disjoint : ∀ i ∈ labels, ∀ l ∈ labels, i < l → last i < l
  pins : ∀ i ∈ labels, ({i,i+1,last i} : Finset ℕ) ⊆ fixed
  free : ∀ i ∈ labels, Disjoint (z.t.reverse.span i (last i)) frame.reserve

variable {z : Arms G F X 0 a} {M cap j : ℕ}

namespace Input

variable (q : Input z M cap j)

def stop := q.wall ∪ q.fixed.image z.t.reverse.p.getVert

def forbidden := q.stop ∪ z.d.support.toFinset

def I (i : ℕ) := z.t.reverse.span (i+1) (q.last i)

def W (i : ℕ) : Forbid.Window := ⟨i+1,q.last i⟩

def block : ℕ → ℕ := Grid.refined z.t.p.length q.g q.fixed

def cfg : Grow.Config z.t.reverse where
  labels := q.labels
  T := q.g
  Z := z.t.p.length+1
  D := z.d.support.toFinset
  I := q.I
  ban _ := q.stop
  stop := q.stop
  block := q.block
  slot := q.block

def barriers : Count.Barriers where
  single := q.fixed
  pref := ∅
  walls _ := (q.wall ∩ z.P).image z.t.reverse.idx

/-- All nondeleted issuing vertices are kept, even those incident to
the outside of a window. -/
def Separated (cut : Finset V) : Prop :=
  ∀ i ∈ q.labels, ∀ l ∈ q.labels, ∀ u ∈ q.I i, ∀ v ∈ q.I l,
    ∀ p : G.Walk u v, Disjoint p.support.toFinset (q.forbidden ∪ cut) → i = l

def amount (n g labels fixed factor : ℕ) :=
  4*((labels + (2*(n/g)+1+2*fixed))*factor) +
    2*((Nat.log 2 n + 1)*(4*n) + n)/g

def budget := amount (Fintype.card V) q.g q.labels.card q.fixed.card (Form.factor q.depth 1)

/-- There is one set of deleted vertices for the group as a whole.
The additional separator never deletes a source or an already forbidden point. -/
structure Result (cut : Finset V) : Prop where
  small : cut.card ≤ q.budget
  fresh : Disjoint cut q.forbidden
  keeps : ∀ i ∈ q.labels, Disjoint cut (q.I i)
  apart : q.Separated cut

end Input

end LargeTransversals.Upper.Cube.Private

end

end

section

noncomputable section

/-! # The common stationary grid seen by a single group -/

namespace LargeTransversals.Upper.Cube.Private.Input
open SimpleGraph Finset Search Grow

variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : Set (Finset V)} {X : Finset V} {a : ArmParams}
    {z : Arms G F X 0 a} {M cap j : ℕ} (q : Input z M cap j)
    {i x y u : ℕ} {v : V}

theorem pin (hi : i ∈ q.labels) : i ∈ q.fixed ∧ i+1 ∈ q.fixed ∧ q.last i ∈ q.fixed :=
  ⟨q.pins i hi (by simp),q.pins i hi (by simp),q.pins i hi (by simp)⟩

theorem bounds (hi : i ∈ q.labels) : i < q.last i ∧ q.last i ≤ z.t.reverse.p.length :=
  ⟨(q.window i hi).1,by rw [show z.t.reverse.p.length = z.t.p.length from Walk.length_reverse _]; exact (q.window i hi).2.1⟩

theorem at_issuer (hi : i ∈ q.labels) (hx : x ≤ z.t.reverse.p.length) :
    z.t.reverse.p.getVert x ∈ q.I i ↔ (q.W i).contains x := by
  rw [I,z.t.reverse.mem_span_iff (q.bounds hi).2,z.t.reverse.idx_getVert hx]
  exact and_iff_right (z.t.reverse.mem _)

theorem in_window (hi : i ∈ q.labels) (hv : v ∈ q.I i) :
    v ∈ z.P ∧ i+1 ≤ z.t.reverse.idx v ∧ z.t.reverse.idx v ≤ q.last i :=
  (z.t.reverse.mem_span_iff (q.bounds hi).2).mp hv

theorem window_block (hi : i ∈ q.labels) (same : q.block x = q.block y)
    (hx : (q.W i).contains x) : (q.W i).contains y :=
  ⟨(Grid.refined_side (q.pin hi).2.1 same).1.mp hx.1,
   (Grid.refined_side (q.pin hi).2.2 same).2.mp hx.2⟩

theorem pin_stop (hx : x ∈ q.fixed) : z.t.reverse.p.getVert x ∈ q.stop :=
  mem_union_right _ (mem_image_of_mem _ hx)

theorem convex : Clear.Convex q.block z.t.reverse.p.length := by
  rw [show z.t.reverse.p.length = z.t.p.length from Walk.length_reverse _]
  exact Grid.refined_convex _ _ _

theorem regular (hx : q.cfg.Regular x) (hu : q.cfg.Regular u)
    (same : q.block x = q.block u) (xy : x ≤ y) (yu : y ≤ u) :
    q.cfg.Regular y := by
  have valid := yu.trans hu.1
  have eq := q.convex x y u xy yu hu.1 same
  refine ⟨valid,?_,?_⟩
  · intro bad
    rcases mem_union.mp bad with hit | pin
    · apply hx.2.1
      exact mem_union_left _ (q.blocks y x
        (by simpa only [show z.t.reverse.p.length = z.t.p.length from Walk.length_reverse _] using valid)
        (by simpa only [show z.t.reverse.p.length = z.t.p.length from Walk.length_reverse _] using hx.1) eq.symm hit)
    · obtain ⟨r,hr,e⟩ := mem_image.mp pin
      by_cases le : r ≤ z.t.reverse.p.length
      · have er := z.t.reverse.hp.getVert_injOn le valid e
        have ex := Grid.refined_single (er ▸ hr : y ∈ q.fixed) eq.symm
        exact hx.2.1 (q.pin_stop ((er.trans ex) ▸ hr))
      · have last := z.t.reverse.p.getVert_of_length_le (le_of_not_ge le)
        have yr := z.t.reverse.hp.getVert_injOn valid (Nat.le_refl _)
          (e.symm.trans (last.trans z.t.reverse.p.getVert_length.symm))
        have uy : y = u := by have := hu.1; omega
        exact hu.2.1 (mem_union_right _ (mem_image.mpr ⟨r,hr,uy ▸ e⟩))
  · intro bad
    obtain ⟨i,hi,h⟩ := Config.mem_starts.mp bad
    have bb := q.window_block hi eq.symm ((q.at_issuer hi valid).mp h)
    exact hx.2.2 (Config.mem_starts.mpr ⟨i,hi,(q.at_issuer hi hx.1).mpr bb⟩)

theorem setup : Setup q.cfg where
  inside i _ := z.t.reverse.span_subset (i+1) (q.last i)
  unique i hi l hl v a b := by
    obtain ⟨_,p,r⟩ := q.in_window hi a
    obtain ⟨_,s,t⟩ := q.in_window hl b
    rcases lt_trichotomy i l with lt | e | gt
    · have := q.disjoint i hi l hl lt
      omega
    · exact e
    · have := q.disjoint l hl i hi gt
      omega
  free i hi v hv hs := ⟨Finset.disjoint_left.mp z.miss.symm (q.in_window hi hv).1,hs⟩

theorem wall_mem : x ∈ q.barriers.walls i ↔
    x ≤ z.t.reverse.p.length ∧ z.t.reverse.p.getVert x ∈ q.wall := by
  constructor
  · intro hx
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hx
    obtain ⟨a,b⟩ := mem_inter.mp hv
    exact ⟨z.t.reverse.idx_le b,by rwa [z.t.reverse.getVert_idx b]⟩
  · exact fun ⟨bd,hw⟩ => mem_image.mpr
      ⟨_,mem_inter.mpr ⟨hw,z.t.reverse.mem _⟩,z.t.reverse.idx_getVert bd⟩

theorem terrain : Terrain q.cfg q.barriers q.W q.g where
  toSetup := q.setup
  bounds _ hi := q.bounds hi
  start_eq _ _ := rfl
  short _ _ _ _ eq := Grid.refined_width q.pos eq
  convex := q.convex
  slot x y u hx hu same xy yu :=
    ⟨q.regular hx hu same xy yu,q.convex x y u xy yu hu.1 same,q.convex x y u xy yu hu.1 same⟩
  own _ hi _ _ _ _ eq := q.window_block hi eq
  ban _ _ _ h := mem_union_left _ (q.wall_mem.mp h).2
  stop _ _ _ h := mem_union_left _ (q.wall_mem.mp h).2
  outside _ _ := notMem_empty _
  split _ _ _ _ _ eq ne := False.elim (ne eq)

theorem reserve : Reservations q.cfg q.barriers q.W ∅ (fun _ => q.wall) q.wall q.fixed where
  miss := z.miss.symm
  old _ h _ := mem_union_left _ h
  obstacle _ _ _ h _ := mem_union_left _ h
  forbidden _ _ _ h _ := mem_union_left _ h
  wall _ _ _ bd h := q.wall_mem.mpr ⟨bd,h⟩
  fixed_stop _ h _ := q.pin_stop h
  single _ h _ _ _ eq := Grid.refined_single h eq
  prefix_stop _ h := False.elim (notMem_empty _ h)
  prefix_ban _ h := False.elim (notMem_empty _ h)
  prefix_block _ h := False.elim (notMem_empty _ h)
  prefix_unique _ h := False.elim (notMem_empty _ h)

theorem core : Count.Core q.cfg q.barriers q.W q.g where
  toTerrain := q.terrain
  forward _ _ := Nat.lt_succ_self _
  separation _ hi _ hl lt := q.disjoint _ hi _ hl lt
  prefixStop i hi x a b := by
    have xi : x = i := le_antisymm (Nat.le_of_lt_succ b) a
    subst x
    exact q.pin_stop (q.pin hi).1

theorem geometry : Count.Geometry q.cfg q.barriers q.W q.g z.d.length cap q.depth where
  toCore := q.core
  shortBlock := q.limited
  narrow _ hi := (q.window _ hi).2.2.1
  covered _ hi := (q.window _ hi).2.2.2
  single _ hi _ _ eq := (Grid.refined_single (q.pin hi).1 eq.symm).symm
  length := by rw [show z.t.reverse.p.length = z.t.p.length from Walk.length_reverse _]; exact q.depth_ok

theorem stage : Count.Stage q.cfg q.barriers q.W q.g z.t q.frame
    (Count.Previous.empty V) true true z.d.length cap q.depth := by
  have eq : Count.Active q.cfg true = q.labels := by
    change q.labels.image (fun i => i) = q.labels
    exact image_id
  refine ⟨q.geometry,rfl,?_,z.miss.symm,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro p hp
    change p ∈ Count.Active q.cfg true at hp
    exact q.roots p (eq ▸ hp)
  · exact fun _ hv _ => mem_union_left _ (q.reserved hv)
  · exact fun _ hi => q.free _ hi
  · intro p hp v hv _ _
    change p ∈ Count.Active q.cfg true at hp
    exact mem_union_left _ (q.tails p (eq ▸ hp) hv)
  all_goals intro h; contradiction

end LargeTransversals.Upper.Cube.Private.Input

end

end

section

noncomputable section

/-! # Two cuts in the current group, in the original order test -/

namespace LargeTransversals.Upper.Cube.Private
open SimpleGraph Finset Search Search.Pattern Search.Splice Search.Inherit

variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : Set (Finset V)} {X : Finset V} {a : ArmParams}
    {z : Arms G F X 0 a} {M cap j : ℕ}
    {x y b i : ℕ}

def pair (x y : ℕ) := Direct.initial (x,x+1) (y,y+1)

theorem pair_port : Splice.port (pair x y) b i ↔
    (b = 0 ∧ (i = x+1 ∨ i = y+1)) ∨ (b = 12 ∧ (i = x ∨ i = y)) :=
  Direct.initial_port

theorem pair_keep (nx : i ≠ x) (ny : i ≠ y) : Splice.keep (pair x y) i := by
  intro c hc
  rcases Direct.initial_mem.mp hc with rfl | rfl <;> simp only [Direct.tag] <;> omega

@[simp] theorem pair_loss (x y : ℕ) : Splice.loss (pair x y) = 2 := by
  simp [pair,Direct.initial,Direct.tag,Splice.loss]

namespace Input
variable (q : Input z M cap j)

theorem layout (hx : x ∈ q.labels) (hy : y ∈ q.labels) (lt : x < y) :
    Splice.Layout z.t.p.length (pair x y) :=
  Direct.initial_layout
    ⟨Nat.lt_succ_self _,(q.window x hx).1.trans_le (q.window x hx).2.1⟩
    ⟨Nat.lt_succ_self _,(q.window y hy).1.trans_le (q.window y hy).2.1⟩
    (lt_of_le_of_lt (q.window _ hx).1 (q.disjoint _ hx _ hy lt))

theorem pair_clear (hx : x ∈ q.labels) (hy : y ∈ q.labels) (h : i ∉ q.fixed) :
    ∀ c ∈ pair x y, i ≠ c.lo ∧ i ≠ c.hi := by
  intro c hc
  have n : i ≠ x ∧ i ≠ x+1 := ⟨fun e => h (e.symm ▸ (q.pin hx).1),
    fun e => h (e.symm ▸ (q.pin hx).2.1)⟩
  have m : i ≠ y ∧ i ≠ y+1 := ⟨fun e => h (e.symm ▸ (q.pin hy).1),
    fun e => h (e.symm ▸ (q.pin hy).2.1)⟩
  rcases Direct.initial_mem.mp hc with rfl | rfl
  · exact n
  · exact m

theorem pair_test (hx : x ∈ q.labels) (hy : y ∈ q.labels) (lt : x < y) :
    ∃ p : Fin 2 → ℕ, Direct.Pos p x y ∧
      Inherit.Test z.t z.d.length q.frame (fun i => flip true z.t.p.length (p i))
        (flipSites true z.t.p.length (pair x y))
        (edgeSet z.t (flipSites true z.t.p.length (pair x y))) := by
  have lay := q.layout hx hy lt
  refine Direct.constructWith true lay (fun _ h => Direct.initial_exposed lay h)
    (by change 2 ≤ 20; decide) ?_ (q.roots x hx) (q.roots y hy) ?_ (Subset.refl _)
  · intro c hc
    have h := q.limited
    have p := q.pos
    rcases Direct.initial_mem.mp hc with rfl | rfl <;> simp only [Direct.tag] <;> omega
  · exact (edgeSet_card_le _ _).trans (by rw [flip_length]; change 2 * 2 ≤ 100; decide)

theorem free_at (hi : i ∈ q.labels) (hx : (q.W i).contains x) :
    (oriented z.t true).p.getVert x ∉ q.frame.reserve :=
  Finset.disjoint_left.mp (q.free _ hi)
    (z.t.reverse.mem_span.mpr ⟨_, (Nat.le_succ i).trans hx.1,hx.2,rfl⟩)

theorem eligible (hi : i ∈ q.labels) : (q.W i).width ≤ cap := by
  have bound := (q.window i hi).2.2.2
  exact (Nat.le_add_left _ q.g).trans ((Nat.le_add_right _ 2).trans bound)

theorem reflected (q : Input z M cap j) {E : Finset V}
    (h : z.t.reverse.p.getVert x ∉ q.frame.reserve)
    {sel : Finset Band} {coords : Finset ℕ}
    (s : Selected z.t q.frame E coords sel) :
    ∀ b ∈ sel, flip true z.t.p.length x ≠ b.root ∧ flip true z.t.p.length x ≠ b.port := by
  intro b hb
  have hb' := mem_Icc.mp (s.port hb)
  have outside : z.t.p.getVert (flip true z.t.p.length x) ∉ q.frame.reserve := by
    rw [← oriented_get z.t true x]
    exact h
  have avoid (r : b.lo ≤ flip true z.t.p.length x ∧ flip true z.t.p.length x ≤ b.hi) : False :=
    outside (mem_sdiff.mp (s.clean b hb
      (z.t.mem_span.mpr ⟨_,r.1,r.2,rfl⟩))).1
  constructor
  · intro eq
    exact avoid (eq.symm ▸ And.intro (min_le_left b.root b.last) (le_max_left b.root b.last))
  · exact fun eq => avoid (eq.symm ▸ hb')

theorem on_edge (q : Input z M cap j) {E : Finset V}
    {sel : Finset Band} {coords : Finset ℕ}
    (s : Selected z.t q.frame E coords sel) {b : Band} (hb : b ∈ sel)
    (hx : x < z.t.p.length)
    (lo : b.lo ≤ flipEdge true z.t.p.length x)
    (hi : flipEdge true z.t.p.length x < b.hi) :
    z.t.reverse.p.getVert x ∈ q.frame.reserve := by
  change z.t.p.length - (x+1) < b.hi at hi
  change b.lo ≤ z.t.p.length - (x+1) at lo
  have ha : b.lo ≤ flip true z.t.p.length x ∧ flip true z.t.p.length x ≤ b.hi := by
    unfold Pattern.flip
    simp only [ite_true]
    omega
  have h := z.t.mem_span.mpr ⟨_,ha.1,ha.2,rfl⟩
  have p := (mem_sdiff.mp (s.clean b hb h)).1
  rw [← oriented_get z.t true x] at p
  exact p

theorem off_edge (q : Input z M cap j) {E : Finset V}
    {sel : Finset Band} {coords : Finset ℕ}
    (s : Selected z.t q.frame E coords sel) (hx : x < z.t.p.length)
    (away : z.t.reverse.p.getVert x ∉ q.frame.reserve) :
    ∀ b ∈ sel, ¬ Restore.Cross b.root b.port (flipEdge true z.t.p.length x) := by
  intro b hb h
  have m := mem_Icc.mp (s.port hb)
  have a : b.lo ≤ b.root := min_le_left _ _
  have c : b.root ≤ b.hi := le_max_left _ _
  exact away (q.on_edge s hb hx ((le_min a m.1).trans h.1)
    (h.2.trans_le (max_le c m.2)))

end Input
end LargeTransversals.Upper.Cube.Private

end

end

section

noncomputable section

/-! # Loading and restoring the two issuing ports of a single group -/

namespace LargeTransversals.Upper.Cube.Private.Input
open SimpleGraph Finset Search Search.Pattern Search.Splice Search.Inherit Search.Forbid

variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : Set (Finset V)} {X : Finset V} {a : ArmParams}
    {z : Arms G F X 0 a} {M cap j : ℕ}
    {x y b i : ℕ} {q : Input z M cap j}
    {K : Mask V} {pos : Fin 2 → ℕ} {E coords : Finset ℕ}
    {H : Finset V} {sel : Finset Band} {u v : V ⊕ ℕ}
    {p : (Over G).Walk u u} {r : (Over G).Walk v v}

theorem guard (hx : x ∈ q.labels) (hy : y ∈ q.labels)
    (valid : K.Valid z.t.reverse.p (q.W x) (q.W y))
    (clear : Disjoint (K.used z.t.reverse.p) q.wall) :
    Guard z.t.reverse q.frame.reserve
      (fun i => z.t.reverse.p.getVert i ∈ q.frame.reserve) (q.W x) (q.W y) K := by
  have away : Disjoint (K.used z.t.reverse.p) q.frame.reserve := clear.mono_right q.reserved
  refine ⟨fun _ h => q.free_at hx h,fun _ h => q.free_at hy h,?_,?_⟩
  · apply away.mono_left
    exact union_subset_union (Subset.refl _) (image_mono _
      (valid.inside.trans subset_union_right))
  · intro i hi
    rcases Mask.mem_track.mp hi with h | h | h
    · exact q.free_at hx h
    · exact q.free_at hy h
    · exact Finset.disjoint_left.mp away
        (mem_union_right _ (mem_image_of_mem _ (mem_union_right _ h)))

section
variable (trial : Trial z M cap q.frame (fun i => Pattern.flip true z.t.p.length (pos i))
      (flipSites true z.t.p.length (pair x y)) H coords sel p)
include trial

theorem load (hx : x ∈ q.labels) (hy : y ∈ q.labels) (lt : x < y)
    (order : Direct.Pos pos x y)
    (valid : K.Valid z.t.reverse.p (q.W x) (q.W y))
    (allow : Allowed z.t.reverse.p z.d.support.toFinset q.wall q.fixed q.block 3 K)
    (clear : Disjoint (K.used z.t.reverse.p) q.wall) :
    Loaded z.t.reverse (q.W x) (q.W y) K q.g q.g (x+1) (y+1) 1 p := by
  have lay := q.layout hx hy lt
  have free := guard hx hy valid clear
  have ix := (q.window x hx).1
  have iy := (q.window y hy).1
  have sep := q.disjoint x hx y hy lt
  have lx := q.eligible hx
  have ly := q.eligible hy
  have gap := q.time
  have width := q.gain
  refine ⟨trial.cycle,?_,Or.inl rfl,Or.inl rfl,?_,?_,?_,?_,?_,?_⟩
  · have e := trial.oriented_gain lay
    rw [pair_loss] at e
    have twice : 12*M*cap = 2*(6*M*cap) := by ring
    omega
  · exact trial.oriented_current (show 0 < 12 by decide) (pair_port.mpr (Or.inl ⟨rfl,Or.inl rfl⟩))
  · exact trial.oriented_current (show 0 < 12 by decide) (pair_port.mpr (Or.inl ⟨rfl,Or.inr rfl⟩))
  · intro k l r
    change x+1 ≤ k at l
    change k < q.last x at r
    have km := r.trans_le (q.window x hx).2.1
    rw [edge_eq_railEdge]
    exact trial.oriented_rails km (pair_keep (by omega) (by omega))
      (q.off_edge trial.sites km (free.first k ⟨l,r.le⟩))
  · intro k l r
    change y+1 ≤ k at l
    change k < q.last y at r
    have km := r.trans_le (q.window y hy).2.1
    rw [edge_eq_railEdge]
    exact trial.oriented_rails km (pair_keep (by omega) (by omega))
      (q.off_edge trial.sites km (free.second k ⟨l,r.le⟩))
  · intro k hm
    have bd := (valid.regular _ hm).1
    rw [show z.t.reverse.p.length = z.t.p.length from Walk.length_reverse _] at bd
    exact trial.oriented_sound lay bd (q.pair_clear hx hy (Finset.disjoint_left.mp allow.clear hm))
      (q.reflected (free.free k (Mask.mem_track.mpr (Or.inr (Or.inr hm)))) trial.sites)
  · intro w hw mem
    have off : w ∉ z.P := fun a => valid.external _ hw
      (List.mem_toFinset.mp (z.t.reverse.verts.ge a))
    have out : w ∉ q.wall := Finset.disjoint_left.mp clear (mem_union_left _ hw)
    rcases trial.outside w off mem with a | ⟨i,h⟩ | a
    · exact Finset.disjoint_left.mp allow.miss (mem_union_left _ hw) (List.mem_toFinset.mpr a)
    · rcases order.either i with e | e
      · rw [e] at h
        exact out (q.tails x hx h)
      · rw [e] at h
        exact out (q.tails y hy h)
    · exact out (q.reserved (mem_sdiff.mp a).1)

theorem exclude (hx : x ∈ q.labels) (hy : y ∈ q.labels) (lt : x < y)
    {sites : Finset V} (act : Action z.t.reverse (q.W x) (q.W y) K q.g q.g 1 p r sites)
    (valid : K.Valid z.t.reverse.p (q.W x) (q.W y))
    (clear : Disjoint (K.used z.t.reverse.p) q.wall) : False := by
  have save := act.saved (guard hx hy valid clear) (by decide) (by decide)
    (q.eligible hx) (q.eligible hy) q.time
  apply trial.oriented_exclude (q.layout hx hy lt) (spent := 6*cap) (q := r)
  · have h := q.gain
    have gap := q.time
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
    obtain ⟨x,h⟩ := trial.oriented_markers (show i < 12 by omega) old
    have := pair_port.mp h
    omega
  · exact fun k hk => save.fixed k (Or.inr (by omega))
  · intro i hi h
    exact save.sound i (hi.trans_eq (Walk.length_reverse _).symm) (mem_sdiff.mp h).1
  · intro b hb i hi low high
    exact save.intact i (hi.trans_eq (Walk.length_reverse _).symm)
      (q.on_edge trial.sites hb hi low high)
  · exact fun w hw => save.clear w (mem_sdiff.mp hw).1

end

theorem noConnection (hx : x ∈ q.labels) (hy : y ∈ q.labels) (lt : x < y)
    (test : Forbid.Test z.t.reverse.p (q.W x) (q.W y) K q.g q.g)
    (allow : Allowed z.t.reverse.p z.d.support.toFinset q.wall q.fixed q.block 3 K)
    (clear : Disjoint (K.used z.t.reverse.p) q.wall) : False := by
  obtain ⟨pos,order,request⟩ := q.pair_test hx hy lt
  obtain ⟨_,_,provide⟩ := q.tree
  obtain ⟨_,_,_,trial⟩ := provide request
  have ld := load trial hx hy lt order test.valid allow clear
  obtain ⟨_,_,_,act⟩ := test.apply_direct ld
  exact exclude trial hx hy lt act test.valid clear

theorem exclusion (q : Input z M cap j) :
    Forbid.Exclusion z.t.reverse q.labels q.W ∅ (fun _ => q.wall)
      z.d.support.toFinset q.wall q.fixed q.block q.g q.g q.cfg.Z 3 := by
  intro x hx y hy ne K test allow clear _ _
  have free := clear.mono_right (show q.wall ⊆ _ from subset_union_left)
  rcases lt_or_gt_of_ne ne with lt | gt
  · exact noConnection hx hy lt test allow free
  · exact noConnection hy hx gt test.swap allow free

theorem safe (q : Input z M cap j) :
    ∃ A : Grow.State q.cfg, A.Safe q.barriers.walls :=
  Grow.screened q.terrain q.reserve (Or.inl le_rfl) q.exclusion

end LargeTransversals.Upper.Cube.Private.Input

end

end

section

noncomputable section

/-!
# Frontier of any recorded integer-time search

The bound depends on the number of active lists, without any hypothesis
about the cost or volume of the permanently unavailable vertices.
-/

namespace LargeTransversals.Upper.Cube.Frontier
open Finset SimpleGraph Search Search.Grow

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} {P : Finset V} {σ : ℕ}
    {t : Track G P σ} {C : Config t} {A : State C}
    {d i n : ℕ} {v u : V}

theorem delay (h : A.Recorded) :
    ∑ v ∈ A.owned, (A.send v - A.time v) ≤
      ∑ e ∈ A.slots, ∑ x ∈ A.tags e.1 e.2,
        (Clock.depart (A.tags e.1 e.2) A.stamp C.T x - A.stamp x) := by
  let R := A.owned.filter fun v => v ∈ P ∧ v ∉ C.starts
  let J := fun e : ℕ × ℕ => (A.tags e.1 e.2).image t.p.getVert
  let f := fun v => A.send v - A.time v
  have zero : ∑ v ∈ R, f v = ∑ v ∈ A.owned, f v := by
    apply sum_filter_of_ne
    intro v _ nz
    by_contra bad
    unfold f at nz
    rw [A.send_eq_time (by tauto),Nat.sub_self] at nz
    exact nz rfl
  have cov : R ⊆ A.slots.biUnion J := by
    intro v hv
    obtain ⟨a,b,c⟩ := mem_filter.mp hv
    have labeled : t.idx v ∈ A.tags (A.owner v) (C.slot (t.idx v)) :=
      State.mem_tags.mpr ⟨State.coords_mem a b c,rfl⟩
    exact mem_biUnion.mpr ⟨(_, _), State.mem_slots.mpr ⟨(h.valid _ a).1,_,labeled⟩,
      mem_image.mpr ⟨_,labeled,t.getVert_idx b⟩⟩
  have dis : (A.slots : Set (ℕ × ℕ)).PairwiseDisjoint J := by
    rintro ⟨i,s⟩ _ ⟨j,u⟩ _ ne
    apply Finset.disjoint_left.mpr
    intro v hv hw
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hv
    obtain ⟨y,hy,e⟩ := mem_image.mp hw
    have eq := t.hp.getVert_injOn (h.tag_regular hy).1 (h.tag_regular hx).1 e
    subst y
    exact h.apart i s j u ne x (Clock.inRange_of_mem hx) (Clock.inRange_of_mem hy)
  refine zero.ge.trans ((sum_le_sum_of_subset cov).trans ?_)
  rw [sum_biUnion dis]
  apply sum_le_sum
  intro e _
  unfold J
  rw [sum_image]
  · refine sum_le_sum fun x hx => ?_
    unfold f
    rw [State.send_eq_depart hx]
    exact le_rfl
  · intro x hx y hy
    exact t.hp.getVert_injOn (h.tag_regular hx).1 (h.tag_regular hy).1

theorem slice (h : A.Recorded) (pos : 0 < C.T)
    (space : t.p.length ≤ n) (size : A.owned.card ≤ n) :
    ∃ d < C.T, (Count.boundary A d).card ≤
      2*A.slots.card + ((Nat.log 2 n + 1)*(4*n)+n)/C.T := by
  let tags := fun e : ℕ × ℕ => A.tags e.1 e.2
  have bound : ∀ e ∈ A.slots, ∀ x ∈ tags e, x ≤ n :=
    fun _ _ _ hx => (h.tag_regular hx).1.trans space
  have apart : Clock.Apart A.slots tags := by
    rintro ⟨i,s⟩ _ ⟨j,u⟩ _
    exact h.apart i s j u
  obtain ⟨d,hd,best⟩ := (range C.T).exists_min_image (fun y => (Count.boundary A y).card)
    ⟨0,mem_range.mpr pos⟩
  have avg : C.T*(Count.boundary A d).card ≤ ∑ e ∈ range C.T, (Count.boundary A e).card := by
    have eq := sum_const_nat (s:=range C.T) (f:=fun _ : ℕ => (Count.boundary A d).card)
      (fun _ _ => rfl)
    rw [card_range] at eq
    rw [← eq]
    exact sum_le_sum best
  have all := avg.trans ((Count.sum_boundary A _).trans
    (Nat.add_le_add ((delay h).trans (Clock.sum_depart_le bound apart A.stamp C.T)) size))
  refine ⟨d,mem_range.mp hd,?_⟩
  apply le_trans ((Nat.le_div_iff_mul_le pos).mpr (Nat.mul_comm _ _ ▸ all))
  rw [Nat.add_assoc,show A.slots.card * (2*C.T) = C.T*(2*A.slots.card) by ring,
    Nat.mul_add_div pos]

theorem fresh (h : A.Recorded) : Disjoint (Count.boundary A d) (C.stop ∪ C.D) := by
  apply Finset.disjoint_left.mpr
  intro v hv hit
  obtain ⟨_,a,b,_⟩ := h.valid _ (mem_filter.mp hv).1
  exact (mem_union.mp hit).elim a b.1

theorem keeps (h : A.Recorded) (hi : i ∈ C.labels) :
    Disjoint (Count.boundary A d) (C.I i) := by
  apply Finset.disjoint_left.mpr
  intro v hv src
  obtain ⟨o,_,late⟩ := mem_filter.mp hv
  have sent := (h.start _ hi _ src (h.valid _ o).2.1).2.2
  have st := Config.mem_starts.mpr ⟨i,hi,src⟩
  rw [A.send_eq_time (Or.inr st),sent] at late
  exact Nat.not_lt_zero _ late

end LargeTransversals.Upper.Cube.Frontier

end

end

section

noncomputable section

/-! # The first-tag count and the group frontier -/

namespace LargeTransversals.Upper.Cube.Private.Input
open SimpleGraph Finset Search

variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : Set (Finset V)} {X : Finset V} {a : ArmParams}
    {z : Arms G F X 0 a} {M cap j : ℕ}
    {i : ℕ} (q : Input z M cap j)
    {A : Grow.State q.cfg}

theorem alive (A : Grow.State q.cfg) (hi : i ∈ q.labels) : i ∈ A.active := by
  rw [Grow.State.mem_active]
  refine ⟨hi,card_image_le.trans ?_⟩
  have le := card_filter_le (Iic z.t.reverse.p.length) (fun x =>
    z.t.reverse.p.getVert x ∈ A.owned ∧ z.t.reverse.p.getVert x ∉ q.cfg.starts ∧
      A.owner (z.t.reverse.p.getVert x) = i)
  change (A.coords i).card ≤ (Iic z.t.reverse.p.length).card at le
  rw [Nat.card_Iic,show z.t.reverse.p.length = z.t.p.length from Walk.length_reverse _] at le
  exact le

theorem slot_eq (A : Grow.State q.cfg) : A.slots = A.occupied := by
  rw [← Clear.pairs_slots,← Clear.pairs_occupied]
  rfl

/-- The order comparison uses just the label count and the coefficient.
All unrelated numerical fields play no role in this comparison. -/
private def rates : Count.Rates where
  n := Fintype.card V
  m := q.labels.card
  T := q.g
  Z := q.cfg.Z
  blocks := 2 * (Fintype.card V/q.g) + 1 + 2*q.fixed.card
  singles := q.fixed.card
  prefixBlocks := 0
  factor := Form.factor q.depth 1
  obstacles := 0
  wall := q.wall.card
  banCost := 0
  prefixCost := 0

theorem slots (h : A.Safe q.barriers.walls) :
    A.slots.card ≤
      (q.labels.card + (2*(Fintype.card V/q.g)+1+2*q.fixed.card))*Form.factor q.depth 1 := by
  have bound : Count.Bound A q.barriers q.rates :=
    q.stage.bound h rfl rfl le_rfl q.tree q.gain
  obtain ⟨Y,earliest,ind,cover⟩ := Count.first_tags A
  have first : ∀ e ∈ Y, Count.First A q.barriers e := fun e hy => Or.inl (earliest e hy)
  have size := bound Y first ind
  have reach : (Y.image fun e => q.cfg.block e.2) ⊆
      (Iic z.t.p.length).image q.block := by
    intro x hx
    obtain ⟨e,he,rfl⟩ := mem_image.mp hx
    have bd := (first _ he).length
    rw [show z.t.reverse.p.length = z.t.p.length from Walk.length_reverse _] at bd
    exact mem_image_of_mem _ (mem_Iic.mpr bd)
  have space : z.t.p.length ≤ Fintype.card V :=
    (Nat.le_succ _).trans (z.t.card.ge.trans (card_le_univ _))
  have num : ((Iic z.t.p.length).image q.block).card ≤ q.rates.blocks := by
    refine (Grid.refined_total _ _ _).trans ?_
    exact Nat.add_le_add_right (Nat.add_le_add_right
      (Nat.mul_le_mul_left 2 (Nat.div_le_div_right space)) _) _
  rw [q.slot_eq]
  exact (card_le_card cover).trans (card_image_le.trans (size.trans
    (Count.Rates.first_mono ((card_le_card reach).trans num))))

theorem time_exists (h : A.Safe q.barriers.walls) :
    ∃ d < q.g, (Count.boundary A d).card ≤ q.budget := by
  have space : z.t.reverse.p.length ≤ Fintype.card V :=
    (Nat.le_succ _).trans (z.t.reverse.card.ge.trans (card_le_univ _))
  obtain ⟨d,hd,bd⟩ := Frontier.slice h.toRecorded q.pos space (card_le_univ _)
  refine ⟨d,hd,bd.trans ?_⟩
  exact Nat.add_le_add (Nat.mul_le_mul (by decide : 2 ≤ 4) (q.slots h))
    (Nat.div_le_div_right (Nat.le_mul_of_pos_left _ (by decide : 0 < 2)))

end LargeTransversals.Upper.Cube.Private.Input

end

end

section

noncomputable section

/-!
# A connected component after deleting one time frontier

Every remaining neighbor of a transmitting vertex belongs to the same
cell. This uses only the off-track and extreme-tag conflicts, without
conditions on the sizes of any of the deletion sets.
-/

namespace LargeTransversals.Upper.Cube.Frontier
open Finset SimpleGraph Search Search.Grow

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} {P : Finset V} {σ : ℕ}
    {t : Track G P σ} {C : Config t} {A : State C} {walls : ℕ → Finset ℕ}
    {d i j : ℕ} {v u : V}

theorem stay (h : A.Safe walls) (hi : i ∈ A.active) (hd : d < C.T)
    (hu : u ∈ A.cell i d) (adj : G.Adj u v)
    (free : C.Open i v) (live : v ∉ C.stop) (inside : v ∉ Count.boundary A d) :
    v ∈ A.cell i d := by
  obtain ⟨own,eq,bd⟩ := State.mem_cell.mp hu
  have offer : A.Offer i d u v := ⟨own,eq,bd,adj,free⟩
  obtain ⟨mem,arrival⟩ := h.toDone.arrived hi offer hd live
  have early : A.send v ≤ d := le_of_not_gt fun late =>
    inside (mem_filter.mpr ⟨mem,arrival,late⟩)
  refine State.mem_cell.mpr ⟨mem,?_,early⟩
  by_cases hp : v ∈ P
  · by_contra ne
    have contact : (i,t.idx v) ∈ A.contacts d := by
      rw [State.mem_contacts,State.Contact,t.getVert_idx hp]
      exact ⟨hi,t.idx_le hp,⟨u,offer⟩,Or.inr ⟨mem,ne⟩⟩
    have no := h.contact_unsent hd contact (by rwa [t.getVert_idx hp])
    rw [t.getVert_idx hp] at no
    omega
  · exact h.off_agree d hd i hi u v offer hp mem

theorem stay_walk (h : A.Safe walls) (hi : i ∈ A.active) (hd : d < C.T)
    (p : G.Walk u v) (hu : u ∈ A.cell i d)
    (free : ∀ x ∈ p.support, C.Open i x ∧ x ∉ C.stop ∧ x ∉ Count.boundary A d) :
    v ∈ A.cell i d := by
  induction p with
  | nil => exact hu
  | @cons a b c adj r ih =>
    have sub : ∀ x ∈ r.support, C.Open i x ∧ x ∉ C.stop ∧ x ∉ Count.boundary A d :=
      fun _ hx => free _ (List.mem_cons_of_mem _ hx)
    obtain ⟨op,ns,nb⟩ := sub _ r.start_mem_support
    exact ih (stay h hi hd hu adj op ns nb) sub

theorem separate (h : A.Safe walls) (hi : i ∈ A.active) (hj : j ∈ C.labels)
    (hd : d < C.T) (hu : u ∈ C.I i) (hv : v ∈ C.I j)
    (p : G.Walk u v)
    (free : ∀ x ∈ p.support, C.Open i x ∧ x ∉ C.stop ∧ x ∉ Count.boundary A d) :
    i = j := by
  have starts := Config.mem_starts.mpr ⟨_,(State.mem_active.mp hi).1,hu⟩
  obtain ⟨mem,own,zero⟩ := h.start i (State.mem_active.mp hi).1 u hu
    (free _ p.start_mem_support).2.1
  have hc : u ∈ A.cell i d := State.mem_cell.mpr
    ⟨mem,own,by rw [A.send_eq_time (Or.inr starts),zero]; exact Nat.zero_le _⟩
  have left := (State.mem_cell.mp (stay_walk h hi hd p hc free)).2.1
  have right := (h.start j hj v hv (free _ p.end_mem_support).2.1).2.1
  exact left.symm.trans right

end LargeTransversals.Upper.Cube.Frontier

end

end

section

noncomputable section

/-! # A single additional separator for all windows in one group -/

namespace LargeTransversals.Upper.Cube.Private.Input
open SimpleGraph Finset Search

variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : Set (Finset V)} {X : Finset V} {a : ArmParams}
    {z : Arms G F X 0 a} {M cap j : ℕ}
    (q : Input z M cap j) {A : Grow.State q.cfg} {d : ℕ}

theorem separates_at (h : A.Safe q.barriers.walls) (hd : d < q.g) :
    q.Separated (Count.boundary A d) := by
  intro i hi l hl u hu v hv p miss
  apply Frontier.separate h (q.alive A hi) hl hd hu hv p
  intro w hw
  have clear := Finset.disjoint_left.mp miss (List.mem_toFinset.mpr hw)
  have stop : w ∉ q.stop := fun f => clear (mem_union_left _ (mem_union_left _ f))
  have off : w ∉ z.d.support.toFinset :=
    fun f => clear (mem_union_left _ (mem_union_right _ f))
  exact ⟨⟨off,stop⟩,stop,fun f => clear (mem_union_right _ f)⟩

/-- The graph minus the permanent exclusions and a small time frontier
has no component touching the surviving windows of two distinct labels.
The additional frontier may include vertices off the track. -/
theorem separate : ∃ cut, q.Result cut := by
  obtain ⟨A,h⟩ := q.safe
  obtain ⟨d,hd,le⟩ := q.time_exists h
  exact ⟨Count.boundary A d,le,Frontier.fresh h.toRecorded,
    fun _ hi => Frontier.keeps h.toRecorded hi,q.separates_at h hd⟩

theorem Result.one {cut component : Finset V} {i l : ℕ} (h : q.Result cut)
    (connected : ConnectedOn G component)
    (free : Disjoint component (q.forbidden ∪ cut))
    (hi : i ∈ q.labels) (hl : l ∈ q.labels)
    (left : ¬ Disjoint component (q.I i)) (right : ¬ Disjoint component (q.I l)) :
    i = l := by
  obtain ⟨u,hu,ui⟩ := Finset.not_disjoint_iff.mp left
  obtain ⟨v,hv,vl⟩ := Finset.not_disjoint_iff.mp right
  obtain ⟨p,sub⟩ := connected _ hu _ hv
  exact h.apart _ hi _ hl _ ui _ vl p (free.mono_left sub)

end LargeTransversals.Upper.Cube.Private.Input

end

end

section

noncomputable section

/-! # Uniform size of each additional separator -/

namespace LargeTransversals.Upper.Cube.Private
open Finset Filter Search Real

variable {n C k g b f m l : ℕ} {ξ δ : ℝ}

/-- Keep all rounding in the integer estimate until the final step. -/
theorem amount_finite (lb : 0 < b) (size : n ≤ k*b) (time : k ≤ C*g)
    (labels : m ≤ b) (fixed : f ≤ b) (coeff : Form.factor l 1 ≤ logK k ^ Form.exponent)
    (cube : n ≤ k^3) :
    Input.amount n g m f (Form.factor l 1) ≤ b * (100*(C+1)*logK k^Form.exponent) := by
  let L := logK k ^ Form.exponent
  have e : 1 ≤ Form.exponent := by unfold Form.exponent; omega
  have lt : 1 ≤ logK k := Nat.succ_pos _
  have log : logK k ≤ L := by
    exact (pow_one (logK k)).symm.le.trans (Nat.pow_le_pow_right lt e)
  have large := lt.trans log
  have logs : Nat.log 2 n + 1 ≤ 3*L := (PickScale.log_le cube).trans (Nat.mul_le_mul_left _ log)
  have bound : n ≤ C*b*g := size.trans ((Nat.mul_le_mul_right b time).trans_eq (by ring))
  have div : n/g ≤ C*b := Nat.div_le_of_le_mul (by rw [Nat.mul_comm g]; exact bound)
  have grid : m+(2*(n/g)+1+2*f) ≤ (4+2*C)*b := by
    rw [Nat.add_mul, Nat.mul_assoc 2 C b]
    omega
  have front : 2*((Nat.log 2 n+1)*(4*n)+n)/g ≤ 26*L*C*b := by
    apply Nat.div_le_of_le_mul
    calc
      _ ≤ 2*((3*L)*(4*(C*b*g))+L*(C*b*g)) := Nat.mul_le_mul_left 2
        (Nat.add_le_add (Nat.mul_le_mul logs (Nat.mul_le_mul_left 4 bound))
          (bound.trans (Nat.le_mul_of_pos_left _ large)))
      _ = _ := by ring
  unfold Input.amount
  calc
    _ ≤ 4*(((4+2*C)*b)*L)+26*L*C*b :=
      Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.mul_le_mul grid coeff)) front
    _ = b*((16+34*C)*L) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by omega))

structure Scale (ξ δ : ℝ) (C k : ℕ) : Prop where
  one : 1 ≤ (k:ℝ)
  pos : 0 < ξ
  small : ξ ≤ 1/1000
  slack : 0 < δ
  floor : 2 ≤ (k:ℝ)^(δ/2)
  factor : ∀ l ≤ 4*logK k, Form.factor l 1 ≤ logK k^Form.exponent
  growth : (100*((C:ℝ)+1)) * (logK k : ℝ)^Form.exponent ≤ (k:ℝ)^(δ/2)

theorem eventually_scale (pos : 0 < ξ) (small : ξ ≤ 1/1000) (slack : 0 < δ) (C : ℕ) :
    ∀ᶠ k : ℕ in atTop, Scale ξ δ C k := by
  filter_upwards [eventually_ge_atTop (1:ℕ),Parents.eventually_power (half_pos slack) 2,
    Form.eventually 1,ClockBill.eventually_polylog Form.exponent (100*((C:ℝ)+1))
      (half_pos slack)] with k base margin factor growth
  exact ⟨by exact_mod_cast base,pos,small,slack,margin,fun _ hl => (factor _ hl).1,growth⟩

theorem Scale.amount_le (h : Scale ξ δ C k) (size : (n:ℝ) ≤ (k:ℝ)^(3-ξ))
    (time : k ≤ C*g) (labels : (m:ℝ) ≤ (k:ℝ)^(2-ξ+δ/2))
    (fixed : (f:ℝ) ≤ (k:ℝ)^(2-ξ+δ/2)) (depth : l ≤ 4*logK k) :
    Input.amount n g m f (Form.factor l 1) ≤ ⌊(k:ℝ)^(2-ξ+δ)⌋₊ := by
  have one := h.one
  have base := zero_lt_one.trans_le one
  let b := ⌊(k:ℝ)^(2-ξ+δ/2)⌋₊
  have large : (k:ℝ)^(2-ξ) ≤ b :=
    Parents.rpow_le_floor one h.floor (by linarith only [h.small]) le_rfl
  have lb : 0 < b := by
    exact_mod_cast (rpow_pos_of_pos base _).trans_le large
  have bound : n ≤ k*b := by
    have calc' : (n:ℝ) ≤ (k:ℝ) * b := by
      refine size.trans ?_
      rw [show 3-ξ = 1+(2-ξ) by ring,rpow_add base,rpow_one]
      exact mul_le_mul_of_nonneg_left large base.le
    exact_mod_cast calc'
  have cube : n ≤ k^3 := by
    have lim := size.trans (rpow_le_rpow_of_exponent_le one (show 3-ξ ≤ (3:ℝ)
      by linarith only [h.pos]))
    norm_num at lim
    exact_mod_cast lim
  have estimate := amount_finite lb bound time (Nat.le_floor labels) (Nat.le_floor fixed)
    (h.factor _ depth) cube
  refine estimate.trans (Nat.le_floor ?_)
  push_cast
  have floor : (b:ℝ) ≤ (k:ℝ)^(2-ξ+δ/2) := Nat.floor_le (rpow_pos_of_pos base _).le
  calc
    _ ≤ (k:ℝ)^(2-ξ+δ/2) * (k:ℝ)^(δ/2) := mul_le_mul floor h.growth
      (by positivity) (by positivity)
    _ = _ := by rw [← rpow_add base]; congr 1; ring

end LargeTransversals.Upper.Cube.Private

end

end

section

noncomputable section

/-! # The group separator at the common track scale -/

namespace LargeTransversals.Upper.Cube.Private
open Finset Filter Search Search.Schedule Real

def multiplier (M : ℕ) := 2000000*scale M

theorem mesh_large {k M d : ℕ} (positive : 0 < mesh M d) (low : k/5000 ≤ d) :
    k ≤ multiplier M * mesh M d := by
  have one := large_scale M
  have step : d < 100*scale M * (mesh M d+1) := by
    have h := Nat.mod_lt d (show 0 < 100*scale M by omega)
    have eq := Nat.mod_add_div d (100*scale M)
    rw [Nat.mul_add, Nat.mul_one]
    unfold mesh
    omega
  have times := Nat.mul_le_mul_left (100*scale M)
    (show mesh M d + 1 ≤ 2*mesh M d by omega)
  have size : k ≤ 10000*d := by
    have : 1 ≤ d := positive.trans_le (Nat.div_le_self _ _)
    omega
  exact size.trans ((Nat.mul_le_mul_left _ (step.le.trans times)).trans_eq
    (by unfold multiplier; ring))

variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : Set (Finset V)} {X : Finset V} {a : ArmParams} {ξ δ : ℝ}
    {z : Arms G F X 0 a} {M cap j k : ℕ}

theorem Input.budget_le (q : Input z M cap j) (h : Scale ξ δ (multiplier M) k)
    (std : Standard k (scale M) a) (order : (Fintype.card V : ℝ) ≤ (k:ℝ)^(3-ξ))
    (grid : q.g = mesh M z.d.length) (depth : q.depth ≤ 4*logK k)
    (fixed : (q.fixed.card:ℝ) ≤ (k:ℝ)^(2-ξ+δ/2)) :
    q.budget ≤ ⌊(k:ℝ)^(2-ξ+δ)⌋₊ := by
  have subset : q.labels ⊆ q.fixed := fun _ hi => (q.pin hi).1
  have loc : k ≤ multiplier M * q.g := by
    rw [grid]
    exact mesh_large (grid ▸ q.pos) (std.r.ge.trans z.toAnchored.length)
  exact h.amount_le order loc ((Nat.cast_le.mpr (card_le_card subset)).trans fixed) fixed depth

/-- Uniform in the group, the ancestry, the number of marked windows
and the actual shape of the deleted set. -/
theorem Input.small_separator (q : Input z M cap j) (h : Scale ξ δ (multiplier M) k)
    (std : Standard k (scale M) a) (order : (Fintype.card V : ℝ) ≤ (k:ℝ)^(3-ξ))
    (grid : q.g = mesh M z.d.length) (depth : q.depth ≤ 4*logK k)
    (fixed : (q.fixed.card:ℝ) ≤ (k:ℝ)^(2-ξ+δ/2)) :
    ∃ cut, q.Result cut ∧ cut.card ≤ ⌊(k:ℝ)^(2-ξ+δ)⌋₊ := by
  obtain ⟨cut,r⟩ := q.separate
  exact ⟨cut,r,r.small.trans (q.budget_le h std order grid depth fixed)⟩

end LargeTransversals.Upper.Cube.Private

end

end
