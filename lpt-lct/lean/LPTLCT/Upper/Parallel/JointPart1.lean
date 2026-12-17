module

public import LPTLCT.Upper.Parallel.Panels
public import LPTLCT.Upper.Sectors.ConflictPart1
public import Mathlib.Data.Nat.Pairing

@[expose] public section

section

noncomputable section

/-! # A joint search with several simultaneous partitions -/

namespace LargeTransversals.Upper.Poly.Sim
open Finset Search Cube

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} {P : Finset V} {σ k : ℕ}

set_option maxHeartbeats 800000 in
/-- The group functions take coordinates on the search track. A panel
uses the same labels, windows, reserved vertices and stationary grid. -/
structure Data (t : Track G P σ) (k : ℕ) where
  labels : Finset ℕ
  group : Index k → ℕ → ℕ
  cut : Index k → ℕ → Finset V
  active : Index k → Finset ℕ
  wall : Finset V
  fixed : Finset ℕ
  D : Finset V
  last : ℕ → ℕ
  g : ℕ
  primary : ℕ → Index k

namespace Data

variable {t : Track G P σ} (q : Data t k)

def members (w : Index k) := q.labels.filter fun i => q.group w i ∈ q.active w

def atPanel (w : Index k) : Joint.Data t where
  labels := q.members w
  group := q.group w
  cut := q.cut w
  wall := q.wall
  fixed := q.fixed
  D := q.D
  last := q.last
  g := q.g

def name (i : ℕ) := Nat.pair (q.primary i).val (q.group (q.primary i) i)

def primaryCut (a : ℕ) : Finset V :=
  if h : a.unpair.1 < panels k then q.cut ⟨a.unpair.1,h⟩ a.unpair.2 else ∅

/-- The data passed to the fresh search. Only the primary partition
is recorded here. The other group cuts enter its extra frontier. -/
def main : Joint.Data t where
  labels := q.labels
  group := q.name
  cut := q.primaryCut
  wall := q.wall
  fixed := q.fixed
  D := q.D
  last := q.last
  g := q.g

def memberships (i : ℕ) : Finset (Index k) :=
  univ.filter fun w => q.group w i ∈ q.active w

def localVerts (i : ℕ) := (q.memberships i).biUnion fun w => q.cut w (q.group w i)

def localCuts (i : ℕ) : Finset ℕ := (q.localVerts i ∩ P).image t.idx

def allCuts := q.labels.biUnion q.localVerts

/-- Every transmitter sees all represented cuts. We never charge this
same union repeatedly in the list count. -/
def all : Joint.Data t := { q.main with cut := fun _ => q.allCuts }

def S := ∑ w, (q.active w).card

def X := ∑ w, ∑ a ∈ q.active w, (q.cut w a).card

def restrict (Y : Finset ℕ) : Data t k := { q with labels := Y }

structure Valid : Prop where
  panels : ∀ w, (q.atPanel w).Valid
  cover : ∀ i ∈ q.labels, q.group (q.primary i) i ∈ q.active (q.primary i)
  disjoint : ∀ i ∈ q.labels, ∀ j ∈ q.labels, i < j → q.last i < j

/-- Two labels may choose their panel after the test has been specified.
No common choice of panel across different pairs is required. -/
def NoDirect : Prop :=
  ∀ i ∈ q.labels, ∀ j ∈ q.labels, i ≠ j →
    ∃ w, i ∈ q.members w ∧ j ∈ q.members w ∧
      ∀ m : Forbid.Mask V, Forbid.Test t.p (q.main.W i) (q.main.W j) m q.g q.g →
        Disjoint (m.used t.p) ((q.atPanel w).before i j) → False

def lists (n depth : ℕ) :=
  q.S * Bisect.receivers n q.g q.fixed.card + q.X +
    depth * (Bisect.receivers n q.g q.fixed.card + 4*q.X)

def amount (n depth : ℕ) :=
  2*q.lists n depth + ((Nat.log 2 n+1)*(4*n)+n)/q.g

/-- The containing frontier includes the extra membership cuts, which
may meet an issuing interval. The actual new time frontier is disjoint
from all issuing intervals. -/
structure Result (n depth : ℕ) (front : Finset V) : Prop where
  sep : q.main.Separated front
  small : front.card ≤ q.X + q.amount n depth
  total : q.main.allCuts.card + front.card ≤ q.X + q.amount n depth

end Data
end LargeTransversals.Upper.Poly.Sim

end

end

section

noncomputable section

/-!
# Primary and simultaneous memberships

The primary partition provides the old input for the next search.
For the current run use all represented cuts, while the grid and the
labels are unchanged. A label's private key only uses its own memberships.
-/

namespace LargeTransversals.Upper.Poly.Sim.Data
open Finset Search Cube

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} {P : Finset V}
    {σ k : ℕ} {t : Track G P σ} {q : Data t k} {Y : Finset ℕ}
    {w : Index k} {i j a x : ℕ} {v : V}

theorem mem_members : i ∈ q.members w ↔ i ∈ q.labels ∧ q.group w i ∈ q.active w :=
  mem_filter

theorem mem_memberships : w ∈ q.memberships i ↔ q.group w i ∈ q.active w := by
  simp only [memberships,mem_filter,mem_univ,true_and]

theorem mem_localVerts : v ∈ q.localVerts i ↔
    ∃ w, q.group w i ∈ q.active w ∧ v ∈ q.cut w (q.group w i) := by
  simp only [localVerts,mem_biUnion,mem_memberships]

theorem mem_localCuts : x ∈ q.localCuts i ↔
    x ≤ t.p.length ∧ t.p.getVert x ∈ q.localVerts i :=
  Bisect.mem_proj (cut := q.localVerts) (g := i)

theorem cut_sub (h : i ∈ q.members w) : q.cut w (q.group w i) ⊆ q.localVerts i :=
  fun _ hm => mem_localVerts.mpr ⟨w,(mem_members.mp h).2,hm⟩

theorem local_sub (hi : i ∈ q.labels) : q.localVerts i ⊆ q.allCuts :=
  subset_biUnion_of_mem _ hi

theorem allCuts_eq (q : Data t k) : q.all.allCuts = q.allCuts := by
  ext v
  constructor
  · intro h
    obtain ⟨_,_,m⟩ := mem_biUnion.mp h
    exact m
  · intro h
    obtain ⟨i,hi,_⟩ := mem_biUnion.mp h
    exact mem_biUnion.mpr ⟨q.name i,mem_image_of_mem _ hi,h⟩

theorem allCuts_card (q : Data t k) : q.allCuts.card ≤ q.X := by
  have sub : q.allCuts ⊆ univ.biUnion (fun w => (q.active w).biUnion (q.cut w)) := by
    intro v hv
    obtain ⟨i,_,mi⟩ := mem_biUnion.mp hv
    obtain ⟨w,hw,m⟩ := mem_localVerts.mp mi
    exact mem_biUnion.mpr ⟨w,mem_univ _,mem_biUnion.mpr ⟨_,hw,m⟩⟩
  exact (card_le_card sub).trans (card_biUnion_le.trans
    (sum_le_sum fun _ _ => card_biUnion_le))

theorem extra_card (q : Data t k) : q.all.extra.card ≤ q.X := by
  have sub : q.all.extra ⊆ (q.allCuts ∩ P).image t.idx := by
    intro x hx
    obtain ⟨bd,m⟩ := Joint.Data.extra_iff.mp hx
    rw [q.allCuts_eq] at m
    exact mem_image.mpr ⟨_,mem_inter.mpr ⟨m,t.mem x⟩,t.idx_getVert bd⟩
  exact (card_le_card sub).trans (card_image_le.trans
    ((card_le_card inter_subset_left).trans q.allCuts_card))

theorem primaryCut_pair (q : Data t k) (w : Index k) (a : ℕ) :
    q.primaryCut (Nat.pair w.val a) = q.cut w a := by
  simp only [primaryCut,Nat.unpair_pair,dite_eq_left w.isLt]

theorem primaryCut_name (q : Data t k) (i : ℕ) :
    q.main.cut (q.main.group i) = q.cut (q.primary i) (q.group (q.primary i) i) :=
  q.primaryCut_pair _ _

theorem name_eq (q : Data t k) {i j : ℕ} :
    q.main.group i = q.main.group j ↔ q.primary i = q.primary j ∧
      q.group (q.primary i) i = q.group (q.primary i) j := by
  change q.name i = q.name j ↔ _
  rw [name,name,Nat.pair_eq_pair]
  constructor
  · rintro ⟨eq,a⟩
    have hi := Fin.ext eq
    exact ⟨hi,a.trans (congrArg (fun w => q.group w j) hi.symm)⟩
  · rintro ⟨eq,a⟩
    exact ⟨congrArg Fin.val eq,a.trans (congrArg (fun w => q.group w j) eq)⟩

theorem panel_sub (h : Y ⊆ q.labels) (w : Index k) :
    (q.restrict Y).members w ⊆ q.members w :=
  filter_subset_filter _ h

def firstPanel (k : ℕ) : Index k :=
  ⟨0,panels_pos k⟩

namespace Valid

variable (h : q.Valid)
include h

theorem restrict (sub : Y ⊆ q.labels) : (q.restrict Y).Valid where
  panels w := (h.panels w).restrict (panel_sub sub w)
  cover i hi := h.cover i (sub hi)
  disjoint _ hi _ hj := h.disjoint _ (sub hi) _ (sub hj)

theorem primary (hi : i ∈ q.labels) : i ∈ q.members (q.primary i) :=
  mem_members.mpr ⟨hi,h.cover i hi⟩

theorem primary_sub (hi : i ∈ q.labels) : q.main.cut (q.main.group i) ⊆ q.localVerts i := by
  rw [q.primaryCut_name]
  exact cut_sub (h.primary hi)

theorem mainCuts_sub : q.main.allCuts ⊆ q.allCuts := by
  intro v hv
  obtain ⟨c,hc,m⟩ := mem_biUnion.mp hv
  obtain ⟨l,hl,rfl⟩ := mem_image.mp hc
  exact local_sub (q:=q) hl (h.primary_sub hl m)

theorem main : q.main.Valid where
  pos := (h.panels (firstPanel k)).pos
  miss := (h.panels (firstPanel k)).miss
  fixed_le := (h.panels (firstPanel k)).fixed_le
  blocks := (h.panels (firstPanel k)).blocks
  window i hi := (h.panels _).window i (h.primary hi)
  disjoint := h.disjoint
  pins i hi := (h.panels _).pins i (h.primary hi)
  separate i hi j hj same u hu v hv p miss := by
    obtain ⟨e,g⟩ := (q.name_eq).mp same
    have hj' : j ∈ q.members (q.primary i) := e.symm ▸ h.primary hj
    rw [q.primaryCut_name] at miss
    exact (h.panels _).separate i (h.primary hi) j hj' g u hu v hv p miss

theorem all : q.all.Valid where
  pos := h.main.pos
  miss := h.main.miss
  fixed_le := h.main.fixed_le
  blocks := h.main.blocks
  window := h.main.window
  disjoint := h.disjoint
  pins := h.main.pins
  separate i hi j hj same u hu v hv p miss :=
    h.main.separate i hi j hj same u hu v hv p
      (miss.mono_right (union_subset_union (Subset.refl _)
        ((h.primary_sub hi).trans (local_sub hi))))

end Valid
end LargeTransversals.Upper.Poly.Sim.Data

end

end

section

noncomputable section

/-!
# Counting each private cut just once

We encode a primary group by its panel and the group name within the
panel. Extra vertices are paid by the codes not occurring as primary
group names. This remains true after deleting an arbitrary set of labels.
-/

namespace LargeTransversals.Upper.Poly.Sim.Data
open Finset Search Cube

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} {P : Finset V}
    {σ k : ℕ} {t : Track G P σ} {q : Data t k}
    {w : Index k} {i j a x : ℕ} {v : V}

def codes (q : Data t k) : Finset ℕ :=
  univ.biUnion fun w => (q.active w).image (Nat.pair w.val)

theorem code_mem (h : a ∈ q.active w) : Nat.pair w.val a ∈ q.codes :=
  mem_biUnion.mpr ⟨w,mem_univ _,mem_image_of_mem _ h⟩

theorem codes_le (q : Data t k) : q.codes.card ≤ q.S :=
  card_biUnion_le.trans (sum_le_sum fun _ _ => card_image_le)

theorem sum_codes (q : Data t k) : ∑ a ∈ q.codes, (q.primaryCut a).card = q.X := by
  let p := fun w : Index k => (q.active w).image (Nat.pair w.val)
  have dis : ((univ : Finset (Index k)) : Set (Index k)).PairwiseDisjoint p := by
    intro u _ v _ ne
    refine Finset.disjoint_left.mpr ?_
    intro a ha hb
    obtain ⟨i,_,rfl⟩ := mem_image.mp ha
    obtain ⟨j,_,e⟩ := mem_image.mp hb
    exact ne (Fin.ext (Nat.pair_eq_pair.mp e).1.symm)
  change ∑ a ∈ univ.biUnion p, (q.primaryCut a).card = _
  rw [sum_biUnion dis]
  refine sum_congr rfl ?_
  intro w _
  unfold p
  rw [sum_image]
  · exact sum_congr rfl (fun a _ => congrArg Finset.card (q.primaryCut_pair w a))
  · exact fun _ _ _ _ eq => (Nat.pair_eq_pair.mp eq).2

theorem allCuts_subset_codes (q : Data t k) : q.allCuts ⊆ q.codes.biUnion q.primaryCut := by
  intro v hv
  obtain ⟨i,_,hi⟩ := mem_biUnion.mp hv
  obtain ⟨w,a,hit⟩ := mem_localVerts.mp hi
  exact mem_biUnion.mpr ⟨_,code_mem a,by rwa [q.primaryCut_pair]⟩

def extraVerts (q : Data t k) := q.allCuts \ q.main.allCuts

theorem extra_subset (q : Data t k) :
    q.extraVerts ⊆ (q.codes \ q.main.groups).biUnion q.primaryCut := by
  intro v hv
  obtain ⟨u,no⟩ := mem_sdiff.mp hv
  obtain ⟨a,ha,mem⟩ := mem_biUnion.mp (q.allCuts_subset_codes u)
  exact mem_biUnion.mpr ⟨a,mem_sdiff.mpr ⟨ha,fun h => no (mem_biUnion.mpr ⟨a,h,mem⟩)⟩,mem⟩

namespace Valid
variable (r : q.Valid)
include r

theorem primary_codes : q.main.groups ⊆ q.codes := by
  intro a ha
  obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
  exact code_mem (r.cover i hi)

theorem group_count : q.main.groups.card ≤ q.S :=
  (card_le_card r.primary_codes).trans q.codes_le

theorem total_le : q.main.total ≤ q.X :=
  (sum_le_sum_of_subset (f := fun a => (q.primaryCut a).card) r.primary_codes).trans_eq q.sum_codes

theorem extras_le : q.main.total + q.extraVerts.card ≤ q.X := by
  have extra := (card_le_card q.extra_subset).trans card_biUnion_le
  have exact := sum_sdiff r.primary_codes (f := fun a => (q.primaryCut a).card)
  rw [q.sum_codes] at exact
  rw [Nat.add_comm]
  exact (Nat.add_le_add_right extra _).trans_eq exact

theorem union_extra : q.main.allCuts ∪ q.extraVerts = q.allCuts :=
  union_sdiff_of_subset r.mainCuts_sub

end Valid
end LargeTransversals.Upper.Poly.Sim.Data

end

end

section

noncomputable section

/-!
# One clock system and label-dependent obstacles

Only the global stop set subdivides the timing grid. A crossing of the
resulting slots may be tested for an individual pair of labels using
the union of the active cuts of those two labels.
-/

namespace LargeTransversals.Upper.Poly.Sim.Data
open Finset Search Search.Grow Cube

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} {P : Finset V}
    {σ k : ℕ} {t : Track G P σ} {q : Data t k}
    {i j x : ℕ} {v : V}

def key (q : Data t k) (i : ℕ) := q.main.H ∪ q.localVerts i

def barriers (q : Data t k) : Search.Count.Barriers where
  single := q.fixed
  pref := ∅
  walls := fun i => (q.key i ∩ P).image t.idx

theorem walls_iff :
    x ∈ q.barriers.walls i ↔ x ≤ t.p.length ∧ t.p.getVert x ∈ q.key i :=
  Bisect.mem_proj (cut := q.key) (g := i)

theorem key_sub (hi : i ∈ q.labels) : q.key i ⊆ q.all.key i :=
  union_subset_union (Subset.refl _) (local_sub hi)

theorem key_stop (hi : i ∈ q.labels) (m : v ∈ q.key i) (free : v ∉ q.D) :
    v ∈ q.all.stop :=
  Joint.Data.key_stop (q := q.all) hi (key_sub hi m) free

theorem all_walls_sub (q : Data t k) :
    q.all.labels.biUnion q.all.barriers.walls ⊆ q.labels.biUnion q.barriers.walls := by
  intro x hx
  obtain ⟨i,hi,h⟩ := mem_biUnion.mp hx
  obtain ⟨le,m⟩ := Joint.Data.walls_iff.mp h
  rcases mem_union.mp m with old | cuts
  · exact mem_biUnion.mpr ⟨i,hi,walls_iff.mpr ⟨le,mem_union_left _ old⟩⟩
  · obtain ⟨j,hj,hit⟩ := mem_biUnion.mp cuts
    exact mem_biUnion.mpr ⟨j,hj,walls_iff.mpr ⟨le,mem_union_right _ hit⟩⟩

theorem before_sub {w : Index k} (hi : i ∈ q.members w) (hj : j ∈ q.members w) :
    (q.atPanel w).before i j ⊆ q.key i ∪ q.key j := by
  rw [Joint.Data.before_eq]
  exact union_subset_union (union_subset_union (Subset.refl _) (cut_sub hi))
    (union_subset_union (Subset.refl _) (cut_sub hj))

namespace Valid

variable (h : q.Valid)
include h

theorem terrain : Terrain q.all.cfg q.barriers q.main.W q.g where
  toSetup := h.all.setup
  bounds := h.all.terrain.bounds
  start_eq := h.all.terrain.start_eq
  short := h.all.terrain.short
  convex := h.all.terrain.convex
  slot := h.all.terrain.slot
  own := h.all.terrain.own
  ban _ hi _ hx := key_stop hi (walls_iff.mp hx).2
    (Finset.disjoint_left.mp h.main.miss (t.mem _))
  stop _ hi _ hx := key_stop hi (walls_iff.mp hx).2
    (Finset.disjoint_left.mp h.main.miss (t.mem _))
  outside _ _ := notMem_empty _
  split _ _ hx hy lt same diff := by
    obtain ⟨c,hc,lo,high⟩ := h.all.terrain.split _ _ hx hy lt same diff
    exact ⟨c,q.all_walls_sub hc,lo,high⟩

theorem reserve : Reservations q.all.cfg q.barriers q.main.W ∅ q.key q.wall q.fixed where
  miss := h.main.miss
  old := h.all.reserve.old
  obstacle _ hi _ mem nd := key_stop hi mem nd
  forbidden _ hi _ mem nd := key_stop hi mem nd
  wall _ _ _ le mem := walls_iff.mpr ⟨le,mem⟩
  fixed_stop := h.all.reserve.fixed_stop
  single := h.all.reserve.single
  prefix_stop _ bad := False.elim (notMem_empty _ bad)
  prefix_ban _ bad := False.elim (notMem_empty _ bad)
  prefix_block _ bad := False.elim (notMem_empty _ bad)
  prefix_unique _ bad := False.elim (notMem_empty _ bad)

omit h in
theorem exclusion (no : q.NoDirect) :
    Forbid.Exclusion t q.labels q.main.W ∅ q.key q.D q.wall q.fixed
      q.main.target q.g q.g q.all.cfg.Z 3 := by
  intro i hi j hj ne m test _ free _ _
  obtain ⟨w,ai,aj,bad⟩ := no i hi j hj ne
  exact bad m test (free.mono_right (before_sub ai aj))

theorem safe [Fintype V] (no : q.NoDirect) :
    ∃ A : State q.all.cfg, A.Safe q.barriers.walls :=
  Grow.screened h.terrain h.reserve (Or.inl le_rfl) (exclusion no)

end Valid
end LargeTransversals.Upper.Poly.Sim.Data

end

end

section

noncomputable section

/-!
# The alternating triple across active cuts

Three marked positions in a target can be compared outside the cuts
of every active membership of the two labels. Their transmitting
lists are still the fine lists of the one simultaneous run.
-/

namespace LargeTransversals.Upper.Poly.Sim.Data.Valid
open Finset Search Search.Grow Cube

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} {P : Finset V}
    {σ k : ℕ} {t : Track G P σ} {q : Data t k}
    {A : State q.all.cfg} {i j x y z : ℕ} (r : q.Valid)

include r

theorem clear_segment (reg : q.all.cfg.Regular x) (bd : z ≤ t.p.length)
    (same : q.main.target x = q.main.target z)
    (free : Disjoint (Icc x z) (q.localCuts i ∪ q.localCuts j)) :
    Disjoint (Icc x z) (q.barriers.walls i ∪ q.barriers.walls j) := by
  apply Finset.disjoint_left.mpr
  intro w hw hit
  obtain ⟨l,h⟩ := mem_Icc.mp hw
  have le := h.trans bd
  have target : q.all.target x = q.all.target w :=
    r.all.terrain.convex _ _ _ l h bd same
  have clear : t.p.getVert w ∉ q.main.H := fun e => r.all.regular_free reg
    (r.all.stable le reg.1 target.symm e)
  have cut (p : ℕ) (m : w ∈ q.barriers.walls p) : w ∈ q.localCuts p :=
    mem_localCuts.mpr ⟨le,(mem_union.mp (walls_iff.mp m).2).resolve_left clear⟩
  exact Finset.disjoint_left.mp free hw (mem_union.mpr ((mem_union.mp hit).imp (cut i) (cut j)))

theorem aba (safe : A.Safe q.barriers.walls)
    (a : (i,x) ∈ A.points) (b : (j,y) ∈ A.points) (c : (i,z) ∈ A.points)
    (ne : i ≠ j) (xy : x < y) (yz : y < z)
    (first : q.main.target x = q.main.target y) (last : q.main.target x = q.main.target z)
    (dis : Disjoint (Icc x z) (q.localCuts i ∪ q.localCuts j)) : False :=
  safe.noTriple i j x y z ne a b c xy yz first (first.symm.trans last)
    (r.clear_segment (safe.toRecorded.regular (State.mem_points.mp a).2)
      (State.mem_coords.mp (State.mem_points.mp c).2).1 last dis)

theorem no_pair (safe : A.Safe q.barriers.walls) :
    Bisect.NoFirstPair A id q.main.target q.localCuts := by
  intro i j a b x y ha hb hx hy ne ab ax ay split free
  have mono : Monotone q.all.cfg.slot := Grid.refined_mono _ _ _
  have xb : x < b := lt_of_not_ge (fun le => (not_le_of_gt split)
    ((min_le_left _ _).trans ((mono le).trans (le_max_right _ _))))
  have aa : a < y := lt_of_not_ge (fun le => (not_le_of_gt split)
    ((min_le_right _ _).trans ((mono le).trans (le_max_left _ _))))
  rcases lt_trichotomy a x with e | e | e
  · exact r.aba safe ha.1 hx.1 hb.1 ne e xb ax ab
      (free.mono_left (Icc_subset_Icc (min_le_left _ _) (le_max_left _ _)))
  · subst x
    exact ne (State.points_unique ha.1 hx.1)
  · rw [union_comm] at free
    exact r.aba safe hx.1 ha.1 hy.1 ne.symm e aa ax.symm (ax.symm.trans ay)
      (free.mono_left (Icc_subset_Icc (min_le_right _ _) (le_max_right _ _)))

end LargeTransversals.Upper.Poly.Sim.Data.Valid

end

end
