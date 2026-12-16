module

public import LPTLCT.Upper.Search.NextGeometry
public import LPTLCT.Upper.Search.CountBound

@[expose] public section

section

noncomputable section

/-! # A later scene may read the track in either direction -/

namespace LargeTransversals.Upper.Search.Next.Setup

open Finset SimpleGraph

variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {P D R : Finset V} {F : Set (Finset V)} {σ : ℕ} {t base : Track G P σ}
    {good old : Finset ℕ} {d w g J : ℕ} {s : ℕ → ℕ}
    {sector : ℕ → ℕ} {n radix T B cap L : ℕ}
    (q : Setup t F D R good old d w g J s) (sel : q.Pick sector n radix T B) (Z : ℕ)

/-- Only the selected roots are checked when applying `Reserve.Start.scene`.
In particular `fr` may already be a restricted common parent class. -/
theorem start (fr : Inherit.Frame base) (rev : Bool)
    (read : t = if rev then base.reverse else base) (reserve : fr.reserve ⊆ R)
    (empty : ∀ p ∈ fr.roots, fr.tail p = ∅)
    (short : 50*g ≤ d) (narrow : 50*w ≤ d)
    (time : T+w+2 ≤ cap) (length : t.p.length < 2^L) :
    Reserve.Start base fr (q.data sel Z) rev d cap w L where
  valid := q.valid sel Z
  pre _ hi := Or.inl (sel.sub hi)
  geometry := q.geometry sel Z short narrow time length
  reading := read
  spaced _ hi _ hj ne := q.spacing sel Z hi hj ne
  width _ hi := q.width sel Z hi
  short := by omega
  old := reserve
  free _ hi := (q.disjoint sel Z _ hi).mono_right reserve
  locked := by
    intro p hp
    rw [empty p hp]
    exact empty_subset _
  exterior := by
    intro p hp
    rw [empty p hp]
    exact disjoint_empty_left _
  separate := by
    intro p hp _ _ _
    rw [empty p hp]
    exact disjoint_empty_left _

end LargeTransversals.Upper.Search.Next.Setup

end

end

section

noncomputable section

/-!
# Paying for a geometric partition

Whole protected prefixes are charged by their transversal costs. The
count of ordinary stops on the rail includes just the old rail reservation,
the private obstacles and the stationary sites. No gate prefix is charged
by its number of vertices.
-/

namespace LargeTransversals.Upper.Search.Grid.Data
open Finset SimpleGraph Grow Forbid _root_.LargeTransversals.Upper.Search.Count

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} {P : Finset V} {σ : ℕ}
    {t : Track G P σ} {A : Data t} {v : V} {b i x : ℕ}

theorem single_le (A : Data t) : A.barriers.single.card ≤ A.stations.card :=
  card_le_card inter_subset_left

theorem walls_le (A : Data t) (i : ℕ) : (A.walls i).card ≤ (A.key i).card :=
  card_image_le.trans (card_le_card inter_subset_left)

theorem pre_cover (hb : b ∈ A.barriers.pref) :
    ∃ i ∈ A.pool, blockSet A.cfg b ⊆ (A.pre i).image t.p.getVert := by
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hb
  obtain ⟨i,hi,hx⟩ := mem_biUnion.mp hx
  refine ⟨i,hi,?_⟩
  intro w hw
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hw
  exact mem_image_of_mem _ ((block_pre (pool_base hi) (mem_filter.mp hy).2.symm).mp hx)

theorem pre_count {u h₀ : ℕ}
    (width : ∀ i ∈ A.pool, (A.W i).lo ≤ i + u)
    (localPins : ∀ i ∈ A.pool, (A.stations ∩ A.pre i).card ≤ h₀) :
    A.barriers.pref.card ≤ A.pool.card * (2*(u/A.g) + 3 + 2*h₀) := by
  have sub : A.barriers.pref ⊆ A.pool.biUnion (fun i => (A.pre i).image A.block) := by
    intro b hb
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hb
    obtain ⟨i,hi,p⟩ := mem_biUnion.mp hx
    exact mem_biUnion.mpr ⟨i,hi,mem_image_of_mem _ p⟩
  refine (card_le_card sub).trans (card_biUnion_le.trans ?_)
  rw [← sum_const_nat (f := fun _ : ℕ => 2*(u/A.g) + 3 + 2*h₀) (fun _ _ => rfl)]
  exact sum_le_sum (fun i hi => (refined_prefix t.p.length A.g A.stations (width i hi)).trans
    (Nat.add_le_add_left (Nat.mul_le_mul_left _ (localPins i hi)) _))

def lightWall (A : Data t) : Finset V :=
  (A.R ∩ P) ∪ A.allKeys ∪ A.barriers.single.image t.p.getVert

theorem lightWall_card (A : Data t) :
    A.lightWall.card ≤ (A.R ∩ P).card + (∑ i ∈ A.labels, (A.key i).card) + A.stations.card :=
  (card_union_le _ _).trans (Nat.add_le_add
    ((card_union_le _ _).trans (Nat.add_le_add_left card_biUnion_le _))
    (card_image_le.trans A.single_le))

theorem in_lightWall (hp : v ∈ P) (hs : v ∈ A.stop)
    (away : v ∉ A.prefixes.image t.p.getVert) : v ∈ A.lightWall := by
  rcases mem_stop.mp hs with h | h | h | h
  · exact mem_union_left _ (mem_union_left _ (mem_inter.mpr ⟨h,hp⟩))
  · exact mem_union_left _ (mem_union_right _ h)
  · exact mem_union_right _ h
  · exact False.elim (away h)

theorem Valid.stopped_le (q : A.Valid) : (stopped A.cfg A.barriers).card ≤ A.lightWall.card := by
  have bound : ∀ x ∈ stopped A.cfg A.barriers, x ≤ t.p.length :=
    fun _ hx => mem_Iic.mp (mem_filter.mp hx).1
  apply card_le_card_of_injOn t.p.getVert
  · intro x hx
    obtain ⟨_,stop,na⟩ := mem_filter.mp hx
    apply in_lightWall (t.mem x) stop
    intro hit
    obtain ⟨y,hy,e⟩ := mem_image.mp hit
    have eq := t.hp.getVert_injOn (q.pre_bound hy) (bound _ hx) e
    exact na ((A.prefix_iff).mpr (eq ▸ hy))
  · intro x hx y hy
    exact t.hp.getVert_injOn (bound _ hx) (bound _ hy)

theorem Valid.starts_le (q : A.Valid) : (A.cfg.starts ∩ A.cfg.stop).card ≤ A.lightWall.card := by
  apply card_le_card
  intro w hw
  obtain ⟨starts,stop⟩ := mem_inter.mp hw
  exact in_lightWall (A.start_subset starts) stop (q.no_protected starts)

variable [Fintype V] {F : Set (Finset V)} {r : Rates} {u h₀ : ℕ}

theorem extra_cost (A : Data t) (F : Set (Finset V)) {c : ℕ}
    (hc : ∀ i ∈ A.bases, h F A.D ((A.pre i).image t.p.getVert) ≤ c) :
    ∑ i ∈ A.labels, h F A.D (A.ban i) ≤
      (∑ i ∈ A.labels, h F A.D (A.extraBan i)) +
      (∑ i ∈ A.labels, (A.key i).card) + A.labels.card * c := by
  have each : ∀ i ∈ A.labels, h F A.D (A.ban i) ≤ h F A.D (A.extraBan i) +
      (A.key i).card + c := by
    intro i hi
    exact (h_union_le _ _ _ _).trans (Nat.add_le_add
      ((h_union_le _ _ _ _).trans (Nat.add_le_add_left (h_le_card _ _ _) _))
      (hc i (label_base hi)))
  refine (sum_le_sum each).trans ?_
  rw [sum_add_distrib, sum_add_distrib, sum_const_nat (f := fun _ : ℕ => c) (fun _ _ => rfl)]

theorem Valid.budget (q : A.Valid) (fit : A.Fits F r u h₀) :
    Budget A.cfg F A.barriers r where
  setup := q.setup
  size := fit.size
  labels := fit.labels
  horizon := fit.horizon
  limit := fit.limit
  convex := q.terrain.convex
  blocks := (refined_total _ _ _).trans fit.blocks
  singles := A.single_le.trans fit.singles
  prefixes := (pre_count fit.width fit.localPins).trans fit.prefixes
  charged b hb := by
    obtain ⟨i,hi,sub⟩ := pre_cover hb
    exact (h_mono _ _ sub).trans (fit.preCost i (pool_base hi))
  forbidden := q.terrain.ban
  obstacles := (sum_le_sum (fun i _ => A.walls_le i)).trans fit.obstacles
  walls := q.stopped_le.trans (A.lightWall_card.trans fit.wall)
  starts := q.starts_le.trans (A.lightWall_card.trans fit.wall)
  exclusions := (A.extra_cost F fit.preCost).trans fit.exclusions

end LargeTransversals.Upper.Search.Grid.Data

end

end

section

noncomputable section

/-!
# From the geometric data to a common set of terminals

The first search cannot reach the exterior part of an original link.
In every later search it suffices to pay for the old exterior reservation
and the private obstacle sets of all labels.
-/

namespace LargeTransversals.Upper.Search.Grid.Data
open Finset SimpleGraph Grow Forbid _root_.LargeTransversals.Upper.Search.Count

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} {P : Finset V} {σ : ℕ}
    {t : Track G P σ} {A : Data t} {v : V} {i d : ℕ} {S : State A.cfg}

/-- Exactly the two ways in which the exterior stops are paid for. -/
def Outer (A : Data t) (r : Rates) : Prop :=
  (A.R \ P).card + (∑ i ∈ A.labels, (A.key i).card) ≤ r.wall ∨
    ∃ fixed ⊆ A.stations, ∃ link, Original A.cfg A.W A.R fixed link

theorem exterior_mem (hv : v ∈ off S i d) : v ∈ (A.R \ P) ∪ A.allKeys := by
  obtain ⟨stop,outside,_⟩ := mem_off.mp hv
  rcases mem_stop.mp stop with h | h | h | h
  · exact mem_union_left _ (mem_sdiff.mpr ⟨h,outside⟩)
  · exact mem_union_right _ h
  · obtain ⟨x,_,rfl⟩ := mem_image.mp h
    exact False.elim (outside (t.mem x))
  · obtain ⟨x,_,rfl⟩ := mem_image.mp h
    exact False.elim (outside (t.mem x))

theorem exterior_full (S : State A.cfg) (d : ℕ) :
    (S.active.biUnion fun i => off S i d).card ≤
      (A.R \ P).card + (∑ i ∈ A.labels, (A.key i).card) := by
  have sub : (S.active.biUnion fun i => off S i d) ⊆ (A.R \ P) ∪ A.allKeys := by
    intro v hv
    obtain ⟨i,_,h⟩ := mem_biUnion.mp hv
    exact exterior_mem h
  exact (card_le_card sub).trans
    ((card_union_le _ _).trans (Nat.add_le_add_left card_biUnion_le _))

namespace Valid

variable (q : A.Valid)
include q

theorem exterior_first {fixed : Finset ℕ} {link : ℕ → Finset V}
    (sub : fixed ⊆ A.stations) (orig : Original A.cfg A.W A.R fixed link)
    (rec : S.Recorded) (hd : d < A.T) :
    (S.active.biUnion fun i => off S i d).card ≤ ∑ i ∈ A.labels, (A.key i).card := by
  have small : (S.active.biUnion fun i => off S i d) ⊆ A.allKeys := by
    intro w hw
    obtain ⟨i,_,h⟩ := mem_biUnion.mp hw
    obtain ⟨_,away,u,offer⟩ := mem_off.mp h
    have free := (offer.delivered hd).avoid_original rec q.terrain (q.reservationsOf sub) orig away
    exact (mem_union.mp (exterior_mem h)).resolve_left (fun z => free (mem_sdiff.mp z).1)
  exact (card_le_card small).trans card_biUnion_le

variable [Fintype V] {F : Set (Finset V)} {r : Rates} {u h₀ m loss volume : ℕ}

theorem exterior (fit : A.Fits F r u h₀) (outer : A.Outer r) (rec : S.Recorded) :
    ∀ d < A.cfg.T, (S.active.biUnion fun i => off S i d).card ≤ r.wall := by
  intro d hd
  rcases outer with full | ⟨fixed,sub,link,orig⟩
  · exact (exterior_full S d).trans full
  · have wall := fit.wall
    exact (q.exterior_first sub orig rec hd).trans (by omega)

theorem solve (fit : A.Fits F r u h₀) (outer : A.Outer r) (fam : Intersecting F)
    (safe : S.Safe A.barriers.walls) (bound : Bound S A.barriers r)
    (fits : r.Fits m loss volume) : Nonempty (Solution S F r m loss volume) :=
  solve_of_bound fam (q.budget fit) safe (q.terrain.cuts safe.toRecorded)
    (q.terrain.unoccupied safe.toRecorded) bound (q.exterior fit outer safe.toRecorded) fits

end Valid
end LargeTransversals.Upper.Search.Grid.Data

end

end
