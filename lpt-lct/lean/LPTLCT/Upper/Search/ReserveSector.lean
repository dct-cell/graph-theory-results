module

public import LPTLCT.Upper.Search.BackPaid
public import LPTLCT.Upper.Search.FormSectors
public import LPTLCT.Upper.Search.SceneStartDefs

@[expose] public section

section

noncomputable section

/-!
# Transport of actual histories through the sampled parent lists

A passage applies to all retained, clear gates at once. The immediate
parent reservoir does not require a common class. Once a class is
selected, its candidate lists yield a full recursive step.
-/

namespace LargeTransversals.Upper.Search.Reserve

open Finset Inherit

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} {P : Finset V} {σ : ℕ}
    {base : Track G P σ} {S : Frame base} {m g d cap w M : ℕ}
    {ξ β : ℝ} {k n : ℕ} {gates T E : Finset ℕ} {anc : ℕ → Finset (Fin m)}

/-- A gate set after avoiding the reservation. All gate coordinates and
keys are in the orientation of the original track. -/
structure Passage (s : Scene base S m g d cap w)
    (a : Parents.Allocation ξ β k n (width M) (choices M) gates s.pos anc s.weight)
    (T : Finset ℕ) : Prop where
  retained : T ⊆ a.t.keep
  valid : ∀ y ∈ T, y ≤ base.p.length
  free : ∀ y ∈ T, base.p.getVert y ∉ s.wall a.u.sample
  reaches : ∀ y ∈ T, ∀ i ∈ a.u.sample, i ∈ anc y → s.reaches i y

namespace Passage

variable {s : Scene base S m g d cap w}
    {a : Parents.Allocation ξ β k n (width M) (choices M) gates s.pos anc s.weight}
    (h : Passage s a T)

include h in
theorem actual {y p : ℕ} (hy : y ∈ T) (hp : p ∈ a.u.chosen)
    (pool : p ∈ a.t.pool y) : s.option a.u.sample y p := by
  obtain ⟨i,hi,rfl⟩ := mem_image.mp (a.t.choice.restrict y (h.retained hy) pool)
  have used : i ∈ a.u.sample := Parents.mem_pull.mpr hp
  exact ⟨i,used,rfl,h.reaches y hy i used hi⟩

/-- This reservoir already applies while different sectors are compared. -/
def supply : Inherit.Supply base S s.C.D cap :=
  s.supply a.u.sample T h.valid h.free (fun y => a.u.chosen ∩ a.t.pool y)
    (fun _ hy _ hp => h.actual hy (mem_inter.mp hp).1 (mem_inter.mp hp).2)

theorem parents {y : ℕ} (hy : y ∈ T) :
    h.supply.parents y = a.u.chosen ∩ a.t.pool y := ite_eq_left hy

theorem pool : h.supply.pool = a.u.chosen := a.u.sample_bases

theorem pool_size : (h.supply.pool.card : ℝ) ≤ (k : ℝ)^(β + 2*η ξ) := by
  rw [h.pool]
  exact a.u.size

theorem pool_bound {p : ℕ} (hp : p ∈ h.supply.pool) : p ≤ base.p.length :=
  S.valid p (h.supply.sampled hp)

theorem many {y : ℕ} (hy : y ∈ T) :
    (Nat.log 2 k + 1)^2 ≤ (h.supply.parents y).card := by
  rw [h.parents hy]
  exact a.u.many_pool (by unfold width allowance; omega) y (h.retained hy)

theorem direction {p : ℕ} (hp : p ∈ h.supply.pool) :
    (h.supply.band p).Directed (!s.rev) :=
  s.pool_direction (F := a.u.sample) hp

theorem narrow {p : ℕ} (hp : p ∈ h.supply.pool) :
    50 * ((h.supply.band p).hi - (h.supply.band p).lo) ≤ d := by
  change p ∈ s.pool a.u.sample at hp
  obtain ⟨i,_,rfl⟩ := mem_image.mp hp
  change 50 * ((s.band _).hi - (s.band _).lo) ≤ d
  rw [s.band_width]
  exact s.narrow i

theorem short {p : ℕ} (hp : p ∈ h.supply.pool) :
    (h.supply.band p).hi - (h.supply.band p).lo ≤ cap := by
  change p ∈ s.pool a.u.sample at hp
  obtain ⟨i,_,rfl⟩ := mem_image.mp hp
  change (s.band _).hi - (s.band _).lo ≤ cap
  rw [s.band_width]
  exact s.short i

theorem apart {p q : ℕ} (hp : p ∈ h.supply.pool) (hq : q ∈ h.supply.pool)
    (ne : p ≠ q) : d ≤ 2 * Nat.dist p q := by
  change p ∈ s.pool a.u.sample at hp
  change q ∈ s.pool a.u.sample at hq
  obtain ⟨i,_,rfl⟩ := mem_image.mp hp
  obtain ⟨j,_,rfl⟩ := mem_image.mp hq
  exact s.spacing i j (fun eq => ne (congrArg _ eq))

theorem full {p : ℕ} (hp : p ∈ h.supply.pool) :
    h.supply.area p ⊆ s.wall a.u.sample :=
  s.pool_cover (F := a.u.sample) hp

theorem pinned {p : ℕ} (hp : p ∈ h.supply.pool) : h.supply.band p ∈ s.anchors a.u.sample := by
  change p ∈ s.pool a.u.sample at hp
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hp
  exact s.add_band hi

theorem root_fixed {p : ℕ} (hp : p ∈ h.supply.pool) (rev : Bool) :
    Pattern.flip rev base.p.length p ∈ s.newFixed a.u.sample rev := by
  change p ∈ s.pool a.u.sample at hp
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hp
  exact s.root_fixed rev hi

/-- Keep the entire reservation even when only a subset of gates is
used for the next step. -/
def frame (sub : E ⊆ T) : Frame base :=
  s.next a.u.sample E (fun _ hy => h.valid _ (sub hy)) (fun _ hy => h.free _ (sub hy))

theorem anchored (sub : E ⊆ T) (old : Anchored S) : Anchored (h.frame sub) :=
  s.anchored_next old

theorem sealed (sub : E ⊆ T) (old : Sealed base g S.reserve) :
    Sealed base g (h.frame sub).reserve :=
  s.sealed _ old

include h in
theorem option (j : Fin (width M)) {y p : ℕ} (hy : y ∈ T) (hp : p ∈ a.lists.options j y) :
    s.option a.u.sample y p :=
  h.actual hy (a.lists.supplies j y (h.retained hy) hp)
    (a.lists.pool j y (h.retained hy) hp)

def step (sub : E ⊆ T) (same : ∀ y ∈ E, ∀ z ∈ E, a.t.key y = a.t.key z) :
    Step base s.C.D M d cap S (h.frame sub) :=
  s.step M a.u.sample E (fun _ hy => h.valid _ (sub hy)) (fun _ hy => h.free _ (sub hy))
    a.lists.options (fun j _ hy _ hp => h.option j (sub hy) hp)
    (fun j y hy => a.lists.number j y (h.retained (sub hy)))
    (a.lists.ordered (sub.trans h.retained) same)

def supplyStep {q : ℕ} (sel : Parents.Supply a.t T q) :
    Step base s.C.D M d cap S (h.frame sel.sub) :=
  h.step sel.sub sel.same

/-- The low phase uses a single common class. The high phase needs
only the immediate reservoir, since it cannot produce another step. -/
def selectionStep {U : Finset ℕ} {f : ℕ → ℕ}
    (sel : Parents.Selection a.t U f ξ β k) (sub : U.image f ⊆ T)
    (low : β < Search.a ξ / 2) :
    Step base s.C.D M d cap S (h.frame (sel.sub.trans sub)) :=
  h.step (sel.sub.trans sub) (sel.same low)

section Tower

variable [Fintype V] {F : Set (Finset V)} {X : Finset V} {r : ArmParams}
    {z : Arms G F X σ r} {A : Frame z.t}
    {scene : Scene z.t A m g z.d.length cap w}
    {alloc : Parents.Allocation ξ β k n (width M) (choices M) gates scene.pos anc scene.weight}
    {l : ℕ}

theorem tower (pass : Passage scene alloc T) (prior : Tower z M cap l A)
    (cycle : scene.C.D = z.d.support.toFinset)
    (sub : E ⊆ T) (same : ∀ y ∈ E, ∀ v ∈ E, alloc.t.key y = alloc.t.key v) :
    Tower z M cap (l+1) (pass.frame sub) := by
  refine .step prior ?_
  rw [← cycle]
  exact pass.step sub same

end Tower

end Passage

end LargeTransversals.Upper.Search.Reserve

end

end

section

noncomputable section

/-!
# A delivered system provides real parent histories

Every selected parent incidence ends at a row exit. Convert the row
contact to the original coordinate of the gate. The same supply can be
used with any definitionally different copy of the missed cycle set.
-/

namespace LargeTransversals.Upper.Search

open Finset Inherit

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} {P : Finset V}
    {F : Set (Finset V)} {X : Finset V} {σ : ℕ} {prm : ArmParams}
    {k m n g d cap w M : ℕ} {ξ β : ℝ}

namespace Reserve.Passage

variable {base : Track G P σ} {S : Frame base} {T gates : Finset ℕ}
    {anc : ℕ → Finset (Fin m)} {sc : Reserve.Scene base S m g d cap w}
    {alloc : Parents.Allocation ξ β k n (width M) (choices M) gates sc.pos anc sc.weight}
    (h : Passage sc alloc T)

/-- The coordinates, pool and histories are unchanged by naming the
same missed cycle by its original support. -/
def supplyOn {D : Finset V} (cycle : sc.C.D = D) : Inherit.Supply base S D cap where
  pool := h.supply.pool
  band := h.supply.band
  area := h.supply.area
  parents := h.supply.parents
  sampled := h.supply.sampled
  options := h.supply.options
  root := h.supply.root
  aligned := h.supply.aligned
  length := h.supply.length
  held := h.supply.held
  links := h.supply.links
  away p hp := by rw [← cycle]; exact h.supply.away p hp
  separate := h.supply.separate
  free := h.supply.free
  history := h.supply.history

/-- Use the sector relation before changing the direction of reading. -/
def sectors : Form.Sectors T h.supply.parents :=
  alloc.t.choice.sectors h.retained (fun _ hy _ hp => by
    rw [h.parents hy] at hp
    exact (mem_inter.mp hp).2)

end Reserve.Passage

namespace Proposal.Delivery

variable [Fintype V] {s c target T : ℕ} {z : Arms G F X σ prm}
    {S : Frame z.t} {sc : Reserve.Scene z.t S m g z.d.length cap w}
    {R : Field G F z.d.support.toFinset m s (logK k)}
    {B : Bucket R (Delta ξ β k) T}
    {H : Proposal z sc B (width M) (choices M)}
    (D : H.Delivery c target)

/-- All delivered gates outside the wall have real arrivals with the
correct physical endpoints, including every sampled option. -/
theorem passage (actual : ∀ i, ∀ y ∈ (R.row i).exits, sc.reaches i (z.t.idx y)) :
    Reserve.Passage sc H.alloc D.good := by
  refine ⟨D.sub,D.room.range,D.outside,?_⟩
  intro y hy i _ hi
  have gate := H.keep_gate y (D.sub hy)
  have last := (B.path (z.t.p.getVert y) gate i hi).hy
  rw [B.endpoint] at last
  have reaches := actual i _ last
  rw [z.t.idx_getVert (D.room.range y hy)] at reaches
  exact reaches

/-- Supply for local tests in the following search. -/
def supply (actual : ∀ i, ∀ y ∈ (R.row i).exits, sc.reaches i (z.t.idx y))
    (cycle : sc.C.D = z.d.support.toFinset) :
    Inherit.Supply z.t S z.d.support.toFinset cap :=
  (D.passage actual).supplyOn cycle

theorem anchor_frame (old : Reserve.Anchored S) : Reserve.Anchored D.frame :=
  sc.anchored_next old

theorem sealed_frame (old : Reserve.Sealed z.t g S.reserve) :
    Reserve.Sealed z.t g D.frame.reserve := sc.sealed H.sample old

theorem frame_away (cycle : sc.C.D = z.d.support.toFinset)
    (old : Disjoint S.reserve z.d.support.toFinset) :
    Disjoint D.frame.reserve z.d.support.toFinset := by
  rw [← cycle] at old ⊢
  exact sc.wall_away H.sample old

end Proposal.Delivery

end LargeTransversals.Upper.Search

end

end

section

noncomputable section

/-!
# Parent orientation for the next search

The same immediate parents are used by the connection exclusions and
the first-arrival count. The former comparison reads the new gates
forwards. The latter reads the supplying bands forwards.
-/

namespace LargeTransversals.Upper.Search.Reserve.Passage

open Finset Inherit

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} {P D : Finset V}
    {σ m n k g d cap w M : ℕ} {ξ β : ℝ}
    {base t : Track G P σ} {S : Frame base} {T gates : Finset ℕ}
    {anc : ℕ → Finset (Fin m)} {s : Scene base S m g d cap w}
    {a : Parents.Allocation ξ β k n (width M) (choices M) gates s.pos anc s.weight}
    (h : Passage s a T)

theorem port_before {p : ℕ} (hp : p ∈ h.supply.pool) :
    Pattern.flip (!s.rev) base.p.length (h.supply.band p).port <
      Pattern.flip (!s.rev) base.p.length p := by
  have aligned := h.direction hp
  have le := h.supply.length p hp
  have root := h.supply.root p hp
  unfold Band.Directed at aligned
  unfold Band.hi at le
  unfold Pattern.flip
  split at aligned <;> rename_i hh
  · rw [ite_eq_left hh,ite_eq_left hh]
    omega
  · rw [ite_eq_right hh,ite_eq_right hh]
    omega

theorem many_flipped {y : ℕ}
    (hy : y ∈ T.image (Pattern.flip (!s.rev) base.p.length)) :
    (Nat.log 2 k + 1)^2 ≤
      (h.supply.parents (Pattern.flip (!s.rev) base.p.length y)).card := by
  obtain ⟨u,hu,rfl⟩ := mem_image.mp hy
  rw [Pattern.flip_flip _ (h.valid _ hu)]
  exact h.many hu

/-- The full two-sector condition for a left search, in its actual
orientation, retaining arbitrary additional cut points. -/
theorem sector (cycle : s.C.D = D) {K : Finset ℕ}
    (pinned : s.newFixed a.u.sample (!s.rev) ⊆ K)
    (num : 20 ≤ (Nat.log 2 k + 1)^2) :
    Forbid.Sector (h.supplyOn cycle) (!s.rev) (h.sectors.gatesFirst (!s.rev))
      (s.wall a.u.sample) (T.image (Pattern.flip (!s.rev) base.p.length)) K
      (h.sectors.address (!s.rev) base.p.length) where
  previous := s.extend _
  held _ hp := h.full hp
  oldPins b hb _ hx :=
    pinned (mem_image_of_mem _ (mem_biUnion.mpr ⟨b,mem_union_left _ hb,hx⟩))
  pins p hp _ hx := pinned (mem_image_of_mem _
    (mem_biUnion.mpr ⟨h.supply.band p,h.pinned hp,hx⟩))
  forward _ hp := h.port_before hp
  short _ hp := h.short hp
  choices _ hy := num.trans (h.many_flipped hy)
  same := h.sectors.same_flip (S := h.supply) _ h.valid
  apart := h.sectors.apart_flip (S := h.supply) _ h.valid

/-- All stationary geometry for counting first arrivals. -/
theorem supplied {K : ℕ} {A : Grid.Data t} (cycle : s.C.D = A.D)
    (valid : A.Valid) (geom : Count.Geometry A.cfg A.barriers A.W A.g d cap K)
    (reading : t = if !s.rev then base.reverse else base)
    (old : A.R = s.wall a.u.sample)
    (away : ∀ i ∈ A.labels, Disjoint (t.span i (A.W i).hi) A.R)
    (pins : s.newFixed a.u.sample (!s.rev) ⊆ A.stations)
    (labels : A.labels ⊆ T.image (Pattern.flip (!s.rev) base.p.length))
    (num : Form.demand K 1 ≤ (Nat.log 2 k + 1)^2) :
    Count.Supplied A.cfg A.barriers A.W A.g d cap K (h.supplyOn cycle) (!s.rev) := by
  have inherited : S.reserve ⊆ A.R := by rw [old]; exact s.extend _
  refine valid.supplied geom reading inherited away ?_ ?_ ?_ ?_ ?_ ?_
  · intro p hp
    rw [old]
    exact h.full hp
  · intro p hp
    exact pins (h.root_fixed hp _)
  · exact fun _ hp => h.direction hp
  · exact fun _ hp => h.narrow hp
  · exact Form.Sectors.supplied (C := A.cfg) (S := h.supplyOn cycle)
      h.sectors h.valid (fun _ hp => h.pool_bound hp) reading labels
  · exact fun _ hi => num.trans (h.many_flipped (labels hi))

end LargeTransversals.Upper.Search.Reserve.Passage

end

end
