module

public import LPTLCT.Upper.Sectors.SlotPart1
public import LPTLCT.Upper.Sectors.StagePart1

@[expose] public section

section

noncomputable section

/-!
# A new frame on the retained physical coordinates

The common reserve and the whole sample are saved even if some sampled
rows never supply a selected slot. Every selected incidence uses an actual
row exit. The simultaneous returns and reverse windows restrict directly.
-/

namespace LargeTransversals.Upper.Cube.Slot.Pool

open Finset SimpleGraph Search Search.Schedule Inherit

variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : Set (Finset V)} {X : Finset V} {a : ArmParams} {z : Arms G F X 0 a}
    {ξ : ℝ} {k H m s Δ M j r b : ℕ}
    {wall : Finset V} {Y : Finset ℕ} {E : Returned z wall k j Y}
    {sample : Finset (Fin m)} {parents : ℕ → Finset (Fin m)}
    {pos : Fin m ↪ ℕ} {rank ga : ℕ → ℕ}

variable (A : Pool ξ k H r b E.good parents sample pos rank ga)

def frame (old : Frame z.t) (band : Fin m → Band) : Frame z.t where
  roots := A.keep
  rank := id
  reserve := wall
  anchors := old.anchors ∪ sample.image band
  tail := fun _ => ∅
  valid y hy := E.room.range y (A.sub hy)
  free y hy := E.outside y (A.sub hy)
  distinct := Set.injOn_id _

theorem routes (old : Frame z.t) (band : Fin m → Band) :
    Routes z (A.frame old band) k (j+1) :=
  E.fee rfl A.sub

theorem windows (ret : ReturnScale ξ k M)
    (std : Standard k (scale M) a) (fit : a.Fits k (Fintype.card V) 0) :
    Nonempty (ReturnWindows z wall k (reversed z A.keep) a.s) :=
  E.standard_windows A.sub ret std fit

theorem anchor_card (old : Frame z.t) (band : Fin m → Band) :
    (A.frame old band).anchors.card ≤ old.anchors.card + sample.card :=
  (card_union_le _ _).trans (Nat.add_le_add_left card_image_le _)

theorem anchor_bound (old : Frame z.t) (band : Fin m → Band)
    (s : Sampling.Scale ξ k) (h : old.anchors.card ≤ m) :
    (A.frame old band).anchors.card ≤ A.keep.card := by
  have two : (2 : ℝ) ≤ (k : ℝ)^(gain ξ/2) :=
    (s.two.trans (Real.rpow_le_rpow_of_exponent_le s.big.le
      (by unfold gain η; linarith [s.pos])))
  have enough : m*2 ≤ A.keep.card := by
    exact_mod_cast (mul_le_mul_of_nonneg_left two (Nat.cast_nonneg m)).trans A.growth
  have hs : sample.card ≤ m := (card_le_univ _).trans_eq (Fintype.card_fin _)
  refine (A.anchor_card old band).trans ?_
  omega

theorem anchored {old : Frame z.t} {band : Fin m → Band} {forward : Bool}
    (oldOK : Reserve.Anchored old) (extend : old.reserve ⊆ wall)
    (direction : ∀ i ∈ sample, (band i).Directed forward)
    (bound : ∀ i ∈ sample, (band i).hi ≤ z.t.p.length)
    (cover : ∀ i ∈ sample, (band i).span z.t ⊆ wall) :
    Reserve.Anchored (A.frame old band) := by
  intro B hB p hp
  rcases mem_union.mp hB with hs | hs
  · obtain ⟨le,mem⟩ := oldOK B hs p hp
    exact ⟨le,extend mem⟩
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hs
  obtain ⟨lo,up⟩ := Reserve.band_cut_bounds (direction i hi) hp
  exact ⟨up.trans (bound i hi),cover i hi (z.t.mem_span.mpr ⟨p,lo,up,rfl⟩)⟩

variable {R : Field G F z.d.support.toFinset m s (logK k)}
    {B : Bucket R Δ (Cube.width ξ k)}

theorem exit (raw : Raw z B) (sub : E.good ⊆ raw.raw)
    (Q : Pool ξ k H r b E.good raw.parents sample pos rank ga)
    (y : ℕ) (hy : y ∈ Q.keep) (i : Fin r) (u : Fin b) :
    z.t.p.getVert y ∈ (R.row (Q.pick y i u)).exits := by
  have gate := raw.gate y (sub (Q.sub hy))
  have edge := (B.path _ gate _ (Q.eligible y hy i u)).hy
  rw [B.endpoint] at edge
  exact edge

end LargeTransversals.Upper.Cube.Slot.Pool

end

end

section

noncomputable section

/-!
# Installing a whole family of ordered classes in the ladder

The layer is built in the original physical coordinates. Every selected
parent is a sampled supplier of an actual exit, and the enlarged wall
excludes that exit from the parent's previous territory. Thus the
registered history is available for every choice and every class.
-/

namespace LargeTransversals.Upper.Cube.Slot.Pool

open Finset SimpleGraph Search Search.Schedule Inherit

variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : Set (Finset V)} {X : Finset V} {a : ArmParams} {z : Arms G F X 0 a}
    {ξ : ℝ} {k H M j Δ : ℕ}
    (u : Generation z ξ k M j) {sample : Finset (Fin u.m)} {Y : Finset ℕ}
    (E : Returned z (u.wall sample) k j Y)

section Frame

variable {parents : ℕ → Finset (Fin u.m)}
    (Q : Pool ξ k H (slotCount M) (copies M) E.good parents sample u.pos u.fr.rank u.group)

def nextFrame : Frame z.t := Q.frame u.fr (u.band ∘ u.pos)

theorem nextRoutes : Routes z (nextFrame u E Q) k (j+1) :=
  Q.routes u.fr (u.band ∘ u.pos)

theorem nextPinned : Reserve.Anchored (nextFrame u E Q) :=
  Q.anchored (band := u.band ∘ u.pos) u.pinned (u.old sample)
    (fun i _ => u.aligned i) (fun i _ => u.length i)
    (fun i hi => (u.held i).trans (u.cover hi))

theorem nextAnchors : 3 * (nextFrame u E Q).anchors.card ≤ 4 * u.m := by
  have le : (nextFrame u E Q).anchors.card ≤ u.fr.anchors.card + sample.card :=
    Q.anchor_card u.fr (u.band ∘ u.pos)
  have size : sample.card ≤ u.m := (card_le_univ _).trans_eq (Fintype.card_fin _)
  have old := u.anchors
  omega

theorem nextSealed :
    Reserve.Sealed z.t (z.d.length/(100*a.scale)) (nextFrame u E Q).reserve := u.sealed sample

theorem nextMiss :
    Disjoint (nextFrame u E Q).reserve z.d.support.toFinset := u.wall_miss sample

end Frame

variable {B : Bucket u.rows Δ (Cube.width ξ k)} (raw : Raw z B)
    (Q : Pool ξ k H (slotCount M) (copies M) E.good raw.parents sample u.pos u.fr.rank u.group)

def layer (sub : Y ⊆ raw.raw) :
    Layer z.t z.d.support.toFinset M z.d.length (Search.allowance M z.d.length) (decide (j=0))
      u.fr (nextFrame u E Q) u.group Q.group where
  pool := Q.pool
  band := u.band
  area := u.territory
  option := Q.option
  prior := u.group
  up := Q.up
  sampled := by
    intro p hp
    obtain ⟨i,_,rfl⟩ := mem_image.mp hp
    exact u.roots i
  supplies := Q.supplies
  same := Q.same
  inside := Q.inside
  ordered := Q.ordered
  oriented := Q.oriented
  apart := by
    intro p hp q hq ne
    obtain ⟨i,_,rfl⟩ := mem_image.mp hp
    obtain ⟨l,_,rfl⟩ := mem_image.mp hq
    exact u.apart i l (fun e => ne (congrArg u.pos e))
  root := by
    intro p hp
    obtain ⟨i,_,rfl⟩ := mem_image.mp hp
    exact u.root i
  aligned := by
    intro p hp
    obtain ⟨i,_,rfl⟩ := mem_image.mp hp
    exact u.aligned i
  length := by
    intro p hp
    obtain ⟨i,_,rfl⟩ := mem_image.mp hp
    exact u.length i
  narrow := by
    intro p hp
    obtain ⟨i,_,rfl⟩ := mem_image.mp hp
    exact u.narrow i
  short := by
    intro p hp
    obtain ⟨i,_,rfl⟩ := mem_image.mp hp
    exact u.short i
  held := by
    intro p hp
    obtain ⟨i,_,rfl⟩ := mem_image.mp hp
    exact u.held i
  links := by
    intro p hp
    obtain ⟨i,_,rfl⟩ := mem_image.mp hp
    exact u.links i
  away := by
    intro p hp
    obtain ⟨i,_,rfl⟩ := mem_image.mp hp
    exact u.away i
  separate := by
    intro p hp q hq ne
    obtain ⟨i,_,rfl⟩ := mem_image.mp hp
    obtain ⟨l,_,rfl⟩ := mem_image.mp hq
    exact u.separate i l (fun e => ne (congrArg u.pos e))
  inheritReserve := u.old sample
  inheritAnchors := subset_union_left
  enlarge := by
    intro p hp
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hp
    exact u.cover hi
  fixed := by
    intro p hp
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hp
    exact mem_union_right _ (mem_image_of_mem (u.band ∘ u.pos) hi)
  terminal _ _ := rfl
  history := by
    intro y hy i l
    have hy' := Q.sub hy
    have ex := exit raw (E.sub.trans sub) Q y hy i l
    exact u.actual (Q.pick y i l) y (E.room.range _ hy') ex
      (fun h => E.outside _ hy' (u.cover (Q.chosen y hy i l) h))

def nextLadder (sub : Y ⊆ raw.raw) :
    Ladder z M (Search.allowance M z.d.length) (j+1) (nextFrame u E Q) Q.group :=
  u.ladder.extend (layer u E raw Q sub)

end LargeTransversals.Upper.Cube.Slot.Pool

end

end

section

noncomputable section

/-!
# Input to the next simultaneous search

The estimates account for subsequent deletion of up to nine tenths of
the gates. Neither the common reserve nor the list of prior anchors has
to be shortened when that deletion is made.
-/

namespace LargeTransversals.Upper.Cube.Slot

open Finset SimpleGraph Search Search.Schedule Inherit

variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : Set (Finset V)} {X : Finset V} {a : ArmParams} {z : Arms G F X 0 a}
    {ξ : ℝ} {k M j : ℕ}

/-- Estimates kept at any admissible later row count. -/
structure Renew (u : Generation z ξ k M j) (H : ℕ) (fr : Frame z.t)
    (group : ℕ → ℕ) (m : ℕ) : Prop where
  retained : (H : ℝ) ≤ (m : ℝ) * (k : ℝ)^(99*η ξ)
  budget : Sampling.WallBudget ξ k m z.t (z.d.length/(100*a.scale)) fr.reserve
  anchors : 3 * fr.anchors.card ≤ m
  few : ((fr.roots.image group).card : ℝ) * (k : ℝ)^(1 - 100*η ξ) ≤ m
  growth : (u.m : ℝ) * (k : ℝ)^(gain ξ/2) ≤ m
  mlo : (k : ℝ)^(1 - η ξ) ≤ m

/-- The common state at the start of a positive generation. Coordinates
in `fr` and `group` are physical. The new windows use reverse coordinates. -/
structure Ready (u : Generation z ξ k M j) where
  positive : 0 < ξ
  base : 1 ≤ (k : ℝ)
  Δ : ℕ
  B : Bucket u.rows Δ (Cube.width ξ k)
  sample : Finset (Fin u.m)
  fr : Frame z.t
  group : ℕ → ℕ
  ladder : Ladder z M (Search.allowance M z.d.length) (j+1) fr group
  windows : ReturnWindows z fr.reserve k (reversed z fr.roots) a.s
  routes : Routes z fr k (j+1)
  room : GateSet.Room z.t.p.length z.d.length fr.roots
  rank : fr.rank = id
  tails : ∀ p, fr.tail p = ∅
  wall : fr.reserve = u.wall sample
  old : u.fr.reserve ⊆ fr.reserve
  cover : ∀ i ∈ sample, u.territory (u.pos i) ⊆ fr.reserve
  closed : Reserve.Sealed z.t (z.d.length/(100*a.scale)) fr.reserve
  pinned : Reserve.Anchored fr
  miss : Disjoint fr.reserve z.d.support.toFinset
  growth : (u.m : ℝ) * (k : ℝ)^(gain ξ) ≤ B.gates.card
  lower : (B.gates.card : ℝ) ≤ (fr.roots.card : ℝ) * (k : ℝ)^(η ξ/4)
  upper : fr.roots.card ≤ B.gates.card
  sample_bound : (sample.card : ℝ) * k ≤ (B.gates.card : ℝ) * (k : ℝ)^(η ξ)
  groups : (fr.roots.image group).card ≤ sample.card
  cap : ∀ p, (fr.roots.filter (fun y => group y = p)).card ≤ k
  mhi : (fr.roots.card : ℝ) ≤ (k : ℝ)^(2-ξ+η ξ)
  renew : ∀ m : ℕ, fr.roots.card / 10 ≤ m → Renew u B.gates.card fr group m

namespace Ready

variable {u : Generation z ξ k M j} (v : Ready u)

abbrev H := v.B.gates.card

abbrev m := v.fr.roots.card

abbrev groupsSet := v.fr.roots.image v.group

abbrev labels := reversed z v.fr.roots

theorem current : Renew u v.H v.fr v.group v.m := v.renew _ (Nat.div_le_self _ _)

theorem tenth : Renew u v.H v.fr v.group (v.m/10) := v.renew _ le_rfl

theorem growth_third : (u.m : ℝ) * (k : ℝ)^(gain ξ/3) ≤ ((v.m/10 : ℕ) : ℝ) :=
  (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le v.base
    (show gain ξ/3 ≤ gain ξ/2 by unfold gain; linarith [v.positive]))
    (Nat.cast_nonneg _)).trans v.tenth.growth

theorem mlo : (k : ℝ)^(1 - η ξ) ≤ v.m := v.current.mlo

theorem few : (v.groupsSet.card : ℝ) * (k : ℝ)^(1 - 100*η ξ) ≤ v.m := v.current.few

theorem size : Number.Layer ξ k v.m v.groupsSet.card := ⟨v.mlo,v.mhi,v.few⟩

theorem anchors : 3 * v.fr.anchors.card ≤ v.m := v.current.anchors

theorem budget : Sampling.WallBudget ξ k v.m z.t
    (z.d.length/(100*a.scale)) v.fr.reserve := v.current.budget

theorem label_count : v.labels.card = v.m := GateSet.flip_card _ v.room.range

theorem group_count {m : ℕ} (enough : v.m/10 ≤ m) (f : Fin m → ℕ)
    (live : ∀ i, f i ∈ v.fr.roots) :
    ((univ.image (v.group ∘ f)).card : ℝ) * (k : ℝ)^(1-100*η ξ) ≤ m := by
  have h : univ.image (v.group ∘ f) ⊆ v.groupsSet := by
    intro p hp
    obtain ⟨i,_,rfl⟩ := mem_image.mp hp
    exact mem_image_of_mem _ (live i)
  exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card h))
    (by positivity)).trans (v.renew m enough).few

end Ready

end LargeTransversals.Upper.Cube.Slot

end

end

section

noncomputable section

/-!
# A repeated two-list signature

The two lists may belong to the same group. Pair them in increasing order
before extraction, keeping only the first component at places 0 and 1
and the second at places 2 and 3 for the physical test. The anchor itself
still records both components of place 0.
-/

namespace LargeTransversals.Upper.Cube.Slot

open Finset Terminal

variable {E : Table} {group target : ℕ → ℕ} {c w : ℕ}

/-- A pair of ordered supplier lists at a single target. -/
structure Occurrence (E : Table) (group target : ℕ → ℕ) where
  x : ℕ
  y : ℕ
  lt : x < y
  same : target x = target y
  first : Fin 4 → ℕ
  second : Fin 4 → ℕ
  increasing : StrictMono first
  increasing' : StrictMono second
  separate : ∀ i j, first i ≠ second j
  left : ∀ i, (first i,x) ∈ E
  right : ∀ i, (second i,y) ∈ E
  classL : ∀ i, group (first i) = group (first 0)
  classR : ∀ i, group (second i) = group (second 0)

namespace Occurrence

variable (A : Occurrence E group target)

def label (i : Fin 4) := if i.val < 2 then A.first i else A.second i

def land (i : Fin 4) := if i.val < 2 then A.x else A.y

theorem supplies (i : Fin 4) : (A.label i,A.land i) ∈ E := by
  unfold label land
  split
  · exact A.left _
  · exact A.right _

theorem injective : Function.Injective A.label := by
  intro i j
  unfold label
  split <;> split
  · exact fun e => A.increasing.injective e
  · exact fun e => (A.separate _ _ e).elim
  · exact fun e => (A.separate _ _ e.symm).elim
  · exact fun e => A.increasing'.injective e

theorem role (i : Fin 4) : group (A.label i) =
    if i.val < 2 then group (A.first 0) else group (A.second 0) := by
  unfold label
  split
  · exact A.classL _
  · exact A.classR _

end Occurrence

/-- Always include the label itself as coordinate zero. -/
def line (X : ℕ → Fin c → ℕ) (p : ℕ) : Fin (c+1) → ℕ := Fin.cons p (X p)

@[simp] theorem line_zero (X : ℕ → Fin c → ℕ) (p : ℕ) : line X p 0 = p := by
  simp [line]

@[simp] theorem line_succ (X : ℕ → Fin c → ℕ) (p : ℕ) (i : Fin c) :
    line X p i.succ = X p i := by
  simp [line]

/-- The two observations are always available as the first target coordinates. -/
def receiver (T : ℕ → ℕ → Fin w → ℕ) (x y : ℕ) : Fin (w+2) → ℕ :=
  Fin.cons x (Fin.cons y (T x y))

/-- First two places supply the left landing, last two the right one. -/
def SameRole (i j : Fin 4) : Prop := i.val < 2 ↔ j.val < 2

/-- For each place one can independently use either occurrence. Every
comparison, including against the target boundaries of either occurrence,
agrees with that at the first occurrence. -/
structure Twin (E : Table) (group target : ℕ → ℕ) (X : ℕ → Fin c → ℕ)
    (T : ℕ → ℕ → Fin w → ℕ) where
  atTarget : Bool → Occurrence E group target
  earlier : (atTarget false).x < (atTarget true).x
  different : target (atTarget false).x ≠ target (atTarget true).x
  anchorL : ∀ u, (atTarget u).first 0 = (atTarget false).first 0
  anchorR : ∀ u, (atTarget u).second 0 = (atTarget false).second 0
  compare : ∀ u v i j, (i = j → u = v) → ∀ p q,
    mark (line X ((atTarget u).label i) p) (line X ((atTarget v).label j) q) =
    mark (line X ((atTarget false).label i) p) (line X ((atTarget false).label j) q)
  inside : ∀ i j, SameRole i j → ∀ p q,
    mark (line X ((atTarget false).label i) p) (line X ((atTarget false).label i) q) =
    mark (line X ((atTarget false).label j) p) (line X ((atTarget false).label j) q)
  pairs : ∀ i j i' j', i < j → i' < j' → SameRole i i' → SameRole j j' → ∀ p q,
    mark (line X ((atTarget false).label i) p) (line X ((atTarget false).label j) q) =
    mark (line X ((atTarget false).label i') p) (line X ((atTarget false).label j') q)
  boundary : ∀ u v i j, SameRole i j → ∀ p q,
    mark (line X ((atTarget u).label i) p)
      (receiver T (atTarget v).x (atTarget v).y q) =
    mark (line X ((atTarget false).label j) p)
      (receiver T (atTarget false).x (atTarget false).y q)

namespace Twin

variable {X : ℕ → Fin c → ℕ} {T : ℕ → ℕ → Fin w → ℕ} (Z : Twin E group target X T)

def selected (take : Fin 4 → Bool) (i : Fin 4) := (Z.atTarget (take i)).label i

theorem compare_selected (take : Fin 4 → Bool) (i j : Fin 4) (p q : Fin (c+1)) :
    mark (line X (Z.selected take i) p) (line X (Z.selected take j) q) =
    mark (line X ((Z.atTarget false).label i) p)
      (line X ((Z.atTarget false).label j) q) :=
  Z.compare _ _ i j (congrArg take) p q

theorem positions (take : Fin 4 → Bool) (i j : Fin 4) :
    mark (Z.selected take i) (Z.selected take j) =
    mark ((Z.atTarget false).label i) ((Z.atTarget false).label j) := by
  simpa using Z.compare_selected take i j 0 0

theorem injective (take : Fin 4 → Bool) : Function.Injective (Z.selected take) := by
  intro i j e
  exact (Z.atTarget false).injective ((mark_eq (Z.positions take i j)).mp e)

theorem group_eq (u v : Bool) (i : Fin 4) :
    group ((Z.atTarget u).label i) = group ((Z.atTarget v).label i) := by
  rw [(Z.atTarget u).role i, (Z.atTarget v).role i, Z.anchorL u, Z.anchorL v,
    Z.anchorR u, Z.anchorR v]

theorem supplies (take : Fin 4 → Bool) (i : Fin 4) :
    (Z.selected take i,(Z.atTarget (take i)).land i) ∈ E :=
  (Z.atTarget _).supplies _

end Twin

end LargeTransversals.Upper.Cube.Slot

end

end

section

noncomputable section

/-!
# The four current gates in a terminal test

The occurrence bit selects the target. The role bit selects its earlier
or later landing. Each role has two gates in fixed increasing order, and
the two role pairs do not interlace.
-/

namespace LargeTransversals.Upper.Cube.Slot.Twin

open Finset Terminal

variable {E : Table} {group target : ℕ → ℕ} {c w : ℕ}
    {X : ℕ → Fin c → ℕ} {T : ℕ → ℕ → Fin w → ℕ}

def addr (b : Bool) (i : Fin 2) : Fin 4 :=
  if b then ⟨2+i.val, by omega⟩ else ⟨i.val, by omega⟩

theorem addr_same (b : Bool) (i j : Fin 2) : SameRole (addr b i) (addr b j) := by
  cases b <;> simp [addr, SameRole] <;> omega

theorem addr_lt (i j : Fin 2) : addr false i < addr true j := by
  simp [addr]
  omega

theorem addr_strict (b : Bool) : StrictMono (addr b) := by
  intro i j h
  cases b <;> simpa [addr] using h

theorem addr_inj {b d : Bool} {i j : Fin 2} (e : addr b i = addr d j) : b = d ∧ i = j := by
  by_cases h : b = d
  · subst d
    exact ⟨rfl, (addr_strict b).injective e⟩
  cases b <;> cases d
  · exact (h rfl).elim
  · exact ((addr_lt i j).ne e).elim
  · exact ((addr_lt j i).ne' e).elim
  · exact (h rfl).elim

variable (Z : Twin E group target X T)

def gate (u b : Bool) (i : Fin 2) := (Z.atTarget u).label (addr b i)

def landing (u b : Bool) := if b then (Z.atTarget u).y else (Z.atTarget u).x

def role (b : Bool) := group (Z.gate false b 0)

def coordinate (u b : Bool) (i : Fin 2) (p : Fin (c+1)) :=
  line X (Z.gate u b i) p

@[simp] theorem coordinate_zero (u b : Bool) (i : Fin 2) :
    Z.coordinate u b i 0 = Z.gate u b i := line_zero _ _

@[simp] theorem coordinate_succ (u b : Bool) (i : Fin 2) (p : Fin c) :
    Z.coordinate u b i p.succ = X (Z.gate u b i) p := line_succ _ _ _

theorem hit (u b : Bool) (i : Fin 2) : (Z.gate u b i,Z.landing u b) ∈ E := by
  have h := (Z.atTarget u).supplies (addr b i)
  have he : (Z.atTarget u).land (addr b i) = Z.landing u b := by
    cases b <;> simp [addr,Occurrence.land,landing] <;> omega
  rw [he] at h
  exact h

theorem landing_lt (u : Bool) : Z.landing u false < Z.landing u true := (Z.atTarget u).lt

theorem landing_target (u b : Bool) : target (Z.landing u b) = target (Z.atTarget u).x := by
  cases b
  · rfl
  · exact (Z.atTarget u).same.symm

theorem landing_before (ord : Monotone target) : Z.landing false true < Z.landing true false := by
  have h := (ord Z.earlier.le).lt_of_ne Z.different
  rw [← Z.landing_target false true, ← Z.landing_target true false] at h
  exact lt_of_not_ge (fun e => (ord e).not_gt h)

theorem member (u b : Bool) (i : Fin 2) : group (Z.gate u b i) = Z.role b := by
  unfold role gate
  rw [Z.group_eq u false, (Z.atTarget false).role, (Z.atTarget false).role]
  simp only [show (addr b i).val < 2 ↔ (addr b 0).val < 2 from addr_same b i 0]

theorem cross (u v b d : Bool) (i j : Fin 2) (hne : b ≠ d ∨ i ≠ j)
    (p q : Fin (c+1)) :
    mark (Z.coordinate u b i p) (Z.coordinate v d j q) =
    mark (Z.coordinate false b i p) (Z.coordinate false d j q) := by
  apply Z.compare
  intro he
  obtain ⟨h,r⟩ := addr_inj he
  exact (hne.elim (· h) (· r)).elim

theorem gate_ne (u v b d : Bool) (i j : Fin 2) (hne : b ≠ d ∨ i ≠ j) :
    Z.gate u b i ≠ Z.gate v d j := by
  have h := Z.cross u v b d i j hne 0 0
  simp only [coordinate_zero] at h
  intro e
  have he := (Z.atTarget false).injective ((mark_eq h).mp e)
  obtain ⟨r,s⟩ := addr_inj he
  exact hne.elim (· r) (· s)

theorem gate_lt (u v b : Bool) : Z.gate u b 0 < Z.gate v b 1 := by
  have e := Z.cross u v b b 0 1 (Or.inr (by decide)) 0 0
  simp only [coordinate_zero] at e
  apply (mark_lt e).mpr
  have h := addr_strict b (by decide : (0 : Fin 2) < 1)
  cases b
  · exact (Z.atTarget false).increasing h
  · exact (Z.atTarget false).increasing' h

theorem two_roles (u v : Bool) (i j : Fin 2) (p q : Fin (c+1)) :
    mark (Z.coordinate u false i p) (Z.coordinate v true j q) =
    mark (Z.coordinate false false 0 p) (Z.coordinate false true 0 q) :=
  (Z.cross u v false true i j (Or.inl (by decide)) p q).trans
    (Z.pairs _ _ _ _ (addr_lt i j) (addr_lt 0 0) (addr_same false _ _)
      (addr_same true _ _) p q)

/-- All gates of one role lie strictly before all gates of the other,
independently of which occurrence supplies each gate. -/
theorem separate :
    (∀ u v i j, Z.gate u false i < Z.gate v true j) ∨
    (∀ u v i j, Z.gate v true j < Z.gate u false i) := by
  have e (u v : Bool) (i j : Fin 2) :
      mark (Z.gate u false i) (Z.gate v true j) =
      mark (Z.gate false false 0) (Z.gate false true 0) := by
    simpa using Z.two_roles u v i j 0 0
  rcases lt_or_gt_of_ne (Z.gate_ne false false false true 0 0 (Or.inl (by decide))) with h | h
  · exact Or.inl (fun u v i j => (mark_lt (e u v i j)).mpr h)
  · exact Or.inr (fun u v i j => (mark_gt (e u v i j)).mpr h)

theorem same_role (u b : Bool) (i : Fin 2) (p q : Fin (c+1)) :
    mark (Z.coordinate u b i p) (Z.coordinate u b i q) =
    mark (Z.coordinate false b 0 p) (Z.coordinate false b 0 q) :=
  (Z.compare u u (addr b i) (addr b i) (fun _ => rfl) p q).trans
    (Z.inside _ _ (addr_same b i 0) p q)

theorem against (u v b : Bool) (i : Fin 2) (p : Fin (c+1)) (q : Fin (w+2)) :
    mark (Z.coordinate u b i p) (receiver T (Z.atTarget v).x (Z.atTarget v).y q) =
    mark (Z.coordinate false b 0 p)
      (receiver T (Z.atTarget false).x (Z.atTarget false).y q) :=
  Z.boundary u v _ _ (addr_same b i 0) p q

theorem to_landing (u v b d : Bool) (i : Fin 2) (p : Fin (c+1)) :
    mark (Z.coordinate u b i p) (Z.landing v d) =
    mark (Z.coordinate false b 0 p) (Z.landing false d) := by
  cases d
  · simpa [receiver,landing] using Z.against u v b i p 0
  · simpa [receiver,landing] using Z.against u v b i p (0 : Fin (w+1)).succ

theorem against_extra (u v b : Bool) (i : Fin 2) (p : Fin (c+1)) (q : Fin w) :
    mark (Z.coordinate u b i p) (T (Z.atTarget v).x (Z.atTarget v).y q) =
    mark (Z.coordinate false b 0 p)
      (T (Z.atTarget false).x (Z.atTarget false).y q) := by
  simpa [receiver] using Z.against u v b i p q.succ.succ

/-- If a role's representative lies outside the first landing gap, every
representative of that role lies on the same side of both gaps. -/
theorem away (b : Bool)
    (h : Z.gate false b 0 < Z.landing false false ∨ Z.landing false true < Z.gate false b 0) :
    (∀ u v i, Z.gate u b i < Z.landing v false) ∨
    (∀ u v i, Z.landing v true < Z.gate u b i) := by
  rcases h with h | h
  · left
    intro u v i
    have e := Z.to_landing u v b false i 0
    simp only [coordinate_zero] at e
    exact (mark_lt e).mpr h
  · right
    intro u v i
    have e := Z.to_landing u v b true i 0
    simp only [coordinate_zero] at e
    exact (mark_gt e).mpr h

theorem outside (ord : Monotone target) (off : ∀ i x, (i,x) ∈ E → target i ≠ target x)
    (b : Bool) :
    (∀ u v i, Z.gate u b i < Z.landing v false) ∨
    (∀ u v i, Z.landing v true < Z.gate u b i) := by
  apply Z.away b
  by_contra! inside
  apply off _ _ (Z.hit false b 0)
  rw [Z.landing_target false b]
  exact le_antisymm ((ord inside.2).trans_eq (Z.landing_target false true))
    ((Z.landing_target false false).symm.trans_le (ord inside.1))

end LargeTransversals.Upper.Cube.Slot.Twin

end

end

section

noncomputable section

/-!
# Fixed endpoints of earlier intervals

A coordinate constant in a group, for instance the end of an old slot
interval, compares in the same way with every gate of a given role.
Both gaps can be handled at once. In particular, avoiding one representative
point suffices to place an entire earlier interval on a fixed side of all
choices of the role.
-/

namespace LargeTransversals.Upper.Cube.Slot.Twin

open Finset Terminal

variable {E : Table} {group target : ℕ → ℕ} {c w : ℕ}
    {X : ℕ → Fin c → ℕ} {T : ℕ → ℕ → Fin w → ℕ}
    {Z : Twin E group target X T} {b d : Bool} {x lo hi : ℕ}

/-- A position recorded as a constant in one of the two roles. -/
def Fixed (Z : Twin E group target X T) (d : Bool) (x : ℕ) : Prop :=
  ∃ q : Fin (c+1), ∀ u i, Z.coordinate u d i q = x

theorem fixed_extra (Z : Twin E group target X T) (d : Bool) (q : Fin c)
    (const : ∀ y ∈ labels E, group y = Z.role d → X y q = x) :
    Z.Fixed d x := by
  refine ⟨q.succ, ?_⟩
  intro u i
  rw [coordinate_succ]
  exact const _ (mem_image.mpr ⟨_, Z.hit u d i, rfl⟩) (Z.member u d i)

namespace Fixed

theorem compare (hx : Z.Fixed d x) (u b : Bool) (i : Fin 2) (p : Fin (c+1)) :
    mark (Z.coordinate u b i p) x = mark (Z.coordinate false b 0 p) x := by
  obtain ⟨q, e⟩ := hx
  by_cases h : b = d
  · subst b
    simpa only [e] using Z.same_role u d i p q
  cases b <;> cases d
  · exact (h rfl).elim
  · simpa only [e] using Z.two_roles u false i 0 p q
  · have r := congrArg Prod.swap (Z.two_roles false u 0 i q p)
    simp only [e] at r
    exact r
  · exact (h rfl).elim

theorem gate (hx : Z.Fixed d x) (u b : Bool) (i : Fin 2) :
    mark (Z.gate u b i) x = mark (Z.gate false b 0) x := by
  simpa using hx.compare u b i 0

theorem gap (hx : Z.Fixed d x) (v b : Bool) :
    mark x (Z.landing v b) = mark x (Z.landing false b) := by
  obtain ⟨q, e⟩ := hx
  simpa only [e] using Z.to_landing false v d b 0 q

theorem gate_lt (hx : Z.Fixed d x) (h : Z.gate false b 0 < x) (u : Bool) (i : Fin 2) :
    Z.gate u b i < x := (mark_lt (hx.gate u b i)).mpr h

theorem lt_gate (hx : Z.Fixed d x) (h : x < Z.gate false b 0) (u : Bool) (i : Fin 2) :
    x < Z.gate u b i := (mark_gt (hx.gate u b i)).mpr h

theorem gate_side (hl : Z.Fixed d lo) (hh : Z.Fixed d hi)
    (h : Z.gate false b 0 < lo ∨ hi < Z.gate false b 0) :
    (∀ u i, Z.gate u b i < lo) ∨ (∀ u i, hi < Z.gate u b i) :=
  h.imp hl.gate_lt hh.lt_gate

theorem gap_side (hl : Z.Fixed d lo) (hh : Z.Fixed d hi)
    (h : Z.landing false false < lo ∨ hi < Z.landing false false) :
    (∀ v, Z.landing v false < lo) ∨ (∀ v, hi < Z.landing v false) :=
  h.imp (fun h v => (mark_gt (hl.gap v false)).mpr h)
    (fun h v => (mark_lt (hh.gap v false)).mpr h)

theorem interval_side (hl : Z.Fixed d lo) (hh : Z.Fixed d hi)
    (h : Z.landing false true < lo ∨ hi < Z.landing false false) :
    (∀ v, Z.landing v true < lo) ∨ (∀ v, hi < Z.landing v false) :=
  h.imp (fun h v => (mark_gt (hl.gap v true)).mpr h)
    (fun h v => (mark_lt (hh.gap v false)).mpr h)

end Fixed

end LargeTransversals.Upper.Cube.Slot.Twin

end

end

section

noncomputable section

/-!
# Charges for returned generations and later row deletions

The territories are disjoint before sampling. The mesh charge therefore
uses the actual order of the graph, and the group count is charged to the
number of distinct pivot positions. The same bounds remain valid at all
later row counts above the promised tenth, using integer division.
-/

namespace LargeTransversals.Upper.Cube.Slot

open Finset SimpleGraph Search Search.Schedule Real

variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : Set (Finset V)} {X : Finset V} {a : ArmParams} {z : Arms G F X 0 a}
    {ξ : ℝ} {k M j r b : ℕ}

namespace PoolScale

variable (q : PoolScale ξ k M r b)
include q

theorem charge (u : Generation z ξ k M j)
    (std : Standard k (scale M) a) (gl : Cube.Global G F z.d.support.toFinset X ξ k)
    (paid : k * z.d.length ≤ 10^7 * Fintype.card V) :
    (∑ i, Sampling.areaCharge z.t (z.d.length/(100*a.scale)) k u.area i) ≤
      (u.m : ℝ) * (k : ℝ)^(2-ξ/3) := by
  have card : (univ.biUnion u.area).card = ∑ i, (u.area i).card :=
    card_biUnion (fun i _ l _ h => u.separate i l h)
  have le : (∑ i, ((u.area i).card : ℝ)) ≤ Fintype.card V := by
    exact_mod_cast (card.symm.le.trans (card_le_univ _))
  have mass : (∑ i, ((u.area i).card : ℝ)) ≤ 5 * (k:ℝ)^(3-ξ) :=
    (le.trans gl.order).trans (le_mul_of_one_le_left (by positivity) (by norm_num))
  exact q.sample.charge_mesh z q.returns.large std gl paid rfl u.area u.level.mlo mass
    (Z := Number.cap ξ k (z.d.length/(100*a.scale))) le_rfl
    (Nat.div_le_self z.d.length a.scale) u.blocks

private theorem ample : 64 ≤ (k : ℝ)^(gain ξ/2) := by
  calc
    (64:ℝ) ≤ 16*16 := by norm_num
    _ ≤ (k:ℝ)^(η ξ/128) * (k:ℝ)^(η ξ/128) :=
      mul_le_mul q.sample.slack q.sample.slack (by norm_num) (by positivity)
    _ ≤ _ := by
      rw [← rpow_add q.returns.positive]
      exact rpow_le_rpow_of_exponent_le q.returns.base (by unfold gain η; linarith [q.sample.pos])

/-- Rounding down the fraction of retained rows costs at most a factor
twenty. In particular, the possible new anchor triples still fit. -/
theorem later {m H n m' : ℕ}
    (lo : (k : ℝ)^(1 - η ξ) ≤ m)
    (growth : (m : ℝ) * (k : ℝ)^(gain ξ/2) ≤ n)
    (lower : (H : ℝ) ≤ (n : ℝ) * (k : ℝ)^(η ξ/4))
    (enough : n / 10 ≤ m') :
    4*m ≤ m' ∧ (H : ℝ) ≤ (m' : ℝ) * (k : ℝ)^(99*η ξ) := by
  have hm : 0 < m := Nat.cast_pos.mp ((rpow_pos_of_pos q.returns.positive _).trans_le lo)
  have many : m*64 ≤ n := by
    exact_mod_cast (mul_le_mul_of_nonneg_left q.ample (Nat.cast_nonneg _)).trans growth
  have le : (n : ℝ) ≤ (m' : ℝ) * 32 := by exact_mod_cast (show n ≤ m' * 32 by omega)
  refine ⟨by omega, lower.trans ?_⟩
  have high := q.returns.grow (show η ξ/4 + η ξ/1000 ≤ 99*η ξ by
    linarith [q.sample.eta_pos])
  refine (mul_le_mul_of_nonneg_right le (by positivity)).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left high (Nat.cast_nonneg _)

variable {Δ : ℕ} {u : Generation z ξ k M j} {B : Bucket u.rows Δ (Cube.width ξ k)}
    {weight : Fin u.m → ℝ} {raw : Raw z B}
    {U : Sampling.Reserved ξ k raw.raw raw.parents (u.group ∘ u.pos) weight}
    {E : Returned z (u.wall U.sample) k j U.keep}

theorem renew
    (growth : (u.m : ℝ) * (k : ℝ)^(gain ξ) ≤ B.gates.card)
    (A : Pool ξ k B.gates.card (slotCount M) (copies M) E.good raw.parents
      U.sample u.pos u.fr.rank u.group)
    (budget : ∀ m' : ℕ, (B.gates.card : ℝ) ≤ (m' : ℝ) * (k : ℝ)^(99*η ξ) →
      Sampling.WallBudget ξ k m' z.t (z.d.length/(100*a.scale)) (u.wall U.sample))
    (m' : ℕ) (enough : A.keep.card / 10 ≤ m') :
    Renew u B.gates.card (Pool.nextFrame u E A) A.group m' := by
  obtain ⟨large,retained⟩ := q.later u.level.mlo A.growth A.lower enough
  have low : (k : ℝ)^(1 - η ξ) ≤ m' :=
    u.level.mlo.trans (Nat.cast_le.mpr (by omega : u.m ≤ m'))
  exact ⟨retained,budget _ retained,(Pool.nextAnchors u E A).trans large,
    q.sample.next_groups U raw.upper retained A.groups,
    q.sample.next_growth growth (q.sample.retained_for_wall retained),low⟩

end PoolScale

end LargeTransversals.Upper.Cube.Slot

end

end

section

noncomputable section

/-!
# From a physical bucket to all the next searches

Choose the separated doors, reserve one two-stage sample and install all
usable pivot classes at once. The new frame fixes real histories for every
available slot before the next search begins. Depth and all data of the
old generation are quantified after the numerical threshold.
-/

namespace LargeTransversals.Upper.Cube.Slot

open Finset Filter SimpleGraph Search Search.Schedule

universe v

variable {V : Type v} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : Set (Finset V)} {X : Finset V} {a : ArmParams} {z : Arms G F X 0 a}
    {ξ : ℝ} {k M j : ℕ}

abbrev Threshold (ξ : ℝ) (k M : ℕ) := PoolScale ξ k M (slotCount M) (copies M)

theorem eventually_threshold (hξ : 0 < ξ) (small : ξ ≤ 1/1000) (M : ℕ) :
    ∀ᶠ k : ℕ in atTop, Threshold ξ k M :=
  eventually_poolScale hξ small M (slotCount_pos M) (lt_trans (by decide) (copies_many M))

theorem PoolScale.ready (q : Threshold ξ k M) (u : Generation z ξ k M j)
    (std : Standard k (scale M) a) (gl : Cube.Global G F z.d.support.toFinset X ξ k)
    (fit : a.Fits k (Fintype.card V) 0) (paid : k * z.d.length ≤ 10^7 * Fintype.card V)
    (depth : j ≤ M) (adv : Cube.Advance ξ k u.rows) :
    Nonempty (Ready u) := by
  obtain ⟨Δ,B,growth,mass,degree,limit,_⟩ := adv
  obtain ⟨raw⟩ := q.returns.raw z std gl u.level B growth u.sparse
  have source := raw.samplingData gl u.level mass degree (u.group ∘ u.pos) u.few
  let g := z.d.length/(100*a.scale)
  obtain ⟨U⟩ := q.sample.reserve source _ (Sampling.areaCharge_nonneg z.t g k u.area)
  obtain ⟨E⟩ := ReturnSupport.sampled raw U (u.support U.sample) gl fit std q.returns
    depth (q.returns.mesh_pos z std)
  obtain ⟨A,_,renew⟩ := q.prepare std (show g = z.d.length/(100*a.scale) from rfl) u.level
    growth limit raw u.pos u.fr.rank u.group u.ranked u.budget (q.charge u std gl paid) U E
  obtain ⟨windows⟩ := A.windows q.returns std fit
  refine ⟨{
    positive := gl.pos
    base := q.returns.base
    Δ := Δ
    B := B
    sample := U.sample
    fr := Pool.nextFrame u E A
    group := A.group
    ladder := Pool.nextLadder u E raw A U.sub
    windows := windows
    routes := Pool.nextRoutes u E A
    room := E.room.subset A.sub
    rank := rfl
    tails := fun _ => rfl
    wall := rfl
    old := u.old U.sample
    cover := fun _ hi => u.cover hi
    closed := Pool.nextSealed u E A
    pinned := Pool.nextPinned u E A
    miss := Pool.nextMiss u E A
    growth := growth
    lower := A.lower
    upper := A.upper
    sample_bound := U.size.trans (mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr raw.upper) (by positivity))
    groups := A.groups
    cap := A.cap
    mhi := A.mhi
    renew := q.renew (raw := raw) (U := U) (E := E) growth A renew
  }⟩

theorem eventually_ready (hξ : 0 < ξ) (small : ξ ≤ 1/1000) (M : ℕ) :
    ∀ᶠ k : ℕ in atTop,
      ∀ {V : Type v} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
        {F : Set (Finset V)} {X : Finset V} {a : ArmParams} {z : Arms G F X 0 a}
        {j : ℕ} (u : Generation z ξ k M j),
        Standard k (scale M) a → Cube.Global G F z.d.support.toFinset X ξ k →
        a.Fits k (Fintype.card V) 0 → k * z.d.length ≤ 10^7 * Fintype.card V →
        j ≤ M → Cube.Advance ξ k u.rows → Nonempty (Ready u) := by
  filter_upwards [eventually_threshold hξ small M] with k q
  intro V _ _ G F X a z j u
  exact q.ready u

/-- The endgame applied to an arbitrary generation supplies another
common ladder and a positive set of reverse windows. -/
theorem eventually_ready_of_endgame (physical : Cube.Endgame.{v})
    (hξ : 0 < ξ) (small : ξ ≤ 1/1000) (M : ℕ) :
    ∀ᶠ k : ℕ in atTop,
      ∀ {V : Type v} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
        {F : Set (Finset V)} {X : Finset V} {a : ArmParams} {z : Arms G F X 0 a}
        {j : ℕ} (u : Generation z ξ k M j),
        Standard k (scale M) a → Cube.Global G F z.d.support.toFinset X ξ k →
        a.Fits k (Fintype.card V) 0 → k * z.d.length ≤ 10^7 * Fintype.card V →
        j ≤ M → Nonempty (Ready u) := by
  filter_upwards [eventually_threshold hξ small M, physical ξ hξ small] with k q endgame
  intro V _ _ G F X a z j u std gl fit paid depth
  exact q.ready u std gl fit paid depth (endgame G F _ X gl u.m a.s u.rows u.level)

end LargeTransversals.Upper.Cube.Slot

end

end

section

noncomputable section

/-!
# Paired lists and their mixed comparisons

The ordered pairing is only used for extraction. The final test takes its
four labels from four different places, so all mixed comparisons follow
from the one-list interchange lemma.
-/

namespace LargeTransversals.Upper.Cube.Slot

open Finset Terminal

variable {E : Table} {group target : ℕ → ℕ} {c w H B : ℕ}
    {X : ℕ → Fin c → ℕ} {T : ℕ → ℕ → Fin w → ℕ}

abbrev pairSize (c : ℕ) := c+1+(c+1)

def pairLine (X : ℕ → Fin c → ℕ) (x y : ℕ) : Fin (pairSize c) → ℕ :=
  Fin.append (line X x) (line X y)

theorem line_le {z n : ℕ} (small : z ≤ n ∧ ∀ i, X z i ≤ n) :
    ∀ p, line X z p ≤ n := by
  intro p
  refine Fin.cases ?_ (fun q => ?_) p
  · simpa using small.1
  · simpa using small.2 q

theorem pairLine_le {x y n : ℕ}
    (small : x ≤ n ∧ ∀ i, X x i ≤ n) (small' : y ≤ n ∧ ∀ i, X y i ≤ n) :
    ∀ p, pairLine X x y p ≤ n := by
  intro p
  refine Fin.addCases (fun q => ?_) (fun q => ?_) p
  · rw [pairLine, Fin.append_left]
    exact line_le small q
  · rw [pairLine, Fin.append_right]
    exact line_le small' q

def component (i : Fin 4) (p : Fin (c+1)) : Fin (pairSize c) :=
  if i.val < 2 then p.castAdd (c+1) else p.natAdd (c+1)

theorem component_eq {i j : Fin 4} (h : SameRole i j) (p : Fin (c+1)) :
    component i p = component j p := by
  unfold component
  simp only [show i.val < 2 ↔ j.val < 2 from h]

def rows (X : ℕ → Fin c → ℕ) (A : Occurrence E group target) (i : Fin 4) :=
  pairLine X (A.first i) (A.second i)

theorem read_component (X : ℕ → Fin c → ℕ) (A : Occurrence E group target)
    (i : Fin 4) (p : Fin (c+1)) :
    line X (A.label i) p = rows X A i (component i p) := by
  unfold Occurrence.label rows pairLine component
  split
  · rw [Fin.append_left]
  · rw [Fin.append_right]

abbrev PairCode (c w H B : ℕ) := Code 4 (pairSize c) (w+2) H B

def Signed (X : ℕ → Fin c → ℕ) (T : ℕ → ℕ → Fin w → ℕ)
    (u : PairCode c w H B) (A : Occurrence E group target) :=
  Logged (rows X A) (receiver T A.x A.y) u

/-- Equality of signatures including the anchor pair produces a repeat
with the full comparison information needed by the physical test. -/
theorem repeated {u : PairCode c w H B} {A D : Occurrence E group target}
    (left : A.first 0 = D.first 0) (right : A.second 0 = D.second 0)
    (ha : Signed X T u A) (hd : Signed X T u D) (lo : A.x < D.x)
    (ne : target A.x ≠ target D.x) :
    Nonempty (Twin E group target X T) := by
  let Z (v : Bool) := if v then D else A
  have log (v : Bool) : Logged (rows X (Z v)) (receiver T (Z v).x (Z v).y) u := by
    cases v
    · exact ha
    · exact hd
  have left' (v : Bool) : (Z v).first 0 = (Z false).first 0 := by
    cases v
    · rfl
    · exact left.symm
  have right' (v : Bool) : (Z v).second 0 = (Z false).second 0 := by
    cases v
    · rfl
    · exact right.symm
  have anchor (v z : Bool) : rows X (Z v) 0 = rows X (Z z) 0 :=
    congrArg₂ (pairLine X) ((left' v).trans (left' z).symm)
      ((right' v).trans (right' z).symm)
  refine ⟨⟨Z, lo, ne, left', right', ?_, ?_, ?_, ?_⟩⟩
  · intro v z i j same p q
    rw [read_component, read_component, read_component, read_component]
    have comp := (log v).preserve (log false) rfl i j (component i p) (component j q)
    by_cases e : i = j
    · obtain rfl := same e
      exact comp
    · exact ((log v).mix (log z) rfl (anchor v z) e _ _).trans comp
  · intro i j hij p q
    rw [read_component, read_component, read_component, read_component,
      component_eq hij p, component_eq hij q]
    exact ((log false).within i _ _).trans ((log false).within j _ _).symm
  · intro i j i' j' h h' hi hj p q
    rw [read_component, read_component, read_component, read_component,
      component_eq hi, component_eq hj]
    exact ((log false).across h _ _).trans ((log false).across h' _ _).symm
  · intro v z i j h p q
    rw [read_component, read_component, component_eq h]
    exact ((log v).target (log z) rfl (anchor v z) i (component j p) q).trans
      ((log false).against j (component j p) q).symm

end LargeTransversals.Upper.Cube.Slot

end

end

section

noncomputable section

/-!
# From the absence of a repeated signature to terminal accounting

Each pair of disjoint supplier batches determines a signed occurrence.
An actual pair of anchor labels and its unanchored code then determine a
unique target, unless there is a four-place repeat.
-/

namespace LargeTransversals.Upper.Cube.Slot

open Finset Terminal Search

variable {E : Table} {group target : ℕ → ℕ} {c w H B k : ℕ} {δ ξ : ℝ}
    {X : ℕ → Fin c → ℕ} {T : ℕ → ℕ → Fin w → ℕ}

abbrev batchSize (c w H : ℕ) := demand 4 (pairSize c) (w+2) H

abbrev ScalePair (c w k H B : ℕ) (δ : ℝ) := Scale 4 (pairSize c) (w+2) k H B δ

theorem occurrence (s : ScalePair c w k H B δ) (T : ℕ → ℕ → Fin w → ℕ)
    (small : ∀ i ∈ labels E, i ≤ k^3 ∧ ∀ p, X i p ≤ k^3)
    {x y : ℕ} (lt : x < y) (same : target x = target y)
    {S U : Finset ℕ} (hs : S.card = batchSize c w H) (hu : U.card = batchSize c w H)
    (disj : Disjoint S U) (l : Supplies E group x S) (r : Supplies E group y U) :
    ∃ (A : Occurrence E group target) (u : PairCode c w H B), Signed X T u A ∧
      A.first 0 ∈ S ∧ A.second 0 ∈ U ∧ A.x = x := by
  let f := S.orderEmbOfFin hs
  let g := U.orderEmbOfFin hu
  have hf (i) : f i ∈ S := S.orderEmbOfFin_mem hs _
  have hg (i) : g i ∈ U := U.orderEmbOfFin_mem hu _
  have small' (i) (_ : i ∈ (univ : Finset (Fin (batchSize c w H)))) (p) :
      pairLine X (f i) (g i) p < B^H := by
    have hf' : f i ∈ labels E := mem_image.mpr ⟨_,l.1 _ (hf i),rfl⟩
    have hg' : g i ∈ labels E := mem_image.mpr ⟨_,r.1 _ (hg i),rfl⟩
    exact (pairLine_le (small _ hf') (small _ hg') p).trans_lt s.span
  have many : demand 4 (pairSize c) (w+2) H ≤
      (univ : Finset (Fin (batchSize c w H))).card := by
    rw [card_univ, Fintype.card_fin]
  obtain ⟨a, u, inc, _, log⟩ := extract s.base (fun i => pairLine X (f i) (g i))
    (receiver T x y) small' many
  let A : Occurrence E group target :=
    ⟨x, y, lt, same, f ∘ a, g ∘ a, f.strictMono.comp inc, g.strictMono.comp inc,
      fun i j e => disjoint_left.mp disj (hf (a i)) (by
        change f (a i) = g (a j) at e
        rw [e]
        exact hg _),
      fun _ => l.1 _ (hf _), fun _ => r.1 _ (hg _),
      fun _ => l.2 _ (hf _) _ (hf _), fun _ => r.2 _ (hg _) _ (hg _)⟩
  exact ⟨A, u, log, hf _, hg _, rfl⟩

/-- An unanchored signature together with both real anchors identifies
the target uniquely. -/
theorem coding (s : ScalePair c w k H B δ)
    (small : ∀ i ∈ labels E, i ≤ k^3 ∧ ∀ p, X i p ≤ k^3)
    (exclude : Twin E group target X T → False) :
    Coding (batchSize c w H) (Fintype.card (PairCode c w H B)) E group target := by
  classical
  let f := Fintype.equivFin (PairCode c w H B)
  let ok (i j : ℕ) (u : PairCode c w H B) (A : Occurrence E group target) :=
    A.first 0 = i ∧ A.second 0 = j ∧ Signed X T u A
  let decode (i j : ℕ) (u : PairCode c w H B) :=
    if h : ∃ A, ok i j u A then target (Classical.choose h).x else 0
  have value (i j : ℕ) (u : PairCode c w H B) (A : Occurrence E group target)
      (ha : ok i j u A) : decode i j u = target A.x := by
    have hex : ∃ D, ok i j u D := ⟨A, ha⟩
    unfold decode
    rw [dite_eq_left hex]
    let D := Classical.choose hex
    change target D.x = _
    have hd : ok i j u D := Classical.choose_spec hex
    have hl := hd.1.trans ha.1.symm
    have hr := hd.2.1.trans ha.2.1.symm
    by_contra ne
    rcases lt_trichotomy D.x A.x with h | h | h
    · exact (repeated hl hr hd.2.2 ha.2.2 h ne).elim exclude
    · exact ne (congrArg target h)
    · exact (repeated hl.symm hr.symm ha.2.2 hd.2.2 h (Ne.symm ne)).elim exclude
  refine ⟨fun i j z => decode i j (f.symm z), ?_⟩
  intro x y lt same S U hs hu disj l r
  obtain ⟨A, u, log, left, right, e⟩ := occurrence s T small lt same hs hu disj l r
  refine ⟨_, left, _, right, f u, ?_⟩
  change decode (A.first 0) (A.second 0) (f.symm (f u)) = _
  rw [Equiv.symm_apply_apply, value _ _ u A ⟨rfl,rfl,log⟩, e]

/-- The complete terminal estimate with the physical repeat exclusion
as the only order-test input besides the two-label direct test. -/
theorem bound (s : ScalePair c w k H B (η ξ)) (h : Terminal.Large ξ k)
    (small : ∀ i ∈ labels E, i ≤ k^3 ∧ ∀ p, X i p ≤ k^3)
    (exclude : Twin E group target X T → False)
    (direct : Direct E group target) {m : ℕ} (mass : (labels E).card ≤ m)
    (num : ((targets E target).card:ℝ) ≤ (k:ℝ)^(2-ξ+5*η ξ))
    (instances : ((cells E group).card:ℝ) ≤ m * (k:ℝ)^(1-ξ+500*η ξ)) :
    ∃ W, Keeps E target W ∧ ((missed E W).card:ℝ) ≤ m * (k:ℝ)^(1-ξ/3) :=
  Terminal.bound h direct (coding s small exclude) (demand_pos _ _ _ _)
    ((Nat.cast_le.mpr s.enough).trans h.log) s.count mass num instances

end LargeTransversals.Upper.Cube.Slot

end

end
