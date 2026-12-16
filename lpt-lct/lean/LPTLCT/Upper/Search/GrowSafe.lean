module

public import LPTLCT.Upper.Basic
public import LPTLCT.Upper.Search.ClearRuns

@[expose] public section

section

noncomputable section

/-!
# Forward search on a marked track

Labels are base coordinates.  Only reached, non-stopping vertices are
stored, so the uncharged part of any row is always a subset of `owned`.
All contacts, including offers rejected at occupied vertices, are recovered
from the adjacency relation.  The clock is computed on the permanent tags
of the current snapshot, including after a label has retired.
-/

namespace LargeTransversals.Upper.Search.Grow
open Finset SimpleGraph

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} {P : Finset V} {σ : ℕ}

/-- The terrain.  `ban i` is a private exclusion in addition to `D`.
`stop` is global.  A stopped offer is still a contact. -/
structure Config (t : Track G P σ) where
  labels : Finset ℕ
  T : ℕ
  Z : ℕ
  D : Finset V
  I : ℕ → Finset V
  ban : ℕ → Finset V
  stop : Finset V
  block : ℕ → ℕ
  slot : ℕ → ℕ

variable {t : Track G P σ} {C : Config t}

def Config.starts (C : Config t) := C.labels.biUnion C.I

def Config.sources (C : Config t) := C.starts \ C.stop

def Config.Open (C : Config t) (i : ℕ) (v : V) : Prop :=
  v ∉ C.D ∧ v ∉ C.ban i

/-- Zero-cost positions are in disjoint starts. Every nonstopped start
is free of the exclusions of its own label. -/
structure Setup (C : Config t) : Prop where
  inside : ∀ i ∈ C.labels, C.I i ⊆ P
  unique : ∀ i ∈ C.labels, ∀ j ∈ C.labels, ∀ v ∈ C.I i, v ∈ C.I j → i = j
  free : ∀ i ∈ C.labels, ∀ v ∈ C.I i, v ∉ C.stop → C.Open i v

structure State (C : Config t) where
  owned : Finset V
  owner : V → ℕ
  time : V → ℕ
  prev : V → V

namespace State
variable (A : State C)

/-- Ordinary tags of a label, with slot restriction added in `tags`. -/
def coords (i : ℕ) : Finset ℕ :=
  (Iic t.p.length).filter fun x =>
    t.p.getVert x ∈ A.owned ∧ t.p.getVert x ∉ C.starts ∧ A.owner (t.p.getVert x) = i

def tags (i s : ℕ) := (A.coords i).filter fun x => C.slot x = s

def occ (i : ℕ) := (A.coords i).image C.block

def active := C.labels.filter fun i => (A.occ i).card ≤ C.Z

def stamp (x : ℕ) := A.time (t.p.getVert x)

def send (v : V) : ℕ :=
  if v ∈ P ∧ v ∉ C.starts then
    Clock.depart (A.tags (A.owner v) (C.slot (t.idx v))) A.stamp C.T (t.idx v)
  else A.time v

def cell (i d : ℕ) := A.owned.filter fun v => A.owner v = i ∧ A.send v ≤ d

/-- A single offer whose source transmits by time `d`.  We do not require
nonretirement here. Early offers remain valid when the source retires. -/
def Offer (i d : ℕ) (u v : V) : Prop :=
  u ∈ A.owned ∧ A.owner u = i ∧ A.send u ≤ d ∧ G.Adj u v ∧ C.Open i v

/-- A terminal contact on the track.  Only contacts with a stopping point
or with another label's tag need be counted. -/
def Contact (i d x : ℕ) : Prop :=
  x ≤ t.p.length ∧ (∃ u, A.Offer i d u (t.p.getVert x)) ∧
    (t.p.getVert x ∈ C.stop ∨
      (t.p.getVert x ∈ A.owned ∧ A.owner (t.p.getVert x) ≠ i))

def contacts (d : ℕ) : Finset (ℕ × ℕ) := by
  classical
  exact (A.active ×ˢ Iic t.p.length).filter fun p => A.Contact p.1 d p.2

def points : Finset (ℕ × ℕ) :=
  C.labels.biUnion fun i => (A.coords i).image fun x => (i,x)

def occupied : Finset (ℕ × ℕ) :=
  C.labels.biUnion fun i => (A.occ i).image fun b => (i,b)

def slots : Finset (ℕ × ℕ) :=
  C.labels.biUnion fun i => (A.coords i).image fun x => (i,C.slot x)

/-- One snapshot of the predecessor forest.  The clock condition is
an equality, not an upper bound on the lengths of links. -/
structure Recorded : Prop where
  valid : ∀ v ∈ A.owned, A.owner v ∈ C.labels ∧ v ∉ C.stop ∧
    C.Open (A.owner v) v ∧ A.time v ≤ C.T
  start : ∀ i ∈ C.labels, ∀ v ∈ C.I i, v ∉ C.stop →
    v ∈ A.owned ∧ A.owner v = i ∧ A.time v = 0
  pred : ∀ v ∈ A.owned, v ∉ C.starts →
    A.prev v ∈ A.owned ∧ A.owner (A.prev v) = A.owner v ∧ G.Adj (A.prev v) v ∧
      A.send (A.prev v) + 1 = A.time v
  capped : ∀ i, (A.occ i).card ≤ C.Z + 1
  apart : ∀ i s j r, (i,s) ≠ (j,r) → ∀ z,
    Clock.InRange (A.tags i s) z → Clock.InRange (A.tags j r) z → False

/-- The chronological priority property. An available offer from an
unretired label to a nonstopping point either arrives after its owner,
or cannot be earlier than any entry in the current snapshot. -/
structure Good : Prop extends Recorded A where
  queue : ∀ i ∈ A.active, ∀ u v, A.Offer i (A.send u) u v → v ∉ C.stop →
    (v ∈ A.owned → A.time v ≤ A.send u + 1) ∧
    (v ∉ A.owned → ∀ w ∈ A.owned, A.time w ≤ A.send u + 1)

/-- Every deliverable nonstopping offer of a surviving label was processed. -/
structure Done : Prop extends Good A where
  closed : ∀ i ∈ A.active, ∀ u v, A.Offer i (A.send u) u v → A.send u < C.T →
    v ∉ C.stop → v ∈ A.owned

end State
end LargeTransversals.Upper.Search.Grow

end

end

section

noncomputable section

namespace LargeTransversals.Upper.Search.Grow
open Finset SimpleGraph

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} {P : Finset V} {σ : ℕ}
variable {t : Track G P σ} {C : Config t}
variable {v u : V} {i j s x d b : ℕ}

namespace Config

@[simp] theorem mem_starts : v ∈ C.starts ↔ ∃ i ∈ C.labels, v ∈ C.I i :=
  mem_biUnion

@[simp] theorem mem_sources : v ∈ C.sources ↔ v ∈ C.starts ∧ v ∉ C.stop :=
  mem_sdiff

theorem starts_sub (hs : Setup C) : C.starts ⊆ P := by
  intro v hv
  obtain ⟨i,hi,h⟩ := mem_starts.mp hv
  exact hs.inside i hi h

end Config

namespace State
variable {A : State C}

@[simp] theorem mem_coords : x ∈ A.coords i ↔
    x ≤ t.p.length ∧ t.p.getVert x ∈ A.owned ∧ t.p.getVert x ∉ C.starts ∧
    A.owner (t.p.getVert x) = i := by
  simp only [coords,mem_filter,mem_Iic]

@[simp] theorem mem_tags : x ∈ A.tags i s ↔ x ∈ A.coords i ∧ C.slot x = s := mem_filter

@[simp] theorem mem_occ : b ∈ A.occ i ↔ ∃ x ∈ A.coords i, C.block x = b := mem_image

@[simp] theorem mem_active : i ∈ A.active ↔ i ∈ C.labels ∧ (A.occ i).card ≤ C.Z :=
  mem_filter

@[simp] theorem mem_cell : v ∈ A.cell i d ↔ v ∈ A.owned ∧ A.owner v = i ∧ A.send v ≤ d :=
  mem_filter

@[simp] theorem mem_contacts : (i,x) ∈ A.contacts d ↔ i ∈ A.active ∧ A.Contact i d x := by
  classical
  simp only [contacts,mem_filter,mem_product,mem_Iic]
  exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,h.2.1⟩,h.2⟩⟩

@[simp] theorem mem_occupied : (i,b) ∈ A.occupied ↔ i ∈ C.labels ∧ b ∈ A.occ i := by
  simp only [occupied,mem_biUnion,mem_image,Prod.mk.injEq]
  constructor
  · rintro ⟨j,hj,k,hk,rfl,rfl⟩
    exact ⟨hj,hk⟩
  · exact fun h => ⟨i,h.1,b,h.2,rfl,rfl⟩

@[simp] theorem mem_points : (i,x) ∈ A.points ↔ i ∈ C.labels ∧ x ∈ A.coords i := by
  simp only [points,mem_biUnion,mem_image,Prod.mk.injEq]
  constructor
  · rintro ⟨j,hj,k,hk,rfl,rfl⟩
    exact ⟨hj,hk⟩
  · exact fun h => ⟨i,h.1,x,h.2,rfl,rfl⟩

@[simp] theorem mem_slots : (i,s) ∈ A.slots ↔ i ∈ C.labels ∧ (A.tags i s).Nonempty := by
  simp only [slots,mem_biUnion,mem_image,Prod.mk.injEq]
  constructor
  · rintro ⟨j,hj,k,hk,rfl,rfl⟩
    exact ⟨hj,k,mem_tags.mpr ⟨hk,rfl⟩⟩
  · rintro ⟨hi,x,hx⟩
    exact ⟨i,hi,x,(mem_tags.mp hx).1,rfl,(mem_tags.mp hx).2⟩

theorem coords_unique (hi : x ∈ A.coords i) (hj : x ∈ A.coords j) : i = j :=
  (mem_coords.mp hi).2.2.2.symm.trans (mem_coords.mp hj).2.2.2

theorem points_unique (hi : (i,x) ∈ A.points) (hj : (j,x) ∈ A.points) : i = j :=
  coords_unique (mem_points.mp hi).2 (mem_points.mp hj).2

theorem coords_mem (hv : v ∈ A.owned) (hp : v ∈ P) (hn : v ∉ C.starts) :
    t.idx v ∈ A.coords (A.owner v) := by
  rw [mem_coords,t.getVert_idx hp]
  exact ⟨t.idx_le hp,hv,hn,rfl⟩

theorem time_le_send (A : State C) (v : V) : A.time v ≤ A.send v := by
  unfold send
  split
  · rename_i h
    have q := @Clock.time_le_depart (A.tags (A.owner v) (C.slot (t.idx v))) A.stamp (t.idx v) C.T
    simp only [stamp,t.getVert_idx h.1] at q
    exact q
  · exact le_rfl

theorem send_eq_time (A : State C) (hv : v ∉ P ∨ v ∈ C.starts) :
    A.send v = A.time v := by
  rw [send,ite_eq_right]
  exact fun h => hv.elim (fun f => f h.1) h.2

theorem send_eq_depart (hx : x ∈ A.tags i s) :
    A.send (t.p.getVert x) = Clock.depart (A.tags i s) A.stamp C.T x := by
  obtain ⟨hcoord,hslot⟩ := mem_tags.mp hx
  obtain ⟨bd,_,hn,e⟩ := mem_coords.mp hcoord
  rw [send,ite_eq_left ⟨t.mem x,hn⟩,e,t.idx_getVert bd,hslot]

theorem tagged_ready (hx : x ∈ A.tags i s) (ht : A.send (t.p.getVert x) < C.T) :
    Clock.Ready (A.tags i s) A.stamp x (A.send (t.p.getVert x)) := by
  rw [send_eq_depart hx] at *
  exact Clock.depart_ready ht

theorem Recorded.coords_label (h : A.Recorded) (hx : x ∈ A.coords i) : i ∈ C.labels := by
  obtain ⟨_,hv,_,rfl⟩ := mem_coords.mp hx
  exact (h.valid _ hv).1

theorem Recorded.pred_lt (h : A.Recorded) (hv : v ∈ A.owned) (hn : v ∉ C.starts) :
    A.time (A.prev v) < A.time v := by
  rw [← (h.pred _ hv hn).2.2.2]
  exact Nat.lt_succ_of_le (A.time_le_send _)

theorem Recorded.coord_at (h : A.Recorded) (hx : x ∈ A.coords i) : A.stamp x ≤ C.T :=
  (h.valid _ (mem_coords.mp hx).2.1).2.2.2

theorem Recorded.send_le (h : A.Recorded) (hv : v ∈ A.owned) : A.send v ≤ C.T := by
  have ht := (h.valid _ hv).2.2.2
  unfold send
  split
  · rename_i o
    exact Clock.depart_le (by simpa only [stamp,t.getVert_idx o.1] using ht)
  · exact ht

theorem Recorded.toOffer (h : A.Recorded) (hv : v ∈ A.owned) (hn : v ∉ C.starts) :
    A.Offer (A.owner v) (A.send (A.prev v)) (A.prev v) v := by
  obtain ⟨hp,he,ha,_⟩ := h.pred _ hv hn
  exact ⟨hp,he,le_rfl,ha,(h.valid _ hv).2.2.1⟩

theorem Recorded.source (h : A.Recorded) (hv : v ∈ A.owned) (hs : v ∈ C.starts) :
    v ∈ C.I (A.owner v) ∧ A.time v = 0 := by
  obtain ⟨i,hi,hm⟩ := Config.mem_starts.mp hs
  obtain ⟨_,ho,hz⟩ := h.start _ hi _ hm (h.valid _ hv).2.1
  exact ⟨ho.symm ▸ hm,hz⟩

theorem Offer.label (ho : A.Offer i d u v) (h : A.Recorded) : i ∈ C.labels :=
  ho.2.1 ▸ (h.valid _ ho.1).1

theorem Offer.tight (ho : A.Offer i d u v) : A.Offer i (A.send u) u v :=
  ⟨ho.1,ho.2.1,le_rfl,ho.2.2.2⟩

theorem Offer.mono {e : ℕ} (ho : A.Offer i d u v) (he : d ≤ e) : A.Offer i e u v :=
  ⟨ho.1,ho.2.1,ho.2.2.1.trans he,ho.2.2.2⟩

theorem Done.arrived (h : A.Done) (hi : i ∈ A.active) (ho : A.Offer i d u v)
    (hd : d < C.T) (hn : v ∉ C.stop) : v ∈ A.owned ∧ A.time v ≤ d+1 := by
  have hv := h.closed _ hi _ _ ho.tight (ho.2.2.1.trans_lt hd) hn
  exact ⟨hv,((h.queue _ hi _ _ ho.tight hn).1 hv).trans (Nat.add_le_add_right ho.2.2.1 1)⟩

end State
end LargeTransversals.Upper.Search.Grow

end

end

section

noncomputable section

/-! # Output of the search for counting and taking a time slice -/

namespace LargeTransversals.Upper.Search.Grow
open Finset SimpleGraph

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} {P : Finset V} {σ : ℕ}
variable {t : Track G P σ} {C : Config t}

namespace State

/-- The local conclusions of the connection tests. These suffice for
the volume and boundary estimates, before selecting the surviving rows. -/
structure Safe (A : State C) (walls : ℕ → Finset ℕ) : Prop extends Done A where
  contact_tip : ∀ d < C.T, ∀ i x, (i,x) ∈ A.contacts d → t.p.getVert x ∉ C.stop →
    t.p.getVert x ∉ C.starts ∧
    ∀ l ∈ A.tags (A.owner (t.p.getVert x)) (C.slot x),
    ∀ u ∈ A.tags (A.owner (t.p.getVert x)) (C.slot x), l < x → x < u → False
  off_unique : ∀ d < C.T, ∀ i ∈ A.active, ∀ j ∈ A.active,
    ∀ u v y, A.Offer i d u y → A.Offer j d v y → y ∉ P → y ∈ C.stop → i = j
  off_agree : ∀ d < C.T, ∀ i ∈ A.active, ∀ u y, A.Offer i d u y →
    y ∉ P → y ∈ A.owned → A.owner y = i
  noTriple : Clear.NoTriple A.points C.block walls
  noDouble : ∀ d < C.T, Clear.NoDouble (A.contacts d) C.block
    (Clear.extend A.points C.slot walls)

variable {A : State C} {walls : ℕ → Finset ℕ} {i d x j : ℕ}

theorem Safe.contact_unsent (h : A.Safe walls) (hd : d < C.T) (hc : (i,x) ∈ A.contacts d)
    (hv : t.p.getVert x ∈ A.owned) : A.send (t.p.getVert x) = C.T := by
  have hn := (h.valid _ hv).2.1
  obtain ⟨hs,tip⟩ := h.contact_tip _ hd _ _ hc hn
  have hh := (mem_contacts.mp hc).2.1
  have hx : x ∈ A.tags (A.owner (t.p.getVert x)) (C.slot x) :=
    mem_tags.mpr ⟨mem_coords.mpr ⟨hh,hv,hs,rfl⟩,rfl⟩
  refine (h.toRecorded.send_le hv).eq_or_lt.resolve_right ?_
  intro ht
  obtain ⟨l,hl,r,hr,lo,hi,_⟩ := tagged_ready hx ht
  exact tip _ hl _ hr lo hi

theorem Safe.contact_out (h : A.Safe walls) (hd : d < C.T) (hc : (i,x) ∈ A.contacts d)
    (j : ℕ) : t.p.getVert x ∉ A.cell j d := by
  intro hc'
  have ht := h.contact_unsent hd hc (mem_cell.mp hc').1
  exact Nat.not_le_of_gt hd (ht ▸ (mem_cell.mp hc').2.2)

theorem Safe.contact_out_range (h : A.Safe walls) (hd : d < C.T) (hc : (i,x) ∈ A.contacts d)
    (s : ℕ)
    (regular : ∀ y, Clock.InRange (A.tags i s) y → t.p.getVert y ∉ C.stop) :
    ¬ Clock.InRange (A.tags i s) x := by
  intro hx
  have H := (mem_contacts.mp hc).2
  obtain ⟨hv,ne⟩ := H.2.2.resolve_left (regular _ hx)
  have hn := (h.contact_tip d hd i x hc (regular _ hx)).1
  have tag : x ∈ A.tags (A.owner (t.p.getVert x)) (C.slot x) :=
    mem_tags.mpr ⟨mem_coords.mpr ⟨H.1,hv,hn,rfl⟩,rfl⟩
  exact h.apart i s _ (C.slot x) (fun e => ne (Prod.mk.inj e).1.symm) x hx
    (Clock.inRange_of_mem tag)

end State
end LargeTransversals.Upper.Search.Grow

end

end
