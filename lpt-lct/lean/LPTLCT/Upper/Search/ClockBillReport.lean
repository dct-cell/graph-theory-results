module

public import LPTLCT.Upper.Search.RestoreGap

@[expose] public section

section

/-!
# Restricting a recorded history to times strictly below a cutoff

For an incoming cable with budget at most `d`, the transmitting pivot
is strictly earlier than `d` whenever it is recorded. Both guards are
earlier as well. Consequently all links retained in the restricted file
have legal predecessors with their original times and charges.
-/

namespace LargeTransversals.Upper.Clock.Book

open Finset

variable {I : Type*} {B : Book I} {i : I} {x c b d : ℕ}

def truncate (B : Book I) (d : ℕ) : Book I where
  tags i := (B.tags i).filter (fun y => B.time y < d)
  time := B.time
  send := B.send
  live := B.live
  apart i j ne z hi hj := B.apart i j ne z
    (hi.mono (filter_subset _ _)) (hj.mono (filter_subset _ _))

@[simp] theorem truncate_tags (B : Book I) (d : ℕ) (i : I) :
    (B.truncate d).tags i = (B.tags i).filter (fun y => B.time y < d) := rfl

@[simp] theorem truncate_time (B : Book I) (d : ℕ) : (B.truncate d).time = B.time := rfl

@[simp] theorem truncate_send (B : Book I) (d : ℕ) : (B.truncate d).send = B.send := rfl

@[simp] theorem truncate_live (B : Book I) (d : ℕ) : (B.truncate d).live = B.live := rfl

theorem truncate_sub (B : Book I) (d : ℕ) (i : I) :
    (B.truncate d).tags i ⊆ B.tags i := filter_subset _ _

theorem Ticket.earlier_mem (h : B.Ticket i x c b) (le : b ≤ d) (hx : x ∈ B.tags i) :
    x ∈ (B.truncate d).tags i :=
  mem_filter.mpr ⟨hx,((h.tagged hx).trans_lt h.early).trans_le le⟩

theorem Ticket.truncate (h : B.Ticket i x c b) (le : b ≤ d) :
    (B.truncate d).Ticket i x c b where
  positive := h.positive
  arrive := h.arrive
  tagged hx := h.tagged (B.truncate_sub d i hx)
  ready := (ready_earlier (B.truncate_sub d i) (fun _ hy lt =>
    mem_filter.mpr ⟨hy,(lt.trans h.early).trans_le le⟩)).mpr h.ready

theorem Ticket.choice_truncate (h : B.Ticket i x c b) (le : b ≤ d) {e : ℕ} :
    (B.truncate d).Choice i x e ↔ B.Choice i x e := by
  have eq : Chosen ((B.truncate d).tags i) B.time x (B.send x) e ↔
      Chosen (B.tags i) B.time x (B.send x) e :=
    chosen_earlier (B.truncate_sub d i) (fun _ hy lt =>
      mem_filter.mpr ⟨hy,(lt.trans h.early).trans_le le⟩)
  have mem : x ∈ (B.truncate d).tags i ↔ x ∈ B.tags i :=
    ⟨fun hx => B.truncate_sub d i hx,h.earlier_mem le⟩
  simp only [Choice,truncate_live,truncate_send,truncate_time,mem,eq]

theorem Trace.truncate {start : ℕ} {L : List (Move I)} (h : B.Trace start L b)
    (le : start ≤ d) : (B.truncate d).Trace start L b := by
  induction h with
  | nil => exact Trace.nil
  | @append L b m before pay reg choice ih =>
    have bd : b ≤ d := (Nat.le_add_right _ _).trans (before.budget.trans le)
    exact ih.append (m:=m) (pay.truncate bd) (fun h => pay.earlier_mem bd (reg h))
      ((pay.choice_truncate bd).mpr choice)

end LargeTransversals.Upper.Clock.Book

namespace LargeTransversals.Upper.Search.Restore.File

open Finset SimpleGraph Clock

variable {I V : Type*} [DecidableEq V] {G : SimpleGraph V} {u w v : V}
    {r : G.Walk u w} {F : File I r} {c : Cable r v} {b d : ℕ}

/-- All ordinary tags before time `d`, with every earlier physical cable
kept verbatim. No artificial cable is introduced at the cutoff. -/
def truncate (F : File I r) (d : ℕ) : File I r where
  book := F.book.truncate d
  start := F.start
  horizon := F.horizon
  start_le := F.start_le
  tag_le i y hy := F.tag_le i y (F.book.truncate_sub d i hy)
  early i y hy := F.early i y (F.book.truncate_sub d i hy)
  link i y hy := F.link i y (F.book.truncate_sub d i hy)
  rule i y hy := by
    have hy' := F.book.truncate_sub d i hy
    have le := (mem_filter.mp hy).2.le
    rcases F.rule i y hy' with h | ⟨j,hx,h⟩
    · exact Or.inl h
    · exact Or.inr ⟨j,h.earlier_mem le hx,h.truncate le⟩
  separate i y hy j z hz diff := F.separate i y (F.book.truncate_sub d i hy)
    j z (F.book.truncate_sub d j hz) diff

@[simp] theorem truncate_tags (F : File I r) (d : ℕ) (i : I) :
    (F.truncate d).book.tags i = (F.book.tags i).filter (fun x => F.book.time x < d) := rfl

@[simp] theorem truncate_start (F : File I r) (d : ℕ) :
    (F.truncate d).start = F.start := rfl

@[simp] theorem truncate_time (F : File I r) (d : ℕ) :
    (F.truncate d).book.time = F.book.time := rfl

@[simp] theorem truncate_send (F : File I r) (d : ℕ) :
    (F.truncate d).book.send = F.book.send := rfl

@[simp] theorem truncate_horizon (F : File I r) (d : ℕ) :
    (F.truncate d).horizon = F.horizon := rfl

theorem truncate_sub (F : File I r) (d : ℕ) (i : I) :
    (F.truncate d).book.tags i ⊆ F.book.tags i := F.book.truncate_sub d i

@[simp] theorem truncate_link (F : File I r) (d : ℕ) (i : I) (y : ℕ)
    (hy : y ∈ (F.truncate d).book.tags i) :
    (F.truncate d).link i y hy = F.link i y (F.truncate_sub d i hy) := rfl

theorem Entry.truncate (h : F.Entry c b) (e : b ≤ d) : (F.truncate d).Entry c b where
  source := by
    rcases h.source with hs | ⟨i,t⟩
    · exact Or.inl hs
    · exact Or.inr ⟨i,t.truncate e⟩
  separate i y hy := h.separate i y (F.truncate_sub d i hy)

theorem Fits.truncate {port trim : ℕ} (h : F.Fits port trim) (d : ℕ) :
    (F.truncate d).Fits port trim where
  port_le := h.port_le
  short := h.short
  separate x hx j hj i inr := h.separate x hx j hj i (inr.mono (F.truncate_sub d i))

theorem onRail_truncate {port x : ℕ} (h : (F.truncate d).OnRail port x) :
    F.OnRail port x := by
  rcases h with h | ⟨i,hi⟩
  · exact Or.inl h
  · exact Or.inr ⟨i,hi.mono (F.truncate_sub d i)⟩

end LargeTransversals.Upper.Search.Restore.File

end

section

noncomputable section

/-!
# Numerical packet for one physical search
-/

namespace LargeTransversals.Upper.Search.ClockBill

/-- Scale and availability of a generation before selecting its level.
The last three counts are the available gates, old pinned positions,
and the number of reserved vertices, respectively. -/
structure Supply (ξ x p : ℝ) (k n d Y O W : ℕ) : Prop where
  xlo : 0 ≤ x
  plo : 0 ≤ p
  hi : p ≤ a ξ - x
  order : (n:ℝ) ≤ (k:ℝ)^(2+a ξ)
  low : (k:ℝ)^(1+x-η ξ/5000) ≤ d
  mass : (k:ℝ)^(1+p-η ξ/3) ≤ Y
  upper : (Y:ℝ) ≤ (k:ℝ)^(1+p+η ξ/8)
  old : (O:ℝ) ≤ (k:ℝ)^(p+1/10)
  reserve : (W:ℝ) ≤ (k:ℝ)^(1+a ξ+p+12*η ξ)

/-- The same output record is used at the initial and subsequent levels.
The local sparsity bound and first-arrival coefficient are used for
passing from the physical bucket to the next available gates. -/
structure Report (ξ x p : ℝ) (k c s : ℕ) (r : Count.Rates) : Prop where
  data : Data ξ x p k c s r
  bounds : Bounds ξ x p k s r
  spacing : (r.m:ℝ) ≤ (k:ℝ)^(1+a ξ-x+η ξ/2000)
  sparse : ((2*r.singles : ℕ):ℝ) ≤ (k:ℝ)^(1+p+η ξ/4)
  coef : (r.factor:ℝ) ≤ (k:ℝ)^(η ξ/1000)

variable {ξ x p : ℝ} {k c s : ℕ} {r : Count.Rates}

theorem report (g : Scale ξ k c) (data : Data ξ x p k c s r)
    (spacing : (r.m:ℝ) ≤ (k:ℝ)^(1+a ξ-x+η ξ/2000))
    (sparse : ((2*r.singles : ℕ):ℝ) ≤ (k:ℝ)^(1+p+η ξ/4)) :
    Report ξ x p k c s r :=
  ⟨data,data.bounds g.large,spacing,sparse,g.factor data.factor⟩

namespace Report

variable (h : Report ξ x p k c s r)
include h

theorem fits : r.Fits (r.m/3) (s/10) (volume ξ p k) := h.bounds.fits

theorem terminals :
    ((r.singles + r.first r.blocks : ℕ):ℝ) ≤ (k:ℝ)^(1+a ξ-x+η ξ/1000) :=
  h.bounds.pool h.spacing

theorem time (g : Scale ξ k c) : r.T ≤ k / logK k ^ 12 := by
  rw [h.data.time]
  exact g.time p h.data.plo

theorem limit_le (g : Scale ξ k c) : r.Z ≤ r.T := by
  rw [h.data.time,h.data.limit]
  exact g.limit_le h.data.xlo

theorem singles : (r.singles:ℝ) ≤ (k:ℝ)^(1+p+η ξ/4) :=
  (Nat.cast_le.mpr (show r.singles ≤ 2*r.singles by omega)).trans h.sparse

end Report
end LargeTransversals.Upper.Search.ClockBill

end

end
