module

public import LPTLCT.Upper.Search.GrowLayer
public import LPTLCT.Upper.Search.PatternPorts

@[expose] public section

section

noncomputable section

/-!
# Support of a label on the current track

In the local orientation a base precedes its issuing interval. The
function `band` writes those same three coordinates in the orientation
of the original track. The support in `area` is independent of the
choice of an incoming cable.
-/

namespace LargeTransversals.Upper.Search.Count
open Finset SimpleGraph Grow Forbid

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} {P : Finset V}
    {σ : ℕ} {t : Track G P σ} {C : Config t} {A : State C}
    {B : Barriers} {W : ℕ → Window} {g i j s x : ℕ} {v : V}

/-- Information about the extended starts, beyond the issuing windows. -/
structure Core (C : Config t) (B : Barriers) (W : ℕ → Window) (g : ℕ) : Prop
    extends Terrain C B W g where
  forward : ∀ i ∈ C.labels, i < (W i).lo
  separation : ∀ i ∈ C.labels, ∀ j ∈ C.labels, i < j → (W i).hi < j
  prefixStop : ∀ i ∈ C.labels, ∀ x, i ≤ x → x < (W i).lo → t.p.getVert x ∈ C.stop

def band (base : Track G P σ) (rev : Bool) (W : ℕ → Window) (i : ℕ) : Inherit.Band :=
  ⟨Pattern.flip rev base.p.length i, Pattern.flip rev base.p.length (W i).lo,
    Pattern.flip rev base.p.length (W i).hi⟩

/-- A rail position occupied by a label, including its whole initial band. -/
def Holds (A : State C) (W : ℕ → Window) (i x : ℕ) : Prop :=
  (i ≤ x ∧ x ≤ (W i).hi) ∨ ∃ s, Clock.InRange (A.tags i s) x

def rangeSites (A : State C) (i : ℕ) : Finset ℕ := by
  classical
  exact (Iic t.p.length).filter fun x => ∃ s, Clock.InRange (A.tags i s) x

def outside (A : State C) (i : ℕ) := A.owned.filter fun v => v ∉ P ∧ A.owner v = i

def area (A : State C) (W : ℕ → Window) (i : ℕ) : Finset V :=
  t.span i (W i).hi ∪ (rangeSites A i).image t.p.getVert ∪ outside A i

theorem mem_area : v ∈ area A W i ↔
    (v ∈ t.span i (W i).hi ∨
      ∃ x, (x ≤ t.p.length ∧ ∃ s, Clock.InRange (A.tags i s) x) ∧ t.p.getVert x = v) ∨
        (v ∈ A.owned ∧ v ∉ P ∧ A.owner v = i) := by
  classical
  simp only [area,rangeSites,outside,mem_union,mem_image,mem_filter,mem_Iic]

theorem mem_area_iff (hh : (W i).hi ≤ t.p.length) :
    v ∈ area A W i ↔
      (v ∈ P ∧ Holds A W i (t.idx v)) ∨ (v ∈ A.owned ∧ v ∉ P ∧ A.owner v = i) := by
  rw [mem_area,t.mem_span_iff hh]
  refine or_congr_left ?_
  constructor
  · rintro (⟨h,lo,hi⟩ | ⟨x,⟨hx,s,range⟩,rfl⟩)
    · exact ⟨h,Or.inl ⟨lo,hi⟩⟩
    · rw [t.idx_getVert hx]
      exact ⟨t.mem x,Or.inr ⟨s,range⟩⟩
  · rintro ⟨h,hx | hx⟩
    · exact Or.inl ⟨h,hx⟩
    · exact Or.inr ⟨_,⟨t.idx_le h,hx⟩,t.getVert_idx h⟩

theorem point_area (hh : (W i).hi ≤ t.p.length) (hx : x ≤ t.p.length) :
    t.p.getVert x ∈ area A W i ↔ Holds A W i x := by
  rw [mem_area_iff hh,t.idx_getVert hx]
  simp only [t.mem x,true_and,not_true_eq_false,false_and,and_false,or_false]

theorem outside_mem {A : State C} : v ∈ outside A i ↔ v ∈ A.owned ∧ v ∉ P ∧ A.owner v = i :=
  mem_filter

theorem area_of_outside (h : v ∈ outside A i) : v ∈ area A W i := mem_union_right _ h

theorem area_of_start (h : v ∈ t.span i (W i).hi) : v ∈ area A W i :=
  mem_union_left _ (mem_union_left _ h)

theorem area_of_range (h : Clock.InRange (A.tags i s) x) (bound : x ≤ t.p.length) :
    t.p.getVert x ∈ area A W i := mem_area.mpr (Or.inl (Or.inr ⟨x,⟨bound,s,h⟩,rfl⟩))

theorem band_span {base : Track G P σ} {rev : Bool}
    (eq : t = if rev then base.reverse else base) (lo : i ≤ (W i).hi)
    (hi : (W i).hi ≤ t.p.length) :
    (band base rev W i).span base = t.span i (W i).hi := by
  cases rev with
  | false =>
    change t = base at eq
    subst t
    simp [band,Pattern.flip,Inherit.Band.span,Inherit.Band.lo,Inherit.Band.hi,
      min_eq_left lo,max_eq_right lo]
  | true =>
    change t = base.reverse at eq
    subst t
    have len : base.reverse.p.length = base.p.length := Walk.length_reverse _
    rw [len] at hi
    have hn : base.p.length - (W i).hi ≤ base.p.length - i := by omega
    simp only [band,Pattern.flip,ite_true,Inherit.Band.span,Inherit.Band.lo,Inherit.Band.hi,
      min_eq_right hn,max_eq_left hn]
    ext v
    have hrev : (W i).hi ≤ base.reverse.p.length := by
      rw [len]
      exact hi
    rw [base.mem_span_iff (Nat.sub_le _ _),base.reverse.mem_span_iff hrev]
    refine and_congr_right fun hp => ?_
    rw [base.reverse_idx hp]
    have hv := base.idx_le hp
    omega

namespace Core
variable (q : Core C B W g)
include q

theorem root_le (hi : i ∈ C.labels) : i ≤ t.p.length :=
  ((q.forward i hi).le.trans (q.bounds _ hi).1).trans (q.bounds _ hi).2

theorem no_band (hi : i ∈ C.labels) (regular : C.Regular x) :
    ¬ (i ≤ x ∧ x ≤ (W i).hi) := by
  rintro ⟨lo,h⟩
  rcases lt_or_ge x (W i).lo with e | e
  · exact regular.2.1 (q.prefixStop _ hi _ lo e)
  · exact q.toTerrain.no_start hi regular ⟨e,h⟩

theorem no_start (rec : A.Recorded) (hj : j ∈ C.labels)
    (h : Clock.InRange (A.tags i s) x) : ¬ (j ≤ x ∧ x ≤ (W j).hi) :=
  q.no_band hj (q.toTerrain.range rec h).1

theorem holds_unique (rec : A.Recorded) (hi : i ∈ C.labels) (hj : j ∈ C.labels)
    (a : Holds A W i x) (b : Holds A W j x) : i = j := by
  rcases a with a | ⟨s,hs⟩ <;> rcases b with b | ⟨r,hr⟩
  · rcases lt_trichotomy i j with lt | eq | gt
    · exact False.elim ((q.separation _ hi _ hj lt).not_ge (b.1.trans a.2))
    · exact eq
    · exact False.elim ((q.separation _ hj _ hi gt).not_ge (a.1.trans b.2))
  · exact False.elim (q.no_start rec hi hr a)
  · exact False.elim (q.no_start rec hj hs b)
  · by_contra ne
    exact rec.apart _ _ _ _ (fun e => ne (Prod.mk.inj e).1) _ hs hr

theorem separate (rec : A.Recorded) (hi : i ∈ C.labels) (hj : j ∈ C.labels)
    (ne : i ≠ j) : Disjoint (area A W i) (area A W j) := by
  apply Finset.disjoint_left.mpr
  intro v a b
  rw [mem_area_iff (q.bounds _ hi).2] at a
  rw [mem_area_iff (q.bounds _ hj).2] at b
  rcases a with ⟨hp,h⟩ | ⟨_,hp,h⟩ <;> rcases b with ⟨kp,k⟩ | ⟨_,kp,k⟩
  · exact ne (q.holds_unique rec hi hj h k)
  · exact kp hp
  · exact hp kp
  · exact ne (h.symm.trans k)

theorem owned (rec : A.Recorded) (hv : v ∈ A.owned) (eq : A.owner v = i) :
    v ∈ area A W i := by
  subst i
  by_cases h : v ∈ P
  · by_cases hs : v ∈ C.starts
    · have hi := (rec.valid v hv).1
      have start := (q.toTerrain.source_iff hi (t.idx_le h)).mp
        ((t.getVert_idx h).symm ▸ (rec.source hv hs).1)
      exact (mem_area_iff (q.bounds _ hi).2).mpr (Or.inl ⟨h,Or.inl
        ⟨(q.forward _ hi).le.trans start.1,start.2⟩⟩)
    · have tag : t.idx v ∈ A.tags (A.owner v) (C.slot (t.idx v)) :=
        State.mem_tags.mpr ⟨State.coords_mem hv h hs,rfl⟩
      exact (mem_area_iff (q.bounds _ (rec.valid _ hv).1).2).mpr (Or.inl
        ⟨h,Or.inr ⟨_,Clock.inRange_of_mem tag⟩⟩)
  · exact area_of_outside (outside_mem.mpr ⟨hv,h,rfl⟩)

theorem cell_subset (rec : A.Recorded) (i d : ℕ) : A.cell i d ⊆ area A W i :=
  fun _ hv => q.owned rec (State.mem_cell.mp hv).1 (State.mem_cell.mp hv).2.1

end Core
end LargeTransversals.Upper.Search.Count

end

end

section

noncomputable section

/-!
# The history attached to one actual arrival

For a first tag the recorded file is cut off just before its arrival.
For a stop, the position cannot be in an ordinary range of that label,
including when the label has already occupied other slots in that block.
-/

namespace LargeTransversals.Upper.Search.Count
open Finset SimpleGraph Grow Forbid Restore Splice

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} {P : Finset V}
    {σ : ℕ} {t : Track G P σ} {C : Config t} {A : State C}
    {B : Barriers} {W : ℕ → Window} {g i s x d cap : ℕ}

def Delivery (A : State C) (i x : ℕ) : Prop :=
  x ≤ t.p.length ∧
    ∃ d H, A.AtHead i (t.p.getVert x) d H ∧ ¬ Ordinary H.F x

theorem contact_delivery (terrain : Terrain C B W g) (rec : A.Recorded)
    (hc : A.Contact i d x) (hd : d < C.T) : Delivery A i x := by
  obtain ⟨hx,⟨u,offer⟩,kind⟩ := hc
  have fresh : t.p.getVert x ∈ A.owned → A.owner (t.p.getVert x) = i →
      A.send u < A.time (t.p.getVert x) :=
    fun own e => False.elim ((kind.resolve_left (rec.valid _ own).2.1).2 e)
  obtain ⟨H,h⟩ := offer.tight.head terrain.toSetup rec (offer.2.2.1.trans_lt hd) fresh
  refine ⟨hx,_,H,h,?_⟩
  intro inside
  obtain ⟨j,hj⟩ := h.range inside
  have reg := (terrain.range rec hj).1
  obtain ⟨own,ne⟩ := kind.resolve_left reg.2.1
  have tag : x ∈ A.tags (A.owner (t.p.getVert x)) (C.slot x) :=
    State.mem_tags.mpr ⟨State.mem_coords.mpr ⟨hx,own,reg.2.2,rfl⟩,rfl⟩
  exact rec.apart _ _ _ _ (fun e => ne (Prod.mk.inj e).1) _ (Clock.inRange_of_mem tag) hj

theorem First.delivery (f : First A B (i,x)) (terrain : Terrain C B W g)
    (rec : A.Recorded) : Delivery A i x := by
  rcases f with early | ⟨d,hd,h,_⟩
  · have hx := (State.mem_points.mp early.1).2
    obtain ⟨le,own,hn,eq⟩ := State.mem_coords.mp hx
    have offer := rec.toOffer own hn
    rw [eq] at offer
    have he := (rec.pred _ own hn).2.2.2
    obtain ⟨H,h⟩ := offer.head terrain.toSetup rec
      (Nat.lt_of_succ_le (he.le.trans (rec.valid _ own).2.2.2)) (fun _ _ => Nat.lt_of_succ_le he.le)
    refine ⟨le,_,H,h,fun ho => h.no_block rec terrain ?_ ho (congrArg C.block (t.idx_getVert le).symm)⟩
    intro y hy lt ee
    rw [t.idx_getVert le] at ee
    exact (Nat.not_le_of_gt (lt.trans_eq he)) (early.2 y hy ee)
  · exact contact_delivery terrain rec (State.mem_contacts.mp h).2 hd

/-- A registration whose terminal avoids every slot in the recorded
file. All off-track vertices have a specified owner in the forward state. -/
structure Verified (t : Track G P σ) (b : Inherit.Band) (support ext : Finset V)
    (x cap : ℕ) (job : Work (t.p.map (embed G))) : Prop
    extends Inherit.Registered t b support x cap job where
  clear : ∀ j k, Clock.InRange (job.file.book.tags j) k → k ≠ job.stop
  external : job.exterior = ext.image (embed G)

theorem Delivery.local_work (hit : Delivery A i x) (q : Core C B W g) (rec : A.Recorded)
    (ne : x ≠ (W i).lo) (short : C.T + ((W i).hi - (W i).lo) + 2 ≤ cap) :
    ∃ job, Verified t (band t false W i) (area A W i) (outside A i) x cap job := by
  obtain ⟨bound,d,H,head,empty⟩ := hit
  have hi := head.label
  have lo := q.forward i hi
  obtain ⟨ord,limit⟩ := q.bounds i hi
  have src : ∀ y ∈ H.F.start, (W i).contains y := fun y hy =>
    (q.toTerrain.source_iff hi (H.F.start_le y hy)).mp (head.start _ hy).1
  have inside : ∀ y ∈ H.F.start, ∀ z, Between (W i).lo y z → (W i).contains z := by
    intro y hy z hz
    have a := src y hy
    unfold Window.contains at a ⊢
    unfold Between at hz
    omega
  have fits : H.F.Fits (W i).lo ((W i).hi - (W i).lo) := by
    refine ⟨ord.trans limit,?_,?_⟩
    · intro y hy
      have a := src y hy
      unfold Window.contains at a
      unfold Nat.dist
      omega
    · intro y hy z hz j hj
      obtain ⟨_,range⟩ := head.range (show Ordinary H.F z from ⟨j,hj⟩)
      exact q.toTerrain.no_start hi (q.toTerrain.range rec range).1 (inside _ hy _ hz)
  have support : ∀ z, H.Off z → z ∈ outside A i := by
    intro z hz
    obtain ⟨np,own,eq,_⟩ := head.outside z hz
    exact outside_mem.mpr ⟨own,np,eq⟩
  let job : Work t.p := {
    Index := ℕ, file := H.F, port := (W i).lo, trim := (W i).hi - (W i).lo,
    stop := x, budget := H.budget, fits := fits, stop_le := bound, separated := ne.symm,
    c := H.c, entry := H.ready, exterior := outside A i,
    last_sub := fun _ hz => support _ (Or.inl hz)
    link_sub := fun j y hy _ hz => support _ (Or.inr ⟨j,y,hy,hz⟩) }
  have safe : ∀ j y, Clock.InRange (H.F.book.tags j) y →
      ¬ (i ≤ y ∧ y ≤ (W i).hi) := by
    intro j y hy
    obtain ⟨_,range⟩ := head.range (show Ordinary H.F y from ⟨j,hy⟩)
    exact q.no_start rec hi range
  refine ⟨job.over,⟨⟨rfl,rfl,?_,?_,?_,?_,?_⟩,?_,rfl⟩⟩
  · intro y hy
    have a := src y hy
    change Between (W i).lo (W i).hi y
    unfold Between
    unfold Window.contains at a
    omega
  · intro y hy
    change H.F.OnRail (W i).lo y at hy
    change y ≠ i ∧ _
    rcases hy with ⟨z,hz,h⟩ | ⟨j,hj⟩
    · have e := inside _ hz _ h
      have b : i < y := lo.trans_le e.1
      exact ⟨b.ne', area_of_start (t.mem_span.mpr ⟨y,b.le,e.2,rfl⟩)⟩
    · obtain ⟨s,range⟩ := head.range (show Ordinary H.F y from ⟨j,hj⟩)
      have yb := (q.toTerrain.range rec range).1.1
      exact ⟨fun e => safe _ _ hj ⟨e.ge,e.le.trans (lo.le.trans ord)⟩,area_of_range range yb⟩
  · intro j y hy
    change Clock.InRange (H.F.book.tags j) y at hy
    change y ∉ Icc (min i (W i).hi) (max i (W i).hi)
    rw [min_eq_left (lo.le.trans ord),max_eq_right (lo.le.trans ord),mem_Icc]
    exact safe _ _ hy
  · intro z hz
    obtain ⟨v,own,rfl⟩ := mem_image.mp hz
    exact ⟨v,area_of_outside own,(outside_mem.mp own).2.1,rfl⟩
  · change H.budget + ((W i).hi - (W i).lo) + 2 ≤ cap
    rw [head.budget]
    exact (Nat.add_le_add_right (Nat.add_le_add_right head.timely _) _).trans short
  · intro j y hy eq
    change y = x at eq
    subst y
    exact empty ⟨j,hy⟩

end LargeTransversals.Upper.Search.Count

end

end

section

noncomputable section

/-!
# Registrations on the original track

A registration is valid in either reading direction. Reflection changes
the coordinates of the band, stop and all ordinary slots, and leaves every
off-track vertex in the same region.
-/

namespace LargeTransversals.Upper.Search.Count
open Finset SimpleGraph Grow Forbid Restore Splice

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} {P : Finset V}
    {σ : ℕ} {t base : Track G P σ} {C : Config t} {A : State C} {rev : Bool}
    {B : Barriers} {W : ℕ → Window} {g i x d cap : ℕ}

theorem Verified.mirror {support ext : Finset V}
    {job : Work (base.reverse.p.map (embed G))}
    (h : Verified base.reverse (band base.reverse false W i) support ext x cap job)
    (hl : i ≤ (W i).hi) (hr : (W i).hi ≤ base.reverse.p.length) :
    Verified base (band base true W i) support ext (base.p.length-x) cap
      (job.mirror (RailFlip.track base).symm) := by
  let f := (RailFlip.track base).symm
  have len : base.reverse.p.length = base.p.length := Walk.length_reverse _
  have length : (base.reverse.p.map (embed G)).length = base.p.length :=
    (Walk.length_map _ _).trans len
  rw [len] at hr
  refine ⟨⟨?_,?_,?_,?_,?_,h.exterior,h.short⟩,?_,h.external⟩
  · rw [Work.mirror_port,h.port,length]
    rfl
  · rw [Work.mirror_stop,h.stop,length]
  · intro y hy
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hy
    have a := h.start _ hk
    change Between (W i).lo (W i).hi k at a
    change Between (base.p.length - (W i).lo) (base.p.length - (W i).hi)
      ((base.reverse.p.map (embed G)).length - k)
    have b := job.file.start_le _ hk
    unfold Between at a ⊢
    omega
  · intro y hy
    obtain ⟨bound,mem⟩ := (job.mirror_onRail f).mp hy
    rw [length] at bound mem
    obtain ⟨ne,inside⟩ := h.rail _ mem
    change base.p.length - y ≠ i at ne
    change y ≠ base.p.length - i ∧ _
    have vert : base.reverse.p.getVert (base.p.length - y) = base.p.getVert y :=
      (RailFlip.reverse base.p).vert _ bound
    rw [vert] at inside
    exact ⟨by omega,inside⟩
  · intro j y hy
    obtain ⟨bound,mem⟩ := (job.file.mirror_range j y).mp hy
    rw [length] at bound mem
    have a := h.slots _ _ mem
    change base.p.length - y ∉ Icc (min i (W i).hi) (max i (W i).hi) at a
    change y ∉ Icc (min (base.p.length-i) (base.p.length-(W i).hi))
      (max (base.p.length-i) (base.p.length-(W i).hi))
    rw [mem_Icc] at a ⊢
    omega
  · intro j y hy
    obtain ⟨_,mem⟩ := (job.file.mirror_range j y).mp hy
    have ne := h.clear _ _ mem
    have lim := job.stop_le
    rw [Work.mirror_stop]
    omega

theorem Delivery.verified (hit : Delivery A i x) (q : Core C B W g) (rec : A.Recorded)
    (eq : t = if rev then base.reverse else base)
    (ne : x ≠ (W i).lo) (short : C.T + ((W i).hi - (W i).lo) + 2 ≤ cap) :
    ∃ job, Verified base (band base rev W i) (area A W i) (outside A i)
      (Pattern.flip rev base.p.length x) cap job := by
  obtain ⟨job,h⟩ := hit.local_work q rec ne short
  cases rev with
  | false =>
    change t = base at eq
    subst t
    exact ⟨job,h⟩
  | true =>
    change t = base.reverse at eq
    subst t
    obtain ⟨_,_,_,a,_⟩ := hit
    exact ⟨_,h.mirror ((q.forward _ a.label).le.trans (q.bounds _ a.label).1)
      (q.bounds _ a.label).2⟩

/-- No first-arrival hypothesis is needed for a future parent connection. -/
theorem contact_registered (q : Core C B W g) (rec : A.Recorded)
    (eq : t = if rev then base.reverse else base)
    (hc : A.Contact i d x) (hd : d < C.T) (ne : x ≠ (W i).lo)
    (short : C.T + ((W i).hi - (W i).lo) + 2 ≤ cap) :
    ∃ job, Inherit.Registered base (band base rev W i) (area A W i)
      (Pattern.flip rev base.p.length x) cap job := by
  obtain ⟨job,ok⟩ := (contact_delivery q.toTerrain rec hc hd).verified q rec eq ne short
  exact ⟨job,ok.toRegistered⟩

theorem First.registered (he : First A B (i,x)) (q : Core C B W g) (rec : A.Recorded)
    (eq : t = if rev then base.reverse else base)
    (ne : x ≠ (W i).lo) (short : C.T + ((W i).hi - (W i).lo) + 2 ≤ cap) :
    ∃ job, Verified base (band base rev W i) (area A W i) (outside A i)
      (Pattern.flip rev base.p.length x) cap job :=
  (he.delivery q.toTerrain rec).verified q rec eq ne short

end LargeTransversals.Upper.Search.Count

end

end
