module

public import LPTLCT.Upper.Search.SpliceArc

@[expose] public section

section

/-!
# Obligations before replaying earlier connections

The list is in replay order. The separation test is directed: the stop
of a later job is not a point at which its own slot must remain sound.
Only positive markers are jobs. Marker zero is the protected closure.
-/

namespace LargeTransversals.Upper.Search.Restore

open SimpleGraph Finset Splice

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} {P : Finset V} {σ : ℕ}
    {a : V ⊕ ℕ}

abbrev Batch (t : Track G P σ) := List (ℕ × Work (t.p.map (embed G)))

namespace Batch

variable (t : Track G P σ)

abbrev Job := ℕ × Work (t.p.map (embed G))

def cost (j : Job t) := j.2.budget + j.2.trim + 2

/-- The ordinary slots need only be sound. In particular they can have
disappeared entirely. The issuing interval itself must be intact. -/
structure Ready (p : (Over G).Walk a a) (j : Job t) : Prop where
  pos : 0 < j.1
  real : ∀ z ∈ j.2.exterior, ∃ v : V, z = .inl v
  outside : ∀ z ∈ j.2.exterior, z ∉ (t.p.map (embed G)).support
  left : s((t.p.map (embed G)).getVert j.2.port,.inr j.1) ∈ p.edges
  right : s((t.p.map (embed G)).getVert j.2.stop,.inr j.1) ∈ p.edges
  start : ∀ x ∈ j.2.file.start, Intact (t.p.map (embed G)) p (min j.2.port x) (max j.2.port x)
  sound : ∀ i x, Clock.InRange (j.2.file.book.tags i) x → Sound (t.p.map (embed G)) p x
  clear : Disjoint j.2.exterior p.support.toFinset

/-- A preceding job cannot use an issuing position, an ordinary slot or
an exterior vertex of a subsequent one. -/
structure Apart (j k : Job t) : Prop where
  ne : j.1 ≠ k.1
  disjoint : Disjoint j.2.exterior k.2.exterior
  rail : ∀ i, (j.2.file.OnRail j.2.port i ∨ i = j.2.stop) → ¬ k.2.file.OnRail k.2.port i

/-- A provisional circuit whose surplus exceeds all remaining charges. -/
structure Valid (jobs : Batch t) (p : (Over G).Walk a a) : Prop where
  cycle : p.IsCycle
  distinct : t.x ≠ t.y
  left : s(.inl t.x, .inr 0) ∈ p.edges
  right : s(.inl t.y, .inr 0) ∈ p.edges
  markers : ∀ m : ℕ, .inr m ∈ p.support → m = 0 ∨ ∃ j ∈ jobs, m = j.1
  apart : jobs.Pairwise (Apart t)
  ready : ∀ j ∈ jobs, Ready t p j
  long : t.p.length + σ + 2 + (jobs.map (cost t)).sum < p.length

/-- Endgame exclusion for the whole list at one orientation of the track. -/
def Exclusion : Prop :=
  ∀ {jobs : Batch t} {z : V ⊕ ℕ} {p : (Over G).Walk z z}, Valid t jobs p → False

end Batch
end LargeTransversals.Upper.Search.Restore

end

section

/-!
# Reversing stored histories

Reindexing the rail does not reverse any cable. It swaps the two witnesses
for a transmission, retaining the same departure time and physical charge.
-/

namespace LargeTransversals.Upper.Search.Restore

open SimpleGraph Finset Clock

variable {I V : Type*} [DecidableEq V] {G : SimpleGraph V} {u w u' w' v v' : V}
    {r : G.Walk u w} {r' : G.Walk u' w'}
    {x y d charge budget trim port : ℕ}

namespace Cable

def mirrorTo (c : Cable r v) (f : RailFlip r r') (eq : v = v') : Cable r' v' where
  pivot := r.length - c.pivot
  path := c.path.copy (f.vert _ c.bound).symm eq
  bound := by rw [f.length]; exact Nat.sub_le _ _
  exterior := by
    constructor
    · rw [Walk.isPath_copy]
      exact c.exterior.1
    · intro z hz hr
      rw [Walk.support_copy] at hz
      rw [List.mem_toFinset,f.support] at hr
      rw [f.vert _ c.bound,← eq]
      exact c.exterior.2 z hz (List.mem_toFinset.mpr hr)
  positive := by rw [Walk.length_copy]; exact c.positive

@[simp] theorem mirrorTo_pivot (c : Cable r v) (f : RailFlip r r') (eq : v = v') :
    (c.mirrorTo f eq).pivot = r.length - c.pivot := rfl

@[simp] theorem mirrorTo_length (c : Cable r v) (f : RailFlip r r') (eq : v = v') :
    (c.mirrorTo f eq).path.length = c.path.length := by
  simp only [mirrorTo,Walk.length_copy]

@[simp] theorem mirrorTo_support (c : Cable r v) (f : RailFlip r r') (eq : v = v') :
    (c.mirrorTo f eq).path.support = c.path.support := by
  simp only [mirrorTo,Walk.support_copy]

@[simp] theorem mirrorTo_inside (c : Cable r v) (f : RailFlip r r') (eq : v = v') :
    (c.mirrorTo f eq).inside = c.inside := by
  ext z
  rw [mem_inside,mirrorTo_support,mirrorTo_pivot,f.vert _ c.bound,← eq,mem_inside]

end Cable

namespace File

variable (F : File I r)

def mirrorBook : Book I where
  tags i := reflected r.length (F.book.tags i)
  time x := F.book.time (r.length - x)
  send x := F.book.send (r.length - x)
  live := F.book.live
  apart := by
    intro i j ne x hi hj
    exact F.book.apart i j ne _ ((reflected.range (F.tag_le i)).mp hi).2
      ((reflected.range (F.tag_le j)).mp hj).2

theorem mirror_tag (i : I) (x : ℕ) : x ∈ F.mirrorBook.tags i ↔
    x ≤ r.length ∧ r.length - x ∈ F.book.tags i :=
  reflected.mem (F.tag_le i)

theorem mirror_range (i : I) (x : ℕ) : InRange (F.mirrorBook.tags i) x ↔
    x ≤ r.length ∧ InRange (F.book.tags i) (r.length - x) :=
  reflected.range (F.tag_le i)

theorem mirror_ticket {i : I} (tag : F.book.Ticket i x charge budget) (hx : x ≤ r.length) :
    F.mirrorBook.Ticket i (r.length-x) charge budget := by
  refine ⟨tag.positive,?_,?_,?_⟩
  · change F.book.send (r.length - (r.length-x)) + charge ≤ budget
    rw [Nat.sub_sub_self hx]
    exact tag.arrive
  · intro ht
    have mem := ((F.mirror_tag i _).mp ht).2
    change F.book.time (r.length - (r.length-x)) ≤ F.book.send (r.length - (r.length-x))
    rw [Nat.sub_sub_self hx] at mem ⊢
    exact tag.tagged mem
  · change Ready _ _ _ (F.book.send (r.length - (r.length-x)))
    rw [Nat.sub_sub_self hx]
    exact reflected.ready (F.tag_le i) tag.ready

def mirrorLink (f : RailFlip r r') (i : I) (y : ℕ) (hy : y ∈ F.mirrorBook.tags i) :
    Cable r' (r'.getVert y) :=
  (F.link i _ ((F.mirror_tag i y).mp hy).2).mirrorTo f
    (f.atPos ((F.mirror_tag i y).mp hy).1).symm

def mirror (f : RailFlip r r') : File I r' where
  book := F.mirrorBook
  start := reflected r.length F.start
  horizon := F.horizon
  start_le := fun _ hx => ((reflected.mem F.start_le).mp hx).1.trans f.length.ge
  tag_le := fun i _ hy => ((F.mirror_tag i _).mp hy).1.trans f.length.ge
  early := fun i y hy => F.early _ _ ((F.mirror_tag i y).mp hy).2
  link := F.mirrorLink f
  rule := by
    intro i y hy
    dsimp only [mirrorLink]
    rw [Cable.mirrorTo_length, Cable.mirrorTo_pivot]
    have hy' := ((F.mirror_tag i y).mp hy).2
    rcases F.rule i _ hy' with ⟨h,h'⟩ | ⟨j,h,h'⟩
    · exact Or.inl ⟨reflected.intro _ h,h'⟩
    · exact Or.inr ⟨j,reflected.intro _ h,F.mirror_ticket h' (F.link i _ hy').bound⟩
  separate := by
    intro i y hy j z hz ne
    unfold mirrorLink at ne ⊢
    rw [Cable.mirrorTo_inside,Cable.mirrorTo_inside]
    rw [Cable.mirrorTo_pivot,Cable.mirrorTo_pivot] at ne
    exact F.separate _ _ _ _ _ _ (fun h => ne (congrArg (r.length - ·) h))

@[simp] theorem mirror_start (f : RailFlip r r') :
    (F.mirror f).start = reflected r.length F.start := rfl

@[simp] theorem mirror_book (f : RailFlip r r') :
    (F.mirror f).book = F.mirrorBook := rfl

@[simp] theorem mirror_horizon (f : RailFlip r r') :
    (F.mirror f).horizon = F.horizon := rfl

variable {F}

theorem Fits.mirror (fit : F.Fits port trim) (f : RailFlip r r') :
    (F.mirror f).Fits (r.length - port) trim := by
  have pn := fit.port_le
  refine ⟨by rw [f.length]; exact Nat.sub_le _ _,?_,?_⟩
  · intro x hx
    obtain ⟨xn,hx'⟩ := (reflected.mem F.start_le).mp hx
    have dist := fit.short _ hx'
    unfold Nat.dist at dist ⊢
    omega
  · intro x hx j sub i inside
    obtain ⟨xn,hx'⟩ := (reflected.mem F.start_le).mp hx
    obtain ⟨jn,inside'⟩ := (F.mirror_range i _).mp inside
    exact fit.separate _ hx' _ (by unfold Between at sub ⊢; omega) i inside'

theorem Entry.mirrorTo {c : Cable r v} (ent : F.Entry c budget) (f : RailFlip r r')
    (eq : v = v') : (F.mirror f).Entry (c.mirrorTo f eq) budget := by
  constructor
  · rw [Cable.mirrorTo_length, Cable.mirrorTo_pivot]
    rcases ent.source with ⟨hx,hl⟩ | ⟨i,tag⟩
    · exact Or.inl ⟨reflected.intro _ hx,hl⟩
    · exact Or.inr ⟨i,F.mirror_ticket tag c.bound⟩
  · intro i y hy ne
    change Disjoint _ (F.mirrorLink f i y hy).inside
    change (c.mirrorTo f eq).pivot ≠ (F.mirrorLink f i y hy).pivot at ne
    unfold mirrorLink at ne ⊢
    rw [Cable.mirrorTo_inside,Cable.mirrorTo_inside]
    rw [Cable.mirrorTo_pivot,Cable.mirrorTo_pivot] at ne
    exact ent.separate _ _ _ (fun h => ne (congrArg (r.length - ·) h))

theorem mirror_onRail (f : RailFlip r r') (pn : port ≤ r.length) :
    (F.mirror f).OnRail (r.length - port) x ↔
      x ≤ r.length ∧ F.OnRail port (r.length-x) := by
  constructor
  · rintro (⟨a,ha,h⟩ | ⟨i,h⟩)
    · obtain ⟨an,ha'⟩ := (reflected.mem F.start_le).mp ha
      unfold Between at h
      exact ⟨by omega,Or.inl ⟨_,ha',by unfold Between; omega⟩⟩
    · obtain ⟨xn,h'⟩ := (F.mirror_range i x).mp h
      exact ⟨xn,Or.inr ⟨i,h'⟩⟩
  · rintro ⟨xn,⟨a,ha,h⟩ | ⟨i,h⟩⟩
    · have an := F.start_le a ha
      exact Or.inl ⟨_,reflected.intro _ ha,by unfold Between at h ⊢; omega⟩
    · exact Or.inr ⟨i,(F.mirror_range i x).mpr ⟨xn,h⟩⟩

end File

namespace Work

def mirror (W : Work r) (f : RailFlip r r') : Work r' where
  Index := W.Index
  file := W.file.mirror f
  port := r.length - W.port
  trim := W.trim
  stop := r.length - W.stop
  budget := W.budget
  fits := W.fits.mirror f
  stop_le := by rw [f.length]; exact Nat.sub_le _ _
  separated := by
    have p := W.fits.port_le
    have s := W.stop_le
    have ne := W.separated
    omega
  c := W.c.mirrorTo f (f.vert _ W.stop_le).symm
  entry := W.entry.mirrorTo f _
  exterior := W.exterior
  last_sub := by rw [Cable.mirrorTo_inside]; exact W.last_sub
  link_sub := by
    intro i y hy
    change (W.file.mirrorLink f i y hy).inside ⊆ W.exterior
    unfold File.mirrorLink
    rw [Cable.mirrorTo_inside]
    exact W.link_sub _ _ _

abbrev reverse (W : Work r) : Work r.reverse := W.mirror (.reverse r)

variable (W : Work r) (f : RailFlip r r')

@[simp] theorem mirror_file : (W.mirror f).file = W.file.mirror f := rfl
@[simp] theorem mirror_port : (W.mirror f).port = r.length - W.port := rfl
@[simp] theorem mirror_stop : (W.mirror f).stop = r.length - W.stop := rfl
@[simp] theorem mirror_trim : (W.mirror f).trim = W.trim := rfl
@[simp] theorem mirror_budget : (W.mirror f).budget = W.budget := rfl
@[simp] theorem mirror_exterior : (W.mirror f).exterior = W.exterior := rfl

theorem mirror_onRail :
    (W.mirror f).file.OnRail (W.mirror f).port x ↔
      x ≤ r.length ∧ W.file.OnRail W.port (r.length-x) :=
  File.mirror_onRail f W.fits.port_le

end Work
end LargeTransversals.Upper.Search.Restore

end

section

/-!
# Resolving all older provisional connections

A job can be run after all preceding jobs. Its marker is still present,
its off-rail interiors are unused, its issuing edges are intact, and every
position of every required slot is sound. The last property alone permits
a whole range to have disappeared. The final protected marker is then
opened to compare with the original track.
-/

namespace LargeTransversals.Upper.Search.Restore.Batch

open SimpleGraph Finset Splice

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} {P : Finset V} {σ : ℕ}
    {t : Track G P σ} {a b : V ⊕ ℕ} {p : (Over G).Walk a a} {q : (Over G).Walk b b}
    {jobs : Batch t} {j k : Job t}

theorem marker_off (t : Track G P σ) (m : ℕ) :
    .inr m ∉ (t.p.map (embed G)).support := by
  intro hm
  rw [Walk.support_map, List.mem_map] at hm
  obtain ⟨x,_,e⟩ := hm
  exact Sum.inl_ne_inr e

theorem marker_ne (t : Track G P σ) (m i : ℕ) :
    .inr m ≠ (t.p.map (embed G)).getVert i :=
  fun h => marker_off t m (h.symm ▸ Walk.getVert_mem_support _ _)

theorem Ready.clean (ready : Ready t p j) (hp : p.IsCycle)
    (long : j.2.budget + j.2.trim + 4 ≤ p.length) :
    j.2.Clean (.inr j.1) p :=
  ⟨hp, long, marker_off _ _, ready.left, ready.right, ready.start,
    j.2.file.slots_of_sound p ready.sound, ready.clear⟩

/-- One reversal never introduces a marker and removes its own. -/
theorem Ready.marker_subset (ready : Ready t p j)
    (step : j.2.Result (.inr j.1) p q) {m : ℕ} (hm : .inr m ∈ q.support) :
    .inr m ∈ p.support ∧ m ≠ j.1 := by
  refine ⟨?_,fun e => step.removed (e ▸ hm)⟩
  rcases step.support _ hm with h | h | ⟨i,_,e⟩
  · exact h
  · obtain ⟨v,hv⟩ := ready.real _ h
    contradiction
  · exact (marker_ne t m i e.symm).elim

/-- The hypotheses for any remaining job pass through a previous
reversal. No disjointness of the two terminal positions is needed. -/
theorem Ready.follow (ready : Ready t p k) (apart : Apart t j k)
    (step : j.2.Result (.inr j.1) p q) : Ready t q k := by
  refine ⟨ready.pos,ready.real,ready.outside,?_,?_,?_,?_,?_⟩
  · exact step.keep_formal ready.left (marker_ne t j.1 _)
      (fun h => apart.ne (Sum.inr.inj h)) (marker_off t k.1)
  · exact step.keep_formal ready.right (marker_ne t j.1 _)
      (fun h => apart.ne (Sum.inr.inj h)) (marker_off t k.1)
  · intro x hx i li ih
    have bounded := ih.trans_le (max_le k.2.fits.port_le (k.2.file.start_le x hx))
    refine step.keep_edge (t.hp.map (embed_injective G)) (marker_off _ _) bounded
      (ready.start x hx i li ih) (Or.inl ?_)
    exact fun h => apart.rail i (Or.inl h) (Or.inl ⟨x,hx,li,ih.le⟩)
  · intro i x hx
    have rail : k.2.file.OnRail k.2.port x := Or.inr ⟨i,hx⟩
    exact step.sound x (k.2.fits.rail_bound rail)
      (fun h => apart.rail x (Or.inl h) rail)
      (fun e => apart.rail x (Or.inr e) rail) (ready.sound i x hx)
  · apply Finset.disjoint_left.mpr
    intro z hz hz'
    rcases step.support z (List.mem_toFinset.mp hz') with h | h | ⟨i,_,e⟩
    · exact Finset.disjoint_left.mp ready.clear hz (List.mem_toFinset.mpr h)
    · exact Finset.disjoint_left.mp apart.disjoint h hz
    · exact ready.outside z hz (e ▸ Walk.getVert_mem_support _ _)

/-- The strict length surplus covers the head job and remains strict for
the tail. The protected edge and every later formal edge are retained. -/
theorem Valid.pop (res : Work.Resolution (t.p.map (embed G)))
    (good : Valid t (j :: jobs) p) :
    ∃ (z : V ⊕ ℕ) (q : (Over G).Walk z z), Valid t jobs q := by
  have ready := good.ready j List.mem_cons_self
  have long := good.long
  rw [List.map_cons, List.sum_cons, cost] at long
  obtain ⟨b,q,step⟩ := res j.2 (t.hp.map (embed_injective G))
    (ready.clean good.cycle (by omega))
  have ap := List.pairwise_cons.mp good.apart
  have nz : (Sum.inr j.1 : V ⊕ ℕ) ≠ .inr 0 :=
    fun h => (Nat.ne_of_gt ready.pos) (Sum.inr.inj h)
  refine ⟨b,q,step.cycle,good.distinct,
    step.keep_formal good.left (by simp) nz (marker_off t 0),
    step.keep_formal good.right (by simp) nz (marker_off t 0),
    ?_, ap.2, ?_, ?_⟩
  · intro m hm
    obtain ⟨old,ne⟩ := ready.marker_subset step hm
    rcases good.markers m old with h | ⟨k,hk,h⟩
    · exact Or.inl h
    · rcases List.mem_cons.mp hk with rfl | hk'
      · exact (ne h).elim
      · exact Or.inr ⟨k,hk',h⟩
  · exact fun k hk => (good.ready k (List.mem_cons_of_mem j hk)).follow (ap.1 k hk) step
  · have length := step.length
    omega

/-- After all prescribed connections are realized the protected edge
gives a path with the original ends exceeding the deficit bound. -/
theorem exclude (res : Work.Resolution (t.p.map (embed G)))
    (good : Valid t jobs p) : False := by
  induction jobs generalizing a with
  | nil =>
    have free : ∀ m : ℕ, .inr m ∈ p.support → m = 0 := by
      intro m hm
      exact (good.markers m hm).resolve_right (fun ⟨_,hj,_⟩ => List.not_mem_nil hj)
    have bound := track_bound good.distinct good.cycle good.left good.right free
    have long := good.long
    simp only [List.map_nil, List.sum_nil, Nat.add_zero] at long
    exact (Nat.not_lt_of_ge bound) long
  | cons j jobs ih =>
    obtain ⟨b,q,ok⟩ := good.pop res
    exact ih ok

theorem exclusion (res : Work.Resolution (t.p.map (embed G))) : Exclusion t :=
  fun h => exclude res h

end LargeTransversals.Upper.Search.Restore.Batch

end
