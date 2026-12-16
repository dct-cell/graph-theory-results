module

public import LPTLCT.Upper.Search.ClockBracketDefs

@[expose] public section

section

/-!
# Resolving one cable when the chosen part of the rail is intact

We use the endpoint turn on the open path. The certificates below
also remember the actual retained edges and the effect on incidences,
which are needed for the next generation.
-/

namespace LargeTransversals.Upper.Search.Restore

open SimpleGraph Finset

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} {u w a v y : V}
    {r : G.Walk u w} {x z j i : ℕ}

theorem Cable.external {c : Cable r v} {p : G.Walk a v}
    (clear : Disjoint c.inside p.support.toFinset) :
    Exterior p.support.toFinset c.path := by
  refine ⟨c.exterior.1,?_⟩
  intro y hy hy'
  by_contra! bad
  exact disjoint_left.mp clear ((c.mem_inside _).mpr ⟨hy,bad⟩) hy'

/-- The two occupied boundary positions and all cable vertices are
explicitly marked. No other site loses an incidence. -/
structure Step (r : G.Walk u w) (p : G.Walk a v) (c : Cable r v) (z : ℕ)
    (q : G.Walk a (r.getVert z)) : Prop where
  simple : q.IsPath
  length : p.length ≤ q.length + Nat.dist c.pivot z
  keep : ∀ e ∈ p.edges,
    (∀ i, Cross c.pivot z i → edge r i ≠ e) → e ∈ q.edges
  cable : c.path.edges ⊆ q.edges
  support : ∀ y ∈ q.support, y ∈ p.support ∨ y ∈ c.path.support ∨
    ∃ j, Between c.pivot z j ∧ r.getVert j = y
  sound : ∀ j, j ≤ r.length → r.getVert j ∉ c.path.support →
    r.getVert j ≠ r.getVert z → Sound r p j → Sound r q j

section

variable {s b d : V} {l : G.Walk a s} {g : G.Walk s b} {t : G.Walk b v}
    {c : G.Walk s v}

/-- The concrete turned path; retaining its decomposition allows us to
replay the same choice on another open path. -/
def rotateEnd (l : G.Walk a s) (c : G.Walk s v) (t : G.Walk b v) : G.Walk a b :=
  (l.append c).append t.reverse

theorem rotateEnd_simple (hp : ((l.append g).append t).IsPath) (ne : s ≠ b)
    (hc : Exterior ((l.append g).append t).support.toFinset c) :
    (rotateEnd l c t).IsPath := by
  have dis := sides_disjoint hp ne
  have ac : (l.append c).IsPath := by
    apply join_path hp.of_append_left.of_append_left hc.1
    intro x hx hx'
    have mem := Walk.support_subset_support_append_left (l.append g) t
      (Walk.support_subset_support_append_left l g hx)
    exact (hc.2 x hx' (List.mem_toFinset.mpr mem)).resolve_right
      (fun eq => dis hx (eq.symm ▸ t.end_mem_support))
  apply join_path ac hp.of_append_right.reverse
  intro x hx hx'
  rw [Walk.support_reverse,List.mem_reverse] at hx'
  rcases (Walk.mem_support_append_iff _ _).mp hx with h | h
  · exact (dis h hx').elim
  · have mem := Walk.support_subset_support_append_right (l.append g) t hx'
    exact (hc.2 x h (List.mem_toFinset.mpr mem)).resolve_left
      (fun eq => dis (eq.symm ▸ l.end_mem_support) hx')

omit [DecidableEq V] in
theorem rotateEnd_vertices (l : G.Walk a s) (c : G.Walk s v) (t : G.Walk b v) :
    y ∈ (rotateEnd l c t).support ↔ y ∈ l.support ∨ y ∈ c.support ∨ y ∈ t.support := by
  simp only [rotateEnd,Walk.mem_support_append_iff,Walk.support_reverse,List.mem_reverse,or_assoc]

omit [DecidableEq V] in
theorem rotateEnd_edges (l : G.Walk a s) (c : G.Walk s v) (t : G.Walk b v) (e : Sym2 V) :
    e ∈ (rotateEnd l c t).edges ↔ e ∈ l.edges ∨ e ∈ c.edges ∨ e ∈ t.edges := by
  simp only [rotateEnd,Walk.edges_append,Walk.edges_reverse,List.mem_append,List.mem_reverse,
    or_assoc]

omit [DecidableEq V] in
theorem rotateEnd_outside (hp : ((l.append g).append t).IsPath)
    (hy : y ∈ (rotateEnd l c t).support) (hc : y ∉ c.support) (hb : y ≠ b) :
    y ∈ ((l.append g).append t).support ∧ y ∉ g.support := by
  rw [rotateEnd_vertices] at hy
  simp only [Walk.mem_support_append_iff]
  rcases hy with hl | h | ht
  · exact ⟨Or.inl (Or.inl hl),fun h => hc ((join_unique hp.of_append_left hl h).symm ▸
      c.start_mem_support)⟩
  · exact (hc h).elim
  · exact ⟨Or.inr ht,fun h => hb (join_unique hp
      (Walk.support_subset_support_append_right _ _ h) ht)⟩

end

theorem step_turn {c : Cable r v}
    {g : G.Walk (r.getVert c.pivot) (r.getVert z)}
    {l : G.Walk a (r.getVert c.pivot)} {t : G.Walk (r.getVert z) v}
    (hr : r.IsPath) (arcg : Arc r c.pivot z g) (ne : c.pivot ≠ z)
    (hp : ((l.append g).append t).IsPath)
    (clear : Disjoint c.inside ((l.append g).append t).support.toFinset) :
    Step r ((l.append g).append t) c z (rotateEnd l c.path t) := by
  have nz : r.getVert c.pivot ≠ r.getVert z :=
    fun eq => ne (hr.getVert_injOn c.bound arcg.finish eq)
  refine ⟨rotateEnd_simple hp nz (Cable.external clear),?_,?_,?_,?_,?_⟩
  · simp only [rotateEnd,Walk.length_append,Walk.length_reverse,arcg.length]
    omega
  · intro e he out
    rw [rotateEnd_edges]
    simp only [Walk.edges_append,List.mem_append] at he
    rcases he with (h | h) | h
    · exact Or.inl h
    · obtain ⟨i,hi,eq⟩ := (arcg.edges _).mp h
      exact (out i hi eq).elim
    · exact Or.inr (Or.inr h)
  · intro e he
    exact (rotateEnd_edges _ _ _ _).mpr (Or.inr (Or.inl he))
  · intro y hy
    rw [rotateEnd_vertices] at hy
    simp only [Walk.mem_support_append_iff]
    tauto
  · intro j _ hc hz old hy i hi near
    obtain ⟨mem,off⟩ := rotateEnd_outside hp hy hc hz
    have he := old mem i hi near
    simp only [Walk.edges_append,List.mem_append] at he
    rw [rotateEnd_edges]
    rcases he with (h | h) | h
    · exact Or.inl h
    · rcases near with rfl | rfl
      · exact (off (g.fst_mem_support_of_mem_edges h)).elim
      · exact (off (g.snd_mem_support_of_mem_edges h)).elim
    · exact Or.inr (Or.inr h)

end LargeTransversals.Upper.Search.Restore

end

section

/-!
# Restoring a missing position or a missing initial gap

If the pivot already has a tag, the gap is a single vertex. An initial
untagged pivot can instead restore the rail up to a chosen guard. The very
same insertion handles both cases, without charging the inserted interval
as a deletion.
-/

namespace LargeTransversals.Upper.Search.Restore

open SimpleGraph Finset

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} {u w a v : V}
    {r : G.Walk u w} {z : ℕ}

def reinsert (p : G.Walk a v) (c : Cable r v)
    (g : G.Walk (r.getVert c.pivot) (r.getVert z)) : G.Walk a (r.getVert z) :=
  (p.append c.path.reverse).append g

theorem step_insert {p : G.Walk a v} {c : Cable r v}
    {g : G.Walk (r.getVert c.pivot) (r.getVert z)}
    (hr : r.IsPath) (arcg : Arc r c.pivot z g) (hp : p.IsPath)
    (clear : Disjoint c.inside p.support.toFinset)
    (off : Absent r p (min c.pivot z) (max c.pivot z)) :
    Step r p c z (reinsert p c g) := by
  have hg := arcg.absent off
  have dis := Cable.external clear
  have cat : (p.append c.path.reverse).IsPath := by
    apply join_path hp c.exterior.1.reverse
    intro y hy hy'
    rw [Walk.support_reverse,List.mem_reverse] at hy'
    exact (dis.2 y hy' (List.mem_toFinset.mpr hy)).resolve_left
      (fun e => hg g.start_mem_support (e ▸ hy))
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · apply join_path cat arcg.simple
    intro y hy gy
    rcases (Walk.mem_support_append_iff _ _).mp hy with py | cy
    · exact (hg gy py).elim
    · rw [Walk.support_reverse,List.mem_reverse] at cy
      exact (c.exterior.2 y cy (List.mem_toFinset.mpr (arcg.support gy))).resolve_right
        (fun e => hg (e ▸ gy) p.end_mem_support)
  · simp only [reinsert,Walk.length_append,Walk.length_reverse]
    omega
  · intro e he _
    simp only [reinsert,Walk.edges_append,List.mem_append]
    exact Or.inl (Or.inl he)
  · intro e he
    simp only [reinsert,Walk.edges_append,List.mem_append,Walk.edges_reverse,List.mem_reverse]
    exact Or.inl (Or.inr he)
  · intro y hy
    simp only [reinsert,Walk.mem_support_append_iff,Walk.support_reverse,List.mem_reverse] at hy
    rcases hy with (h | h) | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr ((arcg.vertices _).mp h))
  · intro j hj hc hz old hy i hi near
    simp only [reinsert,Walk.mem_support_append_iff,Walk.support_reverse,List.mem_reverse] at hy
    simp only [reinsert,Walk.edges_append,List.mem_append]
    rcases hy with (h | h) | h
    · exact Or.inl (Or.inl (old h i hi near))
    · exact (hc h).elim
    · have hjx : j ≠ c.pivot := fun e => hc (e.symm ▸ c.path.start_mem_support)
      have hjz : j ≠ z := fun e => hz (congrArg r.getVert e)
      have between := (arcg.mem_iff hr hj).mp h
      unfold Between at between
      exact Or.inr ((arcg.edge_iff hr hi).mpr (by unfold Cross; omega))

end LargeTransversals.Upper.Search.Restore

end

section

/-!
# The last step at an issuing position

The issuing interval remains intact throughout the resolution. Viewed
from its free end the piece to be trimmed is necessarily a prefix.
-/

namespace LargeTransversals.Upper.Search.Restore.File

open SimpleGraph Finset Clock

variable {I V : Type*} [DecidableEq V] {G : SimpleGraph V} {u w v : V}
    {r : G.Walk u w} {port trim budget x z : ℕ} {F : File I r}
    {c : Cable r v} {p : G.Walk (r.getVert port) v}

theorem used_of_cross {i : ℕ} (hx : x ≤ r.length) (hz : z ≤ r.length)
    (atSite : ∀ j, Between x z j → F.OnRail port j) (cross : Cross x z i) :
    F.UsedEdge port (edge r i) := by
  unfold Cross at cross
  exact ⟨i,by omega,rfl,atSite i (by unfold Between; omega),
    atSite (i+1) (by unfold Between; omega)⟩

theorem used_of_arc {g : G.Walk (r.getVert x) (r.getVert z)} (ga : Arc r x z g)
    (atSite : ∀ j, Between x z j → F.OnRail port j) {e : Sym2 V} (he : e ∈ g.edges) :
    F.UsedEdge port e := by
  obtain ⟨i,hi,rfl⟩ := (ga.edges _).mp he
  exact used_of_cross ga.start ga.finish atSite hi

/-- An additional time bound pays for the recursive call. The weaker
horizon bound in `Result` is independent of the initial temporary gap. -/
structure Closed (F : File I r) (port trim budget : ℕ) (c : Cable r v)
    (p : G.Walk (r.getVert port) v) (sites : Finset V)
    {z : V} (q : G.Walk z z) : Prop extends F.Result port trim budget c p sites q where
  charged : sites.card ≤ 3*budget + 2

theorem close_at_start {g : G.Walk (r.getVert port) (r.getVert c.pivot)}
    {t : G.Walk (r.getVert c.pivot) v}
    (fit : F.Fits port trim) (first : c.pivot ∈ F.start)
    (paid : c.path.length ≤ budget) (ga : Arc r port c.pivot g)
    (hp : (g.append t).IsPath) (lg : budget + trim + 2 ≤ (g.append t).length)
    (clear : Disjoint c.inside (g.append t).support.toFinset) :
    F.Closed port trim budget c (g.append t)
      (insert (r.getVert port) c.path.support.toFinset) (t.append c.path.reverse) := by
  have small := fit.short _ first
  have size : (insert (r.getVert port) c.path.support.toFinset).card ≤ c.path.length + 2 := by
    have h := Finset.card_insert_le (r.getVert port) c.path.support.toFinset
    rw [path_card c.exterior.1] at h
    exact h
  have uses : ∀ j, Between port c.pivot j → F.OnRail port j :=
    fun _ hj => Or.inl ⟨_,first,hj⟩
  refine ⟨⟨?_,?_,by omega,?_,?_,?_,?_,?_⟩,by omega⟩
  · apply close_cycle hp.of_append_right c.exterior.1.reverse
    · rw [Walk.length_append,ga.length] at lg
      exact Or.inl (by omega)
    · intro y hy hc
      rw [Walk.support_reverse,List.mem_reverse] at hc
      exact (Cable.external clear).2 _ hc
        (List.mem_toFinset.mpr (Walk.support_subset_support_append_right _ _ hy))
  · rw [Walk.length_append,ga.length,Walk.length_append,Walk.length_reverse]
    omega
  · intro y hy
    rw [mem_insert,List.mem_toFinset] at hy
    rcases hy with rfl | h
    · exact Or.inr (Or.inl ⟨_,uses _ (by unfold Between; omega),rfl⟩)
    · exact Or.inl h
  · intro e he notUsed
    simp only [Walk.edges_append,List.mem_append] at he ⊢
    exact Or.inl (he.resolve_left fun h => notUsed (used_of_arc ga uses h))
  · intro e he _
    simp only [Walk.edges_append,Walk.edges_reverse,List.mem_append,List.mem_reverse]
    exact Or.inr he
  · intro j _ hj old hmem i hi near
    have hc : r.getVert j ∉ c.path.support := fun h =>
      hj (mem_insert_of_mem (List.mem_toFinset.mpr h))
    rw [Walk.mem_support_append_iff,Walk.support_reverse,List.mem_reverse] at hmem
    have ht := hmem.resolve_right hc
    have he := old (Walk.support_subset_support_append_right _ _ ht) i hi near
    simp only [Walk.edges_append,List.mem_append] at he ⊢
    refine Or.inl (he.resolve_left ?_)
    intro hg
    have hjg : r.getVert j ∈ g.support := by
      rcases near with rfl | rfl
      · exact g.fst_mem_support_of_mem_edges hg
      · exact g.snd_mem_support_of_mem_edges hg
    exact hc ((join_unique hp hjg ht).symm ▸ c.path.start_mem_support)
  · intro y hy
    rw [Walk.mem_support_append_iff,Walk.support_reverse,List.mem_reverse] at hy
    rcases hy with h | h
    · exact Or.inl (Walk.support_subset_support_append_right _ _ h)
    · exact Or.inr (Or.inl (mem_insert_of_mem (List.mem_toFinset.mpr h)))

end LargeTransversals.Upper.Search.Restore.File

end

section

/-!
# Counting sites without charging the whole issuing interval

Only the fixed port and the actual issuing position are used at the last
trim. This sharper localization is needed for an older conflict in the
same sector.
-/

namespace LargeTransversals.Upper.Search.Restore.File

open SimpleGraph Finset Clock

variable {I V : Type*} [DecidableEq V] {G : SimpleGraph V} {u w v : V}
    {r : G.Walk u w} {port trim budget : ℕ} {F : File I r}
    {c : Cable r v}

def Position (F : File I r) (x : ℕ) : Prop :=
  x ∈ F.start ∨ ∃ i, InRange (F.book.tags i) x

def Actual (F : File I r) (y : V) : Prop :=
  (∃ x, F.Position x ∧ r.getVert x = y) ∨
    ∃ i z hz, y ∈ (F.link i z hz).inside

theorem Position.onRail {x : ℕ} (hx : F.Position x) (port : ℕ) : F.OnRail port x :=
  hx.imp_left (fun h => ⟨x,h,min_le_right _ _,le_max_right _ _⟩)

theorem Actual.owned {y : V} (hy : F.Actual y) (port : ℕ) : F.Owned port y := by
  rcases hy with ⟨x,hx,rfl⟩ | h
  · exact Or.inl ⟨x,hx.onRail port,rfl⟩
  · exact Or.inr h

theorem link_actual (F : File I r) (i : I) (z : ℕ) (hz : z ∈ F.book.tags i)
    {y : V} (hy : y ∈ (F.link i z hz).path.support) : F.Actual y := by
  let d := F.link i z hz
  by_cases h : y = r.getVert z
  · exact Or.inl ⟨z,Or.inr ⟨i,inRange_of_mem hz⟩,h.symm⟩
  by_cases hp : y = r.getVert d.pivot
  · have pos : F.Position d.pivot := by
      rcases F.rule i z hz with ⟨s,_⟩ | ⟨j,g,_⟩
      · exact Or.inl s
      · exact Or.inr ⟨j,inRange_of_mem g⟩
    exact Or.inl ⟨_,pos,hp.symm⟩
  · exact Or.inr ⟨i,z,hz,(d.mem_inside _).mpr ⟨hy,hp,h⟩⟩

structure Exact (F : File I r) (port trim budget : ℕ) (c : Cable r v)
    (p : G.Walk (r.getVert port) v) (sites : Finset V)
    {z : V} (q : G.Walk z z) : Prop extends F.Closed port trim budget c p sites q where
  focus : ∀ y ∈ sites, y ∈ c.path.support ∨ y = r.getVert port ∨ F.Actual y

/-- Strengthened form of synchronized replay. -/
def ExactSync (r : G.Walk u w) (I : Type*) : Prop :=
  ∀ (F : File I r) {port trim budget : ℕ} {v : V} (c : Cable r v)
      (p : G.Walk (r.getVert port) v) (keep : V → Bool),
    r.IsPath → F.Fits port trim → F.Entry c budget → F.Open port trim budget c p →
    (∀ j, F.OnRail port j → keep (r.getVert j) = true) →
    ∃ (sites : Finset V) (z : V) (word : List V),
      ∀ p' : G.Walk (r.getVert port) v, F.Open port trim budget c p' →
        p'.support.filter keep = p.support.filter keep →
        ∃ q : G.Walk z z, F.Exact port trim budget c p' sites q ∧
          q.support.filter keep = word

theorem ExactSync.synchronized (h : ExactSync r I) : Synchronized r I := by
  intro F port trim budget v c p keep hr fit ent op land
  obtain ⟨sites,z,word,all⟩ := h F c p keep hr fit ent op land
  refine ⟨sites,z,word,?_⟩
  intro p' op' same
  obtain ⟨q,hq,weq⟩ := all p' op' same
  exact ⟨q,hq.toResult,weq⟩

end LargeTransversals.Upper.Search.Restore.File

end

section

/-! # Composing a resolved suffix with a single backward move -/

namespace LargeTransversals.Upper.Search.Restore.File

open SimpleGraph Finset Clock

variable {I V : Type*} [DecidableEq V] {G : SimpleGraph V} {u w v y : V}
    {r : G.Walk u w} {port trim budget z : ℕ} {F : File I r}
    {c : Cable r v} {p : G.Walk (r.getVert port) v}

/-- The actual vertices consumed by one move, whether it cuts or
reinserts a rail interval. -/
def extra (c : Cable r v) (z : ℕ) : Finset V :=
  insert (r.getVert z) c.path.support.toFinset

theorem extra_card (c : Cable r v) (z : ℕ) : (extra c z).card ≤ 3*c.path.length := by
  have h := Finset.card_insert_le (r.getVert z) c.path.support.toFinset
  rw [path_card c.exterior.1] at h
  have pos := c.positive
  unfold extra
  omega

theorem extend {sites : Finset V} {i : I} {hz : z ∈ F.book.tags i}
    {p' : G.Walk (r.getVert port) (r.getVert z)} {q : G.Walk y y}
    (reg : InRange (F.book.tags i) c.pivot)
    (paid : F.book.time z + Nat.dist c.pivot z + c.path.length ≤ budget)
    (step : Step r p c z p')
    (next : F.Exact port trim (F.book.time z) (F.link i z hz) p' sites q) :
    F.Exact port trim budget c p (extra c z ∪ sites) q := by
  have earlier := F.early _ _ hz
  have cn := next.charged
  have card : (extra c z ∪ sites).card ≤ 3*c.path.length + 3*F.book.time z + 2 := by
    have a := card_union_le (extra c z) sites
    have b := extra_card c z
    omega
  have mask : ∀ j, Between c.pivot z j → F.OnRail port j :=
    fun _ hj => Or.inr ⟨i,reg.between (inRange_of_mem hz) hj.1 hj.2⟩
  have focus : ∀ w ∈ extra c z ∪ sites, w ∈ c.path.support ∨
      w = r.getVert port ∨ F.Actual w := by
    intro w hw
    rw [mem_union,extra,mem_insert,List.mem_toFinset] at hw
    rcases hw with (rfl | mem) | mem
    · exact Or.inr (Or.inr (Or.inl ⟨z,Or.inr ⟨i,inRange_of_mem hz⟩,rfl⟩))
    · exact Or.inl mem
    · rcases next.focus _ mem with h | hs
      · exact Or.inr (Or.inr (F.link_actual i z hz h))
      · exact Or.inr hs
  refine ⟨⟨⟨next.cycle,?_,by omega,?_,?_,?_,?_,?_⟩,by omega⟩,focus⟩
  · have a := step.length
    have b := next.length
    omega
  · intro w hw
    rcases mem_union.mp hw with h | h
    · rw [extra,mem_insert,List.mem_toFinset] at h
      rcases h with rfl | h
      · exact Or.inr (Or.inl ⟨z,Or.inr ⟨i,inRange_of_mem hz⟩,rfl⟩)
      · exact Or.inl h
    · exact (next.touched w h).imp_right id |>.elim
        (fun h => Or.inr ((F.link_actual i z hz h).owned port)) Or.inr
  · intro e he outside
    apply next.keep e _ outside
    apply step.keep e he
    intro j hj eq
    exact outside (eq ▸ used_of_cross c.bound (F.tag_le i _ hz) mask hj)
  · intro e he outside
    exact next.keep e (step.cable he) outside
  · intro j hj out sound
    rw [mem_union,extra,mem_insert,List.mem_toFinset] at out
    exact next.sound j hj (fun h => out (Or.inr h))
      (step.sound j hj (fun h => out (Or.inl (Or.inr h)))
        (fun h => out (Or.inl (Or.inl h))) sound)
  · intro w hw
    rcases next.support _ hw with h | h | h
    · rcases step.support _ h with h | h | ⟨j,hj,eq⟩
      · exact Or.inl h
      · exact Or.inr (Or.inl (mem_union_left _ (mem_insert_of_mem (List.mem_toFinset.mpr h))))
      · exact Or.inr (Or.inr ⟨j,mask _ hj,eq⟩)
    · exact Or.inr (Or.inl (mem_union_right _ h))
    · exact Or.inr (Or.inr h)

end LargeTransversals.Upper.Search.Restore.File

end

section

/-!
# The residual invariant for a backward chain

Live slots retain just the edges that can be requested at the current
or a later pivot. Missing slots retain just the vacancies that will be
needed. This permits the two kinds of moves to alternate.
-/

namespace LargeTransversals.Upper.Search.Restore.File

open SimpleGraph Finset Clock

variable {I V : Type*} [DecidableEq V] {G : SimpleGraph V} {u w a v y : V}
    {r : G.Walk u w} {port trim budget x z d : ℕ} {F : File I r}
    {c : Cable r v} {p : G.Walk (r.getVert port) v} {i : I}
    {live : I → Bool}

def mode (F : File I r) (live : I → Bool) : Book I :=
  {F.book with live := live}

theorem ticket (pay : F.book.Ticket i x d budget) (live : I → Bool) :
    (F.mode live).Ticket i x d budget :=
  ⟨pay.positive,pay.arrive,pay.tagged,pay.ready⟩

theorem ticket_mono {b : ℕ} (pay : F.book.Ticket i x d b) (le : b ≤ budget) :
    F.book.Ticket i x d budget :=
  ⟨pay.positive,pay.arrive.trans le,pay.tagged,pay.ready⟩

def Usable (F : File I r) (live : I → Bool) (p : G.Walk a v) (i : I) (x : ℕ) : Prop :=
  ∀ z, (F.mode live).Choice i x z →
    (live i = true → Intact r p (min x z) (max x z)) ∧
    (live i = false → Absent r p (min x z) (max x z))

structure State (F : File I r) (live : I → Bool) (port trim budget : ℕ)
    (c : Cable r v) (p : G.Walk (r.getVert port) v) : Prop where
  simple : p.IsPath
  long : budget + trim + 2 ≤ p.length
  start : ∀ x ∈ F.start, Intact r p (min port x) (max port x)
  clear : Disjoint c.inside p.support.toFinset
  prior : ∀ i y hy, F.book.time y ≤ budget → Disjoint (F.link i y hy).inside p.support.toFinset
  current : ∀ i, F.book.Ticket i c.pivot c.path.length budget → F.Usable live p i c.pivot
  future : ∀ i x d, x ∈ F.book.tags i → F.book.Ticket i x d budget → F.Usable live p i x

def Stable (F : File I r) (live : I → Bool) (p : G.Walk a v) : Prop :=
  ∀ i, (live i = true → Intact r p (low (F.book.tags i)) (high (F.book.tags i))) ∧
    (live i = false → Absent r p (low (F.book.tags i)) (high (F.book.tags i)))

theorem tag_span {S : Finset ℕ} {j : ℕ} (h : InRange S j) :
    low S ≤ j ∧ j ≤ high S := by
  obtain ⟨l,hl,z,hz,lo,hi⟩ := h
  have ne : S.Nonempty := ⟨l,hl⟩
  simp only [low,high,dite_eq_left ne]
  exact ⟨(min'_le _ _ hl).trans lo,hi.trans (le_max' _ _ hz)⟩

theorem Stable.usable {p : G.Walk a v} (h : F.Stable live p) (i : I) (x : ℕ) :
    F.Usable live p i x := by
  intro z chi
  obtain ⟨lo,hi⟩ := tag_span (show InRange (F.book.tags i) x from chi.inRange)
  obtain ⟨zz,zz'⟩ := tag_span (inRange_of_mem (show z ∈ F.book.tags i from chi.mem))
  exact ⟨fun he j lj hj => (h i).1 he j (by omega) (by omega),
    fun he j lj hj => (h i).2 he j (by omega) (by omega)⟩

theorem Open.state (h : F.Open port trim budget c p) (stable : F.Stable live p) :
    F.State live port trim budget c p :=
  ⟨h.simple,h.long,h.free.start,h.clear,fun i y hy _ => h.free.clear i y hy,
    fun i _ => stable.usable i _, fun i x _ _ _ => stable.usable i x⟩

/-- Select the flags only once. Every path with the prescribed order
on the records and whole-or-missing ranges admits the same flags. -/
theorem common_flags {keep : V → Bool} (op : F.Open port trim budget c p)
    (visible : ∀ j, F.OnRail port j → keep (r.getVert j) = true) :
    ∃ live : I → Bool, ∀ p' : G.Walk (r.getVert port) v, F.Open port trim budget c p' →
      p'.support.filter keep = p.support.filter keep → F.Stable live p' := by
  classical
  let lo := fun i => low (F.book.tags i)
  let hi := fun i => high (F.book.tags i)
  let live := fun i => decide (Intact r p (lo i) (hi i))
  refine ⟨live,?_⟩
  intro p' op' eq i
  have atLo (lt : lo i < hi i) : r.getVert (lo i) ∈ p'.support ↔
      r.getVert (lo i) ∈ p.support := by
    have here : InRange (F.book.tags i) (lo i) :=
      inRange_of_edge (mem_Ico.mpr ⟨le_rfl,lt⟩)
    have kept := visible _ (Or.inr ⟨i,here⟩)
    have h := congrArg (fun l => r.getVert (lo i) ∈ l) eq
    simpa only [List.mem_filter,kept,and_true] using Iff.of_eq h
  constructor
  · intro yes
    have intact : Intact r p (lo i) (hi i) := of_decide_eq_true yes
    rcases op'.free.slots i with good | absent
    · exact good
    intro j lj hj
    have lt : lo i < hi i := lt_of_le_of_lt lj hj
    have base := p.fst_mem_support_of_mem_edges (intact _ le_rfl lt)
    exact (absent _ le_rfl lt.le ((atLo lt).mpr base)).elim
  · intro no
    have missing : ¬ Intact r p (lo i) (hi i) := of_decide_eq_false no
    have lt : lo i < hi i := by
      by_contra! h
      exact missing (fun _ l h' => (not_lt_of_ge (h.trans l) h').elim)
    rcases op'.free.slots i with good | absent
    · have base := p'.fst_mem_support_of_mem_edges (good _ le_rfl lt)
      exact ((op.free.slots i).resolve_left missing _ le_rfl lt.le ((atLo lt).mp base)).elim
    · exact absent

end LargeTransversals.Upper.Search.Restore.File

end

section

/-! # Stability of unprocessed records under one move -/

namespace LargeTransversals.Upper.Search.Restore.File

open SimpleGraph Finset Clock

variable {I V : Type*} [DecidableEq V] {G : SimpleGraph V} {u w v : V}
    {r : G.Walk u w} {port trim budget x z d : ℕ} {F : File I r}
    {c : Cable r v} {p : G.Walk (r.getVert port) v} {i : I}
    {p' : G.Walk (r.getVert port) (r.getVert z)} {live : I → Bool}

theorem tag_entry (F : File I r) (i : I) (z : ℕ) (hz : z ∈ F.book.tags i) :
    F.Entry (F.link i z hz) (F.book.time z) := by
  refine ⟨?_,F.separate i z hz⟩
  rcases F.rule i z hz with h | ⟨j,_,hj⟩
  · exact Or.inl h
  · exact Or.inr ⟨j,hj⟩

theorem old_pivot (fit : F.Fits port trim) (pay : F.book.Ticket i c.pivot c.path.length budget)
    {j : I} {y : ℕ} {hy : y ∈ F.book.tags j} (le : F.book.time y ≤ F.book.send c.pivot) :
    c.pivot ≠ (F.link j y hy).pivot := by
  intro eq
  rcases F.rule j y hy with ⟨start,_⟩ | ⟨_,_,ticket'⟩
  · have mem : c.pivot ∈ F.start := eq.symm ▸ start
    exact fit.separate _ mem c.pivot ⟨min_le_right _ _,le_max_right _ _⟩ i pay.ready.inRange
  · have earlier := ticket'.early
    rw [← eq] at earlier
    exact (not_lt_of_ge le) earlier

theorem step_start (hr : r.IsPath) (fit : F.Fits port trim)
    (chi : (F.mode live).Choice i c.pivot z) (step : Step r p c z p')
    {x : ℕ} (hx : x ∈ F.start) (ok : Intact r p (min port x) (max port x)) :
    Intact r p' (min port x) (max port x) := by
  intro j lj hj
  apply step.keep _ (ok _ lj hj)
  intro k hk eq
  have hz : z ∈ F.book.tags i := chi.mem
  have eq' := edge_injective hr (hk.2.trans_le (max_le c.bound (F.tag_le _ _ hz)))
    (hj.trans_le (max_le fit.port_le (F.start_le _ hx))) eq
  subst k
  exact fit.separate x hx j ⟨lj,hj.le⟩ i
    ((show InRange (F.book.tags i) c.pivot from chi.inRange).between
      (inRange_of_mem hz) hk.1 hk.2.le)

theorem step_clear (fit : F.Fits port trim) (ent : F.Entry c budget)
    (pay : F.book.Ticket i c.pivot c.path.length budget)
    (chi : (F.mode live).Choice i c.pivot z) (step : Step r p c z p')
    (s : F.State live port trim budget c p)
    (j : I) (y : ℕ) (hy : y ∈ F.book.tags j) (le : F.book.time y ≤ F.book.time z) :
    Disjoint (F.link j y hy).inside p'.support.toFinset := by
  have early : F.book.time z ≤ F.book.send c.pivot :=
    (Nat.le_add_right _ _).trans ((ticket pay live).spent chi)
  have free := disjoint_left.mp (s.prior j y hy (le.trans (early.trans pay.early.le)))
  have split := disjoint_left.mp (ent.separate j y hy (old_pivot fit pay (le.trans early)))
  apply Finset.disjoint_left.mpr
  intro a ha ha'
  have off := (F.link j y hy).outside ha
  rcases step.support a (List.mem_toFinset.mp ha') with h | h | ⟨x,_,rfl⟩
  · exact free ha (List.mem_toFinset.mpr h)
  · exact split ((c.mem_inside _).mpr ⟨h,
      fun eq => off (eq.symm ▸ r.getVert_mem_support _),
      fun eq => free ha (List.mem_toFinset.mpr (eq.symm ▸ p.end_mem_support))⟩) ha
  · exact off (r.getVert_mem_support _)

theorem step_future (hr : r.IsPath)
    (pay : F.book.Ticket i c.pivot c.path.length budget)
    (chi : (F.mode live).Choice i c.pivot z) (step : Step r p c z p')
    (s : F.State live port trim budget c p)
    (j : I) (x d : ℕ) (hx : x ∈ F.book.tags j) (next : F.book.Ticket j x d (F.book.time z)) :
    F.Usable live p' j x := by
  have hz : z ∈ F.book.tags i := chi.mem
  have spent := (ticket pay live).spent chi
  have used : (F.mode live).Used (F.book.time z) ⟨i,c.pivot,z,c.path.length⟩ :=
    ⟨chi,pay.positive,le_rfl,spent⟩
  have h := used.available (ticket next live) hx
  have out : x < min c.pivot z ∨ max c.pivot z < x := h.outside
  intro e sel
  have sub : F.book.time z ≤ budget := ((ticket pay live).decrease chi).le
  have before := s.future j x d hx (ticket_mono next sub) e sel
  constructor
  · intro active k lo hi
    have safe := h.intact active e (sel.chosen (Or.inl active)).1
    change max x e ≤ min c.pivot z ∨ max c.pivot z ≤ min x e at safe
    have inb : e ∈ F.book.tags j := sel.mem
    apply step.keep _ (before.1 active _ lo hi)
    intro l crossed eq
    have equal := edge_injective hr (crossed.2.trans_le (max_le c.bound (F.tag_le _ _ hz)))
      (hi.trans_le (max_le (F.tag_le _ _ hx) (F.tag_le _ _ inb))) eq
    unfold Cross at crossed
    omega
  · intro inactive k lo hi
    have same := sel.eq inactive hx
    subst e
    have eq : k = x := by omega
    subst k
    have missing := before.2 inactive x (min_le_left _ _) (le_max_left _ _)
    intro mem
    rcases step.support _ mem with a | a | ⟨l,between,el⟩
    · exact missing a
    · rcases c.exterior.2 _ a (List.mem_toFinset.mpr (r.getVert_mem_support x)) with e | e
      · exact h.fresh (hr.getVert_injOn (F.tag_le _ _ hx) c.bound e)
      · exact missing (e.symm ▸ p.end_mem_support)
    · have equal := hr.getVert_injOn (between.2.trans (max_le c.bound (F.tag_le _ _ hz)))
        (F.tag_le _ _ hx) el
      unfold Between at between
      omega

theorem advance (hr : r.IsPath) (fit : F.Fits port trim) (ent : F.Entry c budget)
    (pay : F.book.Ticket i c.pivot c.path.length budget)
    (chi : (F.mode live).Choice i c.pivot z) (step : Step r p c z p')
    (s : F.State live port trim budget c p) :
    F.State live port trim (F.book.time z) (F.link i z chi.mem) p' := by
  have clear := step_clear fit ent pay chi step s
  have ready := step_future hr pay chi step s
  refine ⟨step.simple,?_,fun x hx => step_start hr fit chi step hx (s.start _ hx),
    clear i z chi.mem le_rfl,clear,?_,ready⟩
  · have paid : F.book.time z + Nat.dist c.pivot z + c.path.length ≤ budget :=
      (ticket pay live).pay chi
    have a := s.long
    have b := step.length
    omega
  · intro j t
    rcases F.rule i z chi.mem with ⟨start,_⟩ | ⟨k,tag,_⟩
    · exact (fit.separate _ start _ ⟨min_le_right _ _,le_max_right _ _⟩ j t.ready.inRange).elim
    · have eq : k = j := by
        by_contra ne
        exact F.book.apart k j ne _ (inRange_of_mem tag) t.ready.inRange
      subst k
      exact ready j _ _ tag t

end LargeTransversals.Upper.Search.Restore.File

end

section

/-! # Choosing the same guard throughout an order class -/

namespace LargeTransversals.Upper.Search.Restore.File

open SimpleGraph Finset Clock

variable {I V : Type*} [DecidableEq V] {G : SimpleGraph V} {u w v : V}
    {r : G.Walk u w} {port trim budget x z d : ℕ} {F : File I r}
    {c : Cable r v} {p : G.Walk (r.getVert port) v} {i : I}
    {live : I → Bool} {keep : V → Bool}

/-- One common guard and simultaneous next paths. -/
def Dispatch (F : File I r) (live : I → Bool) (port trim budget : ℕ)
    (c : Cable r v) (p : G.Walk (r.getVert port) v) (i : I) (keep : V → Bool) : Prop :=
  ∃ z, (F.mode live).Choice i c.pivot z ∧
    ∃ q : G.Walk (r.getVert port) (r.getVert z), Step r p c z q ∧
      ∀ p' : G.Walk (r.getVert port) v, F.State live port trim budget c p' →
        p'.support.filter keep = p.support.filter keep →
        ∃ q' : G.Walk (r.getVert port) (r.getVert z), Step r p' c z q' ∧
          q'.support.filter keep = q.support.filter keep

theorem dispatch_live (hr : r.IsPath) (s : F.State live port trim budget c p)
    (pay : F.book.Ticket i c.pivot c.path.length budget)
    (active : live i = true)
    (visible : ∀ j, F.OnRail port j → keep (r.getVert j) = true)
    (chi : (F.mode live).Choice i c.pivot z) (ne : c.pivot ≠ z)
    {g : G.Walk (r.getVert c.pivot) (r.getVert z)}
    (ga : Arc r c.pivot z g) (sub : g.IsSubwalk p) :
    F.Dispatch live port trim budget c p i keep := by
  obtain ⟨l,t,rfl⟩ := sub
  refine ⟨z,chi,_,step_turn hr ga ne s.simple s.clear,?_⟩
  intro p' s' same
  have hx := visible _ (Or.inr ⟨i,pay.ready.inRange⟩)
  have hz := visible _ (Or.inr ⟨i,inRange_of_mem chi.mem⟩)
  have hg := ga.intact ((s'.current i pay _ chi).1 active)
  obtain ⟨l',t',rfl,left,right⟩ :=
    filter_transfer s.simple s'.simple same.symm hx hz hg
  exact ⟨_,step_turn hr ga ne s'.simple s'.clear,(filter_turn_pair left right c.path).symm⟩

theorem dispatch_missing (hr : r.IsPath) (s : F.State live port trim budget c p)
    (pay : F.book.Ticket i c.pivot c.path.length budget)
    (missing : live i = false) (keep : V → Bool) :
    F.Dispatch live port trim budget c p i keep := by
  have choice : ∃ z, (F.mode live).Choice i c.pivot z := by
    by_cases tag : c.pivot ∈ F.book.tags i
    · exact ⟨_,Book.singleton missing tag⟩
    obtain ⟨z,_,h⟩ := ((ticket pay live).both (Or.inr tag)).1
    exact ⟨z,h⟩
  obtain ⟨z,chi⟩ := choice
  obtain ⟨g,ga⟩ := arc hr c.bound (F.tag_le i z chi.mem)
  refine ⟨z,chi,_,step_insert hr ga s.simple s.clear ((s.current i pay _ chi).2 missing),?_⟩
  intro p' s' same
  exact ⟨_,step_insert hr ga s'.simple s'.clear ((s'.current i pay _ chi).2 missing),
    filter_append_pair (filter_append_pair same rfl) rfl⟩

theorem dispatch (hr : r.IsPath) (s : F.State live port trim budget c p)
    (pay : F.book.Ticket i c.pivot c.path.length budget)
    (visible : ∀ j, F.OnRail port j → keep (r.getVert j) = true) :
    F.Dispatch live port trim budget c p i keep := by
  cases active : live i with
  | false => exact dispatch_missing hr s pay active keep
  | true =>
    obtain ⟨⟨l,lx,L⟩,⟨h,xh,H⟩⟩ := (ticket pay live).both (Or.inl active)
    obtain ⟨a,ha⟩ := arc hr c.bound (F.tag_le i l L.mem)
    obtain ⟨b,hb⟩ := arc hr c.bound (F.tag_le i h H.mem)
    have nl := fun e => lx.ne (hr.getVert_injOn ha.finish ha.start e)
    have nr := fun e => xh.ne (hr.getVert_injOn hb.start hb.finish e)
    have al := ha.intact ((s.current i pay _ L).1 active)
    have ar := hb.intact ((s.current i pay _ H).1 active)
    rcases toward_end s.simple ha.simple hb.simple (Ne.symm nl) nr (Arc.snd_ne hr ha hb lx xh)
        al ar with sub | sub
    · exact dispatch_live hr s pay active visible L lx.ne' ha sub
    · exact dispatch_live hr s pay active visible H xh.ne hb sub

end LargeTransversals.Upper.Search.Restore.File

end

section

/-!
# Restoration of one formal edge

The induction is on the remaining clock budget. In each state it
constructs a plan for an entire order class of compatible open paths.
The first pivot may be untagged. Later pivots, including those reached
after a singleton insertion in an absent range, are actual transmitters.
-/

namespace LargeTransversals.Upper.Search.Restore.File

open SimpleGraph Finset Clock

variable {I V : Type*} [DecidableEq V] {G : SimpleGraph V} {u w v : V}
    {r : G.Walk u w} {port trim budget : ℕ} {F : File I r}
    {c : Cable r v} {p : G.Walk (r.getVert port) v}
    {live : I → Bool} {keep : V → Bool}

def Plan (F : File I r) (live : I → Bool) (port trim budget : ℕ)
    (c : Cable r v) (p : G.Walk (r.getVert port) v) (keep : V → Bool) : Prop :=
  ∃ (sites : Finset V) (z : V) (word : List V),
    ∀ p' : G.Walk (r.getVert port) v, F.State live port trim budget c p' →
      p'.support.filter keep = p.support.filter keep →
      ∃ q : G.Walk z z, F.Exact port trim budget c p' sites q ∧
        q.support.filter keep = word

theorem start_plan (hr : r.IsPath) (fit : F.Fits port trim)
    (start : c.pivot ∈ F.start) (pay : c.path.length ≤ budget)
    (s : F.State live port trim budget c p)
    (visible : ∀ j, F.OnRail port j → keep (r.getVert j) = true) :
    F.Plan live port trim budget c p keep := by
  obtain ⟨g,ga⟩ := arc hr fit.port_le c.bound
  obtain ⟨t,rfl⟩ := prefix_of_edges ga.simple s.simple (ga.intact (s.start _ start))
  refine ⟨extra c port,r.getVert c.pivot,(t.append c.path.reverse).support.filter keep,?_⟩
  intro p' s' same
  obtain ⟨t',rfl⟩ := prefix_of_edges ga.simple s'.simple (ga.intact (s'.start _ start))
  have hx := visible _ (Or.inl ⟨_,start,min_le_right _ _,le_max_right _ _⟩)
  have tail := (filter_split s'.simple same hx).2
  refine ⟨_,⟨close_at_start fit start pay ga s'.simple s'.long s'.clear,?_⟩,
    filter_append_pair tail rfl⟩
  intro y hy
  rw [extra,mem_insert,List.mem_toFinset] at hy
  exact hy.elim (fun h => Or.inr (Or.inl h)) Or.inl

theorem plan (hr : r.IsPath) (fit : F.Fits port trim)
    (ent : F.Entry c budget) (s : F.State live port trim budget c p)
    (visible : ∀ j, F.OnRail port j → keep (r.getVert j) = true) :
    F.Plan live port trim budget c p keep := by
  induction budget using Nat.strong_induction_on generalizing v with
  | h budget ih =>
    rcases ent.source with ⟨start,pay⟩ | ⟨i,pay⟩
    · exact start_plan hr fit start pay s visible
    obtain ⟨z,chi,q,step,matchAll⟩ := dispatch hr s pay visible
    have next := advance hr fit ent pay chi step s
    have smaller : F.book.time z < budget := (ticket pay live).decrease chi
    obtain ⟨sites,y,word,all⟩ :=
      ih _ smaller (F.tag_entry i z chi.mem) next
    refine ⟨extra c z ∪ sites,y,word,?_⟩
    intro p' s' same
    obtain ⟨q',step',eq⟩ := matchAll p' s' same
    obtain ⟨closed,out,order⟩ := all q' (advance hr fit ent pay chi step' s') eq
    exact ⟨closed,extend pay.ready.inRange ((ticket pay live).pay chi) step' out,order⟩

theorem exactSync (r : G.Walk u w) (I : Type*) : ExactSync r I := by
  intro F port trim budget v c p keep hr fit ent op visible
  obtain ⟨live,stable⟩ := common_flags op visible
  obtain ⟨sites,z,word,all⟩ := plan hr fit ent (op.state (stable p op rfl)) visible
  exact ⟨sites,z,word,fun p' op' same => all p' (op'.state (stable p' op' same)) same⟩

theorem synchronize (r : G.Walk u w) (I : Type*) : Synchronized r I :=
  (exactSync r I).synchronized

theorem resolve (r : G.Walk u w) (I : Type*) : Resolution r I :=
  (synchronize r I).resolution

end LargeTransversals.Upper.Search.Restore.File

end

section

/-! # Adjoining a distinguished position to a filtered word -/

namespace LargeTransversals.Upper.Search.Restore

open SimpleGraph

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} {u w m : V}
    {keep : V → Bool}

def mark (keep : V → Bool) (m y : V) : Bool := decide (y = m) || keep y

@[simp] theorem mark_self (keep : V → Bool) (m : V) : mark keep m m = true := by
  simp [mark]

theorem mark_keep {v : V} (h : keep v = true) (m : V) : mark keep m v = true := by
  simp [mark,h]

theorem mark_filter (l : List V) (seen : m ∈ l → keep m = true) :
    l.filter (mark keep m) = l.filter keep := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    have eq : mark keep m a = keep a := by
      by_cases he : a = m
      · subst a
        rw [mark_self,seen List.mem_cons_self]
      · simp [mark,he]
    rw [List.filter_cons,List.filter_cons,eq,ih (fun h => seen (List.mem_cons_of_mem _ h))]

theorem mark_same {p p' : G.Walk u w}
    (same : p'.support.filter keep = p.support.filter keep)
    (off : m ∉ p.support) (off' : m ∉ p'.support) :
    p'.support.filter (mark keep m) = p.support.filter (mark keep m) := by
  rw [mark_filter _ (fun h => (off' h).elim),mark_filter _ (fun h => (off h).elim),same]

end LargeTransversals.Upper.Search.Restore

end

section

/-!
# Two histories with a common provisional marker

Open the provisional edge between the free ends into a path. The left
resolution closes the path using a temporary cable ending in v–m–β.
The marker m is still present, so the cycle can be opened again, now from
β to v. The right resolution then inserts its actual cable. For a direct
test, v is itself the first pivot.
-/

namespace LargeTransversals.Upper.Search.Forbid

open SimpleGraph Finset Restore Clock

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} {s t v m z a u : V}
    {r : G.Walk s t} {T g α β : ℕ} {A B : Window} {M : Mask V}
    {p : G.Walk (r.getVert α) (r.getVert β)}

/-- The exact data needed to pass from the first history to the second. -/
structure Duo (r : G.Walk s t) (A B : Window) (M : Mask V)
    (T g α β : ℕ) (m v : V) where
  F : Restore.File ℕ r
  head : Head r v
  cable : Cable r (r.getVert β)
  budget : ℕ
  valid : M.Valid r A B
  left : Bounds M A T F
  right : head.Bounded M B T
  entry : F.Entry cable budget
  short : cable.path.length ≤ T + 2
  limit : budget ≤ T + g + 3
  base : s(r.getVert β,m) ∈ cable.path.edges
  wire : s(v,m) ∈ cable.path.edges
  ne : r.getVert β ≠ v
  place : v ∈ M.outside ∨ ∃ i ∈ M.track A B, r.getVert i = v
  body : ∀ y ∈ cable.inside, y = m ∨ y ∈ M.outside
  apart : ∀ i, F.OnRail α i → ¬ head.F.OnRail β i
  off : ∀ y, head.Off y → ¬ Interior F y ∧ y ∉ cable.inside

namespace Duo

variable (D : Duo r A B M T g α β m v)
    {sites : Finset V} {q : G.Walk z z} {d : G.Walk (r.getVert β) v}

theorem pivot : D.F.OnRail α D.cable.pivot := by
  rcases D.entry.source with ⟨hx,_⟩ | ⟨i,ticket⟩
  · exact Or.inl ⟨_,hx,min_le_right _ _,le_max_right _ _⟩
  · exact Or.inr ⟨i,ticket.ready.inRange⟩

theorem first_open (fr : Frames r A B M T g α β m p) :
    D.F.Open α A.width D.budget D.cable p := by
  refine ⟨fr.simple,?_,D.left.free D.valid fr,?_⟩
  · have limit := D.limit
    have long := fr.long
    omega
  · apply Finset.disjoint_left.mpr
    intro y hi hm
    rw [List.mem_toFinset] at hm
    rcases D.body _ hi with rfl | h
    · exact fr.fresh hm
    · exact fr.free y h hm

theorem markers (fr : Frames r A B M T g α β m p)
    (ans : D.F.Result α A.width D.budget D.cable p sites q) :
    s(r.getVert β,m) ∈ q.edges ∧ s(v,m) ∈ q.edges := by
  have off : ∀ x : V, ¬ D.F.UsedEdge α s(x,m) := by
    rintro x ⟨i,hi,eq,_⟩
    exact fr.marker_off (r.snd_mem_support_of_mem_edges (eq.symm ▸ edge_mem r hi))
  exact ⟨ans.inserted _ D.base (off _),ans.inserted _ D.wire (off _)⟩

/-- A provisional site is either the other initial port, on the left
cable, at a rail site of the left record, or in its off-rail trees. -/
def FirstSite (y : V) : Prop :=
  y = r.getVert β ∨ y ∈ D.cable.inside ∨
    (∃ i, D.F.OnRail α i ∧ r.getVert i = y) ∨ Interior D.F y

theorem locate (ans : D.F.Result α A.width D.budget D.cable p sites q)
    {y : V} (h : y ∈ sites) : D.FirstSite y := by
  rcases ans.touched y h with hv | a | b
  · by_cases e : y = r.getVert β
    · exact Or.inl e
    by_cases e' : y = r.getVert D.cable.pivot
    · exact Or.inr (Or.inr (Or.inl ⟨_,D.pivot,e'.symm⟩))
    exact Or.inr (Or.inl ((D.cable.mem_inside _).mpr ⟨hv,e',e⟩))
  · exact Or.inr (Or.inr (Or.inl a))
  · exact Or.inr (Or.inr (Or.inr b))

theorem first_vertices (ans : D.F.Result α A.width D.budget D.cable p sites q)
    {y : V} (hy : y ∈ q.support) : y ∈ p.support ∨ D.FirstSite y := by
  rcases ans.support y hy with h | h | h
  · exact Or.inl h
  · exact Or.inr (D.locate ans h)
  · exact Or.inr (Or.inr (Or.inr (Or.inl h)))

theorem head_clear (fr : Frames r A B M T g α β m p)
    (ans : D.F.Result α A.width D.budget D.cable p sites q)
    {y : V} (hy : D.head.Off y) : y ∉ q.support := by
  have ext : y ∈ M.outside :=
    hy.elim (fun h => D.right.last h) (D.right.exterior y)
  have outside := D.valid.external y ext
  have dis := D.off _ hy
  intro mem
  rcases D.first_vertices ans mem with h | rfl | h | ⟨i,_,rfl⟩ | h
  · exact fr.free _ ext h
  · exact outside (r.getVert_mem_support _)
  · exact dis.2 h
  · exact outside (r.getVert_mem_support _)
  · exact dis.1 h

theorem first_adjusted (fr : Frames r A B M T g α β m p) {y : V} (h : D.FirstSite y) :
    y = m ∨ y ∈ M.critical r ∨ ∃ i, (A.contains i ∨ B.contains i) ∧ r.getVert i = y := by
  rcases h with rfl | h | ⟨i,hi,rfl⟩ | h
  · exact Or.inr (Or.inr ⟨β,Or.inr (D.valid.right fr.east),rfl⟩)
  · exact (D.body y h).imp_right (fun he => Or.inl (mem_union_left _ he))
  · rcases D.left.onRail D.valid fr.west hi with a | b
    · exact Or.inr (Or.inr ⟨i,Or.inl a,rfl⟩)
    · exact Or.inr (Or.inl (mem_union_right _ (mem_image_of_mem _ b)))
  · exact Or.inr (Or.inl (mem_union_left _ (D.left.exterior y h)))

theorem ordinary_free (hr : r.IsPath) (fr : Frames r A B M T g α β m p)
    (ans : D.F.Result α A.width D.budget D.cable p sites q)
    (i : ℕ) (hi : Ordinary D.head.F i) : r.getVert i ∉ sites := by
  have reg := D.valid.regular _ (D.valid.inside (D.right.ordinary _ hi))
  intro mem
  rcases D.locate ans mem with e | h | ⟨j,hj,e⟩ | ⟨k,y,hy,inside⟩
  · exact reg.2.2 ((hr.getVert_injOn reg.1
      ((D.valid.right fr.east).2.trans D.valid.second.2) e).symm ▸ D.valid.right fr.east)
  · exact D.cable.outside h (r.getVert_mem_support _)
  · have eq := hr.getVert_injOn (D.valid.track_le (D.left.track D.valid fr.west hj)) reg.1 e
    exact D.apart j hj (Or.inr (eq.symm ▸ hi))
  · exact (D.F.link k y hy).outside inside (r.getVert_mem_support _)

end Duo

end LargeTransversals.Upper.Search.Forbid

end

section

/-! # The provisional two-edge extension of a cable -/

namespace LargeTransversals.Upper.Search.Restore

open SimpleGraph Finset

variable {V : Type*} {G : SimpleGraph V} {u w x v m : V} {r : G.Walk u w}
    {β i : ℕ}

theorem two_edge_path (h : G.Adj x m) (k : G.Adj v m) (diff : x ≠ v) :
    (Walk.cons h (Walk.cons k.symm .nil)).IsPath := by
  rw [Walk.cons_isPath_iff]
  exact ⟨Walk.IsPath.of_adj _,by simp [h.ne,diff]⟩

variable [DecidableEq V]

theorem bare_cable (bound : i ≤ r.length) (h : G.Adj (r.getVert i) m)
    (k : G.Adj (r.getVert β) m) (off : m ∉ r.support)
    (diff : r.getVert i ≠ r.getVert β) :
    ∃ c : Cable r (r.getVert β), c.pivot = i ∧ c.path.length = 2 ∧
      s(r.getVert β,m) ∈ c.path.edges ∧ s(r.getVert i,m) ∈ c.path.edges ∧
      (∀ y ∈ c.inside, y = m) := by
  let p := Walk.cons h (Walk.cons k.symm .nil)
  have free : Exterior r.support.toFinset p := by
    refine ⟨two_edge_path h k diff,?_⟩
    intro y hy H
    simp [p] at hy
    rcases hy with e | rfl | e
    · exact Or.inl e
    · exact (off (List.mem_toFinset.mp H)).elim
    · exact Or.inr e
  let c : Cable r (r.getVert β) := ⟨i,p,bound,free,by simp [p]⟩
  refine ⟨c,rfl,rfl,?_,?_,?_⟩
  · change s(r.getVert β,m) ∈ p.edges
    rw [Sym2.eq_swap]
    exact List.mem_cons_of_mem _ List.mem_cons_self
  · exact List.mem_cons_self
  · intro y hy
    obtain ⟨mem,ne,ne'⟩ := (c.mem_inside _).mp hy
    change y ∈ p.support at mem
    simp [p] at mem
    exact (mem.resolve_left ne).resolve_right ne'

theorem joined_cable (c : Cable r v) (h : G.Adj v m) (k : G.Adj (r.getVert β) m)
    (off : m ∉ r.support) (endOff : v ∉ r.support) (unused : m ∉ c.path.support)
    (diff : r.getVert c.pivot ≠ r.getVert β) :
    ∃ d : Cable r (r.getVert β), d.pivot = c.pivot ∧ d.path.length = c.path.length + 2 ∧
      s(r.getVert β,m) ∈ d.path.edges ∧ s(v,m) ∈ d.path.edges ∧
      (∀ y ∈ d.inside, y = m ∨ y = v ∨ y ∈ c.inside) := by
  have ne : v ≠ r.getVert β := fun eq => endOff (eq.symm ▸ r.getVert_mem_support _)
  have far : r.getVert β ∉ c.path.support := by
    intro mem
    exact (c.exterior.2 _ mem (List.mem_toFinset.mpr (r.getVert_mem_support _))).elim
      diff.symm ne.symm
  let p := Walk.cons h (Walk.cons k.symm .nil)
  have hp (y : V) : y ∈ p.support ↔ y = v ∨ y = m ∨ y = r.getVert β := by
    simp [p]
  have free : Exterior r.support.toFinset (c.path.append p) := by
    constructor
    · apply join_path c.exterior.1 (two_edge_path h k ne)
      intro y hy hy'
      rcases (hp y).mp hy' with e | rfl | rfl
      · exact e
      · exact (unused hy).elim
      · exact (far hy).elim
    · intro y hy H
      rcases (Walk.mem_support_append_iff _ _).mp hy with cy | py
      · exact Or.inl ((c.exterior.2 _ cy H).resolve_right (fun eq =>
          endOff (eq ▸ List.mem_toFinset.mp H)))
      · rcases (hp y).mp py with rfl | rfl | e
        · exact (endOff (List.mem_toFinset.mp H)).elim
        · exact (off (List.mem_toFinset.mp H)).elim
        · exact Or.inr e
  let d : Cable r (r.getVert β) :=
    ⟨c.pivot,c.path.append p,c.bound,free,by simp [p]⟩
  refine ⟨d,rfl,Walk.length_append _ _,?_,?_,?_⟩
  · change s(r.getVert β,m) ∈ (c.path.append p).edges
    rw [Walk.edges_append,List.mem_append,Sym2.eq_swap]
    exact Or.inr (List.mem_cons_of_mem _ List.mem_cons_self)
  · change s(v,m) ∈ (c.path.append p).edges
    rw [Walk.edges_append,List.mem_append]
    exact Or.inr List.mem_cons_self
  · intro y hy
    obtain ⟨mem,notX,notB⟩ := (d.mem_inside _).mp hy
    rcases (Walk.mem_support_append_iff c.path p).mp mem with cy | py
    · by_cases e : y = v
      · exact Or.inr (Or.inl e)
      · exact Or.inr (Or.inr ((c.mem_inside _).mpr ⟨cy,notX,e⟩))
    · rcases (hp y).mp py with e | e | e
      · exact Or.inr (Or.inl e)
      · exact Or.inl e
      · exact (notB e).elim

end LargeTransversals.Upper.Search.Restore

end
