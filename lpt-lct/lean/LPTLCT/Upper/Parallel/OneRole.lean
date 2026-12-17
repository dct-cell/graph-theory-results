module

public import LPTLCT.Upper.Parallel.OneRolePart1

@[expose] public section

section

noncomputable section

namespace LargeTransversals.Upper.Poly

open Finset Search Inherit Splice

variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : Set (Finset V)} {X : Finset V} {a : ArmParams}
    {z : Arms G F X 0 a} {M cap j : ℕ} {fr : Frame z.t} {group : ℕ → ℕ}

namespace SoloStrip

/-- If each cut is entirely on one side of a strip, the strip lies in
one gap of the current ordered list. -/
theorem locate (L : Ladder z M cap j fr group) (g : ℕ) (l : Fin j)
    (r : Fin 24) (cs : List Cut) (valid : ∀ c ∈ cs, c.lo < c.hi)
    (ordered : cs.Pairwise fun c d => c.hi < d.lo)
    (clear : ∀ c ∈ cs, Clear L g l r c) :
    ∃ left right : List Cut, cs = left ++ right ∧
      (∀ c ∈ left, ∀ i, ∀ p ∈ L.options l g (place M r i), c.hi < ((L.layer l).band p).lo) ∧
      (∀ c ∈ right, ∀ i, ∀ p ∈ L.options l g (place M r i), ((L.layer l).band p).hi < c.lo) := by
  induction cs with
  | nil => exact ⟨[],[],rfl,by simp⟩
  | cons c cs ih =>
    obtain ⟨first,ord⟩ := List.pairwise_cons.mp ordered
    rcases clear c List.mem_cons_self with before | after
    · obtain ⟨left,right,eq,lo,hi⟩ :=
        ih (fun d hd => valid d (List.mem_cons_of_mem _ hd)) ord
          (fun d hd => clear d (List.mem_cons_of_mem _ hd))
      refine ⟨c :: left,right,by rw [eq,List.cons_append],?_,hi⟩
      intro d hd
      rcases List.mem_cons.mp hd with rfl | hd
      · exact before
      · exact lo d hd
    · refine ⟨[],c :: cs,rfl,by simp,?_⟩
      intro d hd i p hp
      rcases List.mem_cons.mp hd with rfl | hd
      · exact after i p hp
      · exact (after i p hp).trans ((valid c List.mem_cons_self).trans (first d hd))

end SoloStrip

/-- A single active group has one common strip of six columns, independent
of the choice of labels and representatives. The twenty original obstacles
are charged once. All other cuts lie in disjoint zones of earlier steps,
so their number does not reduce the supply of columns. -/
theorem solo_strip (A : Panel j) (L : Ladder z M cap j fr A.group)
    (zn : Zoned A L) (g : ℕ) (ok : A.Active g) (nonempty : (L.fiber 0 g).Nonempty)
    (l : Fin j) (initial cs : List Cut) (small : initial.length ≤ 20)
    (short : ∀ c ∈ initial, 50*(c.hi-c.lo) ≤ z.d.length)
    (layout : Splice.Layout z.t.p.length cs)
    (guard : ∀ c ∈ cs, (∃ c' ∈ initial, c.lo = c'.lo ∧ c.hi = c'.hi) ∨
      ∃ q : Fin j, q < l ∧ (A.zone g q).lo ≤ c.lo ∧ c.hi ≤ (A.zone g q).hi) :
    ∃ (ix : Fin 6 → Fin (slotCount M)) (left right : List Cut),
      StrictMono ix ∧ cs = left ++ right ∧
      (∀ c ∈ left, ∀ i, ∀ p ∈ L.options l g (ix i), c.hi < ((L.layer l).band p).lo) ∧
      (∀ c ∈ right, ∀ i, ∀ p ∈ L.options l g (ix i), ((L.layer l).band p).hi < c.lo) := by
  obtain ⟨r,live⟩ := SoloStrip.free L g l initial small short
  have clear (c : Cut) (hc : c ∈ cs) : SoloStrip.Clear L g l r c := by
    rcases guard c hc with ⟨c',hc',lo,hi⟩ | ⟨q,hq,lo,hi⟩
    · unfold SoloStrip.Clear
      rw [lo,hi]
      exact live c' hc'
    rcases ok q l hq.ne with before | after
    · left
      intro i p hp
      have held := zn.slots nonempty l (SoloStrip.place M r i)
      exact hi.trans_lt (Nat.lt_of_lt_of_le before
        (held.1.trans (Hull.Bank.cover L hp).1))
    · right
      intro i p hp
      have held := zn.slots nonempty l (SoloStrip.place M r i)
      exact ((Hull.Bank.cover L hp).2.trans held.2).trans_lt (Nat.lt_of_lt_of_le after lo)
  obtain ⟨left,right,h⟩ := SoloStrip.locate L g l r cs (fun c hc => (layout.valid c hc).1)
    layout.ordered clear
  exact ⟨SoloStrip.place M r,left,right,SoloStrip.inc M r,h⟩

end LargeTransversals.Upper.Poly

end

end

section

noncomputable section

/-!
# Keeping the original cuts separate from the inserted ones

A request initially has at most twenty cuts. Every further cut is entirely
contained in the zone of the step that inserted it. Thus at an active
group all these additional cuts are disjoint from every later candidate
strip, and only the original twenty cuts are charged when selecting it.
-/

namespace LargeTransversals.Upper.Poly.Solo
open SimpleGraph Finset Search Inherit Splice Restore

variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : Set (Finset V)} {X : Finset V} {a : ArmParams}
    {z : Arms G F X 0 a} {M cap j r base : ℕ} {fr : Frame z.t} {A : Panel j}
    {pos : Fin r → ℕ} {cs ds : List Cut} {E : Finset V}

/-- Each coordinate pair comes from the original list or from an
already processed zone. The labels at the ends may have changed. -/
def Guard (A : Panel j) (g n : ℕ) (initial cs : List Cut) : Prop :=
  ∀ c ∈ cs, (∃ e ∈ initial, c.lo = e.lo ∧ c.hi = e.hi) ∨
    ∃ q : Fin j, q.val < n ∧ (A.zone g q).lo ≤ c.lo ∧ c.hi ≤ (A.zone g q).hi

theorem Guard.start (A : Panel j) (g : ℕ) (cs : List Cut) :
    Guard A g 0 cs cs :=
  fun c hc => .inl ⟨c,hc,rfl,rfl⟩

theorem Guard.next {g : ℕ} {initial : List Cut} {l : Fin j}
    {L : Ladder z M cap j fr A.group} {depth : j ≤ M}
    {U : Picked (way L g depth l) pos E}
    (h : Guard A g l.val initial cs) (zn : Zoned A L)
    (roots : ∀ i, pos i ∈ (side L g l.val).roots)
    (out : U.LaysOut base cs ds) :
    Guard A g (l.val+1) initial ds := by
  intro c hc
  rcases out.mem.mp hc with ⟨e,he,rfl⟩ | ⟨i,rfl⟩
  · rcases h e he with old | ⟨q,lt,bounds⟩
    · exact Or.inl old
    exact Or.inr ⟨q,Nat.lt_succ_of_lt lt,bounds⟩
  obtain ⟨k,hk⟩ := U.eligible i
  have sub := zn g l k _ (allowed (roots _) hk)
  have hcut := U.extent roots base i
  exact Or.inr ⟨l,Nat.lt_succ_self _,sub.1.trans hcut.1,hcut.2.2.trans sub.2⟩

/-- A stage has a fixed set of admissible coordinates for each label.
The exception set and the original cuts are supplied later. -/
def Staged (L : Ladder z M cap j fr A.group) (g n : ℕ) : Prop :=
  ∃ T : ℕ → Finset ℕ,
    (∀ x ∈ (side L g n).roots, (T x).card ≤ footprintBound M (j-n)) ∧
    ∀ {r base : ℕ} {pos : Fin r → ℕ} {cs : List Cut} {E : Finset V}
      (initial : List Cut), initial.length ≤ 20 →
      (∀ c ∈ initial, 50 * (c.hi - c.lo) ≤ z.d.length) → E.card ≤ 100 →
      Guard A g n initial cs →
      Request z.t M z.d.length (j-n) (side L g n) pos cs E base →
      ∃ (selected : Finset Band) (u : V ⊕ ℕ) (p : (Over G).Walk u u),
        Stage z (j-n) cap base (side L g n) pos cs E (sitesFor T pos) selected p

theorem stages (A : Panel j) (L : Ladder z M cap j fr A.group)
    (zn : Zoned A L) (g : ℕ) (ok : A.Active g) (depth : j ≤ M)
    (nonempty : (L.fiber 0 g).Nonempty) (n : ℕ) (hn : n ≤ j) :
    Staged L g n := by
  induction hn using Nat.decreasingInduction with
  | self =>
    unfold Staged
    rw [Nat.sub_self]
    obtain ⟨T,small,provision⟩ := (side_end L g).stages M cap
    exact ⟨T,small,fun _ _ _ _ _ req => provision req⟩
  | of_succ n h ih =>
    let l : Fin j := ⟨n,h⟩
    obtain ⟨T,bound,older⟩ := ih
    unfold Staged
    rw [show j - n = j - (n+1) + 1 by omega]
    let S := way L g depth l
    refine ⟨S.allSites T,S.allSites_bound bound,?_⟩
    intro r base pos cs E initial small short few guard req
    obtain ⟨ix,left,right,inc,split,low,high⟩ :=
      solo_strip A L zn g ok nonempty l initial cs small short req.layout guard
    obtain ⟨U,ds,out⟩ := insert_layer L g depth l req.arity req.roots req.layout
      req.exposed few ix left right inc split low high
    obtain ⟨selected,u,p,stage⟩ :=
      older initial small short few (guard.next zn req.roots out) (out.earlier req)
    exact ⟨_,_,p,out.advance req stage⟩

end LargeTransversals.Upper.Poly.Solo

end

end

section

noncomputable section

/-!
# A single role in one active panel

All earlier choices are confined to the pointer chain of the current
group. A fixed list of column options suffices for every subsequent
test. An empty group admits no test of positive arity.
-/

namespace LargeTransversals.Upper.Poly
open SimpleGraph Finset Search Inherit Splice Restore

variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : Set (Finset V)} {X : Finset V} {a : ArmParams}
    {z : Arms G F X 0 a} {M cap j r base : ℕ} {fr : Frame z.t} {A : Panel j}
    {pos : Fin r → ℕ} {cs ds : List Cut} {E : Finset V}

/-- Realize every single-role trial in the physical graph. -/
theorem solo (A : Panel j) (L : Ladder z M cap j fr A.group) (zn : Zoned A L)
    (g : ℕ) (ok : A.Active g) (depth : j ≤ M) :
    Search.Inherit.Realization z M cap j (Poly.groupFrame fr A.group g) := by
  rw [← Solo.side_zero L g]
  by_cases nonempty : (L.fiber 0 g).Nonempty
  · have stage := Solo.stages A L zn g ok depth nonempty 0 (Nat.zero_le _)
    unfold Solo.Staged at stage
    rw [Nat.sub_zero] at stage
    obtain ⟨T,bound,provide⟩ := stage
    refine ⟨T,bound,?_⟩
    intro r pos cs E h
    obtain ⟨selected,u,p,trial⟩ :=
      provide cs h.small h.narrow h.few (Solo.Guard.start _ _ _) (h.request depth)
    exact ⟨selected,u,p,trial.top depth⟩
  refine ⟨fun _ => ∅,fun _ _ => Nat.zero_le _,?_⟩
  intro r pos cs E h
  have arity := h.arity
  exact (nonempty ⟨_,h.roots ⟨0,by omega⟩⟩).elim

end LargeTransversals.Upper.Poly

end

end
