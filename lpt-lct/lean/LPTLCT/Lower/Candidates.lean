module

public import LPTLCT.Lower.LinkAccounting

@[expose] public section

section

namespace LargeTransversals.Board
open Finset SimpleGraph
open scoped Sym2

/-! ## The fixed paths through the pieces of an ordinary block and a terminal -/

open Comparison Gadget Plus Site Wire
variable {s : Scale} {I V : Type} [DecidableEq I] [DecidableEq V] {n d h : ℕ}
    (z : Board s I V n)

/-- One tile, including its outgoing peg unless the tile is last. -/
def slab (b : Block I s.k) (j : Place s) : Finset V :=
  z.bin (z.strip b j) ∪
    if h : j.val < 10*s.r then {z.peg b ⟨j.val,h⟩} else ∅

lemma slab_cases {b : Block I s.k} {i : Place s} {v : V} (mem : v ∈ z.slab b i) :
    v ∈ z.bin (z.strip b i) ∨ ∃ k : Peg s, k.val = i.val ∧ z.peg b k = v := by
  rcases mem_union.mp mem with a | a
  · exact Or.inl a
  right
  split at a
  next h => exact ⟨⟨i.val,h⟩,rfl,(mem_singleton.mp a).symm⟩
  contradiction

lemma slabs_disjoint (b : Block I s.k) (i j : Place s) (ne : i ≠ j) :
    Disjoint (z.slab b i) (z.slab b j) := by
  apply Finset.disjoint_left.mpr
  intro v a c
  rcases z.slab_cases a with ai | ⟨k,hk,h⟩ <;>
    rcases z.slab_cases c with cj | ⟨l,hl,e⟩
  · exact ne (z.strip_inj b (z.bins_equal ai cj))
  · exact Finset.disjoint_left.mp (z.pegs_bin _ _) (e ▸ z.peg_mem b l) ai
  · exact Finset.disjoint_left.mp (z.pegs_bin _ _) (h ▸ z.peg_mem b k) cj
  have : k=l := z.peg_inj b (h.trans e.symm)
  exact ne (Fin.ext (hk.symm.trans ((congrArg Fin.val this).trans hl)))

lemma slabs_cover (b : Block I s.k) :
    univ.biUnion (z.slab b) = z.pegs b ∪ z.bank b := by
  ext v
  constructor
  · intro m
    obtain ⟨j,_,mem⟩ := mem_biUnion.mp m
    rcases z.slab_cases mem with inside | ⟨k,_,hk⟩
    · exact mem_union_right _ (z.bank_mem.mpr ⟨j,inside⟩)
    exact mem_union_left _ (z.mem_pegs.mpr ⟨k,hk⟩)
  intro m
  rcases mem_union.mp m with peg | middle
  · obtain ⟨k,rfl⟩ := z.mem_pegs.mp peg
    refine mem_biUnion.mpr ⟨k.castSucc,mem_univ _,mem_union_right _ ?_⟩
    rw [dite_eq_left (show (k.castSucc).val < 10*s.r from k.isLt)]
    exact mem_singleton_self _
  obtain ⟨j,m⟩ := z.bank_mem.mp middle
  exact mem_biUnion.mpr ⟨j,mem_univ _,mem_union_left _ m⟩

def station (b : Block I s.k) (i : Fin (10*s.r+2)) : V :=
  if h : i.val = 0 then z.start b else
    if h' : i.val ≤ 10*s.r then z.peg b ⟨i.val-1,by omega⟩
    else z.back (z.strip b (Fin.last _))

omit [DecidableEq V] in
lemma station_first (b : Block I s.k) : z.station b 0 = z.start b := by simp [station]
omit [DecidableEq V] in
lemma station_last (b : Block I s.k) :
    z.station b (Fin.last _) = z.back (z.strip b (Fin.last _)) := by simp [station]

omit [DecidableEq V] in
lemma at_station (b : Block I s.k) (j : Place s) :
    z.entry (z.strip b j) = some (z.station b j.castSucc) := by
  simp only [entry,strip,station,Fin.val_castSucc]
  split
  · rfl
  rw [dite_eq_left (show j.val ≤ 10*s.r by exact Nat.le_of_lt_succ j.isLt)]

variable [Fintype V]

namespace Works
variable {z} (w : z.Works d h) (bottom : SimpleGraph V)

theorem passage (u : z.Key) (x : V) (entry : z.entry u = some x) :
    ∃ l : Leg (w.graph bottom) x (z.back u) (z.bin u),
      ∀ i j : Fin (z.Len u), i.val+1=j.val → 0 < l.a (z.pos u i) (z.pos u j) := by
  have inEdge : ∀ i : Fin (z.Len u), i.val=0 → (w.graph bottom).Adj x (z.pos u i) := by
    intro i hi
    have eq : z.pos u i = z.front u := congrArg _ (Fin.ext hi)
    rw [eq]
    exact w.enter bottom _ _ entry
  have big : 4 ≤ z.Len u := long z.d _
  obtain ⟨l,_,all⟩ := Leg.through (z.pos u) (z.pos_inj _) inEdge (w.chain bottom u)
    ⟨z.Len u-1,by omega⟩ (by simp; omega)
  exact ⟨l,all⟩

theorem segment (b : Block I s.k) (j : Place s) :
    Nonempty (Leg (w.graph bottom) (z.station b j.castSucc)
      (z.station b j.succ) (z.slab b j)) := by
  obtain ⟨l,_⟩ := w.passage bottom _ _ (z.at_station b j)
  by_cases small : j.val < 10*s.r
  · let k : Peg s := ⟨j.val,small⟩
    have endpt : z.station b j.succ = z.peg b k := by
      simp [station,small,k]
    have exit : z.exit (z.strip b j) = some (z.peg b k) := by
      simp only [Board.exit,strip,dite_eq_left small,k]
    have dis : Disjoint (z.bin (z.strip b j)) {z.peg b k} :=
      (z.pegs_bin b _).symm.mono_right (singleton_subset_iff.mpr (z.peg_mem _ _))
    rw [endpt,slab,dite_eq_left small]
    exact ⟨l.join (Leg.single (w.leave bottom _ _ exit)) dis⟩
  have eq : j = Fin.last (10*s.r) :=
    Fin.ext (show j.val = 10*s.r from le_antisymm (Nat.le_of_lt_succ j.isLt) (by omega))
  have next : j.succ = Fin.last (10*s.r+1) := by rw [eq]; rfl
  rw [next,z.station_last,slab,dite_eq_right small,union_empty,← eq]
  exact ⟨l⟩

theorem strip_leg (b : Block I s.k) :
    Nonempty (Leg (w.graph bottom) (z.start b) (z.back (z.strip b (Fin.last _)))
      (z.pegs b ∪ z.bank b)) := by
  let l := fun j => Classical.choice (w.segment bottom b j)
  have count : ∀ v, present (z.pegs b ∪ z.bank b) v =
      ∑ j : Place s, present (z.slab b j) v := by
    intro v
    rw [← z.slabs_cover]
    exact present_sum _ (z.slabs_disjoint b) _
  have L := Leg.series (z.station b) (z.slab b) l count
  rw [z.station_first,z.station_last] at L
  exact ⟨L⟩

end Works
end LargeTransversals.Board

end

section

namespace LargeTransversals.Board
open Finset SimpleGraph
open scoped Sym2

/-! ## Producing the routes required by the pair construction -/

open Plus Gadget Comparison Site
variable {s : Scale} {I V : Type} [DecidableEq I] [DecidableEq V] [Fintype V]
    {n d h : ℕ} {z : Board s I V n}

namespace Works
variable (w : z.Works d h) (bottom : SimpleGraph V)

theorem strand (e : Aux.V I) (a : Edge) :
    ∃ l : Strand (w.graph bottom) ((z.cell e).node (src a))
      ((z.cell e).node (dst a)) ((z.cell e).box a),
      a = seamEdge → 0 < l.a ((z.cell e).gap false) ((z.cell e).gap true) := by
  rw [z.cell_node,z.cell_node,z.cell_box]
  by_cases hs : a = special
  · subst a
    rw [z.room_special]
    obtain ⟨l⟩ := w.strip_leg bottom (.inl e)
    have he : z.exit (z.strip (.inl e) (Fin.last _)) =
        some (z.orig e (dst special)) := by simp [Board.exit,strip,stop]
    exact ⟨l.finish (w.leave bottom _ _ he),fun he => (seam_ne he.symm).elim⟩
  let r : Ordinary := ⟨a,hs⟩
  rw [show z.room e a = z.bin (z.plain e r) from z.room_plain e r]
  obtain ⟨l,step⟩ := w.passage bottom (z.plain e r) (z.orig e (src a)) rfl
  let right := w.leave bottom (z.plain e r) (z.orig e (dst a)) rfl
  refine ⟨l.finish right, ?_⟩
  intro ha
  subst a
  have pos : 0 < l.a ((z.cell e).gap false) ((z.cell e).gap true) :=
    step ⟨0,by have a : 4 ≤ z.Len (z.plain e r) := long z.d _; omega⟩
      ⟨1,by have a : 4 ≤ z.Len (z.plain e r) := long z.d _; omega⟩ rfl
  exact Nat.add_pos_left pos _

theorem cables (e : Aux.V I) : Nonempty (Cables (w.graph bottom) (z.cell e)) := by
  choose l good using w.strand bottom e
  exact ⟨l,good _ rfl⟩

omit [Fintype V] in
theorem joint_edge (e : Aux.V I) :
    (w.graph bottom).Adj (z.gap e false) (z.gap e true) :=
  w.chain bottom _ _ _ rfl

omit [Fintype V] in
lemma seams [Fintype I] (f : Sym2 V) (hf : f ∈ z.labelling.seams) :
    f ∈ (w.graph bottom).edgeSet := by
  obtain ⟨e,_,rfl⟩ := mem_image.mp hf
  exact w.joint_edge bottom e

end Works

variable [Fintype I]

theorem candidates (z : Board s I V n) (w : z.Works d h) (size : Fintype.card I = s.m)
    (good : Aux.Good z.P s.len) : Candidates s (w.graph z.bottom) z.labelling := by
  classical
  apply Tour.Input.candidates
  exact {
    m := size
    P := z.P
    good := good
    L := z.L
    c := z.cell
    f := fun e => Classical.choice (w.cables z.bottom e)
    tail := z.tail
    size := z.tail_size
    endpt := fun t => z.back (z.strip (.inr t) (Fin.last _))
    leg := fun t => Classical.choice (w.strip_leg z.bottom (.inr t))
    regionSep := z.region_separate
    tailSep := z.tail_separate
    free := z.region_tail
    regionLabel := fun e x hx => congrArg Subtype.val (z.index_region e x hx)
    tailLabel := fun t x hx => congrArg Subtype.val (z.index_terminal t x (z.tail_owner hx))
    link := z.tour_edge w }

end LargeTransversals.Board

end
