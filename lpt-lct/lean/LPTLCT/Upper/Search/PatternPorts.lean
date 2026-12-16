module

public import LPTLCT.Upper.Search.InheritSupply
public import Mathlib.Data.Fin.Basic

@[expose] public section

section

/-!
# The six orders and the separated arrangements of a matrix of first arrivals

The position coordinates have already been rotated to begin at the
relevant sector. No comparison of different options in a single row is
required. Only one of those options will be used.
-/

namespace LargeTransversals.Upper.Search.Pattern

abbrev Matrix := Fin 6 → Fin 3 → ℕ

/-- A homogeneous comparison on two distinct rows. -/
inductive Shape where
  | row (inc : Bool)
  | col (groupsInc withinInc : Bool)
  deriving DecidableEq, Repr

/-- Test for whether an entry in column `a` of the *earlier* row
precedes one in column `b` of the later row. -/
def Shape.test (s : Shape) (a b : Fin 3) : Bool :=
  match s with
  | .row inc => inc
  | .col g w => if a = b then w else if a < b then g else !g

def Shape.Fits (s : Shape) (f : Matrix) : Prop :=
  ∀ i j, i < j → ∀ a b, f i a ≠ f j b ∧ (f i a < f j b ↔ s.test a b = true)

def Contacts (inc : Bool) (t : Matrix) : Prop :=
  ∀ i j, i < j → ∀ a, t i a ≠ t j a ∧ (t i a < t j a ↔ inc = true)

/-- Here `ypb` and `ybp` refer to one pair of sectors, the last two
cases to different sector pairs. -/
inductive Layout where
  | initial
  | ypb
  | ybp
  | gatesFirst
  | parentsFirst
  deriving DecidableEq, Repr

def RowsOrdered (f : Matrix) : Prop :=
  ∀ i j, i < j → ∀ a b, f i a < f j b

def ColsOrdered (f : Matrix) : Prop :=
  ∀ a b, a < b → ∀ i j, f i a < f j b

def Before (f g : Matrix) : Prop :=
  ∀ i a j b, f i a < g j b

/-- In a separated pair of sectors a single selected entry has its own
two cuts in the specified order. Different rows lie in disjoint pairs. -/
def Interleaved (f g : Matrix) : Prop :=
  (∀ i a, f i a < g i a) ∧ (∀ i j, i < j → ∀ a b, g i a < f j b)

def Layout.Separated (l : Layout) (y p t : Matrix) : Prop :=
  match l with
  | .initial => Before y t
  | .ypb => Before y p ∧ Before p t
  | .ybp => Before y t ∧ Before t p
  | .gatesFirst => Interleaved y p ∧ Before p t
  | .parentsFirst => Interleaved p y ∧ Before y t

structure Layout.Arranged (l : Layout) (y p t : Matrix) : Prop where
  gates : RowsOrdered y
  blocks : ColsOrdered t
  order : l.Separated y p t

/-- Complete input for the order test. In the initial case the first
parent comparison can be filled with the increasing row order of `y`,
by using `p := y`. -/
structure ArrayFits (l : Layout) (sp sd : Shape) (inc : Bool)
    (y p d t : Matrix) : Prop where
  arranged : l.Arranged y p t
  parent : sp.Fits p
  detour : sd.Fits d
  contact : Contacts inc t

theorem RowsOrdered.fits {y : Matrix} (h : RowsOrdered y) : (Shape.row true).Fits y := by
  intro i j hij a b
  have h' := h i j hij a b
  exact ⟨Nat.ne_of_lt h', iff_of_true h' rfl⟩

end LargeTransversals.Upper.Search.Pattern

end

section

/-!
# A test in either orientation

Read the coordinates on the original opened track. The exceptional
set below consists exactly of the endpoints of the cuts. In particular
it is unchanged as a set if the cuts are reordered.
-/

namespace LargeTransversals.Upper.Search.Pattern
open Finset

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} {P : Finset V} {σ : ℕ}

def flip (rev : Bool) (n x : ℕ) : ℕ := if rev then n - x else x

def flipSites (rev : Bool) (n : ℕ) (cs : List Splice.Cut) : List Splice.Cut :=
  if rev then Splice.mirror n cs else cs

def edgeSet (t : Track G P σ) (cs : List Splice.Cut) : Finset V :=
  (cs.map fun c => t.p.getVert c.lo).toFinset ∪
    (cs.map fun c => t.p.getVert c.hi).toFinset

variable {t : Track G P σ} {v : V} {cs : List Splice.Cut}
  {rev : Bool} {n r d : ℕ} {pos : Fin r → ℕ} {A : Inherit.Frame t}

@[simp] theorem flip_length (rev : Bool) (n : ℕ) (cs : List Splice.Cut) :
    (flipSites rev n cs).length = cs.length := by
  cases rev <;> simp [flipSites]

theorem flip_flip (rev : Bool) {n x : ℕ} (hx : x ≤ n) :
    flip rev n (flip rev n x) = x := by
  cases rev
  · rfl
  · change n - (n - x) = x
    omega

theorem flip_le (rev : Bool) {n x : ℕ} (hx : x ≤ n) : flip rev n x ≤ n := by
  cases rev
  · exact hx
  · exact Nat.sub_le _ _

theorem mem_edgeSet :
    v ∈ edgeSet t cs ↔ ∃ c ∈ cs, v = t.p.getVert c.lo ∨ v = t.p.getVert c.hi := by
  simp only [edgeSet, mem_union, List.mem_toFinset, List.mem_map]
  grind

theorem mem_edgeSet_flip :
    v ∈ edgeSet t (flipSites rev n cs) ↔
      ∃ c ∈ cs, v = t.p.getVert (flip rev n c.lo) ∨ v = t.p.getVert (flip rev n c.hi) := by
  cases rev
  · exact mem_edgeSet
  · rw [mem_edgeSet]
    constructor
    · rintro ⟨c,hc,e⟩
      obtain ⟨q,hq,rfl⟩ := Splice.mem_mirror.mp hc
      exact ⟨q,hq,e.symm⟩
    · rintro ⟨c,hc,e⟩
      exact ⟨c.flip n,Splice.mem_mirror.mpr ⟨_,hc,rfl⟩,e.symm⟩

theorem edgeSet_card_le (t : Track G P σ) (cs : List Splice.Cut) :
    (edgeSet t cs).card ≤ 2 * cs.length := by
  unfold edgeSet
  apply (card_union_le _ _).trans
  rw [two_mul]
  refine Nat.add_le_add ((List.toFinset_card_le _).trans ?_)
    ((List.toFinset_card_le _).trans ?_) <;> simp

theorem flip_layout (rev : Bool) (h : Splice.Layout n cs) :
    Splice.Layout n (flipSites rev n cs) := by
  cases rev
  · exact h
  · exact h.mirror

theorem flip_exposed (rev : Bool) (h : Splice.Layout n cs) (e : Splice.Exposed cs pos 12) :
    Splice.Exposed (flipSites rev n cs) (fun i => flip rev n (pos i)) 12 := by
  cases rev
  · exact e
  · exact e.mirror h

theorem flip_port {a u : ℕ} (rev : Bool) (n : ℕ) :
    Splice.port (flipSites rev n cs) a u ↔
      ∃ x, Splice.port cs a x ∧ u = flip rev n x := by
  cases rev
  · simp [flipSites, flip]
  · exact Splice.mirror_port _ _ _

theorem flip_narrow (rev : Bool) (h : Splice.Layout n cs)
    (hn : ∀ c ∈ cs, 50 * (c.hi-c.lo) ≤ d) :
    ∀ c ∈ flipSites rev n cs, 50 * (c.hi-c.lo) ≤ d := by
  cases rev
  · exact hn
  · intro c hc
    obtain ⟨q,hq,rfl⟩ := Splice.mem_mirror.mp hc
    have hq' := h.valid _ hq
    have hn' := hn _ hq
    simp only [Splice.Cut.flip]
    omega

/-- Instantiate the interface of the preceding class, allowing any
specified exceptional vertices in addition to the cut endpoints. -/
theorem toTestWith {E : Finset V} (rev : Bool)
    (h : Splice.Layout t.p.length cs) (e : Splice.Exposed cs pos 12)
    (arity : r = 2 ∨ r = 4 ∨ r = 6)
    (roots : ∀ i, flip rev t.p.length (pos i) ∈ A.roots)
    (order : StrictMono (fun i => A.rank (flip rev t.p.length (pos i))))
    (small : cs.length ≤ 20)
    (narrow : ∀ c ∈ cs, 50 * (c.hi-c.lo) ≤ d)
    (few : E.card ≤ 100) (cover : edgeSet t (flipSites rev t.p.length cs) ⊆ E) :
    Inherit.Test t d A (fun i => flip rev t.p.length (pos i))
      (flipSites rev t.p.length cs) E := by
  refine ⟨arity, roots, order, flip_layout rev h, flip_exposed rev h e, ?_,
    flip_narrow rev h narrow, few, ?_⟩
  · simpa only [flip_length] using small
  · intro c hc
    exact ⟨cover (mem_edgeSet.mpr ⟨c,hc,Or.inl rfl⟩),
      cover (mem_edgeSet.mpr ⟨c,hc,Or.inr rfl⟩)⟩

theorem toTest (rev : Bool)
    (h : Splice.Layout t.p.length cs) (e : Splice.Exposed cs pos 12)
    (arity : r = 2 ∨ r = 4 ∨ r = 6)
    (roots : ∀ i, flip rev t.p.length (pos i) ∈ A.roots)
    (order : StrictMono (fun i => A.rank (flip rev t.p.length (pos i))))
    (small : cs.length ≤ 20)
    (narrow : ∀ c ∈ cs, 50 * (c.hi-c.lo) ≤ d) :
    Inherit.Test t d A (fun i => flip rev t.p.length (pos i))
      (flipSites rev t.p.length cs) (edgeSet t (flipSites rev t.p.length cs)) := by
  apply toTestWith rev h e arity roots order small narrow _ (fun _ hx => hx)
  apply (edgeSet_card_le _ _).trans
  rw [flip_length]
  omega

end LargeTransversals.Upper.Search.Pattern

end

section

/-!
# Transfer between a current track and the original track

Vertices at positions `i` and `i+1` are interchanged when reading a
rail edge from the other end. The edge index therefore transforms by
`n-(i+1)`, whereas the vertex index transforms by `n-i`.
-/

namespace LargeTransversals.Upper.Search.Pattern
open SimpleGraph Splice Restore

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} {P : Finset V} {σ : ℕ}
  {cs : List Splice.Cut} {n i x y : ℕ}

def oriented (t : Track G P σ) (rev : Bool) : Track G P σ :=
  if rev then t.reverse else t

def flipEdge (rev : Bool) (n i : ℕ) : ℕ :=
  if rev then n - (i+1) else i

@[simp] theorem oriented_length (t : Track G P σ) (rev : Bool) :
    (oriented t rev).p.length = t.p.length := by
  cases rev
  · rfl
  · exact Walk.length_reverse _

theorem oriented_get (t : Track G P σ) (rev : Bool) (x : ℕ) :
    (oriented t rev).p.getVert x = t.p.getVert (flip rev t.p.length x) := by
  cases rev
  · rfl
  · exact Walk.getVert_reverse _ _

theorem flip_get (t : Track G P σ) (rev : Bool) (hx : x ≤ t.p.length) :
    (oriented t rev).p.getVert (flip rev t.p.length x) = t.p.getVert x := by
  rw [oriented_get, flip_flip _ hx]

theorem flip_set (t : Track G P σ) (rev : Bool) (cs : List Splice.Cut) :
    edgeSet t (flipSites rev t.p.length cs) = edgeSet (oriented t rev) cs := by
  ext x
  rw [mem_edgeSet_flip, mem_edgeSet]
  simp only [oriented_get]

theorem flipEdge_lt (rev : Bool) (hi : i < n) : flipEdge rev n i < n := by
  cases rev
  · exact hi
  · change n - (i+1) < n
    omega

theorem flipEdge_flipEdge (rev : Bool) (hi : i < n) :
    flipEdge rev n (flipEdge rev n i) = i := by
  cases rev
  · rfl
  · change n - (n - (i+1) + 1) = i
    omega

theorem flip_cross (rev : Bool) (hx : x ≤ n) (hy : y ≤ n) (hi : i < n) :
    Cross (flip rev n x) (flip rev n y) (flipEdge rev n i) ↔ Cross x y i := by
  cases rev
  · rfl
  · change Cross (n-x) (n-y) (n-(i+1)) ↔ Cross x y i
    unfold Cross
    omega

theorem flip_between (rev : Bool) (hx : x ≤ n) (hy : y ≤ n) (hi : i ≤ n) :
    Between (flip rev n x) (flip rev n y) (flip rev n i) ↔ Between x y i := by
  cases rev
  · rfl
  · change Between (n-x) (n-y) (n-i) ↔ Between x y i
    unfold Between
    omega

theorem flip_keep (rev : Bool) (hi : i < n) :
    keep (flipSites rev n cs) (flipEdge rev n i) ↔ keep cs i := by
  cases rev
  · rfl
  · change keep (mirror n cs) (n-(i+1)) ↔ keep cs i
    constructor
    · intro h c hc
      have e := h _ (mem_mirror.mpr ⟨c,hc,rfl⟩)
      simp only [Splice.Cut.flip] at e
      omega
    · intro h c hc
      obtain ⟨q,hq,rfl⟩ := mem_mirror.mp hc
      have e := h _ hq
      simp only [Splice.Cut.flip]
      omega

theorem flip_rail (t : Track G P σ) (rev : Bool) (hi : i < t.p.length) :
    Splice.railEdge (oriented t rev) i = Splice.railEdge t (flipEdge rev t.p.length i) := by
  cases rev
  · rfl
  · unfold Splice.railEdge
    rw [oriented_get, oriented_get]
    simp only [flip, flipEdge, ↓reduceIte]
    rw [show t.p.length - (i+1) + 1 = t.p.length - i by omega, Sym2.eq_swap]

theorem flip_edge (t : Track G P σ) (rev : Bool) (hi : i < t.p.length) :
    Restore.edge ((oriented t rev).p.map (embed G)) i = Splice.railEdge t (flipEdge rev t.p.length i) := by
  rw [← flip_rail t rev hi]
  rw [Restore.edge, Splice.railEdge, Walk.getVert_map, Walk.getVert_map]
  rfl

theorem flip_sound (t : Track G P σ) (rev : Bool) {u v : V ⊕ ℕ}
    {p : (Over G).Walk u v} (hx : x ≤ t.p.length) :
    Sound ((oriented t rev).p.map (embed G)) p x ↔
      Sound (t.p.map (embed G)) p (flip rev t.p.length x) := by
  cases rev
  · rfl
  · change Sound (t.reverse.p.map (embed G)) p x ↔
      Sound (t.p.map (embed G)) p (t.p.length - x)
    have f := RailFlip.track t
    have hn : (t.p.map (embed G)).length = t.p.length := Walk.length_map _ _
    constructor
    · intro h
      have hs := f.symm.sound (x := x) (by rw [f.length,hn]; exact hx) h
      rwa [f.length,hn] at hs
    · intro h
      have hs := f.sound (x := t.p.length - x) (by rw [hn]; exact Nat.sub_le _ _) h
      rwa [hn,Nat.sub_sub_self hx] at hs

theorem flip_loss (rev : Bool) (h : Splice.Layout n cs) :
    loss (flipSites rev n cs) = loss cs := by
  cases rev
  · rfl
  · change loss (mirror n cs) = loss cs
    rw [loss, loss, mirror, List.map_map, List.map_reverse, List.sum_reverse]
    apply congrArg List.sum
    apply List.map_congr_left
    intro c hc
    have := h.valid c hc
    simp only [Function.comp_apply, Splice.Cut.flip]
    omega

end LargeTransversals.Upper.Search.Pattern

end

section

/-!
# Formal cuts in a first-arrival test

An entry records a row and a column, in that order. A contact cable
has the name of its row, a gate-to-parent cable has that name plus six,
and the detours are numbered from twelve. At a detour the two extreme
positions have offset zero, followed by the successive interior pairs.
-/

namespace LargeTransversals.Upper.Search.Pattern

abbrev Entry := Fin 6 × Fin 3

def atEntry (f : Matrix) (a : Entry) : ℕ := f a.1 a.2

/-- Four kinds of cut. Only initial searches use `root`. -/
inductive Cut where
  | root (a : Entry)
  | gate (a : Entry)
  | parent (a : Entry)
  | receiver (a b : Entry)
  deriving DecidableEq, Repr

/-- The gate or root position singles out a cut before its full gap
is specified. A receiver uses two positions in the same block. -/
def Cut.start (y p t : Matrix) : Cut → ℕ
  | .root a | .gate a => atEntry y a
  | .parent a => atEntry p a
  | .receiver a _ => atEntry t a

def Cut.finish (y p t : Matrix) : Cut → ℕ
  | .root a | .gate a => atEntry y a
  | .parent a => atEntry p a
  | .receiver _ b => atEntry t b

structure Plan where
  chosen : List Entry
  parents : List Entry
  detours : List Entry
  receivers : List (Entry × Entry)

def endsOf (r : List (Entry × Entry)) : List Entry :=
  r.flatMap fun z => [z.1,z.2]

/-- First and last in position order form the outside pair. -/
def pairIndex (t i : ℕ) : ℕ := ((i+1)/2) % (t/2)

def Plan.detour (z : Plan) (a : Entry) : ℕ :=
  12 + pairIndex z.detours.length (z.detours.idxOf a)

/-- The actual cut at which an earlier pairing is used. -/
def exposed (l : Layout) (a : Entry) : Cut :=
  if l = .initial then .root a else .parent a

def Plan.cuts (z : Plan) (l : Layout) : List Cut :=
  let b := z.receivers.map fun r => Cut.receiver r.1 r.2
  match l with
  | .initial => z.chosen.map Cut.root ++ b
  | .ypb => (z.chosen.map Cut.gate ++ z.parents.map Cut.parent) ++ b
  | .ybp => (z.chosen.map Cut.gate ++ b) ++ z.parents.map Cut.parent
  | .gatesFirst => (z.chosen.flatMap fun i => [Cut.gate i, Cut.parent i]) ++ b
  | .parentsFirst => (z.chosen.flatMap fun i => [Cut.parent i, Cut.gate i]) ++ b

def Plan.ports (z : Plan) : Cut → ℕ × ℕ
  | .root a => (z.detour a, a.1.val)
  | .gate a => (a.1.val, 6 + a.1.val)
  | .parent a => (z.detour a, 6 + a.1.val)
  | .receiver a b => (a.1.val, b.1.val)

def Plan.word (z : Plan) (l : Layout) : Splice.Word ℕ :=
  (z.cuts l).map z.ports

/-- This part of the certificate does not involve any coordinates. -/
structure Plan.Valid (z : Plan) : Prop where
  size : z.chosen.length = 2 ∨ z.chosen.length = 4 ∨ z.chosen.length = 6
  rows : z.chosen.Pairwise (fun a b => a.1 < b.1)
  parentPerm : z.parents.Perm z.chosen
  detourPerm : z.detours.Perm z.chosen
  receiverPerm : (endsOf z.receivers).Perm z.chosen
  sameBlock : ∀ q ∈ z.receivers, q.1.2 = q.2.2
  blocks : z.receivers.Pairwise (fun a b => a.1.2 < b.1.2)

/-- The positions sorted along the track, the paired detour order,
and the single-circuit property of the unreduced word. -/
structure Plan.Good (z : Plan) (l : Layout) (y p d t : Matrix) : Prop extends z.Valid where
  parentOrder : z.parents.Pairwise (fun a b => atEntry p a < atEntry p b)
  detourOrder : z.detours.Pairwise (fun a b => atEntry d a < atEntry d b)
  contactOrder : ∀ q ∈ z.receivers, atEntry t q.1 < atEntry t q.2
  ordered : (z.cuts l).Pairwise (fun a b => a.finish y p t < b.start y p t)
  circuit : Splice.Circuit (z.word l)

/-- Interface for the finite order table. All comparisons are only
assumed between *different* rows. -/
def Table : Prop :=
  ∀ {l : Layout} {sp sd : Shape} {inc : Bool} {y p d t : Matrix},
    ArrayFits l sp sd inc y p d t → ∃ z : Plan, z.Good l y p d t

end LargeTransversals.Upper.Search.Pattern

end

section

/-!
# Positions of the formal first-arrival cuts

The matrices `α` and `β` give the free ends of the starting gaps at
the gates (or initial roots) and at their parents. At a left gate the
free end comes first. The receivers use their actual two contacts.
-/

namespace LargeTransversals.Upper.Search.Pattern

def Cut.lo (y p t α : Matrix) : Cut → ℕ
  | .root a => atEntry y a
  | .gate a => atEntry α a
  | .parent a => atEntry p a
  | .receiver a _ => atEntry t a

def Cut.hi (y t α β : Matrix) : Cut → ℕ
  | .root a => atEntry α a
  | .gate a => atEntry y a
  | .parent a => atEntry β a
  | .receiver _ b => atEntry t b

def Plan.site (z : Plan) (y p t α β : Matrix) (c : Cut) : Splice.Cut :=
  ⟨c.lo y p t α, c.hi y t α β, (z.ports c).1, (z.ports c).2⟩

def Plan.sites (z : Plan) (l : Layout) (y p t α β : Matrix) : List Splice.Cut :=
  (z.cuts l).map (z.site y p t α β)

def Plan.pos (z : Plan) (l : Layout) (y p : Matrix) (i : Fin z.detours.length) : ℕ :=
  atEntry (if l = .initial then y else p) (z.detours.get i)

def Plan.uses (z : Plan) (l : Layout) : Cut → Prop
  | .root a => l = .initial ∧ a ∈ z.chosen
  | .gate a | .parent a => l ≠ .initial ∧ a ∈ z.chosen
  | .receiver a b => (a,b) ∈ z.receivers

/-- Bounds and separation on the opened track, independent of the
rotation used to select the entries. -/
structure Plan.Bounds (z : Plan) (l : Layout) (n : ℕ) (y p t α β : Matrix) : Prop where
  valid : ∀ c ∈ z.cuts l, c.lo y p t α < c.hi y t α β ∧ c.hi y t α β ≤ n
  separate : ∀ c ∈ z.cuts l, ∀ d ∈ z.cuts l, c ≠ d →
    c.hi y t α β < d.lo y p t α ∨ d.hi y t α β < c.lo y p t α

variable {l : Layout} {z : Plan} {y p d t α β : Matrix} {n : ℕ}

theorem Plan.Valid.mem_iff (v : z.Valid) (l : Layout) (c : Cut) :
    c ∈ z.cuts l ↔ z.uses l c := by
  have hp : ∀ a, a ∈ z.parents ↔ a ∈ z.chosen := fun _ => v.parentPerm.mem_iff
  cases l <;> cases c <;> simp [Plan.cuts, Plan.uses, hp]

theorem Plan.Valid.mem_exposed (v : z.Valid) (l : Layout) {a : Entry} (ha : a ∈ z.chosen) :
    exposed l a ∈ z.cuts l := by
  rw [v.mem_iff]
  unfold exposed
  split
  · exact ⟨by assumption, ha⟩
  · exact ⟨by assumption, ha⟩

theorem Plan.Valid.nonempty (v : z.Valid) (l : Layout) : z.cuts l ≠ [] := by
  have h : z.chosen ≠ [] := by
    intro h
    have h' := v.size
    simp [h] at h'
  obtain ⟨a, ha⟩ := List.exists_mem_of_ne_nil z.chosen h
  exact List.ne_nil_of_mem (v.mem_exposed l ha)

theorem Plan.Valid.nonempty_sites (v : z.Valid) (l : Layout) (y p t α β : Matrix) :
    z.sites l y p t α β ≠ [] := by
  simpa only [Plan.sites, ne_eq, List.map_eq_nil_iff] using v.nonempty l

theorem Plan.site_word (z : Plan) (l : Layout) (y p t α β : Matrix) :
    Splice.cutWord (z.sites l y p t α β) = z.word l := by
  rw [Splice.cutWord, Plan.sites, List.map_map]
  rfl

theorem Plan.Bounds.pivot (b : z.Bounds l n y p t α β) {c : Cut} (hc : c ∈ z.cuts l) :
    c.lo y p t α ≤ c.start y p t ∧ c.start y p t ≤ c.finish y p t ∧
    c.finish y p t ≤ c.hi y t α β := by
  have h := (b.valid c hc).1
  cases c <;> simp only [Cut.lo, Cut.hi, Cut.start, Cut.finish] at * <;> omega

theorem Plan.Bounds.sites_valid (b : z.Bounds l n y p t α β) :
    ∀ c ∈ z.sites l y p t α β, c.lo < c.hi ∧ c.hi ≤ n := by
  intro c hc
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hc
  exact b.valid a ha

/-- Straight-coordinate version. A cyclic change of origin may be
applied separately, since it does not change the available ports. -/
theorem Plan.Good.layout (h : z.Good l y p d t) (b : z.Bounds l n y p t α β) :
    Splice.Layout n (z.sites l y p t α β) := by
  refine ⟨h.toValid.nonempty_sites _ _ _ _ _ _, b.sites_valid, ?_, ?_⟩
  · apply List.pairwise_map.mpr
    apply h.ordered.imp_of_mem
    intro a q ha hq hao
    obtain ⟨hal,ham,_⟩ := b.pivot ha
    obtain ⟨_,hqm,hqh⟩ := b.pivot hq
    have ne : a ≠ q := by
      intro e
      subst q
      omega
    rcases b.separate a ha q hq ne with yes | no
    · exact yes
    · omega
  · rw [Plan.site_word]
    exact h.circuit

end LargeTransversals.Upper.Search.Pattern

end

section

/-!
# All ends of the selected contact, parent and detour cables

The description is invariant under rotation of the list of cuts. In
particular, distinct detour *positions* keep separate slot indices even
when they are currently joined by the same detour label.
-/

namespace LargeTransversals.Upper.Search.Pattern

variable {l : Layout} {z : Plan} {y p d t α β : Matrix} {n a u : ℕ}

theorem Plan.Valid.chosen_nodup (v : z.Valid) : z.chosen.Nodup := by
  apply v.rows.imp
  intro a b hab e
  subst b
  exact lt_irrefl _ hab

theorem Plan.Valid.detours_nodup (v : z.Valid) : z.detours.Nodup :=
  v.detourPerm.nodup_iff.mpr v.chosen_nodup

theorem Plan.Valid.detour_count (v : z.Valid) :
    z.detours.length = 2 ∨ z.detours.length = 4 ∨ z.detours.length = 6 := by
  rw [v.detourPerm.length_eq]
  exact v.size

theorem Plan.Valid.detour_at (v : z.Valid) (i : Fin z.detours.length) :
    z.detour (z.detours.get i) = Splice.dLetter 12 i := by
  rw [Plan.detour, List.get_idxOf v.detours_nodup]
  rfl

theorem Plan.Valid.detours_iff (v : z.Valid) {e : Entry} :
    e ∈ z.chosen ↔ ∃ i, z.detours.get i = e := by
  rw [← v.detourPerm.mem_iff, List.mem_iff_get]

theorem Plan.Valid.receivers_iff (v : z.Valid) {e : Entry} :
    e ∈ z.chosen ↔ (∃ b, (e,b) ∈ z.receivers) ∨ (∃ a, (a,e) ∈ z.receivers) := by
  rw [← v.receiverPerm.mem_iff, endsOf, List.mem_flatMap]
  constructor
  · rintro ⟨⟨a,b⟩,hab,h⟩
    simp at h
    rcases h with rfl | rfl
    · exact Or.inl ⟨b,hab⟩
    · exact Or.inr ⟨a,hab⟩
  · rintro (⟨b,h⟩ | ⟨a,h⟩)
    · exact ⟨(e,b),h,by simp⟩
    · exact ⟨(a,e),h,by simp⟩

theorem Plan.port_iff_cut :
    Splice.port (z.sites l y p t α β) a u ↔ ∃ c ∈ z.cuts l,
      (a = (z.ports c).1 ∧ u = c.lo y p t α) ∨
      (a = (z.ports c).2 ∧ u = c.hi y t α β) := by
  constructor
  · rintro ⟨c,hc,h⟩
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hc
    exact ⟨q,hq,h⟩
  · rintro ⟨c,hc,h⟩
    exact ⟨_, List.mem_map_of_mem hc, h⟩

/-- Characterization of every port without any order hypotheses on
the actual coordinates. -/
theorem Plan.Valid.port_iff (v : z.Valid) :
    Splice.port (z.sites l y p t α β) a u ↔
    ∃ e ∈ z.chosen,
      (a = e.1.val ∧ (u = atEntry α e ∨ u = atEntry t e)) ∨
      (l ≠ .initial ∧ a = 6 + e.1.val ∧ (u = atEntry y e ∨ u = atEntry β e)) ∨
      (a = z.detour e ∧ u = atEntry (if l = .initial then y else p) e) := by
  rw [Plan.port_iff_cut]
  constructor
  · rintro ⟨c,hc,h⟩
    rw [v.mem_iff] at hc
    cases c with
    | root e =>
      change l = .initial ∧ e ∈ z.chosen at hc
      refine ⟨e,hc.2,?_⟩
      rcases h with ⟨ha,hu⟩ | ⟨ha,hu⟩
      · exact Or.inr (Or.inr ⟨ha,by rw [ite_eq_left hc.1]; exact hu⟩)
      · exact Or.inl ⟨ha,Or.inl hu⟩
    | gate e =>
      change l ≠ .initial ∧ e ∈ z.chosen at hc
      refine ⟨e,hc.2,?_⟩
      rcases h with ⟨ha,hu⟩ | ⟨ha,hu⟩
      · exact Or.inl ⟨ha,Or.inl hu⟩
      · exact Or.inr (Or.inl ⟨hc.1,ha,Or.inl hu⟩)
    | parent e =>
      change l ≠ .initial ∧ e ∈ z.chosen at hc
      refine ⟨e,hc.2,?_⟩
      rcases h with ⟨ha,hu⟩ | ⟨ha,hu⟩
      · exact Or.inr (Or.inr ⟨ha,by rw [ite_eq_right hc.1]; exact hu⟩)
      · exact Or.inr (Or.inl ⟨hc.1,ha,Or.inr hu⟩)
    | receiver e f =>
      rcases h with ⟨ha,hu⟩ | ⟨ha,hu⟩
      · exact ⟨e,v.receivers_iff.mpr (Or.inl ⟨f,hc⟩), Or.inl ⟨ha,Or.inr hu⟩⟩
      · exact ⟨f,v.receivers_iff.mpr (Or.inr ⟨e,hc⟩), Or.inl ⟨ha,Or.inr hu⟩⟩
  · rintro ⟨e,he,h⟩
    rcases h with ⟨ha,hu | hu⟩ | ⟨hl,ha,hu | hu⟩ | ⟨ha,hu⟩
    · by_cases hl : l = .initial
      · exact ⟨.root e,(v.mem_iff _ _).mpr ⟨hl,he⟩, Or.inr ⟨ha,hu⟩⟩
      · exact ⟨.gate e,(v.mem_iff _ _).mpr ⟨hl,he⟩, Or.inl ⟨ha,hu⟩⟩
    · rcases v.receivers_iff.mp he with ⟨f,hf⟩ | ⟨f,hf⟩
      · exact ⟨.receiver e f,(v.mem_iff _ _).mpr hf, Or.inl ⟨ha,hu⟩⟩
      · exact ⟨.receiver f e,(v.mem_iff _ _).mpr hf, Or.inr ⟨ha,hu⟩⟩
    · exact ⟨.gate e,(v.mem_iff _ _).mpr ⟨hl,he⟩, Or.inr ⟨ha,hu⟩⟩
    · exact ⟨.parent e,(v.mem_iff _ _).mpr ⟨hl,he⟩, Or.inr ⟨ha,hu⟩⟩
    · split at hu
      · exact ⟨.root e,(v.mem_iff _ _).mpr ⟨by assumption,he⟩, Or.inl ⟨ha,hu⟩⟩
      · exact ⟨.parent e,(v.mem_iff _ _).mpr ⟨by assumption,he⟩, Or.inl ⟨ha,hu⟩⟩

theorem Plan.Valid.detour_ports (v : z.Valid) (ha : 12 ≤ a) :
    Splice.port (z.sites l y p t α β) a u ↔
      ∃ i, a = Splice.dLetter 12 i ∧ u = z.pos l y p i := by
  rw [v.port_iff]
  constructor
  · rintro ⟨e,he,h⟩
    obtain ⟨i, rfl⟩ := v.detours_iff.mp he
    rcases h with ⟨h,_⟩ | ⟨_,h,_⟩ | ⟨h,hu⟩
    · omega
    · omega
    · exact ⟨i,h.trans (v.detour_at i),hu⟩
  · rintro ⟨i,h,hu⟩
    exact ⟨_,v.detours_iff.mpr ⟨i,rfl⟩,Or.inr (Or.inr ⟨h.trans (v.detour_at i).symm,hu⟩)⟩

theorem Plan.Valid.pos_injective (v : z.Valid) (b : z.Bounds l n y p t α β) :
    Function.Injective (z.pos l y p) := by
  have lo (i : Fin z.detours.length) :
      (exposed l (z.detours.get i)).lo y p t α = z.pos l y p i := by
    unfold exposed Plan.pos
    split <;> rfl
  have mem (i : Fin z.detours.length) := v.mem_exposed l (v.detours_iff.mpr ⟨i,rfl⟩)
  intro i j eq
  by_contra ne
  have sep : exposed l (z.detours.get i) ≠ exposed l (z.detours.get j) := by
    have hne : z.detours.get i ≠ z.detours.get j :=
      fun h => ne (v.detours_nodup.injective_get h)
    unfold exposed
    split <;> simpa using hne
  have a := (b.valid _ (mem i)).1
  have c := (b.valid _ (mem j)).1
  have h := b.separate _ (mem i) _ (mem j) sep
  rw [lo] at a c
  rw [lo, lo] at h
  omega

theorem Plan.Valid.exposed (v : z.Valid) (b : z.Bounds l n y p t α β) :
    Splice.Exposed (z.sites l y p t α β) (z.pos l y p) 12 :=
  ⟨v.pos_injective b, fun _ _ ha => v.detour_ports ha⟩

theorem Plan.Valid.row_inj (v : z.Valid) {e f : Entry} (he : e ∈ z.chosen)
    (hf : f ∈ z.chosen) (eq : e.1 = f.1) : e = f := by
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp he
  obtain ⟨j,rfl⟩ := List.mem_iff_get.mp hf
  rcases lt_trichotomy i j with h | rfl | h
  · exact ((v.rows.rel_get_of_lt h).ne eq).elim
  · rfl
  · exact ((v.rows.rel_get_of_lt h).ne eq.symm).elim

private theorem length_pair_map {A B : Type} (xs : List A) (f g : A → B) :
    (xs.flatMap fun x => [f x,g x]).length = 2 * xs.length := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    rw [List.flatMap_cons, List.length_append, ih, List.length_cons]
    simp only [List.length_cons, List.length_nil]
    omega

theorem Plan.Valid.sites_size (v : z.Valid) (l : Layout) (y p t α β : Matrix) :
    (z.sites l y p t α β).length ≤ 15 := by
  have hs := v.size
  have hr := v.receiverPerm.length_eq
  rw [endsOf, length_pair_map] at hr
  have hp := v.parentPerm.length_eq
  cases l <;>
    simp only [Plan.sites, Plan.cuts, List.length_map, List.length_append, length_pair_map] <;>
    omega

theorem Plan.Good.rank_mono (h : z.Good l y p d t) (r : Fin z.detours.length → ℕ)
    (hr : ∀ i, r i = atEntry d (z.detours.get i)) : StrictMono r := by
  intro i j hij
  rw [hr i, hr j]
  exact h.detourOrder.rel_get_of_lt hij

end LargeTransversals.Upper.Search.Pattern

end
