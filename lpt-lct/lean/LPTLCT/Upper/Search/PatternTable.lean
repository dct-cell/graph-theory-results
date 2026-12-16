module

public import LPTLCT.Upper.Search.Shape

@[expose] public section

section

/-!
# Feeding the rotated first-arrival cuts into the earlier class

The order on the positions may be reversed. The auxiliary detour
order is always the rank on the original, unrotated track.
-/

namespace LargeTransversals.Upper.Search.Shape
open Form Pattern

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} {P : Finset V} {σ : ℕ}
  {t : Track G P σ} {A : Inherit.Frame t}
  {scene : Scene} {M : Edges} {initial rev : Bool} {N n d : ℕ}
  {w : Witness scene M initial N} {z : Plan} {α β : Matrix}

theorem Cuts.edge_iff (s : Cuts w z n d α β) {v : V} :
    v ∈ edgeSet t (flipSites rev n s.cs) ↔
      ∃ c ∈ z.cuts w.l, v = t.p.getVert (Pattern.flip rev n (c.lo w.y w.p w.t α)) ∨
        v = t.p.getVert (Pattern.flip rev n (c.hi w.y w.t α β)) := by
  rw [mem_edgeSet_flip]
  constructor
  · rintro ⟨c,hc,e⟩
    obtain ⟨a,ha,rfl⟩ := s.mem_iff.mp hc
    exact ⟨a,ha,e⟩
  · rintro ⟨a,ha,e⟩
    exact ⟨_,s.mem_iff.mpr ⟨a,ha,rfl⟩,e⟩

theorem Cuts.port_flip (s : Cuts w z n d α β) {a u : ℕ} :
    Splice.port (flipSites rev n s.cs) a u ↔
    ∃ e ∈ z.chosen,
      (a = e.1.val ∧ (u = Pattern.flip rev n (atEntry α e) ∨ u = Pattern.flip rev n (atEntry w.t e))) ∨
      (w.l ≠ .initial ∧ a = 6 + e.1.val ∧
        (u = Pattern.flip rev n (atEntry w.y e) ∨ u = Pattern.flip rev n (atEntry β e))) ∨
      (a = z.detour e ∧ u = Pattern.flip rev n (atEntry w.p e)) := by
  rw [Pattern.flip_port]
  constructor
  · rintro ⟨x,hx,rfl⟩
    obtain ⟨e,he,h⟩ := s.port_iff.mp hx
    refine ⟨e,he,?_⟩
    rcases h with ⟨a,rfl|rfl⟩ | ⟨hl,a,rfl|rfl⟩ | ⟨a,rfl⟩
    · exact Or.inl ⟨a,Or.inl rfl⟩
    · exact Or.inl ⟨a,Or.inr rfl⟩
    · exact Or.inr (Or.inl ⟨hl,a,Or.inl rfl⟩)
    · exact Or.inr (Or.inl ⟨hl,a,Or.inr rfl⟩)
    · exact Or.inr (Or.inr ⟨a,rfl⟩)
  · rintro ⟨e,he,h⟩
    rcases h with ⟨a,rfl|rfl⟩ | ⟨hl,a,rfl|rfl⟩ | ⟨a,rfl⟩
    · exact ⟨_,s.port_iff.mpr ⟨e,he,Or.inl ⟨a,Or.inl rfl⟩⟩,rfl⟩
    · exact ⟨_,s.port_iff.mpr ⟨e,he,Or.inl ⟨a,Or.inr rfl⟩⟩,rfl⟩
    · exact ⟨_,s.port_iff.mpr ⟨e,he,Or.inr (Or.inl ⟨hl,a,Or.inl rfl⟩)⟩,rfl⟩
    · exact ⟨_,s.port_iff.mpr ⟨e,he,Or.inr (Or.inl ⟨hl,a,Or.inr rfl⟩)⟩,rfl⟩
    · exact ⟨_,s.port_iff.mpr ⟨e,he,Or.inr (Or.inr ⟨a,rfl⟩)⟩,rfl⟩

theorem Cuts.earlierOrder (s : Cuts w z t.p.length d α β) (rev : Bool)
    (rank : ∀ q ∈ Split.coords w.p, A.rank (Pattern.flip rev t.p.length q) = scene.detour q) :
    StrictMono (fun i => A.rank (Pattern.flip rev t.p.length (z.pos w.l w.y w.p i))) := by
  intro i j hij
  dsimp only
  rw [rank _ (s.roots i),rank _ (s.roots j)]
  exact s.order hij

theorem Cuts.testWith (s : Cuts w z t.p.length d α β) (rev : Bool) {E : Finset V}
    (roots : ∀ q ∈ Split.coords w.p, Pattern.flip rev t.p.length q ∈ A.roots)
    (rank : ∀ q ∈ Split.coords w.p, A.rank (Pattern.flip rev t.p.length q) = scene.detour q)
    (few : E.card ≤ 100) (cover : edgeSet t (flipSites rev t.p.length s.cs) ⊆ E) :
    Inherit.Test t d A (fun i => Pattern.flip rev t.p.length (z.pos w.l w.y w.p i))
      (flipSites rev t.p.length s.cs) E :=
  toTestWith rev s.layout s.exposed s.arity (fun i => roots _ (s.roots i))
    (s.earlierOrder rev rank) (s.small.trans (by decide)) s.narrow few cover

theorem Cuts.test (s : Cuts w z t.p.length d α β) (rev : Bool)
    (roots : ∀ q ∈ Split.coords w.p, Pattern.flip rev t.p.length q ∈ A.roots)
    (rank : ∀ q ∈ Split.coords w.p, A.rank (Pattern.flip rev t.p.length q) = scene.detour q) :
    Inherit.Test t d A (fun i => Pattern.flip rev t.p.length (z.pos w.l w.y w.p i))
      (flipSites rev t.p.length s.cs) (edgeSet t (flipSites rev t.p.length s.cs)) :=
  toTest rev s.layout s.exposed s.arity (fun i => roots _ (s.roots i))
    (s.earlierOrder rev rank) (s.small.trans (by decide)) s.narrow

end LargeTransversals.Upper.Search.Shape

end

section

/-!
# Putting the selected symbolic cuts in track order

The two positions at a receiver may be far apart. Even in that case
only the order of the receiver blocks, and not any comparison of
different entries of a particular row, is used.
-/

namespace LargeTransversals.Upper.Search.Pattern

variable {l : Layout} {z : Plan} {y p d t : Matrix}

private def precedes (y p t : Matrix) (a b : Cut) : Prop :=
  a.finish y p t < b.start y p t

private theorem receiver_order (v : z.Valid) (ht : ColsOrdered t) :
    (z.receivers.map fun r => Cut.receiver r.1 r.2).Pairwise (precedes y p t) := by
  apply List.pairwise_map.mpr
  apply v.blocks.imp_of_mem
  intro a b ha _ hab
  change atEntry t a.2 < atEntry t b.1
  rw [v.sameBlock a ha] at hab
  exact ht _ _ hab _ _

private theorem interleaved_order (v : z.Valid) (ht : ColsOrdered t)
    (f g : Entry → Cut) (u w : Matrix) (huw : Interleaved u w) (hw : Before w t)
    (hf : ∀ i, (f i).start y p t = atEntry u i ∧ (f i).finish y p t = atEntry u i)
    (hg : ∀ i, (g i).start y p t = atEntry w i ∧ (g i).finish y p t = atEntry w i) :
    ((z.chosen.flatMap fun i => [f i, g i]) ++
      z.receivers.map fun r => Cut.receiver r.1 r.2).Pairwise (precedes y p t) := by
  have left (i : Entry) : atEntry u i < atEntry w i := huw.1 _ _
  refine List.pairwise_append.mpr ⟨List.pairwise_flatMap.mpr ⟨?_, ?_⟩,
    receiver_order v ht, ?_⟩
  · intro i _
    simp [precedes, (hf i).2, (hg i).1, left i]
  · apply v.rows.imp
    intro a b hab x hx q hq
    have h : atEntry w a < atEntry u b := huw.2 _ _ hab _ _
    simp at hx hq
    unfold precedes
    rcases hx with rfl | rfl <;> rcases hq with rfl | rfl
    · rw [(hf a).2, (hf b).1]
      exact (left a).trans h
    · rw [(hf a).2, (hg b).1]
      exact ((left a).trans h).trans (left b)
    · rw [(hg a).2, (hf b).1]
      exact h
    · rw [(hg a).2, (hg b).1]
      exact h.trans (left b)
  · intro a ha b hb
    obtain ⟨i, _, hi⟩ := List.mem_flatMap.mp ha
    obtain ⟨r, _, rfl⟩ := List.mem_map.mp hb
    have h : atEntry w i < atEntry t r.1 := hw _ _ _ _
    simp at hi
    unfold precedes
    rcases hi with rfl | rfl
    · rw [(hf i).2]
      exact (left i).trans h
    · rw [(hg i).2]
      exact h

theorem Plan.Valid.ordered (v : z.Valid) (sep : l.Arranged y p t)
    (hp : z.parents.Pairwise (fun a b => atEntry p a < atEntry p b)) :
    (z.cuts l).Pairwise (fun a b => a.finish y p t < b.start y p t) := by
  have hg : (z.chosen.map Cut.gate).Pairwise (precedes y p t) :=
    List.pairwise_map.mpr (v.rows.imp fun h => sep.gates _ _ h _ _)
  have hq : (z.parents.map Cut.parent).Pairwise (precedes y p t) :=
    List.pairwise_map.mpr hp
  have ht := receiver_order (y := y) (p := p) v sep.blocks
  have order := sep.order
  cases l with
  | initial =>
    change Before y t at order
    refine List.pairwise_append.mpr ⟨List.pairwise_map.mpr ?_, ht, ?_⟩
    · exact v.rows.imp fun h => sep.gates _ _ h _ _
    · intro a ha b hb
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp ha
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp hb
      exact order _ _ _ _
  | ypb =>
    change Before y p ∧ Before p t at order
    refine List.pairwise_append.mpr ⟨List.pairwise_append.mpr ⟨hg, hq, ?_⟩, ht, ?_⟩
    · intro a ha b hb
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp ha
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp hb
      exact order.1 _ _ _ _
    · intro a ha b hb
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp hb
      rcases List.mem_append.mp ha with h | h
      · obtain ⟨_, _, rfl⟩ := List.mem_map.mp h
        exact (order.1 _ _ 0 0).trans (order.2 0 0 _ _)
      · obtain ⟨_, _, rfl⟩ := List.mem_map.mp h
        exact order.2 _ _ _ _
  | ybp =>
    change Before y t ∧ Before t p at order
    refine List.pairwise_append.mpr ⟨List.pairwise_append.mpr ⟨hg, ht, ?_⟩, hq, ?_⟩
    · intro a ha b hb
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp ha
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp hb
      exact order.1 _ _ _ _
    · intro a ha b hb
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp hb
      rcases List.mem_append.mp ha with h | h
      · obtain ⟨_, _, rfl⟩ := List.mem_map.mp h
        exact (order.1 _ _ 0 0).trans (order.2 0 0 _ _)
      · obtain ⟨_, _, rfl⟩ := List.mem_map.mp h
        exact order.2 _ _ _ _
  | gatesFirst =>
    exact interleaved_order v sep.blocks Cut.gate Cut.parent y p order.1 order.2
      (fun _ => ⟨rfl,rfl⟩) (fun _ => ⟨rfl,rfl⟩)
  | parentsFirst =>
    exact interleaved_order v sep.blocks Cut.parent Cut.gate p y order.1 order.2
      (fun _ => ⟨rfl,rfl⟩) (fun _ => ⟨rfl,rfl⟩)

end LargeTransversals.Upper.Search.Pattern

end

section

/-!
# The eight words used in the small table

The word gives the receiver column of each consecutive row. The cut in
each receiver is written first in increasing row order and reversed if
needed. All incidences and the two independent sorted orders are checked
below.
-/

namespace LargeTransversals.Upper.Search.Pattern

inductive Code where
  | w00 | w0011 | w0101 | w1010 | w1001 | w0110 | w1100 | w001122
  deriving DecidableEq, Repr

def Code.chosen : Code → List Entry
  | .w00 => [(0,0),(1,0)]
  | .w0011 => [(0,0),(1,0),(2,1),(3,1)]
  | .w0101 => [(0,0),(1,1),(2,0),(3,1)]
  | .w1010 => [(0,1),(1,0),(2,1),(3,0)]
  | .w1001 => [(0,1),(1,0),(2,0),(3,1)]
  | .w0110 => [(0,0),(1,1),(2,1),(3,0)]
  | .w1100 => [(0,1),(1,1),(2,0),(3,0)]
  | .w001122 => [(0,0),(1,0),(2,1),(3,1),(4,2),(5,2)]

def Code.pairs : Code → List (Entry × Entry)
  | .w00 => [((0,0),(1,0))]
  | .w0011 => [((0,0),(1,0)),((2,1),(3,1))]
  | .w0101 => [((0,0),(2,0)),((1,1),(3,1))]
  | .w1010 => [((1,0),(3,0)),((0,1),(2,1))]
  | .w1001 => [((1,0),(2,0)),((0,1),(3,1))]
  | .w0110 => [((0,0),(3,0)),((1,1),(2,1))]
  | .w1100 => [((2,0),(3,0)),((0,1),(1,1))]
  | .w001122 => [((0,0),(1,0)),((2,1),(3,1)),((4,2),(5,2))]

def Code.contacts (c : Code) (inc : Bool) : List (Entry × Entry) :=
  if inc then c.pairs else c.pairs.map Prod.swap

def Shape.byRow : Shape → Bool
  | .row _ => true
  | .col _ _ => false

/-- The finite table. For the last two layouts the parent cuts remain
in the word, without any compression. -/
def choose (l : Layout) (sp sd : Shape) (inc : Bool) : Code :=
  match l with
  | .initial | .gatesFirst | .parentsFirst =>
    if inc then .w00 else .w0101
  | .ypb =>
    match sp with
    | .row true | .col _ true => if inc then .w00 else .w0011
    | .row false | .col false false => if inc then .w0011 else .w0101
    | .col true false =>
      if inc then .w1100 else if sd.byRow then .w001122 else .w0110
  | .ybp =>
    if !inc then .w00 else
    match sp with
    | .row true => if sd.byRow then .w1010 else .w1001
    | .col true true => if sd.byRow then .w0110 else .w1001
    | .col false true => .w0011
    | .row false | .col _ false => .w00

def Shape.lt (s : Shape) (a b : Entry) : Bool :=
  if a.1 < b.1 then s.test a.2 b.2 else decide (b.1 < a.1) && !s.test b.2 a.2

/-- Insertion on the fixed six rows, with a reducible definition for
the finite proof below. -/
def Shape.insert (s : Shape) (a : Entry) : List Entry → List Entry
  | [] => [a]
  | b :: bs => if s.lt a b then a :: b :: bs else b :: s.insert a bs

def Shape.sorted (s : Shape) (xs : List Entry) : List Entry :=
  xs.foldr s.insert []

theorem Shape.insert_perm (s : Shape) (a : Entry) (xs : List Entry) :
    (s.insert a xs).Perm (a :: xs) := by
  induction xs with
  | nil => exact .refl _
  | cons b bs ih =>
    rw [Shape.insert]
    split
    · exact .refl _
    · exact (ih.cons b).trans (.swap a b bs)

theorem Shape.sorted_perm (s : Shape) (xs : List Entry) : (s.sorted xs).Perm xs := by
  induction xs with
  | nil => exact .refl _
  | cons a l ih => exact (s.insert_perm a (s.sorted l)).trans (ih.cons a)

def Code.plan (c : Code) (sp sd : Shape) (inc : Bool) : Plan :=
  ⟨c.chosen, sp.sorted c.chosen, sd.sorted c.chosen, c.contacts inc⟩

theorem Shape.Fits.lt {s : Shape} {f : Matrix} (h : s.Fits f) {a b : Entry}
    (hab : s.lt a b = true) : atEntry f a < atEntry f b := by
  unfold Shape.lt at hab
  split at hab
  · rename_i hij
    exact (h a.1 b.1 hij a.2 b.2).2.mpr hab
  · rw [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hab
    obtain ⟨hn, he⟩ := h b.1 a.1 hab.1 b.2 a.2
    exact Nat.lt_of_not_ge (fun hle => (Bool.eq_false_iff.mp hab.2) (he.mp (Nat.lt_of_le_of_ne hle hn)))

theorem Contacts.lt {inc : Bool} {t : Matrix} (h : Contacts inc t) {q : Entry × Entry}
    (same : q.1.2 = q.2.2)
    (ord : if inc then q.1.1 < q.2.1 else q.2.1 < q.1.1) :
    atEntry t q.1 < atEntry t q.2 := by
  unfold atEntry
  rw [same]
  cases inc with
  | true => exact (h _ _ ord _).2.mpr rfl
  | false =>
    obtain ⟨hn, he⟩ := h _ _ ord q.2.2
    exact Nat.lt_of_not_ge (fun hle => Bool.false_ne_true (he.mp (Nat.lt_of_le_of_ne hle hn)))

theorem Code.chosen_ok (c : Code) :
    (c.chosen.length = 2 ∨ c.chosen.length = 4 ∨ c.chosen.length = 6) ∧
    c.chosen.Pairwise (fun a b => a.1 < b.1) := by
  cases c <;> decide

theorem Code.contacts_ok (c : Code) (inc : Bool) :
    (endsOf (c.contacts inc)).Perm c.chosen ∧
    (∀ q ∈ c.contacts inc, q.1.2 = q.2.2) ∧
    (c.contacts inc).Pairwise (fun a b => a.1.2 < b.1.2) ∧
    (∀ q ∈ c.contacts inc, if inc then q.1.1 < q.2.1 else q.2.1 < q.1.1) := by
  have test :
      (endsOf (c.contacts inc)).Nodup ∧
      c.chosen.length ≤ (endsOf (c.contacts inc)).length ∧
      (endsOf (c.contacts inc)).all (fun a => c.chosen.contains a) = true ∧
      (c.contacts inc).all (fun q => q.1.2 == q.2.2) = true ∧
      (c.contacts inc).Pairwise (fun a b => a.1.2 < b.1.2) ∧
      (c.contacts inc).all (fun q => if inc then decide (q.1.1 < q.2.1)
        else decide (q.2.1 < q.1.1)) = true := by
    cases c <;> cases inc <;> decide
  simp only [List.all_eq_true, List.contains_iff_mem, beq_iff_eq] at test
  obtain ⟨nd, len, sub, bl, ord, ct⟩ := test
  refine ⟨(nd.subperm (fun {a} ha => sub a ha)).perm_of_length_le len, bl, ord, ?_⟩
  intro q hq
  specialize ct q hq
  cases inc <;> simpa using ct

theorem Code.sorted_ok (c : Code) (s : Shape) :
    (s.sorted c.chosen).Pairwise (fun a b => s.lt a b = true) := by
  cases s with
  | row b => cases b <;> cases c <;> decide
  | col g w => cases g <;> cases w <;> cases c <;> decide

theorem Code.sorted_order {s : Shape} {f : Matrix} (c : Code) (h : s.Fits f) :
    (s.sorted c.chosen).Pairwise (fun a b => atEntry f a < atEntry f b) :=
  (c.sorted_ok s).imp h.lt

theorem Code.contact_order {inc : Bool} {t : Matrix} (c : Code) (h : Contacts inc t) :
    ∀ q ∈ c.contacts inc, atEntry t q.1 < atEntry t q.2 := by
  intro q hq
  obtain ⟨_, same, _, order⟩ := c.contacts_ok inc
  exact h.lt (same q hq) (order q hq)

theorem Code.valid (c : Code) (sp sd : Shape) (inc : Bool) :
    (c.plan sp sd inc).Valid := by
  obtain ⟨size, rows⟩ := c.chosen_ok
  obtain ⟨perm, blocks, order, _⟩ := c.contacts_ok inc
  exact ⟨size, rows, sp.sorted_perm _, sd.sorted_perm _, perm, blocks, order⟩

end LargeTransversals.Upper.Search.Pattern

end

section

/-!
# A certificate for a circuit of numbered labels

Start at label zero. A pass through the rails marks the other end of
an edge when an end has been reached. We use a bit set of arbitrary
precision. Only the soundness of the certificate matters, so we can
fix the number of passes that suffices for the small words in the table.
-/

namespace LargeTransversals.Upper.Search.Pattern
open Splice

def mark (s : ℕ) (e : ℕ × ℕ) : ℕ :=
  if s.testBit e.1 then s ||| (2 ^ e.2)
  else if s.testBit e.2 then s ||| (2 ^ e.1)
  else s

def seen (r : Word ℕ) : ℕ → ℕ
  | 0 => 2 ^ 0
  | n+1 => r.foldl mark (seen r n)

private def Sound (r : Word ℕ) (s : ℕ) : Prop :=
  ∀ i, s.testBit i = true → Relation.EqvGen (fun x y => (x,y) ∈ r) 0 i

private theorem mark_sound {r : Word ℕ} {s : ℕ} {e : ℕ × ℕ}
    (h : Sound r s) (he : e ∈ r) : Sound r (mark s e) := by
  have rel : Relation.EqvGen (fun x y => (x,y) ∈ r) e.1 e.2 := .rel _ _ he
  unfold mark
  split
  · rename_i ha
    intro i hi
    rw [Nat.testBit_or, Bool.or_eq_true, Nat.testBit_two_pow, decide_eq_true_eq] at hi
    rcases hi with hi | rfl
    · exact h i hi
    · exact .trans _ _ _ (h _ ha) rel
  split
  · rename_i hb
    intro i hi
    rw [Nat.testBit_or, Bool.or_eq_true, Nat.testBit_two_pow, decide_eq_true_eq] at hi
    rcases hi with hi | rfl
    · exact h i hi
    · exact .trans _ _ _ (h _ hb) (.symm _ _ rel)
  exact h

private theorem pass_sound {r r' : Word ℕ} {s : ℕ}
    (h : Sound r s) (sub : r' ⊆ r) : Sound r (r'.foldl mark s) := by
  induction r' generalizing s with
  | nil => exact h
  | cons a l ih =>
    exact ih (mark_sound h (sub List.mem_cons_self)) (fun _ hb => sub (List.mem_cons_of_mem _ hb))

private theorem seen_sound (r : Word ℕ) (n : ℕ) : Sound r (seen r n) := by
  induction n with
  | zero =>
    intro i hi
    rw [seen, Nat.testBit_two_pow, decide_eq_true_eq] at hi
    subst i
    exact .refl _
  | succ n ih => exact pass_sound ih (fun _ h => h)

/-- The first part checks the exact multiplicities. The second part
checks coverage of all labels after the given number of passes. -/
def check (w : Word ℕ) (passes : ℕ := 5) : Bool :=
  let l := letters w
  let r := Rails w
  (l.all fun i => l.count i == 2) && (letters r).all (seen r passes).testBit

theorem check_sound {w : Word ℕ} {passes : ℕ} (h : check w passes = true) : Circuit w := by
  unfold check at h
  simp only [Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at h
  refine ⟨h.1, ?_⟩
  intro x hx y hy
  have sound := seen_sound (Rails w) passes
  exact .trans _ _ _ (.symm _ _ (sound x (h.2 x hx))) (sound y (h.2 y hy))

/-- A direct connection between two initial roots. -/
theorem initial_circuit : Circuit [(12,0),(12,0)] :=
  check_sound (passes := 1) (by decide)

/-- Two gates in one interval with parents in the same order. -/
theorem aligned_circuit : Circuit [(0,6),(0,7),(12,6),(12,7)] :=
  check_sound (passes := 2) (by decide)

/-- Two gates in disjoint sector pairs, both sectors in the same order. -/
def twoGates (firstParentOwn : Bool) : Word ℕ :=
  if firstParentOwn then [(0,6),(12,6),(0,7),(12,7)]
  else [(0,6),(12,7),(0,7),(12,6)]

theorem twoGates_circuit (own : Bool) : Circuit (twoGates own) := by
  apply check_sound (passes := 2)
  cases own <;> decide

/-- The letter zero denotes the older connection. At the shared gate
only the gap between the new and the old starting intervals is cut. -/
def threeGates (oldParentFirst : Bool) : Word ℕ :=
  [(0,6),(1,7),(1,0)] ++
    if oldParentFirst then [(12,6),(12,7)] else [(12,7),(12,6)]

theorem threeGates_circuit (oldFirst : Bool) : Circuit (threeGates oldFirst) := by
  apply check_sound (passes := 3)
  cases oldFirst <;> decide

end LargeTransversals.Upper.Search.Pattern

end

section

/-!
# All the circuit tests for first arrivals

For every separated layout we check all six parent orders, all six
detour orders independently, and both contact orders. The proof uses
the full cut words, including the uncompressed gate and parent cuts.
-/

namespace LargeTransversals.Upper.Search.Pattern

def selection (l : Layout) (sp sd : Shape) (inc : Bool) : Plan :=
  (choose l sp sd inc).plan sp sd inc

private def shapes : List Shape :=
  [.row true, .row false, .col true true, .col true false, .col false true, .col false false]

private theorem mem_shapes (s : Shape) : s ∈ shapes := by
  cases s with
  | row b => cases b <;> decide
  | col g w => cases g <;> cases w <;> decide

private def tests (l : Layout) : Bool :=
  shapes.all fun sp => shapes.all fun sd =>
    check ((selection l sp sd true).word l) &&
    check ((selection l sp sd false).word l)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem all_tests (l : Layout) : tests l = true := by
  cases l <;> decide

theorem selection_circuit (l : Layout) (sp sd : Shape) (inc : Bool) :
    Splice.Circuit ((selection l sp sd inc).word l) := by
  have h := all_tests l
  simp only [tests, List.all_eq_true, Bool.and_eq_true] at h
  obtain ⟨yes, no⟩ := h sp (mem_shapes sp) sd (mem_shapes sd)
  cases inc
  · exact check_sound no
  · exact check_sound yes

end LargeTransversals.Upper.Search.Pattern

end

section

/-!
# First-arrival circuit from a homogeneous matrix
-/

namespace LargeTransversals.Upper.Search.Pattern

theorem ArrayFits.good {l : Layout} {sp sd : Shape} {inc : Bool} {y p d t : Matrix}
    (h : ArrayFits l sp sd inc y p d t) : (selection l sp sd inc).Good l y p d t := by
  let c := choose l sp sd inc
  have valid := c.valid sp sd inc
  have parent := c.sorted_order h.parent
  exact ⟨valid, parent, c.sorted_order h.detour, c.contact_order h.contact,
    valid.ordered h.arranged parent, selection_circuit l sp sd inc⟩

theorem table : Table := by
  intro l sp sd inc y p d t h
  exact ⟨selection l sp sd inc, h.good⟩

end LargeTransversals.Upper.Search.Pattern

end
