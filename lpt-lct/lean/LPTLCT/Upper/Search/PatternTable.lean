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
