module

public import LPTLCT.Upper.Wiring.Words
public import LPTLCT.Upper.Search.InheritSupply

@[expose] public section

section

noncomputable section

/-! # From an ordered pattern to physical intervals

Each active index specifies one removed interval of edges. Its two
surviving ends carry the two corresponding formal letters. -/

namespace LargeTransversals.Upper.Search.Wiring

open Splice
open scoped Classical

variable {j t n : ℕ}

/-- Validity and strict separation of physical cut intervals. -/
structure Sites (O : Order j t) (lo hi : Index j t → ℕ) (n : ℕ) : Prop where
  valid : ∀ x ∈ O.line, lo x < hi x ∧ hi x ≤ n
  ordered : O.line.Pairwise (fun x y => hi x < lo y)

/-- Actual cuts in the order of the formal word. -/
def cuts (O : Order j t) (lo hi : Index j t → ℕ) (w : Index j t → ℕ × ℕ) : List Cut :=
  O.line.map fun x => ⟨lo x,hi x,(w x).1,(w x).2⟩

/-- At depth zero the gates are the original contacts. At positive
depth those contacts are at the bottom level of the slots. -/
def originalIndex (j : ℕ) (b : Bool) (i : Fin t) : Index j t :=
  if h : 0 < j then .slot ⟨j - 1,by omega⟩ b i else .gate b i

/-- The original contacts in increasing rank on the omitted cycle. -/
def pos (lo : Index j t → ℕ) (r : Rank t) (z : Fin (2 * t)) : ℕ :=
  lo (originalIndex j (r.symm z).1 (r.symm z).2)

/-- The gate or previous slot supplying the first end of a parent cable. -/
def childIndex (l : Fin j) (b : Bool) (i : Fin t) : Index j t :=
  if h : 0 < l.val then .slot ⟨l.val - 1,by omega⟩ b i else .gate b i

/-- The lower level takes a cable at its left end, except at the last
level, where the cycle link occupies that end. -/
def slotPort (lo hi : Index j t → ℕ) (l : Fin j) (b : Bool) (i : Fin t) :=
  if l.val + 1 < j then lo (.slot l b i) else hi (.slot l b i)

/-- Mate at the gap if present, and at the opposite gate otherwise. -/
def freeMate (O : Order j t) (lo hi : Index j t → ℕ) (f : Flips t)
    (b : Bool) (i : Fin t) :=
  if O.has i then (if b = f i then lo (.gap i) else hi (.gap i))
  else lo (.gate (!b) i)

/-- Free gate end for the terminal test, including its depth-zero version. -/
def terminalGate (lo hi : Index j 2 → ℕ) (b : Bool) (i : Fin 2) :=
  if j = 0 then hi (.gate b i) else lo (.gate b i)

/-- The corresponding terminal end at the assigned gap. -/
def terminalMate (lo hi : Index j 2 → ℕ) (a : Assign) (b : Bool) (i : Fin 2) :=
  if b then hi (.gap ((a b).symm i)) else lo (.gap ((a b).symm i))

/-- Common properties of the physical layout in all three tests. -/
structure WiredSites (O : Order j t) (lo hi : Index j t → ℕ) (n : ℕ)
    (w : Index j t → ℕ × ℕ) (r : Rank t) : Prop where
  layout : Splice.Layout n (cuts O lo hi w)
  exposed : Exposed (cuts O lo hi w) (pos lo r) (base j)
  length : (cuts O lo hi w).length ≤ 6 * j + 9
  ports : ∀ a u, port (cuts O lo hi w) a u ↔ ∃ x ∈ O.line,
    (a = (w x).1 ∧ u = lo x) ∨ (a = (w x).2 ∧ u = hi x)
  keep : ∀ i, Splice.keep (cuts O lo hi w) i ↔ ∀ x ∈ O.line, i < lo x ∨ hi x ≤ i
  alive : ∀ i, Splice.alive (cuts O lo hi w) i ↔ ∀ x ∈ O.line, i ≤ lo x ∨ hi x ≤ i
  loss : Splice.loss (cuts O lo hi w) = (O.line.map (fun x => hi x - lo x)).sum

/-- Exact pins of all parent letters. -/
def ParentPorts (cs : List Cut) (lo hi : Index j t → ℕ) (π : Step j t) : Prop :=
  ∀ (l : Fin j) (b : Bool) (i : Fin t) (u : ℕ),
    port cs (parentLetter l.val b i) u ↔
      u = hi (childIndex l b i) ∨ u = slotPort lo hi l b (π l b i)

/-- Exact pins of ordinary free letters. -/
def FreePorts (cs : List Cut) (O : Order j t) (lo hi : Index j t → ℕ) (f : Flips t) : Prop :=
  ∀ (b : Bool) (i : Fin t) (u : ℕ), port cs (free O.has b i) u ↔
    u = lo (.gate b i) ∨ u = freeMate O lo hi f b i

/-- Exact pins of terminal free letters in either terminal test. -/
def TerminalPorts (cs : List Cut) (lo hi : Index j 2 → ℕ) (a : Assign) : Prop :=
  ∀ (b : Bool) (i : Fin 2) (u : ℕ), port cs (2 * i.val + b.toNat) u ↔
    u = terminalGate lo hi b i ∨ u = terminalMate lo hi a b i

/-- Exhaustion of all letters below the detour threshold. -/
def MarkerTypes (cs : List Cut) (j : ℕ) (has : Fin t → Bool) : Prop :=
  ∀ a ∈ letters (cutWord cs), a < base j →
    (∃ (b : Bool) (i : Fin t), a = free has b i) ∨
    (∃ (l : Fin j) (b : Bool) (i : Fin t), a = parentLetter l.val b i)

end LargeTransversals.Upper.Search.Wiring

end

end

section

noncomputable section

/-! # Common interval and incidence lemmas for all tests

An ordered list of strictly separated intervals determines distinct
positions for every port. The pairing condition in a circuit implies
that once two different positions are identified for a letter, they
are the only positions for that letter. -/

namespace LargeTransversals.Upper.Search.Wiring

open Splice
open scoped Classical

variable {j t n : ℕ}

variable {O : Order j t} {lo hi : Index j t → ℕ} {w : Index j t → ℕ × ℕ}
    {r : Rank t} {π : Step j t} {f : Flips t} {has : Fin t → Bool}

theorem cutWord_cuts (O : Order j t) (lo hi : Index j t → ℕ) (w : Index j t → ℕ × ℕ) :
    cutWord (cuts O lo hi w) = O.line.map w := by
  rw [cutWord,cuts,List.map_map]
  rfl

theorem cuts_mem {c : Cut} :
    c ∈ cuts O lo hi w ↔ ∃ x ∈ O.line, ⟨lo x,hi x,(w x).1,(w x).2⟩ = c :=
  List.mem_map

theorem cuts_port (O : Order j t) (lo hi : Index j t → ℕ)
    (w : Index j t → ℕ × ℕ) (a u : ℕ) :
    port (cuts O lo hi w) a u ↔ ∃ x ∈ O.line,
      (a = (w x).1 ∧ u = lo x) ∨ (a = (w x).2 ∧ u = hi x) := by
  constructor
  · rintro ⟨c,hc,p⟩
    obtain ⟨x,hx,rfl⟩ := cuts_mem.mp hc
    exact ⟨x,hx,p⟩
  rintro ⟨x,hx,p⟩
  exact ⟨_,cuts_mem.mpr ⟨x,hx,rfl⟩,p⟩

theorem cuts_port_active (O : Order j t) (lo hi : Index j t → ℕ)
    (w : Index j t → ℕ × ℕ) (a u : ℕ) :
    port (cuts O lo hi w) a u ↔ ∃ x, Index.active O.has x ∧
      ((a = (w x).1 ∧ u = lo x) ∨ (a = (w x).2 ∧ u = hi x)) := by
  simp only [cuts_port,O.mem]

theorem cuts_left {x : Index j t} (hx : x ∈ O.line) {a : ℕ} (e : (w x).1 = a) :
    port (cuts O lo hi w) a (lo x) :=
  (cuts_port _ _ _ _ _ _).mpr ⟨x,hx,.inl ⟨e.symm,rfl⟩⟩

theorem cuts_right {x : Index j t} (hx : x ∈ O.line) {a : ℕ} (e : (w x).2 = a) :
    port (cuts O lo hi w) a (hi x) :=
  (cuts_port _ _ _ _ _ _).mpr ⟨x,hx,.inr ⟨e.symm,rfl⟩⟩

theorem cuts_keep (O : Order j t) (lo hi : Index j t → ℕ)
    (w : Index j t → ℕ × ℕ) (i : ℕ) :
    keep (cuts O lo hi w) i ↔ ∀ x ∈ O.line, i < lo x ∨ hi x ≤ i := by
  simp only [keep,cuts,List.forall_mem_map]

theorem cuts_alive (O : Order j t) (lo hi : Index j t → ℕ)
    (w : Index j t → ℕ × ℕ) (i : ℕ) :
    alive (cuts O lo hi w) i ↔ ∀ x ∈ O.line, i ≤ lo x ∨ hi x ≤ i := by
  simp only [alive,cuts,List.forall_mem_map]

theorem cuts_loss (O : Order j t) (lo hi : Index j t → ℕ)
    (w : Index j t → ℕ × ℕ) :
    loss (cuts O lo hi w) = (O.line.map (fun x => hi x - lo x)).sum := by
  rw [loss,cuts,List.map_map]
  rfl

theorem cuts_length (O : Order j t) (lo hi : Index j t → ℕ)
    (w : Index j t → ℕ × ℕ) : (cuts O lo hi w).length = O.line.length :=
  List.length_map _

theorem original_mem (O : Order j t) (b : Bool) (i : Fin t) :
    originalIndex j b i ∈ O.line := by
  rw [O.mem,originalIndex]
  split <;> trivial

theorem original_inj {b b' : Bool} {i i' : Fin t} :
    originalIndex j b i = originalIndex j b' i' → b = b' ∧ i = i' := by
  unfold originalIndex
  split <;> simp

theorem pos_rank (lo : Index j t → ℕ) (r : Rank t) (b : Bool) (i : Fin t) :
    pos lo r (r (b,i)) = lo (originalIndex j b i) := by
  simp [pos]

namespace Sites

variable (s : Sites O lo hi n)
include s

theorem split {x y : Index j t} (hx : x ∈ O.line) (hy : y ∈ O.line) (ne : x ≠ y) :
    hi x < lo y ∨ hi y < lo x := by
  obtain ⟨i,ei⟩ := List.mem_iff_get.mp hx
  obtain ⟨l,el⟩ := List.mem_iff_get.mp hy
  have lt := List.pairwise_iff_get.mp s.ordered
  rcases lt_trichotomy i l with il | il | il
  · exact .inl (by simpa only [ei,el] using lt i l il)
  · exact (ne (ei.symm.trans (il ▸ el))).elim
  exact .inr (by simpa only [ei,el] using lt l i il)

theorem disjoint {x y : Index j t} (hx : x ∈ O.line) (hy : y ∈ O.line) (ne : x ≠ y)
    {u v : ℕ} (hu : u = lo x ∨ u = hi x) (hv : v = lo y ∨ v = hi y) : u ≠ v := by
  have a := (s.valid x hx).1
  have b := (s.valid y hy).1
  have c := s.split hx hy ne
  omega

theorem distinct : Function.Injective (pos lo r) := by
  intro u v eq
  let x := originalIndex j (r.symm u).1 (r.symm u).2
  let y := originalIndex j (r.symm v).1 (r.symm v).2
  have same : x = y := by
    by_contra ne
    exact s.disjoint (original_mem O _ _) (original_mem O _ _) ne (.inl rfl) (.inl rfl) eq
  obtain ⟨e,f⟩ := original_inj same
  exact r.symm.injective (Prod.ext e f)

theorem layout (ht : 0 < t) (h : Circuit (O.line.map w)) :
    Splice.Layout n (cuts O lo hi w) := by
  refine ⟨?_,?_,?_,?_⟩
  · intro eq
    have len := cuts_length O lo hi w
    rw [eq,List.length_nil] at len
    exact (O.line_length_pos ht).ne len
  · intro c hc
    obtain ⟨x,hx,rfl⟩ := cuts_mem.mp hc
    exact s.valid _ hx
  · rw [cuts,List.pairwise_map]
    exact s.ordered
  · rw [cutWord_cuts]
    exact h

end Sites

/-- A letter occurs at precisely the two supplied, different positions. -/
theorem paired_ports {cs : List Cut} (layout : Splice.Layout n cs)
    {a x y : ℕ} (hx : port cs a x) (hy : port cs a y) (ne : x ≠ y) :
    ∀ u, port cs a u ↔ u = x ∨ u = y := by
  obtain ⟨p,q,_,pin⟩ := layout.pair (port_mem hx)
  intro u
  rw [pin]
  have xp := (pin x).mp hx
  have yp := (pin y).mp hy
  omega

end LargeTransversals.Upper.Search.Wiring

end

end

section

noncomputable section

/-! # Marker and detour classification

The three word constructions share the same slot labels. A marker is
either a free letter or one of the parent letters. Only the left end at
an original contact may carry a detour letter. -/

namespace LargeTransversals.Upper.Search.Wiring

open Splice
open scoped Classical

variable {j t n : ℕ}

variable {O : Order j t} {lo hi : Index j t → ℕ} {w : Index j t → ℕ × ℕ}
    {r : Rank t} {π : Step j t} {f : Flips t} {has : Fin t → Bool}

namespace Coding

def Mark (j : ℕ) (has : Fin t → Bool) (a : ℕ) : Prop :=
  (∃ (b : Bool) (i : Fin t), a = free has b i) ∨
  (∃ (l : Fin j) (b : Bool) (i : Fin t), a = parentLetter l.val b i)

theorem Mark.small {a : ℕ} (mark : Mark j has a) (ht : t ≤ 3) :
    a < base j := by
  rcases mark with ⟨b,i,rfl⟩ | ⟨l,b,i,rfl⟩
  · exact (free_lt ht has b i).trans_le (base_ge _)
  exact parent_lt ht l.isLt b i

structure Codes (w : Index j t → ℕ × ℕ) (r : Rank t) (has : Fin t → Bool) : Prop where
  root : ∀ b i, (w (originalIndex j b i)).1 = dLetter (base j) (r (b,i))
  fst : ∀ x, Mark j has (w x).1 ∨ ∃ b i, x = originalIndex j b i
  snd : ∀ x, Mark j has (w x).2

/-- Both tests at positive depth have these gate and slot assignments. -/
structure Positive (w : Index j t → ℕ × ℕ) (r : Rank t)
    (π : Step j t) (has : Fin t → Bool) : Prop where
  gate : ∀ b i, w (.gate b i) = (free has b i,parentLetter 0 b i)
  slot : ∀ l b i, w (.slot l b i) = slotWord r π l b i
  gap : ∀ i, Mark j has (w (.gap i)).1 ∧ Mark j has (w (.gap i)).2

theorem Positive.codes (p : Positive w r π has) (hj : 0 < j) :
    Codes w r has := by
  constructor
  · intro b i
    rw [originalIndex,dite_eq_left hj,p.slot,slotWord,ite_eq_right (by dsimp; omega)]
  · intro x
    cases x with
    | gate b i =>
      rw [p.gate]
      exact .inl (.inl ⟨b,i,rfl⟩)
    | gap i => exact .inl (p.gap i).1
    | slot l b i =>
      by_cases before : l.val + 1 < j
      · rw [p.slot,slotWord,ite_eq_left before]
        exact .inl (.inr ⟨l,b,_,rfl⟩)
      · right
        refine ⟨b,i,?_⟩
        rw [originalIndex,dite_eq_left hj]
        exact congrArg (fun m => Index.slot m b i) (Fin.ext (by dsimp; omega))
  · intro x
    cases x with
    | gate b i =>
      rw [p.gate]
      exact .inr ⟨⟨0,hj⟩,b,i,rfl⟩
    | gap i => exact (p.gap i).2
    | slot l b i =>
      rw [p.slot,slotWord]
      split
      next before => exact .inr ⟨⟨l.val + 1,before⟩,b,i,rfl⟩
      next => exact .inr ⟨l,b,_,rfl⟩

namespace Codes

theorem exposed (h : Codes w r has) (s : Sites O lo hi n) (ht : t ≤ 3) :
    Exposed (cuts O lo hi w) (pos lo r) (base j) := by
  refine ⟨s.distinct,?_⟩
  intro a u high
  rw [cuts_port]
  constructor
  · rintro ⟨x,hx,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩
    · rcases h.fst x with mark | ⟨b,i,rfl⟩
      · exact (not_lt_of_ge high (mark.small ht)).elim
      exact ⟨r (b,i),h.root _ _,(pos_rank lo r b i).symm⟩
    exact (not_lt_of_ge high ((h.snd x).small ht)).elim
  rintro ⟨z,rfl,rfl⟩
  refine ⟨_,original_mem O (r.symm z).1 (r.symm z).2,.inl ⟨?_,rfl⟩⟩
  rw [h.root,Prod.mk.eta,Equiv.apply_symm_apply]

theorem markers (h : Codes w r has) (O : Order j t) (lo hi : Index j t → ℕ) :
    MarkerTypes (cuts O lo hi w) j has := by
  intro a used low
  obtain ⟨u,hu⟩ := exists_port_iff.mpr used
  obtain ⟨x,_,⟨rfl,_⟩ | ⟨rfl,_⟩⟩ := (cuts_port _ _ _ _ _ _).mp hu
  · rcases h.fst x with mark | ⟨b,i,rfl⟩
    · exact mark
    rw [h.root] at low
    exact (not_lt_of_ge (d_ge _ _) low).elim
  exact h.snd x

theorem wired (h : Codes w r has) (s : Sites O lo hi n) (ht : 0 < t)
    (ht3 : t ≤ 3) (hc : Circuit (O.line.map w)) :
    WiredSites O lo hi n w r :=
  ⟨s.layout ht hc,h.exposed s ht3,(cuts_length _ _ _ _).le.trans
    (O.line_length_le ht3),cuts_port _ _ _ _,cuts_keep _ _ _ _,
    cuts_alive _ _ _ _,cuts_loss _ _ _ _⟩

end Codes

theorem direct (O : Order j t) (r : Rank t) (π : Step j t) (f : Flips t) :
    Positive (word O r π f) r π O.has :=
  ⟨fun _ _ => rfl,fun _ _ _ => rfl,
    fun i => ⟨.inl ⟨f i,i,rfl⟩,.inl ⟨!(f i),i,rfl⟩⟩⟩

theorem bit_mark {j : ℕ} (b : Bool) (i : Fin 2) :
    Mark j (fun _ : Fin 2 => true) (2 * i.val + b.toNat) :=
  .inl ⟨b,i,rfl⟩

theorem terminal (j : ℕ) (r : Rank 2) (π : Step j 2) (a : Assign) :
    Positive (terminalWord j r π a) r π (fun _ => true) := by
  refine ⟨fun _ _ => rfl,fun _ _ _ => rfl,?_⟩
  intro i
  exact ⟨bit_mark false (a false i),bit_mark true (a true i)⟩

theorem roots (r : Rank 2) (a : Assign) :
    Codes (rootWord r a) r (fun _ => true) := by
  refine ⟨fun _ _ => rfl,?_,?_⟩
  · intro x
    cases x with
    | gate b i => exact .inr ⟨b,i,rfl⟩
    | gap i => exact .inl (bit_mark false (a false i))
    | slot l => exact Fin.elim0 l
  intro x
  cases x with
  | gate b i => exact bit_mark b i
  | gap i => exact bit_mark true (a true i)
  | slot l => exact Fin.elim0 l

end Coding

end LargeTransversals.Upper.Search.Wiring

end

end

section

noncomputable section

/-! # Endpoints of parent cables

The source is at the right end of its child cut. The target is the
permuted slot in the next strip. At the original contacts a detour
already occupies the left end, so the target switches to the right. -/

namespace LargeTransversals.Upper.Search.Wiring

open Splice
open scoped Classical

variable {j t n : ℕ}

variable {O : Order j t} {lo hi : Index j t → ℕ} {w : Index j t → ℕ × ℕ}
    {r : Rank t} {π : Step j t} {f : Flips t} {has : Fin t → Bool}

theorem child_mem (O : Order j t) (l : Fin j) (b : Bool) (i : Fin t) :
    childIndex l b i ∈ O.line := by
  rw [O.mem,childIndex]
  split <;> trivial

theorem child_ne_slot (l : Fin j) (b : Bool) (i i' : Fin t) :
    childIndex l b i ≠ .slot l b i' := by
  rw [childIndex]
  split
  · intro eq
    have e := congrArg Fin.val (Index.slot.inj eq).1
    dsimp at e
    omega
  · exact fun h => by cases h

theorem slot_port_side (lo hi : Index j t → ℕ) (l : Fin j) (b : Bool) (i : Fin t) :
    slotPort lo hi l b i = lo (.slot l b i) ∨ slotPort lo hi l b i = hi (.slot l b i) := by
  unfold slotPort
  split <;> simp

theorem Sites.parent_ne (s : Sites O lo hi n) (l : Fin j) (b : Bool) (i i' : Fin t) :
    hi (childIndex l b i) ≠ slotPort lo hi l b i' :=
  s.disjoint (child_mem O l b i) ((O.mem (.slot l b i')).mpr trivial)
    (child_ne_slot l b i i') (.inr rfl) (slot_port_side _ _ _ _ _)

namespace Coding.Positive

variable (p : Positive w r π has)
include p

theorem child_label (l : Fin j) (b : Bool) (i : Fin t) :
    (w (childIndex l b i)).2 = parentLetter l.val b i := by
  rw [childIndex]
  split
  next h =>
    rw [p.slot,slotWord,ite_eq_left (by dsimp; omega)]
    exact congrArg (fun m => parentLetter m b i) (Nat.sub_add_cancel h)
  next h =>
    have z : l.val = 0 := by omega
    rw [p.gate,z]

theorem slot_label (l : Fin j) (b : Bool) (i : Fin t) :
    port (cuts O lo hi w) (parentLetter l.val b i) (slotPort lo hi l b (π l b i)) := by
  have live : Index.slot l b (π l b i) ∈ O.line := (O.mem _).mpr trivial
  rw [slotPort]
  split
  next h =>
    apply cuts_left live
    simp only [p.slot,slotWord,h,ite_true,Equiv.symm_apply_apply]
  next h =>
    apply cuts_right live
    simp only [p.slot,slotWord,h,ite_false,Equiv.symm_apply_apply]

theorem parents (s : Sites O lo hi n) (layout : Splice.Layout n (cuts O lo hi w)) :
    ParentPorts (cuts O lo hi w) lo hi π := by
  intro l b i
  exact paired_ports layout (cuts_right (child_mem O l b i) (p.child_label l b i))
    (p.slot_label l b i) (s.parent_ne l b i _)

end Coding.Positive

end LargeTransversals.Upper.Search.Wiring

end

end

section

noncomputable section

/-! # Endpoints of the free and terminal cables

Without a gap the two gates are joined directly. An active gap has a
chosen orientation. In the terminal tests each role instead has its
own assignment of gates to gaps. -/

namespace LargeTransversals.Upper.Search.Wiring

open Splice
open scoped Classical

variable {j t n : ℕ}

variable {O : Order j t} {lo hi : Index j t → ℕ} {w : Index j t → ℕ × ℕ}
    {r : Rank t} {π : Step j t} {f : Flips t} {has : Fin t → Bool}

theorem Sites.free_ne (s : Sites O lo hi n) (f : Flips t) (b : Bool) (i : Fin t) :
    lo (.gate b i) ≠ freeMate O lo hi f b i := by
  have gate : Index.gate b i ∈ O.line := (O.mem _).mpr trivial
  rw [freeMate]
  split
  next h =>
    have gap : Index.gap i ∈ O.line := (O.mem _).mpr h
    exact s.disjoint gate gap (by simp) (.inl rfl)
      (by split <;> simp)
  next =>
    exact s.disjoint gate ((O.mem (.gate (!b) i)).mpr trivial)
      (by cases b <;> simp) (.inl rfl) (.inl rfl)

theorem mate_port (O : Order j t) (lo hi : Index j t → ℕ) (r : Rank t)
    (π : Step j t) (f : Flips t) (b : Bool) (i : Fin t) :
    port (cuts O lo hi (word O r π f)) (free O.has b i) (freeMate O lo hi f b i) := by
  rw [freeMate]
  split
  next h =>
    have gap : Index.gap i ∈ O.line := (O.mem _).mpr h
    split
    next e =>
      apply cuts_left gap
      rw [e]
      rfl
    next e =>
      apply cuts_right gap
      have eq : b = !(f i) := by cases b <;> cases e' : f i <;> simp_all
      rw [eq]
      rfl
  next h =>
    apply cuts_left ((O.mem (.gate (!b) i)).mpr trivial)
    simp [word,free,h]

theorem Sites.free_ports (s : Sites O lo hi n)
    (layout : Splice.Layout n (cuts O lo hi (word O r π f))) :
    FreePorts (cuts O lo hi (word O r π f)) O lo hi f := by
  intro b i
  exact paired_ports layout (cuts_left ((O.mem (.gate b i)).mpr trivial) rfl)
    (mate_port O lo hi r π f b i) (s.free_ne f b i)

section Terminal

variable {O : Order j 2} {lo hi : Index j 2 → ℕ} {w : Index j 2 → ℕ × ℕ}

theorem Sites.terminal_ne (s : Sites O lo hi n) (all : ∀ i, O.has i = true)
    (a : Assign) (b : Bool) (i : Fin 2) :
    terminalGate lo hi b i ≠ terminalMate lo hi a b i := by
  have gate : Index.gate b i ∈ O.line := (O.mem _).mpr trivial
  have gap : Index.gap ((a b).symm i) ∈ O.line := (O.mem _).mpr (all _)
  exact s.disjoint gate gap (by simp)
    (by unfold terminalGate; split <;> simp)
    (by unfold terminalMate; split <;> simp)

theorem terminal_mate_port (O : Order j 2) (lo hi : Index j 2 → ℕ) (a : Assign)
    (all : ∀ i, O.has i = true)
    (gap : ∀ i, w (.gap i) = (2 * (a false i).val,2 * (a true i).val + 1))
    (b : Bool) (i : Fin 2) :
    port (cuts O lo hi w) (2 * i.val + b.toNat) (terminalMate lo hi a b i) := by
  have live : Index.gap ((a b).symm i) ∈ O.line := (O.mem _).mpr (all _)
  cases b
  · apply cuts_left live
    simp [gap]
  · apply cuts_right live
    simp [gap]

theorem Sites.terminal_ports (s : Sites O lo hi n)
    (layout : Splice.Layout n (cuts O lo hi w))
    (all : ∀ i, O.has i = true) (a : Assign)
    (gate : ∀ b i, port (cuts O lo hi w) (2 * i.val + b.toNat) (terminalGate lo hi b i))
    (gap : ∀ i, w (.gap i) = (2 * (a false i).val,2 * (a true i).val + 1)) :
    TerminalPorts (cuts O lo hi w) lo hi a := by
  intro b i
  exact paired_ports layout (gate b i) (terminal_mate_port O lo hi a all gap b i)
    (s.terminal_ne all a b i)

end Terminal

end LargeTransversals.Upper.Search.Wiring

end

end

section

noncomputable section

/-! # Restricting physical intervals and recovering their markers

When a double test is selected from a triple test the smaller list
inherits strict separation. This operation cannot erase an edge that
was retained in the triple test. Both statements are independent of
the new permutation of cables. -/

namespace LargeTransversals.Upper.Search.Wiring

open Splice
open scoped Classical

variable {j t n : ℕ}

variable {O : Order j t} {lo hi : Index j t → ℕ} {w : Index j t → ℕ × ℕ}
    {r : Rank t} {π : Step j t} {f : Flips t} {has : Fin t → Bool}

theorem Sites.of_priority {priority : Index j t → ℕ}
    (valid : ∀ x, Index.active O.has x → lo x < hi x ∧ hi x ≤ n)
    (separated : ∀ x, Index.active O.has x → ∀ y, Index.active O.has y →
      priority x < priority y → hi x < lo y)
    (sorted : O.line.Pairwise (fun x y => priority x < priority y)) :
    Sites O lo hi n :=
  ⟨fun x hx => valid x ((O.mem _).mp hx),sorted.imp_of_mem fun hx hy =>
    separated _ ((O.mem _).mp hx) _ ((O.mem _).mp hy)⟩

theorem keep_active {i : ℕ} :
    keep (cuts O lo hi w) i ↔ ∀ x, Index.active O.has x → i < lo x ∨ hi x ≤ i := by
  simp only [cuts_keep,O.mem]

theorem alive_active {i : ℕ} :
    alive (cuts O lo hi w) i ↔ ∀ x, Index.active O.has x → i ≤ lo x ∨ hi x ≤ i := by
  simp only [cuts_alive,O.mem]

theorem WiredSites.loss_le (g : WiredSites O lo hi n w r) {b : ℕ}
    (short : ∀ x, Index.active O.has x → hi x - lo x ≤ b) :
    Splice.loss (cuts O lo hi w) ≤ (6 * j + 9) * b := by
  rw [g.loss]
  have count := g.length
  rw [cuts_length] at count
  have sum := List.sum_le_length_nsmul (O.line.map fun x => hi x - lo x) b (by
    intro z hz
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hz
    exact short x ((O.mem x).mp hx))
  rw [List.length_map,smul_eq_mul] at sum
  exact sum.trans (Nat.mul_le_mul_right _ count)

theorem ParentPorts.used {cs : List Cut} (h : ParentPorts cs lo hi π)
    (l : Fin j) (b : Bool) (i : Fin t) : parentLetter l.val b i ∈ letters (cutWord cs) :=
  port_mem ((h l b i _).mpr (.inl rfl))

theorem FreePorts.used {cs : List Cut} (h : FreePorts cs O lo hi f)
    (b : Bool) (i : Fin t) : free O.has b i ∈ letters (cutWord cs) :=
  port_mem ((h b i _).mpr (.inl rfl))

theorem TerminalPorts.used {cs : List Cut} {lo hi : Index j 2 → ℕ} {a : Assign}
    (h : TerminalPorts cs lo hi a) (b : Bool) (i : Fin 2) :
    2 * i.val + b.toNat ∈ letters (cutWord cs) :=
  port_mem ((h b i _).mpr (.inl rfl))

theorem MarkerTypes.parent {cs : List Cut} (m : MarkerTypes cs j has)
    (ht3 : t ≤ 3) {a : ℕ} (used : a ∈ letters (cutWord cs))
    (large : 6 ≤ a) (small : a < base j) :
    ∃ (l : Fin j) (b : Bool) (i : Fin t), a = parentLetter l.val b i := by
  rcases m a used small with ⟨b,i,rfl⟩ | rest
  · exact (not_lt_of_ge large (free_lt ht3 _ _ _)).elim
  exact rest

theorem MarkerTypes.gate {cs : List Cut} (m : MarkerTypes cs j has)
    {a : ℕ} (used : a ∈ letters (cutWord cs)) (small : a < 6) :
    ∃ (b : Bool) (i : Fin t), a = free has b i := by
  rcases m a used (small.trans_le (base_ge _)) with gate | ⟨l,b,i,rfl⟩
  · exact gate
  exact (not_lt_of_ge (parent_ge l.val b i) small).elim

section Part
variable {O : Order j 3} {U : Order j 2} {lo hi : Index j 3 → ℕ}
    {s : Fin 2 ↪ Fin 3}

theorem Sites.part (g : Sites O lo hi n) (h : O.Part s U) :
    Sites U (lo ∘ Index.incl s) (hi ∘ Index.incl s) n := by
  refine ⟨fun x hx => g.valid _ (h.2.subset (List.mem_map.mpr ⟨x,hx,rfl⟩)),?_⟩
  exact List.pairwise_map.mp (g.ordered.sublist h.2)

theorem Order.Part.keep {w : Index j 3 → ℕ × ℕ} {i : ℕ} (h : O.Part s U)
    (kept : Splice.keep (cuts O lo hi w) i) (w' : Index j 2 → ℕ × ℕ) :
    Splice.keep (cuts U (lo ∘ Index.incl s) (hi ∘ Index.incl s) w') i := by
  rw [cuts_keep] at kept ⊢
  exact fun x hx => kept _ (h.2.subset (List.mem_map.mpr ⟨x,hx,rfl⟩))

theorem Order.Part.alive {w : Index j 3 → ℕ × ℕ} {i : ℕ} (h : O.Part s U)
    (kept : Splice.alive (cuts O lo hi w) i) (w' : Index j 2 → ℕ × ℕ) :
    Splice.alive (cuts U (lo ∘ Index.incl s) (hi ∘ Index.incl s) w') i := by
  rw [cuts_alive] at kept ⊢
  exact fun x hx => kept _ (h.2.subset (List.mem_map.mpr ⟨x,hx,rfl⟩))

end Part

end LargeTransversals.Upper.Search.Wiring

end

end

section

noncomputable section

/-! # Physical realizations of the three circuit tests

The assignment changes only which formal labels occur at the prescribed
endpoints. The same geometry controls the layout, the exposed detours
and the retained rail intervals. -/

namespace LargeTransversals.Upper.Search.Wiring

open Splice
open scoped Classical

variable {j t n : ℕ}

variable {O : Order j t} {lo hi : Index j t → ℕ} {w : Index j t → ℕ × ℕ}
    {r : Rank t} {π : Step j t} {f : Flips t} {has : Fin t → Bool}

/-- Physical interpretation of a successful ordinary circuit test. -/
theorem Sites.word (s : Sites O lo hi n)
    (hj : 0 < j) (ht : 0 < t) (ht3 : t ≤ 3)
    (r : Rank t) (π : Step j t) (f : Flips t)
    (h : Circuit (O.line.map (Wiring.word O r π f))) :
    WiredSites O lo hi n (Wiring.word O r π f) r ∧
    ParentPorts (cuts O lo hi (Wiring.word O r π f)) lo hi π ∧
    FreePorts (cuts O lo hi (Wiring.word O r π f)) O lo hi f ∧
    MarkerTypes (cuts O lo hi (Wiring.word O r π f)) j O.has := by
  have p := Coding.direct O r π f
  have a := p.codes hj
  have w := a.wired s ht ht3 h
  exact ⟨w,p.parents s w.layout,s.free_ports w.layout,a.markers O lo hi⟩

section Terminal

variable {O : Order j 2} {lo hi : Index j 2 → ℕ}

/-- The two independent assignments attach terminal gates to gaps. -/
theorem Sites.terminalWord (s : Sites O lo hi n)
    (hj : 0 < j) (all : ∀ i, O.has i = true)
    (r : Rank 2) (π : Step j 2) (a : Assign)
    (h : Circuit (O.line.map (Wiring.terminalWord j r π a))) :
    WiredSites O lo hi n (Wiring.terminalWord j r π a) r ∧
    ParentPorts (cuts O lo hi (Wiring.terminalWord j r π a)) lo hi π ∧
    TerminalPorts (cuts O lo hi (Wiring.terminalWord j r π a)) lo hi a ∧
    MarkerTypes (cuts O lo hi (Wiring.terminalWord j r π a)) j (fun _ : Fin 2 => true) := by
  have p := Coding.terminal j r π a
  have v := p.codes hj
  have w := v.wired s (by decide) (by decide) h
  refine ⟨w,p.parents s w.layout,s.terminal_ports w.layout all a ?_ (fun _ => rfl),
    v.markers O lo hi⟩
  intro b i
  rw [terminalGate,ite_eq_right hj.ne']
  exact cuts_left ((O.mem (.gate b i)).mpr trivial) rfl

end Terminal

section Root

variable {O : Order 0 2} {lo hi : Index 0 2 → ℕ}

/-- At depth zero the original contacts are at the gates themselves. -/
theorem Sites.rootWord (s : Sites O lo hi n)
    (all : ∀ i, O.has i = true) (r : Rank 2) (a : Assign)
    (h : Circuit (O.line.map (Wiring.rootWord r a))) :
    WiredSites O lo hi n (Wiring.rootWord r a) r ∧
    TerminalPorts (cuts O lo hi (Wiring.rootWord r a)) lo hi a ∧
    MarkerTypes (cuts O lo hi (Wiring.rootWord r a)) 0 (fun _ : Fin 2 => true) := by
  have v := Coding.roots r a
  have w := v.wired s (by decide) (by decide) h
  refine ⟨w,s.terminal_ports w.layout all a ?_ (fun _ => rfl),v.markers O lo hi⟩
  intro b i
  exact cuts_right ((O.mem (.gate b i)).mpr trivial) rfl

end Root

end LargeTransversals.Upper.Search.Wiring

end

end
