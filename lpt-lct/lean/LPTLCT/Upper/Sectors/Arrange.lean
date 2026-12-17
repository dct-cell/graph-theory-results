module

public import LPTLCT.Upper.Sectors.TwinPart1
public import LPTLCT.Upper.Sectors.Hull
public import LPTLCT.Upper.Sectors.Replay

@[expose] public section

section

noncomputable section

/-!
# Both targets and their alternative representatives as top cuts
-/

namespace LargeTransversals.Upper.Cube.Twin.Top

def asTop (A : Top) : Arrange.Top 2 where
  has _ := true
  gate := A.c
  gap := A.q
  gg b i d k := A.c_apart b d i k
  gp b i k _ := A.cq_apart b i k
  pp i k _ _ ne := by
    rcases lt_or_gt_of_ne ne with lt | gt
    · rw [show i = 0 by omega,show k = 1 by omega]
      exact A.q_lt.apart
    · rw [show i = 1 by omega,show k = 0 by omega]
      exact A.q_lt.apart.symm

end LargeTransversals.Upper.Cube.Twin.Top

end

end

section

noncomputable section

/-!
# Assignment to a pair of consecutive target cuts

The role hulls and the joint hull of both gaps are avoided by every
ancestral strip. This fixes every comparison before the representatives
of the two targets have been selected.
-/

namespace LargeTransversals.Upper.Cube.Arrange
open Search Wiring Hull

variable {j R : ℕ} {A : Family j R} (T : Twin.Top) (p : Pick A T.obstacles)

theorem terminal_protected : Protected T.asTop T.obstacles :=
  ⟨fun b i => ⟨_,T.mem_gate b,T.c_sub b i⟩,fun i _ => ⟨_,T.mem_gap,T.q_sub i⟩⟩

private theorem clear (B : Index j 2 → Interval) (f : Fin 2 → Index j 2) (o : Interval)
    (held : ∀ i, o.Contains (B (f i)))
    (outer : ∀ x, (∀ i, x ≠ f i) → (B x).Apart o) :
    ClearStrip (fun _ => true) (fun x => (B x).lo) f := by
  intro x _ ne
  rcases outer x ne with h | h
  · exact Or.inl fun i => (h.sub (.refl _) (held i)).lo
  · exact Or.inr fun i => (h.sub (held i) (.refl _)).lo

theorem terminal_priorities :
    TerminalPriorities T.asTop.has (priority T.asTop A (Boxes.ix p (by decide : 2 ≤ 3))) := by
  let B := T.asTop.box A (Boxes.ix p (by decide : 2 ≤ 3))
  refine ⟨Boxes.priorities p (terminal_protected T) _,fun _ => rfl,?_,T.q_lt.lo,?_⟩
  · apply clear B Index.gap T.Q T.q_sub
    intro x ne
    cases x with
    | gap i => exact (ne i rfl).elim
    | gate b i => exact (T.apartQ b).sub (T.c_sub b i) (.refl _)
    | slot l b i => exact p.avoids l b (Fin.castSucc i) T.mem_gap
  · intro b
    apply clear B (.gate b) (T.C b) (T.c_sub b)
    intro x ne
    cases x with
    | gap i => exact (T.apartQ b).symm.sub (T.q_sub i) (.refl _)
    | slot l c i => exact p.avoids l c (Fin.castSucc i) (T.mem_gate b)
    | gate c i =>
      have diff : c ≠ b := fun e => ne i (by rw [e])
      have h : (T.C c).Apart (T.C b) := by
        cases c <;> cases b
        · exact (diff rfl).elim
        · exact T.apart
        · exact T.apart.symm
        · exact (diff rfl).elim
      exact h.sub (T.c_sub c i) (.refl _)

theorem terminal (hj : 0 < j) (p : Pick A T.obstacles) : Nonempty (TerminalPlan A T.asTop) := by
  obtain ⟨O,has,sorted,term⟩ := Wiring.arrangeTerminals (terminal_priorities T p)
  have ord := Boxes.order p (terminal_protected T) (by decide : 2 ≤ 3) has sorted
  obtain ⟨r,hr⟩ := Boxes.rank p hj (by decide : 2 ≤ 3)
  obtain ⟨π,a,h⟩ := Wiring.terminals hj O term r
  exact ⟨⟨⟨O,r,Boxes.ix p (by decide),π,hj,Or.inl rfl,has,ord,hr⟩,a,term.1,h⟩⟩

end LargeTransversals.Upper.Cube.Arrange

end

end

section

noncomputable section

/-!
# Actual physical sites in a chosen order

The coordinates used for every assignment are only required to lie in
the corresponding fixed intervals. No comparison between the eventual
representatives is needed when choosing the word.
-/

namespace LargeTransversals.Upper.Cube.Arrange
open Search Wiring Hull

variable {j t R n : ℕ} {A : Family j R} {T : Top t}
  {top : Bool → Fin t → ℕ} {g h : Fin t → ℕ}
  {s u : Fin j → Bool → Fin t → ℕ} {rank : ℕ → ℕ}

namespace Plan

variable (P : Plan A T)

include P in
theorem pos : 0 < t := by have := P.size; omega

include P in
theorem le_three : t ≤ 3 := by have := P.size; omega

/-- The realization of the prescribed slots and bottom ranks. -/
structure Slots (n : ℕ) (s u : Fin j → Bool → Fin t → ℕ) (rank : ℕ → ℕ) : Prop where
  valid : ∀ l b i, s l b i < u l b i ∧ u l b i ≤ n
  inside : ∀ l b i, let B := A.slots l b (P.ix l b i)
    B.lo ≤ s l b i ∧ u l b i ≤ B.hi
  ordered : ∀ l : Fin j, l.val + 1 = j → ∀ b i,
    (A.rank b (P.ix l b i)).Has (rank (s l b i))

theorem in_box (ups : T.Fits n top g h) (slots : P.Slots n s u rank)
    (x : Index j t) (hx : x ∈ P.O.line) :
    low top g s x < high top h u x ∧ high top h u x ≤ n ∧
    (T.box A P.ix x).lo ≤ low top g s x ∧ high top h u x ≤ (T.box A P.ix x).hi := by
  cases x with
  | gate b i =>
    rw [low_gate P.depth,high_gate P.depth]
    obtain ⟨pos,rest⟩ := ups.gate b i
    exact ⟨by omega,rest⟩
  | slot l b i => exact ⟨(slots.valid l b i).1,(slots.valid l b i).2,slots.inside l b i⟩
  | gap i =>
    rw [P.O.mem,P.has] at hx
    exact ups.gap i hx

theorem sites (ups : T.Fits n top g h) (slots : P.Slots n s u rank) :
    Sites P.O (low top g s) (high top h u) n := by
  constructor
  · intro x hx
    have v := P.in_box ups slots x hx
    exact ⟨v.1,v.2.1⟩
  · apply P.order.imp_of_mem
    intro x y hx hy before
    exact (P.in_box ups slots x hx).2.2.2.trans_lt
      (Nat.lt_of_lt_of_le before (P.in_box ups slots y hy).2.2.1)

theorem mono (top : Bool → Fin t → ℕ) (g : Fin t → ℕ)
    (slots : P.Slots n s u rank) :
    StrictMono (fun m => rank (Wiring.pos (low top g s) P.r m)) := by
  let l : Fin j := ⟨j-1,by have := P.depth; omega⟩
  have last : l.val+1 = j := Nat.sub_add_cancel P.depth
  have value (m : Fin (2*t)) : Wiring.pos (low top g s) P.r m =
      s l (P.r.symm m).1 (P.r.symm m).2 := by
    rw [Wiring.pos,originalIndex,dite_eq_left P.depth]
    rfl
  intro m k mk
  dsimp only
  rw [value m,value k]
  have before := P.ranks l last m k mk
  exact (slots.ordered l last _ _).2.trans_lt
    (Nat.lt_of_lt_of_le before (slots.ordered l last _ _).1)

end Plan

def PairPlan.w (P : PairPlan A T) := Wiring.word P.O P.r P.π P.f

def TerminalPlan.w {T : Top 2} (P : TerminalPlan A T) :=
  Wiring.terminalWord j P.r P.π P.a

theorem PairPlan.closed (P : PairPlan A T) (ups : T.Fits n top g h)
    (slots : P.toPlan.Slots n s u rank) :
    let lo := low top g s
    let hi := high top h u
    let cs := cuts P.O lo hi P.w
    WiredSites P.O lo hi n P.w P.r ∧ ParentPorts cs lo hi P.π ∧
      FreePorts cs P.O lo hi P.f ∧ MarkerTypes cs j P.O.has :=
  (P.toPlan.sites ups slots).word P.depth P.toPlan.pos P.toPlan.le_three
    P.r P.π P.f P.circuit

theorem TerminalPlan.closed {T : Top 2} (P : TerminalPlan A T)
    {top : Bool → Fin 2 → ℕ} {g h : Fin 2 → ℕ} {s u : Fin j → Bool → Fin 2 → ℕ}
    (ups : T.Fits n top g h) (slots : P.toPlan.Slots n s u rank) :
    let lo := low top g s
    let hi := high top h u
    let cs := cuts P.O lo hi P.w
    WiredSites P.O lo hi n P.w P.r ∧ ParentPorts cs lo hi P.π ∧
      TerminalPorts cs lo hi P.a ∧ MarkerTypes cs j P.O.has := by
  obtain ⟨wired,parents,ports,marks⟩ := (P.toPlan.sites ups slots).terminalWord
    P.depth P.all P.r P.π P.a P.circuit
  have eq : P.O.has = fun _ => true := funext P.all
  exact ⟨wired,parents,ports,eq.symm ▸ marks⟩

end LargeTransversals.Upper.Cube.Arrange

end

end

section

noncomputable section

/-!
# Recovering the sites of actual ancestor choices

All slots are read in their original order. The chain construction
chooses the parent used in each slot after the child permutation is
known. Containment in the fixed local family then proves the required
physical order on the base cycle.
-/

namespace LargeTransversals.Upper.Cube.Arrange
open Search Wiring Hull Finset Inherit

variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
  {F : Set (Finset V)} {X : Finset V} {a : ArmParams}
  {z : Arms G F X 0 a} {M cap j t : ℕ} {fr : Frame z.t} {group : ℕ → ℕ}
  {L : Ladder z M cap j fr group} {hj : 0 < j}
  {grp : Bool → ℕ} {Y : Bool → Finset ℕ}
  {sub : ∀ b, Y b ⊆ L.fiber 0 (grp b)} {ne : ∀ b, (Y b).Nonempty}
  {E : Finset V} {T : Top t} {top : Bool → Fin t → ℕ} {g h : Fin t → ℕ}

namespace Plan

variable (P : Plan (Family.ofLocal L hj grp Y sub ne) T)

theorem choose (valid : ∀ b i, top b i ∈ Y b) (few : E.card ≤ 100) :
    Nonempty (L.Chains Y P.ix top P.π E) := by
  have roots (b i) : top b i ∈ fr.roots := by
    have mem := sub b (valid b i)
    rw [L.fiber_top] at mem
    exact (mem_filter.mp mem).1
  exact L.chains Y _ _ _ roots valid few P.le_three

variable (c : L.Chains Y P.ix top P.π E)

theorem chain_slots : P.Slots z.t.p.length c.lo c.hi (L.frame j).rank := by
  constructor
  · intro l b i
    obtain ⟨_,lt,hi,hn⟩ := c.range l b i
    exact ⟨lt,hi.trans hn⟩
  · intro l b i
    obtain ⟨a,_,d,_⟩ := c.range l b i
    obtain ⟨left,right⟩ := Family.cover_local L hj grp Y sub ne (c.mem l b i)
    exact ⟨left.trans a,d.trans right⟩
  · intro l hl b i
    rw [c.bottom_lo l hl]
    exact Family.rank_local L hj grp Y sub ne hl (c.mem l b i)

theorem chain_order (g : Fin t → ℕ) :
    StrictMono (fun m => (L.frame j).rank (Wiring.pos (low top g c.lo) P.r m)) :=
  P.mono top g (P.chain_slots c)

theorem short (pos : 0 < cap) (small : ∀ i, T.has i = true → h i - g i ≤ cap) :
    ∀ x, Index.active P.O.has x → high top h c.hi x - low top g c.lo x ≤ cap := by
  intro x active
  cases x with
  | gate b i =>
    rw [low_gate P.depth,high_gate P.depth]
    omega
  | gap i =>
    rw [P.has] at active
    exact small i active
  | slot l b i =>
    have sub : (c.band l b i).hi - (c.band l b i).lo ≤ cap :=
      (L.layer l).short _ (c.eligible l b i)
    have h₁ := c.range l b i
    rw [low_slot,high_slot]
    omega

theorem fit
    (gate : ∀ b i, z.t.p.getVert (top b i - 1) ∉ region fr E ∧
      z.t.p.getVert (top b i) ∉ region fr E)
    (gap : ∀ i, T.has i = true → z.t.p.getVert (g i) ∉ region fr E ∧
      z.t.p.getVert (h i) ∉ region fr E) :
    Replay.Fit z.t fr E P.O (low top g c.lo) (high top h c.hi) := by
  constructor
  · intro b i
    rw [low_gate P.depth,high_gate P.depth]
    exact gate b i
  · intro i hi
    rw [P.has] at hi
    exact gap i hi

end Plan
end LargeTransversals.Upper.Cube.Arrange

end

end

section

noncomputable section

/-!
# From preselected boxes to an actual circuit test

Choose a plan before the representatives. Then obtain the actual
ancestor chains and their surviving jobs. Once the current, free
letters have been resolved, replay of all older jobs contradicts
the length of the original member.
-/

namespace LargeTransversals.Upper.Cube.Arrange
open Search Wiring Hull Finset Inherit

variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
  {F : Set (Finset V)} {X : Finset V} {a : ArmParams}
  {z : Arms G F X 0 a} {M cap j t : ℕ} {fr : Frame z.t} {group : ℕ → ℕ}
  {L : Ladder z M cap j fr group} {hj : 0 < j}
  {grp : Bool → ℕ} {Y : Bool → Finset ℕ}
  {sub : ∀ b, Y b ⊆ L.fiber 0 (grp b)} {ne : ∀ b, (Y b).Nonempty}
  {E : Finset V}

theorem PairPlan.exclude {T : Top t} {top : Bool → Fin t → ℕ} {g h : Fin t → ℕ}
    (P : PairPlan (Family.ofLocal L hj grp Y sub ne) T)
    (depth : j ≤ M)
    (charge : 4*((z.hi-z.lo)+12*M*cap+12*cap) < z.d.length)
    (pos : 0 < cap)
    (fits : T.Fits z.t.p.length top g h)
    (valid : ∀ b i, top b i ∈ Y b)
    (few : E.card ≤ 100)
    (short : ∀ i, T.has i = true → h i - g i ≤ cap)
    (gate : ∀ b i, z.t.p.getVert (top b i - 1) ∉ region fr E ∧
      z.t.p.getVert (top b i) ∉ region fr E)
    (gap : ∀ i, T.has i = true → z.t.p.getVert (g i) ∉ region fr E ∧
      z.t.p.getVert (h i) ∉ region fr E)
    (run : ∀ s u : Fin j → Bool → Fin t → ℕ,
      let lo := low top g s
      let hi := high top h u
      ∀ (R : Replay.Data z lo hi P.π P.r fr E cap),
        FreePorts (cuts P.O lo hi P.w) P.O lo hi P.f →
        ∀ {v : V ⊕ ℕ} {p : (Splice.Over G).Walk v v},
          Opening.Circuit R P.O P.w p → Opening.Replayed R p) : False := by
  obtain ⟨c⟩ := P.toPlan.choose valid few
  obtain ⟨wired,parents,free,marks⟩ := P.closed fits (P.toPlan.chain_slots c)
  let R := c.replay P.r g h (P.toPlan.chain_order c g)
  exact R.exclude_top P.toPlan.pos P.toPlan.le_three (P.toPlan.fit c gate gap)
    wired parents marks depth charge pos (P.toPlan.short c pos short)
    (fun trial => run c.lo c.hi R free trial)

theorem TerminalPlan.exclude {T : Top 2} {top : Bool → Fin 2 → ℕ} {g h : Fin 2 → ℕ}
    (P : TerminalPlan (Family.ofLocal L hj grp Y sub ne) T)
    (depth : j ≤ M)
    (charge : 4*((z.hi-z.lo)+12*M*cap+12*cap) < z.d.length)
    (pos : 0 < cap)
    (fits : T.Fits z.t.p.length top g h)
    (valid : ∀ b i, top b i ∈ Y b)
    (few : E.card ≤ 100)
    (short : ∀ i, T.has i = true → h i - g i ≤ cap)
    (gate : ∀ b i, z.t.p.getVert (top b i - 1) ∉ region fr E ∧
      z.t.p.getVert (top b i) ∉ region fr E)
    (gap : ∀ i, T.has i = true → z.t.p.getVert (g i) ∉ region fr E ∧
      z.t.p.getVert (h i) ∉ region fr E)
    (run : ∀ s u : Fin j → Bool → Fin 2 → ℕ,
      let lo := low top g s
      let hi := high top h u
      ∀ (R : Replay.Data z lo hi P.π P.r fr E cap),
        TerminalPorts (cuts P.O lo hi P.w) lo hi P.a →
        ∀ {v : V ⊕ ℕ} {p : (Splice.Over G).Walk v v},
          Opening.Circuit R P.O P.w p → Opening.Replayed R p) : False := by
  obtain ⟨c⟩ := P.toPlan.choose valid few
  obtain ⟨wired,parents,free,marks⟩ := P.closed fits (P.toPlan.chain_slots c)
  let R := c.replay P.r g h (P.toPlan.chain_order c g)
  exact R.exclude_top P.toPlan.pos P.toPlan.le_three (P.toPlan.fit c gate gap)
    wired parents marks depth charge pos (P.toPlan.short c pos short)
    (fun trial => run c.lo c.hi R free trial)

end LargeTransversals.Upper.Cube.Arrange

end

end
