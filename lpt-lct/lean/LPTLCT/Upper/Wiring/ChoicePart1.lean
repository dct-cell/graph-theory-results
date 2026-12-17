module

public import LPTLCT.Upper.Wiring.Words
public import LPTLCT.Upper.Wiring.MergePart1

@[expose] public section

section

noncomputable section

namespace LargeTransversals.Upper.Search.Wiring
open Splice Subst List
open scoped Classical
variable {j t : ℕ}

/-- All the children at a given level and role allow arbitrary assignments. -/
def Bank (j t a b : ℕ) : Prop :=
  ∃ (l : Fin j) (r : Bool) (i h : Fin t),
    a = parentLetter l.val r i ∧ b = parentLetter l.val r h

/-- An optional gap can have its two incidences reversed. -/
def Switch (O : Order j t) (a b : ℕ) : Prop :=
  Bank j t a b ∨ ∃ (i : Fin t) (u v : Bool), O.has i = true ∧
    a = free O.has u i ∧ b = free O.has v i

/-- The terminal test can independently permute the two occurrences
of each role between the two gaps. -/
def TerminalSwitch (j a b : ℕ) : Prop :=
  Bank j 2 a b ∨ ∃ (e : Bool) (i h : Fin 2),
    a = 2*i.val + e.toNat ∧ b = 2*h.val + e.toNat

abbrev trial (O : Order j t) (r : Rank t) (w : Step j t × Flips t) := word O r w.1 w.2
abbrev dual (j : ℕ) (r : Rank 2) (w : Step j 2 × Assign) := terminalWord j r w.1 w.2

abbrev bot {j : ℕ} (hj : 0 < j) : Fin j := ⟨j-1,by omega⟩
abbrev rootIndex (hj : 0 < j) (ht : 0 < t) (b : Bool) : Index j t :=
  .slot (bot hj) b ⟨0,ht⟩

/-- Role of the predecessor, ignoring all optional gaps. -/
def Index.role : Index j t → Option Bool
  | .gap _ => none
  | .slot _ b _ => some b
  | .gate b _ => some b

end LargeTransversals.Upper.Search.Wiring

end

end

section

namespace LargeTransversals.Upper.Search.Wiring
open Splice Subst List
open scoped Classical
variable {j t : ℕ}

/-- Read the cyclic order starting just after x, and ignore optional
gaps at the end. The last remaining cut has the indicated role. -/
def Before (O : Order j t) (x : Index j t) (b : Bool) : Prop :=
  ∃ left right pre post y, O.line = left ++ x :: right ∧
    right ++ left = pre ++ y :: post ∧ y.role = some b ∧
    ∀ z ∈ post, z.role = none

def Prev (hj : 0 < j) (ht : 0 < t) (O : Order j t) (p : Bool → Bool) : Prop :=
  ∀ b, Before O (rootIndex hj ht b) (p b)

/-- The two first-slot predecessor roles can be kept when dropping
one pair of gates and the last slot from every block. -/
def Reduce : Prop :=
  ∀ {j : ℕ} (hj : 0 < j) (O : Order j 3),
    ∃ (s : Fin 2 ↪ Fin 3) (U : Order j 2) (p : Bool → Bool),
      O.Part s U ∧ Prev hj (by decide) O p ∧ Prev hj (by decide) U p

end LargeTransversals.Upper.Search.Wiring

end

section

namespace LargeTransversals.Upper.Search.Wiring
open Splice Subst List
open scoped Classical
variable {j t : ℕ}

def AtBank (t : ℕ) (f : ℕ → Bool) (c : Bool → Bool) (j : ℕ) : Prop :=
  ∀ (l : Fin j) (b : Bool) (i : Fin t), f (parentLetter l.val b i) = c b

def AncestorColor : Prop :=
  ∀ {j t : ℕ}, 0 < j → 2 ≤ t → ∀ (O : Order j t) (r : Rank t)
    (π : Step j t) (w : Index j t → ℕ × ℕ),
    (∀ l b i, w (.slot l b i) = slotWord r π l b i) →
    ∀ f : ℕ → Bool, Plain (Rails (O.line.map w)) f →
    (∀ a b, Bank j t a b → f a = f b) → ∃ c, AtBank t f c j

/-- A nonconstant coloring has to distinguish the two roles. -/
def DistinctRoles : Prop :=
  ∀ {j t : ℕ} (_hj : 0 < j) (_ht : 2 ≤ t) (O : Order j t) (r : Rank t)
    (w : Step j t × Flips t) (f : ℕ → Bool) (c : Bool → Bool),
    Plain (Rails (O.line.map (trial O r w))) f →
    (∀ a b, Switch O a b → f a = f b) → AtBank t f c j →
    (∃ x ∈ letters (O.line.map (trial O r w)), ∃ y ∈ letters (O.line.map (trial O r w)), f x ≠ f y) →
    c false ≠ c true

/-- The predecessor roles determine the two exceptional colors at level zero. -/
def RootColor : Prop :=
  ∀ {j t : ℕ} (hj : 0 < j) (ht : 0 < t) (O : Order j t) (r : Rank t)
    (w : Step j t × Flips t) (f : ℕ → Bool) (c : Bool → Bool),
    Plain (Rails (O.line.map (trial O r w))) f →
    (∀ a b, Switch O a b → f a = f b) → AtBank t f c j →
    ∀ p, Prev hj ht O p → ∀ (b : Bool) (i : Fin t),
      f (dLetter (base j) (r (b,i))) = if i.val = 0 then c (p b) else c b

end LargeTransversals.Upper.Search.Wiring

end
