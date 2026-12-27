module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Union
public import Mathlib.Data.Fintype.Card

@[expose] public section
open Finset
namespace Six

/-- A normalized entropy function, with capacity one per leaf. -/
structure Rank (Ω : Type) [DecidableEq Ω] where
  toFun : Finset Ω → ℝ
  empty : toFun ∅ = 0
  mono : ∀ {A B}, A ⊆ B → toFun A ≤ toFun B
  submod : ∀ A B, toFun (A ∪ B) + toFun (A ∩ B) ≤ toFun A + toFun B
  le_card : ∀ A, toFun A ≤ (A.card : ℝ)

instance {Ω : Type} [DecidableEq Ω] : CoeFun (Rank Ω) (fun _ => Finset Ω → ℝ) :=
  ⟨Rank.toFun⟩

variable {Ω : Type} [DecidableEq Ω]

def Rank.cond (f : Rank Ω) (U Z : Finset Ω) := f (Z ∪ U) - f Z

structure Good (f : Rank Ω) (level : Finset (Finset Ω)) (η : ℝ) (Z : Finset Ω) : Prop where
  ent : ∀ U : Finset Ω, Disjoint U Z → η * U.card ≤ f.cond U Z
  gap : ∀ u ∈ level, ¬u ⊆ Z → η * u.card ≤ ((u \ Z).card : ℝ)

/-- The blocks of a partition have equal positive cardinalities. -/
structure Layer [Fintype Ω] (level : Finset (Finset Ω)) (n w : ℕ) : Prop where
  count : level.card = n
  width : ∀ u ∈ level, u.card = w
  pos : 0 < w
  disj : ∀ u ∈ level, ∀ v ∈ level, u ≠ v → Disjoint u v
  cover : level.biUnion id = univ

def kids (level : Finset (Finset Ω)) (u : Finset Ω) := level.filter fun v => v ⊆ u

structure Splits (P C : Finset (Finset Ω)) (b : ℕ) : Prop where
  part : ∀ u ∈ P, (kids C u).biUnion id = u
  count : ∀ u ∈ P, (kids C u).card = b
  parent : ∀ v ∈ C, ∃ u ∈ P, v ⊆ u

end Six

