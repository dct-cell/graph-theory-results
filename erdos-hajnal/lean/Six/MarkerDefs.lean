module

public import Mathlib.Data.Finset.Card

@[expose] public section

namespace Six

/-- A simple edge-coloured graph of girth at least five in which every pair
of sufficiently large vertex sets sees every colour. The two sets may overlap. -/
structure Marker (C V : Type) (k : ℕ) where
  rel : V → V → C → Prop
  symm {x y : V} {c : C} : rel x y c → rel y x c
  loopless {x : V} {c : C} : ¬ rel x x c
  unique {x y : V} {c d : C} : rel x y c → rel x y d → c = d
  triangle {x y z : V} {a b c : C} : rel x y a → rel y z b → rel z x c → False
  square {x y z w : V} {a b c d : C} :
    rel x y a → rel y z b → rel z w c → rel w x d → x = z ∨ y = w
  rich (A B : Finset V) (c : C) : k ≤ A.card → k ≤ B.card →
    ∃ x ∈ A, ∃ y ∈ B, rel x y c

end Six
