module

public import Mathlib.Algebra.Group.Defs
public import Mathlib.Data.Finset.Card

/-! Interface of the filter indexed by a label and a difference up to sign. -/

@[expose] public section

namespace Six

/-- Two transmitted records expose the ends of a genuinely changed column. -/
def DirectionMeet {I J Q : Type} (s t : I → Q) (x y : J → Q) : Prop :=
  ∃ i j, s i = x j ∧ t i = y j ∧ x j ≠ y j

/-- P is the outer label, T the micro-pattern, I the record slots, J the current
table slots, V the additive space containing all scaled pivots, Q the table alphabet.
U is the finite set of possible scaled pivots. One instance handles every label. -/
structure DirectionPolicy (P T I J V Q : Type) [AddCommGroup V] (U : Finset V) (k : ℕ) where
  ok : P → V → T → (I → Q) → (J → Q) → (J → Q) → Prop
  symm {p w t s x y} : ok p w t s x y → ok p (-w) t s y x
  unique {p w t t' s s' x y x' y'} :
    ok p w t s x y → ok p w t' s' x' y' → t = t'
  congr {p w t s x y x' y'} : ok p w t s x y →
    (∀ j, x' j ≠ y' j → x' j = x j ∧ y' j = y j) → ok p w t s x' y'
  cross {p q w z t t' u u' s s' r r' x y x' y' a b a' b'} :
    p ≠ q →
    ok p w t s x y → ok p w t' s' x' y' →
    ok q z u r a b → ok q z u' r' a' b' →
    DirectionMeet s s' a b → DirectionMeet r r' x y → False
  rich (p : P) (t : T) (s : I → Q) (X : Finset V) (f : V → J → Q) :
    X ⊆ U → k ≤ X.card → ∃ x ∈ X, ∃ y ∈ X, x ≠ y ∧ ok p (y - x) t s (f x) (f y)

end Six
