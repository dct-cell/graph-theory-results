module

public import Six.Tree
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.Pi

/-! A layer of simultaneous child omissions. -/

@[expose] public section
namespace Six

open Finset
variable {Ω : Type} [DecidableEq Ω]

/-- For each active parent, each of the designated children is missing from its
own auxiliary mask and belongs to all other masks, including the base mask. -/
structure Control (P C : Pattern Ω) (n : ℕ) where
  base : Node Ω
  active : Finset ↥P
  omitMask : ↥P → Fin n → Node Ω
  child : ↥P → Fin n → Node Ω
  child_mem : ∀ u ∈ active, ∀ i, child u i ∈ kids C u.val
  in_base : ∀ u ∈ active, ∀ i, child u i ⊆ base
  missing : ∀ u ∈ active, ∀ i, ¬ child u i ⊆ omitMask u i
  other : ∀ u ∈ active, ∀ i, ∀ v ∈ active, ∀ j,
    (u, i) ≠ (v, j) → child u i ⊆ omitMask v j

namespace Control

variable {P C : Pattern Ω} {n : ℕ}

/-- The mask family being intersected with the base. -/
def selected (a : Control P C n) (x : ↥P → Finset (Fin n)) : Pattern Ω :=
  a.active.biUnion fun u => (x u).image (a.omitMask u)

/-- The final mask is the intersection of the base with all selected masks. -/
def meet (a : Control P C n) (x : ↥P → Finset (Fin n)) : Node Ω :=
  a.base.filter fun i => ∀ Z ∈ a.selected x, i ∈ Z

/-- A fixed decoder works for all targets and all possible layer controls. -/
def Works (P C : Pattern Ω) (labels : Finset (Pattern Ω)) (n : ℕ)
    (dec : Node Ω → Pattern Ω → Pattern Ω) : Prop :=
  ∀ L ∈ labels, ∀ a : Control P C n, ∃ x : ↥P → Finset (Fin n),
    ∀ u ∈ a.active, dec u.val (kids (kids C u.val) (a.meet x)) = L

/-- Sufficient number of choices per batch, with 2c children per active parent.
The last two terms count the bits for the masks and the chosen children. -/
def budget (D c L : ℕ) : ℕ :=
  4 * L * (D + 1) + (L + (D + (D + (D * (2*c) * D + D * (2*c) * D))))

end Control
end Six
