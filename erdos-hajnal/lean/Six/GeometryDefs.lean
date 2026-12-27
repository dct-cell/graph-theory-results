module

public import Six.UniformDefs
public import Mathlib.Data.Nat.Dist
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Tactic.Ring

/-! Euclidean data at one level of the tree construction. -/

@[expose] public section

namespace Six.Geo

abbrev Grid (E r : ℕ) := Fin E → Fin r
abbrev Dir (E : ℕ) := Fin E → ℝ

variable {D E r : ℕ} {ι Ω α : Type}

/-- A linear direction; the positive coefficient is represented by its predecessor. -/
def Along (c : ι → Fin D) (x y : ι → Grid E r) (w : Dir E) : Prop :=
  ∀ j i, ((y j i).val : ℝ) - (x j i).val = ((c j).val + (1 : ℝ)) * w i

/-- The finite range of the projection, with one distinguished pivot. -/
abbrev Projection (D E r : ℕ) {ι : Type} (p : ι) :=
  {j : ι // j ≠ p} → Fin E → Fin (2 * D * r + 1)

/-- Squared distance represented as a natural number. -/
def distSq (x y : Grid E r) : ℕ :=
  ∑ i, Nat.dist (x i).val (y i).val ^ 2

/-- A distance class only records the specified positions at the specified labels. -/
def FixedDistance
    (labels : Finset (Finset (Finset Ω)))
    (pos : Finset (Finset Ω) → Finset (Finset Ω))
    (f : UniformTable Ω α (Grid E r)) (V : Finset (Ω → α)) : Prop :=
  ∀ P ∈ labels, ∀ j ∈ pos P, ∀ l ∈ pos P, ∀ x ∈ V, ∀ y ∈ V,
    distSq (f P j x) (f P l x) = distSq (f P j y) (f P l y)

end Six.Geo
