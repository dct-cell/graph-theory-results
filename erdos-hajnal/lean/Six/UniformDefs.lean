module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Card

/-!
# Interface for the uniform list property on subwords

An outer label is a finite set of nodes, and a node is a finite set of leaves.
The supplied position set at a label includes the whole-word marker whenever
it is used. Inadmissible labels can have empty position set.
-/

@[expose] public section

namespace Six

variable {Ω α Q : Type}

/-- The numerical array, evaluated on whole words; a separate property restricts
the information read at each position. -/
abbrev UniformTable (Ω α Q : Type) :=
  Finset (Finset Ω) → Finset Ω → (Ω → α) → Q

/-- A table on a node reads only that node's leaves. -/
def UniformLocal (f : UniformTable Ω α Q) : Prop :=
  ∀ (P : Finset (Finset Ω)) (i : Finset Ω) (x y : Ω → α),
    (∀ u ∈ i, x u = y u) → f P i x = f P i y

/-- Uniform short lists for predicting a subword. Each predictor may see all
strictly lower tables as well as all other positions of the current label.
Unused positions and their lists may simply be ignored. -/
def UniformLists (B M k sMax : ℕ)
    (pos : Finset (Finset Ω) → Finset (Finset Ω)) (f : UniformTable Ω α Q) : Prop :=
  ∀ (s : ℕ), s ≤ sMax → ∀ (j : Finset Ω)
    (L : Finset (Finset Ω) → (Ω → α) → Finset Q),
    (∀ P x, (L P x).card ≤ k) →
    (∀ P : Finset (Finset Ω), P.card = s → ∀ x y : Ω → α,
      (∀ T ⊂ P, ∀ i ∈ pos T, f T i x = f T i y) →
      (∀ i ∈ pos P, i ≠ j → f P i x = f P i y) → L P x = L P y) →
    ∃ A : Finset (↥j → α), A.card < B ∧
      ∀ (x : Ω → α) (t : Finset (Finset (Finset Ω))), M ≤ t.card →
        (∀ P ∈ t, P.card = s ∧ f P j x ∈ L P x) →
        (fun u : ↥j => x u) ∈ A

/-- The exact numerical cost of all certificates. Here D is the number of
leaves, W bounds the size of a position set, and sMax the label size. -/
def UniformCost (sMax D W N q B M k : ℕ) : Prop :=
  ((sMax + 1) * 2 ^ D) *
    (((2 ^ q) ^ (q ^ (W * 2 ^ sMax))) ^ (2 ^ (2 ^ D)) *
      ((N ^ D) ^ B * ((2 ^ (2 ^ (2 ^ D))) ^ B))) * k ^ (B * M) < q ^ (B * M)

/-- The interface supplied by the uniform table lemma. -/
def UniformExistence (Ω α Q : Type) [Fintype Ω] [Fintype α] [Fintype Q] : Prop :=
  ∀ (sMax W B M k : ℕ) (pos : Finset (Finset Ω) → Finset (Finset Ω)),
    (∀ P, (pos P).card ≤ W) →
    UniformCost sMax (Fintype.card Ω) W (Fintype.card α) (Fintype.card Q) B M k →
    ∃ f : UniformTable Ω α Q, UniformLocal f ∧ UniformLists B M k sMax pos f

end Six
