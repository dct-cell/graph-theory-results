module

public import LPTLCT.Lower.Foundation
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

/-!
# Detours on an ordered path

Each detour can enter and leave at two of its contact points. Only one
such choice will be used for each detour. The supports outside the rail
are protected so the new path can replace the rail in a longer route.
-/

namespace LargeTransversals.Upper.Rail

open Finset SimpleGraph

variable {V I : Type} [DecidableEq V] {G : SimpleGraph V} {x y : V}

/-- A family of detours with `r` distinct contacts each. The paths
witnessing two different choices at the same detour may overlap. -/
structure Detours (P : G.Walk x y) (I : Type) (r w : ℕ) where
  contact : I → Fin r → V
  inj : Function.Injective (fun z : I × Fin r => contact z.1 z.2)
  onPath : ∀ i j, contact i j ∈ P.support
  outer : I → Finset V
  off : ∀ i, Disjoint (outer i) P.support.toFinset
  apart : ∀ i j, i ≠ j → Disjoint (outer i) (outer j)
  route : ∀ i a b, a ≠ b → ∃ Q : G.Walk (contact i a) (contact i b),
    Q.IsPath ∧ w ≤ Q.length ∧
    Q.support.toFinset ⊆ insert (contact i a) (insert (contact i b) (outer i))

variable [Fintype I] {P : G.Walk x y} {r w : ℕ}

/-- All vertices allowed on the replacement path. -/
def Detours.allowed (D : Detours P I r w) : Finset V :=
  P.support.toFinset ∪ univ.biUnion D.outer

/-- Uniform formulation with an ambient upper bound on the number of
detours. The constant is independent of the graph, rail and weight. -/
def Three (ε c : ℝ) : Prop :=
  ∀ {V I : Type} [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]
    {G : SimpleGraph V} {x y : V} {N w : ℕ} {P : G.Walk x y},
    P.IsPath → Fintype.card I ≤ N → ∀ D : Detours P I 3 w,
    ∃ Q : G.Walk x y, Q.IsPath ∧ Q.support.toFinset ⊆ D.allowed ∧
      c * w * Fintype.card I ≤ (N : ℝ) ^ ε * Q.length

end LargeTransversals.Upper.Rail
