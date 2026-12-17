module

public import LPTLCT.Upper.Marks
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

@[expose] public section

namespace LargeTransversals.Upper
open Finset SimpleGraph
open scoped Sym2

/-!
# From the obstruction at large transversal number to bounds in terms of order

An edge on a longest cycle can be deleted to give a path with fixed ends,
so the search argument also works for cycles. All estimates apply to the
combined family whenever it is intersecting.
-/
open Filter Real Pairs

noncomputable section
def Exponent (α : ℝ) : Prop :=
  ∃ N : ℕ, ∀ {V : Type} [DecidableEq V] [Fintype V],
    N ≤ Fintype.card V → ∀ (G : SimpleGraph V) (F : Set (Finset V)),
      Intersecting F → (∀ A ∈ F, Deficit G A 0) →
      (τ F:ℝ) < (Fintype.card V:ℝ)^α

variable {V : Type} [DecidableEq V] [Fintype V]

def TwoConnected (G : SimpleGraph V) : Prop :=
  G.Connected ∧ 3 ≤ Fintype.card V ∧
    ∀ S : Finset V, S.card < 2 → (Connectivity.rest G S).Connected

abbrev LongPaths (G : SimpleGraph V) := Route.family Route.verts (Route.Path G)
abbrev LongCycles (G : SimpleGraph V) := Route.family Route.verts (Route.Cycle G)

/-- One hitting set for the longest paths and, when G is two-connected,
simultaneously for its longest cycles. -/
def BoundAt (G : SimpleGraph V) (x : ℝ) : Prop :=
  ∃ S : Finset V, (S.card:ℝ) ≤ x ∧ Hits 1 (LongPaths G) S ∧
    (TwoConnected G → Hits 1 (LongCycles G) S)

omit [Fintype V] [DecidableEq V] in
theorem Exponent.eventually_bound {α : ℝ} (theoremF : Exponent α) :
    ∃ N : ℕ, ∀ {U : Type} [DecidableEq U] [Fintype U],
      N ≤ Fintype.card U → ∀ G : SimpleGraph U, G.Connected →
        BoundAt G ((Fintype.card U:ℝ)^α) := by
  obtain ⟨N,number⟩ := theoremF
  refine ⟨N,?_⟩
  intro U dec fin big G conn
  by_cases two : TwoConnected G
  · have int := longestBoth_intersecting two
    have bound := number big G _ int (fun _ => longestBoth_deficit)
    obtain ⟨S,meet,eq,_⟩ := τ_minimum int.empty_notMem
    refine ⟨S,?_,fun A hA => meet A (Or.inl hA), fun _ A hA => meet A (Or.inr hA)⟩
    rw [eq]
    exact bound.le
  have int := longestPaths_intersecting conn
  have bound := number big G _ int (fun _ hA => longestBoth_deficit (Or.inl hA))
  obtain ⟨S,meet,eq,_⟩ := τ_minimum int.empty_notMem
  refine ⟨S,?_,meet,fun h => False.elim (two h)⟩
  rw [eq]
  exact bound.le

end

end LargeTransversals.Upper
