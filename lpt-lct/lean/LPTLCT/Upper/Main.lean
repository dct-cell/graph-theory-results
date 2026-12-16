module

public import LPTLCT.Upper.Search.Main
public import LPTLCT.Upper.Conclusion
public import LPTLCT.Upper.Rails

@[expose] public section

namespace LargeTransversals.Upper
open Finset SimpleGraph
open scoped Sym2

/-!
# The upper bound

Search.noArms discharges the final inductive clause using the physical
endgame. The exponent applies to any pairwise intersecting family whose
paths are longest between their own ends and whose cycles are longest in G.
-/

theorem intersecting_upper (ε : ℝ) (pos : 0 < ε) :
    Exponent (7/18 + ε) :=
  exponent_of_no_arms Rail.three (Search.noArms physical_endgame) ε pos

theorem longest_upper (ε : ℝ) (pos : 0 < ε) :
    ∃ N : ℕ, ∀ {V : Type} [DecidableEq V] [Fintype V],
      N ≤ Fintype.card V → ∀ G : SimpleGraph V, G.Connected →
        BoundAt G ((Fintype.card V:ℝ)^(7/18+ε)) :=
  (intersecting_upper ε pos).eventually_bound

/-- A direct statement that quantifies over every longest path and
every longest cycle. When applicable the same set meets both families. -/
theorem common_upper (ε : ℝ) (pos : 0 < ε) :
    ∃ N : ℕ, ∀ {V : Type} [DecidableEq V] [Fintype V],
      N ≤ Fintype.card V → ∀ G : SimpleGraph V, G.Connected →
        ∃ S : Finset V, (S.card:ℝ) ≤ (Fintype.card V:ℝ)^(7/18+ε) ∧
          (∀ p, Route.Best (Route.Path G) p → ∃ v ∈ S, v ∈ p.verts) ∧
          (TwoConnected G → ∀ q, Route.Best (Route.Cycle G) q → ∃ v ∈ S, v ∈ q.verts) := by
  obtain ⟨N,bound⟩ := longest_upper ε pos
  refine ⟨N,?_⟩
  intro V dec fin large G conn
  obtain ⟨S,sz,hp,hc⟩ := bound large G conn
  refine ⟨S,sz,?_,?_⟩
  · intro p best
    obtain ⟨v,hv⟩ := card_pos.mp (hp _ ⟨p,best,rfl⟩)
    exact ⟨v,mem_inter.mp hv⟩
  intro two q best
  obtain ⟨v,hv⟩ := card_pos.mp (hc two _ ⟨q,best,rfl⟩)
  exact ⟨v,mem_inter.mp hv⟩

end LargeTransversals.Upper
