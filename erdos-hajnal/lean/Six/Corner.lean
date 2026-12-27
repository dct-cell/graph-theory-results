module

public import Six.Prism
public import Six.CornerClaw
public import Six.CornerLong
public import Six.CornerClique

/-! Structural consequences for the tree construction. -/

namespace Six

open SimpleGraph

variable {Ω V α : Type} [DecidableEq Ω] [Fintype Ω] [DecidableEq α]
  {d R : ℕ}

/-- The tree height controls the clique number with no dependence on the alphabet. -/
public theorem Tree.binaryCliqueNum_le [Finite V] (T : Tree Ω d R) (h : ℕ)
    (word : V → Ω → α) (G : SimpleGraph V)
    (geom : PrismGeometry G (T.tags h word)) (hr : CornerRules G (T.tags h word))
    (hv : ∀ {x y}, G.Adj x y → T.Legal h ((T.tags h word).P x y)) :
    G.cliqueNum ≤ 2 ^ R :=
  Six.binaryCliqueNum_le geom hr (heightOf h)
    (fun e => ⟨(hv e).2.1,(hv e).2.2.1⟩)
    (fun e e' hs => (hv e).strict_height (hv e') hs)

end Six
