module

public import Six.GraphStructureBase
public import Six.DirectionFilter

/-! The structural conclusions for every induced graph in a distance class. -/

@[expose] public section

namespace Six

open SimpleGraph Geo

variable {Ω α : Type} [DecidableEq Ω] [Fintype Ω]
  {d R D E r k kM : ℕ}

omit [DecidableEq Ω] [Fintype Ω] in
theorem Geo.FixedDistance.mono
    {labels : Finset (Pattern Ω)} {pos : Pattern Ω → Pattern Ω}
    {f : UniformTable Ω α (Grid E r)} {V X : Finset (Ω → α)}
    (hd : FixedDistance labels pos f V) (hX : X ⊆ V) :
    FixedDistance labels pos f X :=
  fun P hp u hu v hv x hx y hy => hd P hp u hu v hv x (hX hx) y (hX hy)

namespace GraphData

variable [DecidableEq α] (G : GraphData Ω α d R D E r k kM)
    (V : Finset (Ω → α))

theorem cornerRules (hd : FixedDistance (G.tree.labels G.h) (G.tree.pos G.h) G.f V) :
    CornerRules (G.induced V) (G.tags V) :=
  Six.cornerRules (G.prismGeometry V hd) (G.prismMarks V) (G.directionFilter V)

theorem no_six_hole (hd : FixedDistance (G.tree.labels G.h) (G.tree.pos G.h) G.f V) :
    IsEmpty (cycleGraph 6 ↪g (G.induced V)ᶜ) :=
  Six.noPrism (G.cornerRules V hd)

end GraphData
end Six
