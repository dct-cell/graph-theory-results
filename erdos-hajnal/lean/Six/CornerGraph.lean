module

public import Six.Corner
public import Six.GraphStructure

/-! The corner consequences for every subset of a common distance class. -/

namespace Six.GraphData
open SimpleGraph Geo

variable {Ω α : Type} [DecidableEq Ω] [Fintype Ω] [DecidableEq α]
  {d R D E r k kM : ℕ} (G : GraphData Ω α d R D E r k kM)
  (V : Finset (Ω → α))

public theorem cornerCliqueNum_le
    (hd : FixedDistance (G.tree.labels G.h) (G.tree.pos G.h) G.f V) :
    (G.induced V).cliqueNum ≤ 2 ^ R :=
  G.tree.binaryCliqueNum_le G.h (fun x : ↥V => x.val) (G.induced V)
    (G.prismGeometry V hd) (G.cornerRules V hd) (fun h => (G.induced_edge h).valid.legal)

public theorem no_long_hole
    (hd : FixedDistance (G.tree.labels G.h) (G.tree.pos G.h) G.f V)
    (ℓ : ℕ) (hl : 6 ≤ ℓ) : IsEmpty (cycleGraph ℓ ↪g (G.induced V)ᶜ) :=
  Six.noLongHole (G.cornerRules V hd) ℓ hl

public theorem no_claw_subdivision
    (hd : FixedDistance (G.tree.labels G.h) (G.tree.pos G.h) G.f V) :
    IsEmpty (S222 ↪g (G.induced V)ᶜ) :=
  Six.noClawSubdivision (G.cornerRules V hd)

end Six.GraphData
