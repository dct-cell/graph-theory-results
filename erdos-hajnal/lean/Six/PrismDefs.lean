module

public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Maps

@[expose] public section

namespace Six

open SimpleGraph

/-- Complete row and level-node agreement data. All labels are defined also on nonedges. -/
structure PrismLabels (Ω V : Type) where
  P : V → V → Finset (Finset Ω)
  T : V → V → Finset (Finset Ω)
  fullMicro : V → V → Finset Ω

/-- Only the full outer rows and the leaves covered by agreeing nodes enter the
combinatorial proof. -/
abbrev PrismTag (Ω : Type) := Finset (Finset Ω) × Finset Ω

variable {Ω V : Type} {G : SimpleGraph V}

def PrismLabels.tag (D : PrismLabels Ω V) (x y : V) : PrismTag Ω :=
  (D.P x y, D.fullMicro x y)

def tagLT (a b : PrismTag Ω) : Prop := a.1 ⊂ b.1 ∧ a.2 ⊆ b.2

def PrismLabels.apex (D : PrismLabels Ω V) (x y z : V) : Prop :=
  D.tag x y = D.tag x z ∧ tagLT (D.tag x y) (D.tag y z)

/-- A chordless four-cycle in cyclic order. -/
structure PrismSquare (G : SimpleGraph V) (x y z w : V) : Prop where
  xy : G.Adj x y
  yz : G.Adj y z
  zw : G.Adj z w
  wx : G.Adj w x
  xz : ¬G.Adj x z
  yw : ¬G.Adj y w
  neXZ : x ≠ z
  neYW : y ≠ w

def PrismLabels.corners (D : PrismLabels Ω V) (x y z w : V) : Prop :=
  (D.tag x y = D.tag x w ∧ D.tag z y = D.tag z w) ∨
  (D.tag y x = D.tag y z ∧ D.tag w x = D.tag w z)

/-- Small interface for the prism, token sliding and the subdivided claw. -/
structure CornerRules (G : SimpleGraph V) (D : PrismLabels Ω V) : Prop where
  symm (x y : V) : D.tag x y = D.tag y x
  triangle {x y z : V} : G.Adj x y → G.Adj x z → G.Adj y z →
    D.apex x y z ∨ D.apex y z x ∨ D.apex z x y
  nested {x y z : V} : G.Adj x y → G.Adj x z →
    tagLT (D.tag x y) (D.tag x z) → G.Adj y z
  square {x y z w : V} : PrismSquare G x y z w → D.corners x y z w

/-- Geometry interface. The two final projections are the common-endpoint
and opposite-edge lemmas for possibly different stopping depths. -/
structure PrismGeometry (G : SimpleGraph V) (D : PrismLabels Ω V) : Prop where
  symm (x y : V) : D.tag x y = D.tag y x
  trans {x y z : V} {i : Finset Ω} : i ∈ D.P x y → i ∈ D.P x z → i ∈ D.P y z
  compare {x y z : V} : G.Adj y z → D.P x y ⊆ D.P x z ∨ D.P x z ⊆ D.P x y
  triangleLeaves {x y z : V} : G.Adj x y → G.Adj x z → G.Adj y z →
    D.tag x y = D.tag x z → D.P x y ⊂ D.P y z → D.fullMicro x y ⊆ D.fullMicro y z
  commonRow {x y z : V} : G.Adj x y → G.Adj x z →
    (¬D.P y z ⊆ D.P x y) → D.tag x y = D.tag x z
  commonNode {x y z w : V} : G.Adj x y → G.Adj x z → G.Adj w y → G.Adj w z →
    D.tag w y = D.tag w z → D.P w y ⊆ D.P x y → D.P w y ⊆ D.P x z →
    (¬D.fullMicro w y ⊆ D.fullMicro x y) → D.tag x y = D.tag x z
  opposite {x y z w : V} : PrismSquare G x y z w →
    (∃ i ∈ D.P y z, i ∉ D.P x y ∧ i ∉ D.P z w) →
    (∃ i ∈ D.P w x, i ∉ D.P x y ∧ i ∉ D.P z w) → D.P x y = D.P z w

/-- The high-girth colour marker gives exactly these consequences on short cycles. -/
structure PrismMarks (G : SimpleGraph V) (D : PrismLabels Ω V) : Prop where
  triangle {x y z : V} : G.Adj x y → G.Adj x z → G.Adj y z →
    D.P x y = D.P x z → D.P x y ⊆ D.P y z →
    D.tag x y = D.tag x z ∧ D.P x y ⊂ D.P y z
  repeatEdge {x y z w : V} : PrismSquare G x y z w →
    D.P x y ⊆ D.P y z → D.P x y ⊆ D.P z w → D.P x y ⊆ D.P w x →
    D.tag x y = D.tag y z ∨ D.tag x y = D.tag z w ∨ D.tag x y = D.tag w x
  noAlt {x y z w : V} : PrismSquare G x y z w → D.P x y = D.P y z →
    D.tag x y = D.tag z w → D.tag y z = D.tag w x → D.tag x y = D.tag y z

/-- Nested substitution and both paired-edge exclusions from the direction filter. -/
structure PrismFilter (G : SimpleGraph V) (D : PrismLabels Ω V) : Prop where
  nested {x y z : V} : G.Adj x y → G.Adj x z →
    tagLT (D.tag x y) (D.tag x z) → G.Adj y z
  noAlt {x y z w : V} : PrismSquare G x y z w →
    D.P x y = D.P z w → D.P y z = D.P w x →
    (¬D.P x y ⊆ D.P y z) → (¬D.P y z ⊆ D.P x y) → False
  parallel {x y z w : V} : PrismSquare G x y z w →
    D.tag x y = D.tag z w → D.P x y ⊂ D.P y z → D.P x y ⊂ D.P w x →
    D.fullMicro x y ⊆ D.fullMicro y z

/-- Rank and colour hypotheses used only for cliques. -/
structure PrismRank (G : SimpleGraph V) (D : PrismLabels Ω V) (q R : ℕ) where
  rank : Finset (Finset Ω) → ℕ
  pos : 0 < q
  valid {x y : V} : G.Adj x y → 1 ≤ rank (D.P x y) ∧ rank (D.P x y) ≤ R
  strict {x y u v : V} : G.Adj x y → G.Adj u v → D.P x y ⊂ D.P u v →
    rank (D.P x y) < rank (D.P u v)
  color : Finset (Finset Ω) → V → Fin q
  change {x y : V} : G.Adj x y → color (D.P x y) x ≠ color (D.P x y) y

end Six
