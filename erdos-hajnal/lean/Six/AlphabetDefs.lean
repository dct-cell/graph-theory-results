module

public import Six.CleanHits
public import Six.GraphBounds
public import Mathlib.Analysis.SpecialFunctions.Log.Base

/-! One choice of the leaf alphabet and all list parameters. -/

@[expose] public section

namespace Six

namespace Outer

variable {ε : ℝ} (p : Outer ε)

/-- The number of exceptional subwords allowed by the list theorem. -/
abbrev listBound (E r : ℕ) := (r ^ E) ^ (p.D ^ 2 / 8)

/-- The threshold in the direction policy and the twentieth root of the grid size. -/
abbrev markerSize (e r : ℕ) := r ^ (50 * p.D * e)

/-- Size of a complete row over the leaf alphabet. -/
abbrev rowSize (E r : ℕ) := Fintype.card (Fin (p.N (r ^ E))) ^ p.B

end Outer

/-- Numerical estimates and local tables for the same value of `r`.
The marker graph and direction policy can be chosen separately. -/
structure Alphabet {ε : ℝ} (p : Outer ε) (T : Tree (Fin p.D) p.d p.R)
    (e E r : ℕ) where
  f : UniformTable (Fin p.D) (Fin (p.N (r ^ E))) (Geo.Grid E r)
  locality : UniformLocal f
  lists : UniformLists (p.listBound E r) p.M (r ^ E / r ^ e) p.s (T.pos p.h) f
  hlog : Real.logb (Fintype.card (Fin (p.N (r ^ E)))) (p.listBound E r) < 1 / (p.D : ℝ) ^ 2
  hl : 0 < p.listBound E r
  hlarge : hitLoss p.D ≤ Fintype.card (Fin (p.N (r ^ E)))
  he : 0 < e
  hE : E = 1000 * p.D * e
  hEpos : 0 < E
  hr : 1 < r
  hu : (3 * p.D) ^ (E * p.D) ≤ r
  ht : p.markerSize e r ^ 20 = r ^ E
  ht1 : 1 < p.markerSize e r
  hQ : Fintype.card (Geo.Grid E r) = r ^ E
  hN : Fintype.card (Fin (p.N (r ^ E))) = p.N (r ^ E)
  hN1 : 1 < Fintype.card (Fin (p.N (r ^ E)))
  hm : p.d ^ 2 ≤ p.rowSize E r
  hm1 : 1 < p.rowSize E r
  hm_eq : p.rowSize E r = r ^ (E * p.μ * p.B)
  hsize : Fintype.card (Fin (p.N (r ^ E))) ^ Fintype.card (Fin p.D) =
    (p.rowSize E r) ^ p.d
  hbudget : (E * r ^ 2 + 1) ^ (2 ^ p.d * (p.D + 1) ^ 2) ≤ p.rowSize E r

end Six
