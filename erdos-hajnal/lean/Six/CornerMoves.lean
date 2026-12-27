module

public import Six.PrismCycle

/-! A legal slide of a token in the complementary graph preserves which
token is the apex. Neither lemma uses the square condition. -/

namespace Six.CornerRules

open SimpleGraph

variable {Ω V : Type} {G : SimpleGraph V} {D : PrismLabels Ω V}
  {x y z u : V}

public theorem apex_swap (r : CornerRules G D) (h : D.apex x y z) : D.apex x z y := by
  refine ⟨h.1.symm,?_⟩
  rw [← h.1,r.symm z y]
  exact h.2

/-- The moving token remains the apex if it was the apex before the slide. -/
public theorem moveApex (r : CornerRules G D) (h : D.apex x y z)
    (hxy : G.Adj x y) (hxz : G.Adj x z) (hyz : G.Adj y z)
    (huy : G.Adj u y) (huz : G.Adj u z) (hne : ¬G.Adj x u) : D.apex u y z := by
  rcases r.triangle huy huz hyz with ha|hb|hc
  · exact ha
  · exfalso
    apply hne
    apply r.nested hxy.symm huy.symm
    rw [r.symm y x, ← hb.1]
    exact h.2
  · exfalso
    apply hne
    apply r.nested hxz.symm huz.symm
    rw [r.symm z x, hc.1]
    exact (r.apex_swap h).2

/-- A stationary apex remains the apex after the third token slides. -/
public theorem keepApex (r : CornerRules G D) (h : D.apex x y z)
    (hxy : G.Adj x y) (hxz : G.Adj x z)
    (hxu : G.Adj x u) (hyu : G.Adj y u) (hne : ¬G.Adj z u) : D.apex x y u := by
  rcases r.triangle hxy hxu hyu with ha|hb|hc
  · exact ha
  · exfalso
    apply hne
    apply r.nested hxz hxu
    rw [← h.1, r.symm x y, ← hb.1, r.symm x u]
    exact hb.2
  · exfalso
    apply hne
    apply SimpleGraph.Adj.symm
    apply r.nested hxu hxz
    rw [r.symm x u, ← h.1]
    exact hc.2

end Six.CornerRules
