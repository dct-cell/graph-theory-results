module

public import Six.PrismDefs

namespace Six
open SimpleGraph

variable {Ω V : Type} {G : SimpleGraph V} {D : PrismLabels Ω V}

/-- The two ends of a triangle's base cannot both lie on a side rectangle
whose opposite edge avoids the apex. -/
public theorem CornerRules.noBaseSquare (r : CornerRules G D) {a b c u v : V}
    (h : D.apex a b c) (hab : G.Adj a b) (hac : G.Adj a c)
    (s : PrismSquare G b c v u) (hau : ¬G.Adj a u) (hav : ¬G.Adj a v) : False := by
  rcases r.square s with ht | ht
  · apply hau
    apply r.nested hab.symm s.wx.symm
    rw [r.symm b a, ← ht.1]
    exact h.2
  · apply hav
    apply r.nested hac.symm s.yz
    rw [r.symm c a, ← ht.1, r.symm c b, ← h.1]
    exact h.2

/-- Three repeated-corner tests rule out the complement of a six-cycle. -/
public theorem noPrism (r : CornerRules G D) : IsEmpty (cycleGraph 6 ↪g Gᶜ) := by
  refine ⟨fun emb => ?_⟩
  have e : (cycleGraph 6)ᶜ ↪g G := by
    simpa only [compl_compl] using SimpleGraph.Embedding.complEquiv emb
  have adj {i j : Fin 6} (h : (cycleGraph 6)ᶜ.Adj i j) : G.Adj (e i) (e j) :=
    e.map_rel_iff.mpr h
  have non {i j : Fin 6} (h : (cycleGraph 6).Adj i j) : ¬G.Adj (e i) (e j) :=
    fun hij => (e.map_rel_iff.mp hij).2 h
  have sq {i j k l : Fin 6}
      (hij : (cycleGraph 6)ᶜ.Adj i j) (hjk : (cycleGraph 6)ᶜ.Adj j k)
      (hkl : (cycleGraph 6)ᶜ.Adj k l) (hli : (cycleGraph 6)ᶜ.Adj l i)
      (hik : (cycleGraph 6).Adj i k) (hjl : (cycleGraph 6).Adj j l) :
      PrismSquare G (e i) (e j) (e k) (e l) :=
    ⟨adj hij, adj hjk, adj hkl, adj hli, non hik, non hjl,
      e.injective.ne hik.ne, e.injective.ne hjl.ne⟩
  have h02 := adj (i := 0) (j := 2) (by decide)
  have h04 := adj (i := 0) (j := 4) (by decide)
  have h24 := adj (i := 2) (j := 4) (by decide)
  rcases r.triangle h02 h04 h24 with ha | hb | hc
  · refine r.noBaseSquare (u := e 5) (v := e 1) ha h02 h04 ?_ (non ?_) (non ?_)
    · apply sq <;> decide
    all_goals decide
  · refine r.noBaseSquare (u := e 1) (v := e 3) hb h24 h02.symm ?_ (non ?_) (non ?_)
    · apply sq <;> decide
    all_goals decide
  · refine r.noBaseSquare (u := e 3) (v := e 5) hc h04.symm h24.symm ?_ (non ?_) (non ?_)
    · apply sq <;> decide
    all_goals decide

end Six
