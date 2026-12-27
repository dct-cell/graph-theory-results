module

public import Six.DirectionCross
public import Six.GraphLabels

/-! The direction and nested-replacement fields of the prism interface. -/

@[expose] public section
namespace Six.GraphData

variable {Ω α : Type} [DecidableEq Ω] [Fintype Ω] [DecidableEq α]
variable {d R D E r k kM : ℕ}
variable (G : GraphData Ω α d R D E r k kM) (V : Finset (Ω → α))
variable {x y z w : ↥V}

theorem noAlt (sq : PrismSquare (G.induced V) x y z w)
    (hp : (G.tags V).P x y = (G.tags V).P z w)
    (hq : (G.tags V).P y z = (G.tags V).P w x)
    (hpq : ¬(G.tags V).P x y ⊆ (G.tags V).P y z)
    (hqp : ¬(G.tags V).P y z ⊆ (G.tags V).P x y) : False := by
  have ezw := G.induced_edge sq.zw
  have ewx := G.induced_edge sq.wx
  rw [← hp] at ezw
  rw [← hq] at ewx
  exact (G.induced_edge sq.xy).noAlt ezw.symm ewx.symm (G.induced_edge sq.yz) hpq hqp

theorem parallel (sq : PrismSquare (G.induced V) x y z w)
    (he : (G.tags V).tag x y = (G.tags V).tag z w)
    (hpq : (G.tags V).P x y ⊂ (G.tags V).P y z)
    (hps : (G.tags V).P x y ⊂ (G.tags V).P w x) :
    (G.tags V).fullMicro x y ⊆ (G.tags V).fullMicro y z := by
  have ezw := G.induced_edge sq.zw
  have hp : (G.tags V).P x y = (G.tags V).P z w := congrArg Prod.fst he
  have hl : cover ((G.tags V).T x y) = cover ((G.tags V).T z w) := congrArg Prod.snd he
  rw [← hp] at ezw
  exact (G.induced_edge sq.xy).symm.parallel ezw (G.induced_edge sq.yz)
    (G.induced_edge sq.wx).symm hl hpq hps

theorem directionFilter : PrismFilter (G.induced V) (G.tags V) where
  nested := by
    intro x y z xy xz h
    exact ((G.induced_edge xy).nested (G.induced_edge xz) h.1 h.2).symm.adj
  noAlt := G.noAlt V
  parallel := G.parallel V

end Six.GraphData
