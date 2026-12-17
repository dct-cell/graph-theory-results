module

public import LPTLCT.Upper.Basic
public import LPTLCT.Lower.Crossings

@[expose] public section

section

namespace LargeTransversals.Upper.Rail

open Finset SimpleGraph
variable {V I : Type} [DecidableEq V] {G : SimpleGraph V} {a b : V}
    {P : G.Walk a b} {l : I → V}

abbrev orderOn (P : G.Walk a b) (l : I → V) (i : I) := P.support.idxOf (l i)

theorem orderOn_inj (onPath : ∀ i, l i ∈ P.support) (inj : Function.Injective l) :
    Function.Injective (orderOn P l) := by
  intro i j e
  exact inj ((P.getVert_support_idxOf (onPath i)).symm.trans
    ((congrArg P.getVert e).trans (P.getVert_support_idxOf (onPath j))))

end LargeTransversals.Upper.Rail

end

section

namespace LargeTransversals.Upper.Rail

open Finset SimpleGraph
open scoped Classical

open Wire Route
open scoped Sym2

/-! ## Reading every edge of a connected incidence pattern -/

variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V} {x y : V}

/-- Every positive entry appears on the path, even when the ambient
graph has shortcuts between other vertices of the collection. -/
theorem path_with_edges {F : Flux V} {U : Finset V} (leg : Legal G F)
    (conn : United F U) (bal : Balanced F U (some (x,y))) :
    ∃ p : G.Walk x y, p.IsPath ∧ p.support.toFinset = U ∧
      ∀ u v, s(u,v) ∈ p.edges ↔ 0 < F u v := by
  have first : x ∈ U := bal.tip_mem (by simp [tip])
  have last : y ∈ U := bal.tip_mem (by simp [tip])
  obtain ⟨p,hp⟩ := (conn.reach leg first last).exists_isPath
  have below (u v : V) : (Route.read p).wt u v ≤ F u v := by
    rcases Nat.eq_zero_or_pos ((Route.read p).wt u v) with nil|pos
    · exact nil.trans_le (Nat.zero_le _)
    have edge : leg.graph.Adj u v :=
      p.adj_of_mem_edges (List.mem_toFinset.mp (wt_pos.mp pos))
    exact ((Route.read p).wt_le u v).trans edge
  obtain ⟨same,full⟩ := conn.exhaust bal _ (read_legal p) (read_path p hp)
    ⟨x,List.mem_toFinset.mpr p.start_mem_support⟩ below
  refine ⟨p.mapLe leg.sub,hp.mapLe leg.sub,by simpa [Route.read] using same,?_⟩
  intro u v
  rw [← congrFun (congrFun full u) v,wt_pos]
  simp [Route.read]

end LargeTransversals.Upper.Rail

end
