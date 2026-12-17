module

public import LPTLCT.Upper.Marks

@[expose] public section

/-! # First contact with a maximal missed block -/

namespace LargeTransversals.Upper.Physical

open SimpleGraph Finset

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V}
  {Y J : Finset V} {x : V}

theorem project_link (conn : ConnectedOn G Y) (hx : x ∈ Y)
    (meet : ¬Disjoint Y J) : ∃ l : Link G {x} J, l.verts ⊆ Y := by
  obtain ⟨z,hz,hj⟩ := not_disjoint_iff.mp meet
  obtain ⟨p,hp⟩ := conn _ hx _ hz
  exact inner_link (mem_singleton_self x) hj p hp

end LargeTransversals.Upper.Physical
