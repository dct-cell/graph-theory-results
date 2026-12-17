module

public import LPTLCT.Upper.Parallel.ReturnPart2

@[expose] public section

noncomputable section

/-!
# Direct and exterior conflict bounds at a renewal

Use the ladder belonging to each selected panel. The actual records in
the fresh search are common to all of them.
-/

namespace LargeTransversals.Upper.Poly

open Finset SimpleGraph Search

variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : Set (Finset V)} {X : Finset V} {b : ArmParams} {z : Arms G F X 0 b}
    {ξ : ℝ} {k M j : ℕ} {u : Generation z ξ k M j}

namespace Ready

variable (v : Ready u)

theorem prohibit (c : Cube.First.Context z ξ k M) (depth : j+1 ≤ M)
    (cut : Index k → ℕ → Finset V) (cuts : v.Cuts cut) (w : Index k) :
    Conflict.CompatibleOnly (v.atlas w) ((v.sim cut).atPanel w) :=
  v.compatibleOf c depth cut (v.stage c cut cuts) w

theorem prune (c : Cube.First.Context z ξ k M) (depth : j+1 ≤ M)
    (cut : Index k → ℕ → Finset V) (cuts : v.Cuts cut) :
    ∃ Y ⊆ v.labels, v.m ≤ Y.card + 4*v.S^2 ∧ (v.data cut Y).NoDirect :=
  v.pruneOf cut cuts (v.aligned cut) (v.prohibit c depth cut cuts)

end Ready

namespace Screen

variable {v : Ready u} (a : Screen v)

theorem controlled (c : Cube.First.Context z ξ k M) (depth : j+1 ≤ M) (w : Index k) :
    Contacts.Controlled (v.atlas w) (fun x i => (i,x) ∈ a.r.O) 3 :=
  a.controlledOf a.aligned (v.same c depth a.cut a.cuts) (v.prohibit c depth a.cut a.cuts) w

end Screen
end LargeTransversals.Upper.Poly

end
