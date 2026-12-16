module

public import LPTLCT.Upper.Search.RamseyPhase

@[expose] public section

noncomputable section

/-!
# The delivered parent system in the following search

The stationary partition is fixed before selecting a level. The sector
conclusion therefore holds for the entire setup. The counting conclusion
holds after any permitted choice of a level and its surviving labels.
-/

namespace LargeTransversals.Upper.Search.Proposal.Delivery

open Finset Inherit

variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : Set (Finset V)} {X : Finset V} {σ : ℕ} {prm : ArmParams}
    {k m g cap w M : ℕ} {ξ β : ℝ}
    {s c target T : ℕ} {z : Arms G F X σ prm}
    {S : Frame z.t} {sc : Reserve.Scene z.t S m g z.d.length cap w}
    {R : Field G F z.d.support.toFinset m s (logK k)}
    {B : Bucket R (Delta ξ β k) T}
    {H : Proposal z sc B (width M) (choices M)}
    (D : H.Delivery c target)
    (actual : ∀ i, ∀ y ∈ (R.row i).exits, sc.reaches i (z.t.idx y))
    (cycle : sc.C.D = z.d.support.toFinset)
    {win J : ℕ} {vals : ℕ → ℕ}
    (Q : Next.Setup (Pattern.oriented z.t (!sc.rev)) F z.d.support.toFinset H.wall
      D.forwardSet (sc.newFixed H.sample (!sc.rev)) z.d.length win g J vals)

abbrev address : ℕ → ℕ := (D.passage actual).sectors.address (!sc.rev) z.t.p.length

abbrev gatesFirst : Bool := (D.passage actual).sectors.gatesFirst (!sc.rev)

theorem sector (num : 20 ≤ (Nat.log 2 k + 1)^2) :
    Forbid.Sector (D.supply actual cycle) (!sc.rev) (D.gatesFirst actual)
      H.wall D.forwardSet Q.fixed (D.address actual) :=
  (D.passage actual).sector cycle Q.old_subset num

theorem supply_size :
    ((D.supply actual cycle).pool.card : ℝ) ≤ (k : ℝ)^(β + 2*η ξ) :=
  (D.passage actual).pool_size

theorem supplied {address' : ℕ → ℕ} {n radix time budget K : ℕ}
    (sel : Q.Pick address' n radix time budget) (Z : ℕ)
    (geom : Count.Geometry (Q.data sel Z).cfg (Q.data sel Z).barriers (Q.data sel Z).W
      g z.d.length cap K)
    (num : Form.demand K 1 ≤ (Nat.log 2 k + 1)^2) :
    Count.Supplied (Q.data sel Z).cfg (Q.data sel Z).barriers (Q.data sel Z).W
      g z.d.length cap K (D.supply actual cycle) (!sc.rev) :=
  (D.passage actual).supplied (A := Q.data sel Z) cycle
    (Q.valid sel Z) geom rfl rfl (Q.disjoint sel Z)
    (fun _ hx => Q.old_station sel Z hx) (Q.labels sel Z) num

end LargeTransversals.Upper.Search.Proposal.Delivery

end
