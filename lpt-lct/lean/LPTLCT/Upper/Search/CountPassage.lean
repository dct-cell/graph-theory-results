module

public import LPTLCT.Upper.Search.ReserveNext
public import LPTLCT.Upper.Search.GrowParents

@[expose] public section

noncomputable section

/-!
# First arrivals and a full search after delivery

The inherited supply is transported into the selected new windows
before growth. In particular a later choice of the common time or of
a terminal matching has no influence on the static parent data.
-/

namespace LargeTransversals.Upper.Search.Proposal.Delivery
open Finset Inherit Grow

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
    {address' : ℕ → ℕ} {n radix time budget depth rate j : ℕ}
    (sel : Q.Pick address' n radix time budget) (Z : ℕ)
    (shortBlock : 50*g ≤ z.d.length) (narrow : 50*win ≤ z.d.length)
    (timed : time+win+2 ≤ cap) (length : z.t.p.length < 2^depth)
    (num : Form.demand depth 1 ≤ (Nat.log 2 k + 1)^2)
    (factor : Form.factor depth 1 ≤ rate)
    (real : Realization z M cap j S)
    (gain : 4*((z.hi-z.lo)+12*M*cap+12*cap+σ) < z.d.length)

include shortBlock narrow timed length num

theorem count_stage :
    Count.Stage (Q.data sel Z).cfg (Q.data sel Z).barriers (Q.data sel Z).W g z.t S
      (Count.Previous.ofSupply (D.supply actual cycle) (!sc.rev)) false (!sc.rev)
      z.d.length cap depth :=
  Count.supply_stage (D.supplied actual cycle Q sel Z
    (Q.geometry sel Z shortBlock narrow timed (by rw [Pattern.oriented_length]; exact length)) num)

include actual cycle factor real gain

theorem count_bound (A : State (Q.data sel Z).cfg)
    (safe : A.Safe (Q.data sel Z).barriers.walls) :
    Count.Bound A (Q.data sel Z).barriers (Q.rates sel Z rate) :=
  (D.count_stage actual cycle Q sel Z shortBlock narrow timed length num).bound
    safe rfl rfl factor real gain

theorem count_search {rows loss volume : ℕ}
    (size : Fintype.card V ≤ n) (fam : Intersecting F)
    (fits : (Q.rates sel Z rate).Fits rows loss volume)
    (exclude : Forbid.Exclusion (Pattern.oriented z.t (!sc.rev)) sel.Y (Q.win sel.j)
      sel.pool sel.S z.d.support.toFinset H.wall Q.fixed Q.block time g Z 3) :
    ∃ A : State (Q.data sel Z).cfg, A.Safe (Q.data sel Z).barriers.walls ∧
      Nonempty (Count.Solution A F (Q.rates sel Z rate) rows loss volume) := by
  refine Q.search sel Z rate fam size fits exclude
    (D.supplied actual cycle Q sel Z ?_ num) factor real gain
  exact Q.geometry sel Z shortBlock narrow timed (by rw [Pattern.oriented_length]; exact length)

end LargeTransversals.Upper.Search.Proposal.Delivery

end
