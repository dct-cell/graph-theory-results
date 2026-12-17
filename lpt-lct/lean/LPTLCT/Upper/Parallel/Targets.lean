module

public import LPTLCT.Upper.Parallel.ReturnPart2
public import LPTLCT.Upper.Parallel.Twin
public import LPTLCT.Upper.Sectors.Terminal

@[expose] public section

noncomputable section

/-!
# All terminal tests at the screened generation

The tracked labels belong to the common fresh run. Every active
membership can be used for counting a representative, including those
in a panel other than the label's primary panel.
-/

namespace LargeTransversals.Upper.Poly.Screen

open Finset Search

variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : Set (Finset V)} {X : Finset V} {b : ArmParams} {z : Arms G F X 0 b}
    {ξ : ℝ} {k M j : ℕ} {u : Generation z ξ k M j}
    {v : Ready u} (a : Screen v)

abbrev landCost :=
  Cube.Terminal.groupCost k z.t.p.length a.q.g a.q.fixed.card (bits k)

theorem land_track (z : Arms G F X 0 b) : z.t.p.length ≤ Fintype.card V :=
  (Nat.le_succ _).trans (z.t.card.ge.trans (card_le_univ _))

theorem land_window (c : Cube.First.Context z ξ k M) :
    a.q.g ≤ allowance M z.d.length :=
  (Nat.le_add_right _ _).trans ((Nat.le_add_right _ _).trans c.cover)

theorem land_tests (c : Cube.First.Context z ξ k M) (depth : j+1 ≤ M) (w : Index k) :
    Land.Tests (v.atlas w) a.r.E (Cube.Fresh.target a.q) a.landCost := by
  have short : 50 * mesh M z.d.length ≤ z.d.length := by
    have := c.limit_ok
    omega
  exact Land.tests (v.atlas w) (v.ladder w) (v.zoned w) a.r (a.input c)
    v.pinned subset_union_right (Nat.succ_pos j) depth
    (c.thresholds.ret.charge_cap z c.standard) short (a.land_window c)
    (Cube.Global.track_bound z c.global) (fun g _ => v.cap w g)

theorem land_cost (c : Cube.First.Context z ξ k M) (num : Cube.Number.Scale ξ k)
    (mesh : Cube.Number.Mesh ξ k (Fintype.card V) z.d.length a.q.g v.m) :
    (a.landCost:ℝ) ≤ (k:ℝ)^(2-ξ+500*η ξ) := by
  have coeff := c.thresholds.clock.factor c.thresholds.factor
  exact Cube.Terminal.groupCost_le num v.size mesh (land_track z)
    (show a.q.fixed.card ≤ 10*v.m from v.fixed_card.trans (by omega))
    (coeff.trans (num.mono (by linarith only [num.eta_pos])))

theorem land_code (id : Twin.Identifies k) (c : Cube.First.Context z ξ k M)
    (depth : j+1 ≤ M) (order : M ≤ rounds k) (w : Index k) :
    Coding (v.atlas w) a.r.E (Cube.Fresh.target a.q) (batch k) (words k) :=
  Twin.coding_fresh id (v.ladder w) (v.zoned w) a.r (a.input c) v.pinned subset_union_right
    (Nat.succ_pos j) depth (c.thresholds.ret.charge_cap z c.standard)
    (a.r.valid.pos.trans_le (a.land_window c)) (a.land_window c)
    ((land_track z).trans c.global.cube_order) order

end LargeTransversals.Upper.Poly.Screen

end
