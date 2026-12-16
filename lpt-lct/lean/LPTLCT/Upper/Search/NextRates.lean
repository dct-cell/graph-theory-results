module

public import LPTLCT.Upper.Search.Regime
public import LPTLCT.Upper.Search.RamseyPhase

@[expose] public section

section

noncomputable section

/-!
# Uniform thresholds, chosen before the graph is given

The order estimates apply to any phase that can occur before the fixed
depth bound. In particular the choice of the threshold is independent of
the length of the cycle, the positions of the labels and the time slice.
-/

namespace LargeTransversals.Upper.Search
open SimpleGraph Finset Filter Schedule

variable {ξ x p : ℝ} {k M J c : ℕ}

def coefficient (k : ℕ) := Form.factor (bits k) 1

structure Uniform (ξ : ℝ) (k M J c : ℕ) : Prop where
  large : Schedule.Large ξ k M
  clock : ClockBill.Scale ξ k c
  power : 6 ≤ c
  density : Density.Rates ξ k (scale M) J
  coefficient_le : coefficient k ≤ logK k^c
  demand : Form.demand (bits k) 1 ≤ logK k^2
  arm : ArmScale ξ k J (3*c+4)
  levels : PickScale ξ k J (LevelPick.orderCost (Forbid.maxFixed M))
  bundle : Parents.Bundle ξ k (scale M) (Inherit.width M) (Inherit.choices M)
  width : ∀ d g : ℕ, 100*scale M ≤ d → g = d/(100*scale M) →
    (GateSet.width d g : ℝ) ≤ (k:ℝ)^(η ξ/1000)

theorem uniform (pos : 0 < ξ) (small : ξ ≤ 1/1000) (M : ℕ) :
    ∃ J c : ℕ, ∀ᶠ k : ℕ in atTop, Uniform ξ k M J c := by
  obtain ⟨J,_,rise⟩ := PickScale.choose_level_count pos
  have sp : 0 < scale M := lt_of_lt_of_le (by decide) (large_scale _)
  let c := max 6 Form.exponent
  refine ⟨J,c,?_⟩
  filter_upwards [Schedule.eventually_large pos M, ClockBill.eventually_scale pos small c,
    Density.eventually_rates pos small (scale M) J sp, Form.eventually 1,
    ArmScale.eventually_scale ξ pos small J (3*c+4) (by omega),
    rise (LevelPick.orderCost (Forbid.maxFixed M)),
    Parents.eventually_scene pos small (scale M) M,GateSet.eventually_width pos sp]
    with k big clock density form arm sel bundle w
  obtain ⟨bound,dem⟩ := form (bits k) (by unfold bits; omega)
  exact ⟨big,clock,le_max_left _ _,density,
    bound.trans (Nat.pow_le_pow_right (show 0 < logK k from Nat.succ_pos _)
      (le_max_right _ _)),dem,arm,sel,bundle,w⟩

variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
  {F : Set (Finset V)} {X : Finset V} {b : ArmParams} {z : Arms G F X 0 b}

/-- The only property of the physical closing argument needed by
the iterative proof, specialized to the fixed graph and marked cycle. -/
def Improvement (z : Arms G F X 0 b) (ξ x : ℝ) (k : ℕ) : Prop :=
  ∀ (p : ℝ) (m s : ℕ) (R : Field G F z.d.support.toFinset m s (logK k)),
    Level ξ x p k m s R → Advance ξ x p k R

structure Context (z : Arms G F X 0 b) (ξ x : ℝ) (k M J c : ℕ) : Prop
    extends Regime z ξ x k M c where
  thresholds : Uniform ξ k M J c
  improve : Improvement z ξ x k

namespace Context

variable (u : Context z ξ x k M J c)
include u

theorem density : Density.Rates ξ k b.scale J := by
  rw [u.standard.depth]
  exact u.thresholds.density

theorem grid : z.d.length/(100*b.scale) = mesh M z.d.length := by
  rw [u.standard.depth]
  rfl

theorem arm : z.d.length/b.scale = window M z.d.length := by
  rw [u.standard.depth]
  rfl

theorem positive_grid : 0 < z.d.length/(100*b.scale) :=
  u.grid.symm ▸ u.positive

theorem short_grid : 50*(z.d.length/(100*b.scale)) ≤ z.d.length := by
  rw [u.grid]
  have := Regime.compare M z.d.length
  have := Regime.thin M z.d.length
  omega

theorem short_arm : 50*(z.d.length/b.scale) ≤ z.d.length := by
  rw [u.arm]
  have := Regime.thin M z.d.length
  omega

theorem timed (hp : 0 ≤ p) :
    ClockBill.horizon ξ p k + z.d.length/b.scale + 2 ≤ allowance M z.d.length := by
  rw [u.arm]
  exact u.cover hp

theorem ample : 20 ≤ (Nat.log 2 k + 1)^2 :=
  (show 20 ≤ logK k by have := u.large.log_min; omega).trans (Nat.le_self_pow (by decide) _)

theorem price {p : ℝ} (lo : κ ξ + 3*α₀ ξ ≤ p) (hi : p ≤ a ξ-x)
    {parents : ℕ} (pool : (parents:ℝ) ≤ (k:ℝ)^(p+2*η ξ)) :
    Forbid.Budget M (allowance M z.d.length) (ClockBill.horizon ξ p k)
      (z.d.length/(100*b.scale)) (ClockBill.limit ξ x p k) (pickBudget ξ k)
      z.d.length (z.hi-z.lo) parents := by
  have hp : 0 ≤ p := by
    unfold κ a α₀ at lo
    linarith [u.global.pos,u.global.small]
  rw [u.grid]
  exact Forbid.funds_of_scale u.thresholds.levels u.global.xlo lo hi pool
    (u.spare hp) (Regime.small_cap _ _) u.branch

end Context
end LargeTransversals.Upper.Search

end

end

section

noncomputable section

/-!
# From a physical delivery to the next gate intervals

The physical argument already gives the high costs in the new, forward
direction. The old reservation and anchors still use original positions.
Here the same direction change is applied to the old fixed points and
to the sealed coarse partition.
-/

namespace LargeTransversals.Upper.Search

open Finset SimpleGraph

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} {P wall : Finset V}
    {σ g : ℕ} {base : Track G P σ}

theorem Reserve.Sealed.oriented (h : Reserve.Sealed base g wall) (rev : Bool) :
    Reserve.Sealed (Pattern.oriented base rev) g wall := by
  cases rev
  · exact h
  · exact h.reverse

variable [Fintype V] {F : Set (Finset V)} {X : Finset V} {prm : ArmParams}
    {z : Arms G F X σ prm} {t : Track G z.P σ} {good old : Finset ℕ}
    {L cost target : ℕ}

/-- The gap of radius 2d is more than enough for the whole extended
start of length at most d/scale. -/
theorem ForwardGates.input (f : ForwardGates z wall L cost target t good)
    (positive : 0 < g) (sealed : Reserve.Sealed t g wall)
    (held : ∀ x ∈ old, t.p.getVert x ∈ wall) :
    Next.Input t z.d.support.toFinset wall good old z.d.length (z.d.length/prm.scale) g where
  positive := positive
  short := Nat.div_le_self _ _
  miss := z.miss.symm
  sealed := sealed
  held := held
  left := f.room.left
  right := f.room.right
  spaced := f.room.spaced
  free i hi := by
    apply Finset.disjoint_left.mpr
    intro v hv
    obtain ⟨u,l,r,rfl⟩ := t.mem_span.mp hv
    have right := f.room.right i hi
    have small := Nat.div_le_self z.d.length prm.scale
    exact f.clear i hi u (by omega) (by unfold Nat.dist; omega)

namespace Proposal.Delivery

variable {k m cap w s T slots choices : ℕ} {ξ β : ℝ}
    {S : Inherit.Frame z.t} {sc : Reserve.Scene z.t S m g z.d.length cap w}
    {R : Field G F z.d.support.toFinset m s (logK k)}
    {B : Bucket R (Delta ξ β k) T} {H : Proposal z sc B slots choices}
    (D : H.Delivery cost target)

/-- The enlarged wall is sealed in the new reading direction. -/
theorem turned_wall (prior : Reserve.Sealed z.t g S.reserve) :
    Reserve.Sealed (Pattern.oriented z.t (!sc.rev)) g H.wall :=
  (sc.sealed H.sample prior).oriented _

theorem turned_fixed (prior : Reserve.Anchored S) :
    ∀ x ∈ sc.newFixed H.sample (!sc.rev),
      (Pattern.oriented z.t (!sc.rev)).p.getVert x ∈ H.wall :=
  fun _ hx => sc.fixed_next_mem prior rfl hx

/-- D.forwardSet is the image of D.good under the new orientation.
The pin set is in those same coordinates. -/
theorem next_input (positive : 0 < g) (sealed : Reserve.Sealed z.t g S.reserve)
    (pinned : Reserve.Anchored S) :
    Next.Input (Pattern.oriented z.t (!sc.rev)) z.d.support.toFinset H.wall D.forwardSet
      (sc.newFixed H.sample (!sc.rev)) z.d.length (z.d.length/prm.scale) g :=
  D.forward.input positive (turned_wall sealed) (turned_fixed pinned)

theorem next_setup {J c : ℕ} (positive : 0 < g) (sealed : Reserve.Sealed z.t g S.reserve)
    (pinned : Reserve.Anchored S) (scale : ArmScale ξ k J c)
    (threshold : k / logK k ^ 6 ≤ target) :
    Nonempty (Next.Setup (Pattern.oriented z.t (!sc.rev)) F z.d.support.toFinset H.wall
      D.forwardSet (sc.newFixed H.sample (!sc.rev)) z.d.length (z.d.length/prm.scale)
      g J (levelCost k J c)) :=
  (D.next_input positive sealed pinned).standard scale
    (fun i hi => threshold.trans (D.forward.cost i hi))

end Proposal.Delivery

namespace Next.Setup

variable {t : Track G P σ} {D : Finset V} {d w J : ℕ} {s : ℕ → ℕ}
    (q : Setup t F D wall good old d w g J s)

include q in
theorem good_card : good.card ≤ Fintype.card V := by
  have sub : good ⊆ Iic t.p.length :=
    fun i hi => mem_Iic.mpr ((Nat.le_add_right i w).trans (q.toInput.bound hi))
  have le := card_le_card sub
  rw [Nat.card_Iic,← t.card] at le
  exact le.trans (card_le_univ _)

/-- Select using n equal to the graph order. -/
theorem choose {ξ : ℝ} {k C : ℕ} (scale : PickScale ξ k J C)
    (order : Fintype.card V ≤ k^3) (sector : ℕ → ℕ) (T : ℕ) :
    Nonempty (q.Pick sector (Fintype.card V) (pickRadix ξ k) T (pickBudget ξ k)) :=
  q.exists_pick sector T _ q.good_card scale.radix (scale.steps order) scale.height

end Next.Setup
end LargeTransversals.Upper.Search

end

end

section

noncomputable section

/-!
# The finite charging inequalities of a positive generation

The old rail reservation and exterior reservation together fit in the
single bound R.card. Private obstacles are summed over selected labels.
Only prefixes require the larger partner pool, and each such prefix
contains stationary sites from one gate only.
-/

namespace LargeTransversals.Upper.Search.Next.Setup

open SimpleGraph Finset Forbid

variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {P D R : Finset V} {F : Set (Finset V)} {σ : ℕ} {t : Track G P σ}
    {good old : Finset ℕ} {d w g J : ℕ} {s : ℕ → ℕ}
    {sector : ℕ → ℕ} {n radix T B : ℕ} {i : ℕ}
    (q : Setup t F D R good old d w g J s) (sel : q.Pick sector n radix T B)
    (Z factor : ℕ)

theorem local_pins (hi : i ∈ (q.data sel Z).pool) :
    ((q.data sel Z).stations ∩ (q.data sel Z).pre i).card ≤ 3*J := by
  rw [q.stations]
  exact q.fixed_local (sel.inside hi) sel.level.1 sel.level.2

theorem pre_cost (hi : i ∈ (q.data sel Z).bases) :
    h F D (((q.data sel Z).pre i).image t.p.getVert) ≤ 1 + levelTotal s (sel.j-1) := by
  have good := q.inside sel Z hi
  rw [q.prefix_eq sel Z good]
  exact (q.arm i good).prefix_cost sel.level.2

theorem key_cost : (∑ i ∈ sel.Y, (sel.S i).card) ≤ sel.Y.card * (B * logK n) := by
  calc
    _ ≤ ∑ _i ∈ sel.Y, B * logK n := sum_le_sum (fun i _ => sel.small i)
    _ = _ := by rw [sum_const,nsmul_eq_mul,Nat.cast_id]

theorem fits (size : Fintype.card V ≤ n) :
    (q.data sel Z).Fits F (q.rates sel Z factor) w (3*J) where
  size := size
  labels := rfl
  horizon := rfl
  limit := rfl
  blocks := by rw [q.stations]; exact le_rfl
  singles := by rw [q.stations]; exact le_rfl
  width i hi :=
    ((q.limits (sel.inside hi) sel.level.1 sel.level.2).2.1).trans
      (q.limits (sel.inside hi) sel.level.1 sel.level.2).2.2.1
  localPins _ hi := q.local_pins sel Z hi
  prefixes := le_rfl
  preCost _ hi := q.pre_cost sel Z hi
  obstacles := q.key_cost sel
  wall := by
    rw [q.stations]
    change (R ∩ P).card + (∑ i ∈ sel.Y, (sel.S i).card) + q.fixed.card ≤
      R.card + q.fixed.card + sel.Y.card * (B * logK n)
    have oldPart : (R ∩ P).card ≤ R.card := card_le_card inter_subset_left
    have obstacles := q.key_cost sel
    omega
  exclusions := by
    change (∑ _i ∈ sel.Y, h F D ∅) + (∑ i ∈ sel.Y, (sel.S i).card) +
      sel.Y.card * (1+levelTotal s (sel.j-1)) ≤
        sel.Y.card * (B * logK n) + sel.Y.card * (1+levelTotal s (sel.j-1))
    simp only [h_empty,sum_const_zero,zero_add]
    exact Nat.add_le_add_right (q.key_cost sel) _

theorem outer : (q.data sel Z).Outer (q.rates sel Z factor) := by
  left
  change (R \ P).card + (∑ i ∈ sel.Y, (sel.S i).card) ≤
    R.card + q.fixed.card + sel.Y.card * (B * logK n)
  exact Nat.add_le_add ((card_le_card sdiff_subset).trans (Nat.le_add_right _ _)) (q.key_cost sel)

theorem budget (size : Fintype.card V ≤ n) :
    Count.Budget (q.data sel Z).cfg F (q.data sel Z).barriers (q.rates sel Z factor) :=
  (q.valid sel Z).budget (q.fits sel Z factor size)

end LargeTransversals.Upper.Search.Next.Setup

end

end
