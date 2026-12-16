module

public import LPTLCT.Upper.Search.ReserveSector
public import LPTLCT.Upper.Search.Grid

@[expose] public section

section

noncomputable section

/-!
# Selection after a physical delivery

The current search may run in the reverse of the original coordinates.
The physical field is indexed by its own labels, whereas its inherited
parent lists remain in the original coordinates. All cardinality transfers
use the same reversal as the physical delivery.
-/

namespace LargeTransversals.Upper.Search.Proposal.Delivery

open Finset SimpleGraph Real

variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : Set (Finset V)} {X : Finset V} {σ : ℕ} {prm : ArmParams}
    {k m g cap w s T slots choices cost target : ℕ} {ξ β : ℝ}
    {z : Arms G F X σ prm} {S : Inherit.Frame z.t}
    {sc : Reserve.Scene z.t S m g z.d.length cap w}
    {R : Field G F z.d.support.toFinset m s (logK k)}
    {B : Bucket R (Delta ξ β k) T} {H : Proposal z sc B slots choices}
    (D : H.Delivery cost target)

/-- Gate coordinates in the direction of the new search. -/
abbrev forwardSet : Finset ℕ :=
  D.good.image (Pattern.flip (!sc.rev) z.t.p.length)

theorem forward_card : D.forwardSet.card = D.good.card :=
  GateSet.flip_card _ D.room.range

theorem forward_back :
    D.forwardSet.image (Pattern.flip (!sc.rev) z.t.p.length) = D.good :=
  GateSet.flip_back _ D.room.range

theorem forward_range (i) (hi : i ∈ D.forwardSet) : i ≤ z.t.p.length :=
  (D.room.turn (!sc.rev)).range i hi

theorem forward_mass :
    (k : ℝ)^(1+β-η ξ/3) ≤ (D.forwardSet.card : ℝ) := by
  rw [D.forward_card]
  exact D.mass

theorem forward_upper (q : Parents.Quant ξ k) :
    (D.forwardSet.card : ℝ) ≤ (k : ℝ)^(1+β+η ξ/8) := by
  rw [D.forward_card]
  have sub := D.sub.trans H.alloc.t.choice.sub
  exact ((Nat.cast_le.mpr (card_le_card sub)).trans H.upper).trans
    (rpow_le_rpow_of_exponent_le q.large.le (by linarith [q.small]))

theorem costs (q : Parents.Quant ξ k)
    (paid : Parents.Paid ξ β k g z.t H.wall (sc.anchors H.sample)) :
    (k : ℝ)^(1+β-η ξ/3) ≤ (D.forwardSet.card : ℝ) ∧
    (D.forwardSet.card : ℝ) ≤ (k : ℝ)^(1+β+η ξ/8) ∧
    ((sc.newFixed H.sample (!sc.rev)).card : ℝ) ≤ (k : ℝ)^(β+1/10) ∧
    (H.wall.card : ℝ) ≤ (k : ℝ)^(1+a ξ+β+12*η ξ) :=
  ⟨D.forward_mass,D.forward_upper q,paid.newFixed _,
    paid.stock.wall_le.trans (rpow_le_rpow_of_exponent_le q.large.le
      (by linarith [q.small]))⟩

/-- Rows chosen for the physical field. Their origins lie in the original
delivery even when all surviving rows are used. -/
structure Chosen (D : H.Delivery cost target) (K : Finset ℕ)
    extends Parents.Selection H.alloc.t K (Pattern.flip (!sc.rev) z.t.p.length) ξ β k where
  live : K.image (Pattern.flip (!sc.rev) z.t.p.length) ⊆ D.good
  inside : K ⊆ D.forwardSet

variable {n radix J budget : ℕ} {sector : ℕ → ℕ} {C : LevelCert V}

/-- Number of candidate rows before the simultaneous time slice. -/
theorem active (q : Parents.Quant ξ k) (hn : n ≤ k^3)
    (sel : Forbid.Selection D.forwardSet sector C n radix J budget)
    (hrad : radix ≤ ⌈(k : ℝ)^(η ξ/2)⌉₊) :
    (k : ℝ)^(1+β-η ξ) ≤ (sel.Y.card : ℝ) := by
  have half : H.keep.card ≤ 2 * D.forwardSet.card := D.forward_card.symm ▸ D.half
  exact q.active hn H.alloc.lower half
    (sel.many.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
      (Nat.mul_le_mul_left _ hrad))))

theorem active_upper (q : Parents.Quant ξ k)
    (sel : Forbid.Selection D.forwardSet sector C n radix J budget) :
    (sel.Y.card : ℝ) ≤ (k : ℝ)^(1+β+η ξ/8) :=
  (Nat.cast_le.mpr (card_le_card (sel.sub.trans sel.inside))).trans (D.forward_upper q)

/-- Select after a possibly reversed search. The only assumption about
the retained set is its inclusion and the elementary count. -/
theorem choose_rows (q : Parents.Quant ξ k) (hb : 0 ≤ β)
    {Y K : Finset ℕ} (labels : Y ⊆ D.forwardSet) (inside : K ⊆ Y)
    (many : (k : ℝ)^(1+β-η ξ) ≤ (Y.card : ℝ)) (third : Y.card / 3 ≤ K.card) :
    Nonempty (D.Chosen K) := by
  let f := Pattern.flip (!sc.rev) z.t.p.length
  have subset := inside.trans labels
  have live : K.image f ⊆ D.good :=
    (image_mono f subset).trans D.forward_back.le
  have lo : (k : ℝ)^(1+β-7*η ξ/4) ≤ ((K.image f).card : ℝ) := by
    rw [card_image_of_injOn (GateSet.flip_inj (!sc.rev)
      (fun i hi => D.forward_range i (subset hi)))]
    exact q.enough hb many third
  obtain ⟨rows⟩ := Parents.Selection.of_bounds H.alloc.t q (live.trans D.sub) lo H.upper
  exact ⟨⟨rows,live,subset⟩⟩

variable {P : Finset V} {t : Track G P σ} {cfg : Grow.Config t}
  {A : Grow.State cfg} {rates : Count.Rates} {num loss volume : ℕ}

/-- Direct passage from the level selection and the time-slice estimate
to the two alternatives for `Level.rowsSmall` and `Level.rowsLarge`. -/
theorem selection (q : Parents.Quant ξ k) (hb : 0 ≤ β) (hn : n ≤ k^3)
    (sel : Forbid.Selection D.forwardSet sector C n radix J budget)
    (hrad : radix ≤ ⌈(k : ℝ)^(η ξ/2)⌉₊)
    (sol : Count.Solution A F rates num loss volume)
    (labels : cfg.labels ⊆ sel.Y) (third : sel.Y.card / 3 ≤ num) :
    Nonempty (D.Chosen sol.keep) :=
  D.choose_rows q hb (sel.sub.trans sel.inside)
    ((sol.active.trans (filter_subset _ _)).trans labels)
    (D.active q hn sel hrad) (third.trans sol.enough)

namespace Chosen

variable {D} {K : Finset ℕ} (e : D.Chosen K)

theorem origins_sub : e.origins ⊆ D.good :=
  e.toSelection.sub.trans e.live

theorem position (i : Fin e.m) :
    Pattern.flip (!sc.rev) z.t.p.length (e.index i) = e.e i :=
  e.coordinate i

theorem index_mem (i : Fin e.m) : e.index i ∈ K := e.mem i

theorem original (i : Fin e.m) : e.e i ∈ D.good :=
  e.origins_sub (e.toSelection.origin i)

theorem index_bound (i : Fin e.m) : e.index i ≤ z.t.p.length :=
  D.forward_range _ (e.inside (e.mem i))

theorem flip_index (i : Fin e.m) :
    Pattern.flip (!sc.rev) z.t.p.length (e.e i) = e.index i := by
  rw [← e.position i, Pattern.flip_flip _ (e.index_bound i)]

theorem full_count (high : a ξ / 2 ≤ β) : e.m = K.card := by
  rw [← e.toSelection.card, e.full high]
  exact GateSet.flip_card _ (fun i hi => D.forward_range _ (e.inside hi))

end Chosen

end LargeTransversals.Upper.Search.Proposal.Delivery

end

end

section

noncomputable section

/-!
# Extending the inherited tower at the retained origins

The next frame contains the entire paid reservation. Its root set uses
only the retained supplying class in the low regime. The high regime
keeps all surviving rows and never needs a further substitution.
-/

namespace LargeTransversals.Upper.Search.Proposal.Delivery.Chosen

open Finset SimpleGraph

variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : Set (Finset V)} {X : Finset V} {σ : ℕ} {prm : ArmParams}
    {k m g cap w s T M cost target : ℕ} {ξ β : ℝ}
    {z : Arms G F X σ prm} {S : Inherit.Frame z.t}
    {sc : Reserve.Scene z.t S m g z.d.length cap w}
    {R : Field G F z.d.support.toFinset m s (logK k)}
    {B : Bucket R (Delta ξ β k) T}
    {H : Proposal z sc B (Inherit.width M) (Inherit.choices M)}
    {D : H.Delivery cost target} {K : Finset ℕ} (e : D.Chosen K)

/-- The frame is available as soon as the rows have been selected. -/
def frame : Inherit.Frame z.t :=
  sc.next H.sample e.origins (fun i hi => D.room.range i (e.origins_sub hi))
    (fun i hi => D.outside i (e.origins_sub hi))

@[simp] theorem frame_roots : e.frame.roots = e.origins := rfl
@[simp] theorem frame_reserve : e.frame.reserve = H.wall := rfl
@[simp] theorem frame_anchors : e.frame.anchors = sc.anchors H.sample := rfl
@[simp] theorem frame_tail (i : ℕ) : e.frame.tail i = ∅ := rfl
@[simp] theorem frame_rank (i : ℕ) : e.frame.rank i = i := rfl

theorem selected (i : Fin e.m) : e.e i ∈ e.frame.roots := e.toSelection.origin i

theorem root_eq : univ.image (fun i => Pattern.flip (!sc.rev) z.t.p.length (e.index i)) =
    e.frame.roots := by
  simp only [e.position]
  exact e.image

theorem stock (paid : Parents.Paid ξ β k g z.t H.wall (sc.anchors H.sample)) :
    Parents.FrameStock ξ β k g e.frame := paid.stock

theorem sealed (old : Reserve.Sealed z.t g S.reserve) :
    Reserve.Sealed z.t g e.frame.reserve :=
  sc.sealed _ old

theorem anchored (old : Reserve.Anchored S) : Reserve.Anchored e.frame :=
  sc.anchored_next old

theorem fixed_cost (paid : Parents.Paid ξ β k g z.t H.wall (sc.anchors H.sample))
    (rev : Bool) :
    ((Reserve.fixed e.frame rev).card : ℝ) ≤ (k : ℝ)^(β + 1/10) :=
  paid.newFixed rev

/-- All parent links of the chosen class were already registered. -/
def step (h : Reserve.Passage sc H.alloc D.good) (low : β < a ξ / 2) :
    Inherit.Step z.t sc.C.D M z.d.length cap S e.frame :=
  h.selectionStep e.toSelection e.live low

/-- Substitute the chosen class at the latest layer of an existing tower. -/
theorem tower {l : ℕ} (h : Reserve.Passage sc H.alloc D.good)
    (low : β < a ξ / 2) (old : Inherit.Tower z M cap l S)
    (cycle : sc.C.D = z.d.support.toFinset) :
    Inherit.Tower z M cap (l+1) e.frame :=
  h.tower old cycle e.origins_sub (e.same low)

/-- All frame invariants passed to an additional search. -/
theorem inherit_step {l : ℕ} (h : Reserve.Passage sc H.alloc D.good)
    (low : β < a ξ / 2) (old : Inherit.Tower z M cap l S)
    (cycle : sc.C.D = z.d.support.toFinset)
    (oldSeal : Reserve.Sealed z.t g S.reserve) (oldMarks : Reserve.Anchored S)
    (paid : Parents.Paid ξ β k g z.t H.wall (sc.anchors H.sample)) :
    Inherit.Tower z M cap (l+1) e.frame ∧ Reserve.Sealed z.t g e.frame.reserve ∧
      Reserve.Anchored e.frame ∧ Parents.FrameStock ξ β k g e.frame :=
  ⟨e.tower h low old cycle, e.sealed oldSeal, e.anchored oldMarks, e.stock paid⟩

theorem away (cycle : sc.C.D = z.d.support.toFinset)
    (old : Disjoint S.reserve z.d.support.toFinset) :
    Disjoint e.frame.reserve z.d.support.toFinset :=
  D.frame_away cycle old

/-- Direct application when the contact information is on the old field. -/
theorem next_tower {l : ℕ}
    (actual : ∀ i, ∀ y ∈ (R.row i).exits, sc.reaches i (z.t.idx y))
    (low : β < a ξ / 2) (old : Inherit.Tower z M cap l S)
    (cycle : sc.C.D = z.d.support.toFinset) :
    Inherit.Tower z M cap (l+1) e.frame :=
  e.tower (D.passage actual) low old cycle

end LargeTransversals.Upper.Search.Proposal.Delivery.Chosen

end

end

section

noncomputable section

/-!
# Assembling a positive generation

The proposal is costed on the original track before any gates are
discarded. The delivery supplies all four input counts for the clock.
From the actual solution we keep the prescribed rows and recover the
original coordinates of their inherited starts.
-/

namespace LargeTransversals.Upper.Search

open Finset SimpleGraph

variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : Set (Finset V)} {X : Finset V} {σ : ℕ} {prm : ArmParams}
    {k m g cap w s T slots choices scale cost target M : ℕ} {ξ x p β : ℝ}
    {z : Arms G F X σ prm} {S : Inherit.Frame z.t}
    {sc : Reserve.Scene z.t S m g z.d.length cap w}
    {R : Field G F z.d.support.toFinset m s (logK k)}
    {B : Bucket R (Delta ξ β k) T}

/-- A successful low-phase transition lands above the initial jump. -/
theorem Parents.positive_phase (lo : 0 < ξ) (mode : p = 0 ∨ κ ξ + 3*α₀ ξ ≤ p)
    (gain : p + jump ξ p - 6*η ξ ≤ β) : κ ξ + 3*α₀ ξ ≤ β := by
  have h : 6*η ξ ≤ α₀ ξ := by unfold η α₀; linarith
  have ht : 0 < α₀ ξ := by unfold α₀; positivity
  unfold jump at gain
  split at gain
  · linarith
  · rcases mode with e | e
    · contradiction
    · linarith

namespace Proposal

theorem pay (H : Proposal z sc B slots choices)
    (q : Parents.Bundle ξ k scale slots choices)
    (gl : Global G F z.d.support.toFinset X ξ x k)
    (lv : Level ξ x p k m s R)
    (gain : p + jump ξ p - 6*η ξ ≤ β)
    (old : Parents.FrameStock ξ p k g S)
    (pos : 0 < g) (hg : g = z.d.length/(100*scale)) (hw : w ≤ z.d.length)
    (hZ : sc.C.Z ≤ ⌈(k : ℝ)^(a ξ - x - p + 4*η ξ)⌉₊) :
    Parents.Paid ξ β k g z.t H.wall (sc.anchors H.sample) := by
  have hd := gl.high
  rw [cycle_card z.cycle] at hd
  exact q.pay (Parents.Move.before gl lv gain) sc old hd pos hg hw hZ H.alloc

namespace Delivery

variable {H : Proposal z sc B slots choices} (D : H.Delivery cost target)

/-- The concrete numerical input for the positive-generation time slice. -/
theorem clockSupply (q : Parents.Quant ξ k)
    (gl : Global G F z.d.support.toFinset X ξ x k)
    (hb : 0 ≤ β) (hi : β ≤ a ξ - x)
    (paid : Parents.Paid ξ β k g z.t H.wall (sc.anchors H.sample)) :
    ClockBill.Supply ξ x β k (Fintype.card V) z.d.length D.forwardSet.card
      (sc.newFixed H.sample (!sc.rev)).card H.wall.card := by
  obtain ⟨mass, upper, fixed, wall⟩ := D.costs q paid
  have hd := gl.low
  rw [cycle_card z.cycle] at hd
  exact ⟨gl.xlo,hb,hi,gl.order,hd,mass,upper,fixed,wall⟩

/-- Equivalent input using only the two estimates returned with
a physically committed delivery. -/
theorem clockSupply_frame (q : Parents.Quant ξ k)
    (gl : Global G F z.d.support.toFinset X ξ x k)
    (hb : 0 ≤ β) (hi : β ≤ a ξ - x)
    (stock : Parents.FrameStock ξ β k g D.frame)
    (fixed : ∀ rev, ((Reserve.fixed D.frame rev).card : ℝ) ≤ (k : ℝ)^(β+1/10)) :
    ClockBill.Supply ξ x β k (Fintype.card V) z.d.length D.forwardSet.card
      (sc.newFixed H.sample (!sc.rev)).card H.wall.card := by
  have hd := gl.low
  rw [cycle_card z.cycle] at hd
  exact ⟨gl.xlo,hb,hi,gl.order,hd,D.forward_mass,D.forward_upper q,fixed _,
    stock.wall_le.trans (Real.rpow_le_rpow_of_exponent_le q.large.le
      (by linarith [q.small]))⟩

variable {J : ℕ} {sz : ℕ → ℕ} {n radix time budget Z factor : ℕ} {sector : ℕ → ℕ}

/-- The domain used for a search after a delivery, including its
orientation and the fixed points on the older wall. -/
abbrev Plan (J : ℕ) (sz : ℕ → ℕ) :=
  Next.Setup (Pattern.oriented z.t (!sc.rev)) F z.d.support.toFinset H.wall
    D.forwardSet (sc.newFixed H.sample (!sc.rev)) z.d.length (z.d.length/prm.scale) g J sz

/-- A clock report already contains the required bound on the number
of labels. This version therefore needs no further level arithmetic. -/
theorem from_report (q : Parents.Quant ξ k) (hb : 0 ≤ β)
    (plan : D.Plan J sz) (sel : plan.Pick sector n radix time budget)
    {c supply loss volume : ℕ}
    (report : ClockBill.Report ξ x β k c supply (plan.rates sel Z factor))
    {A : Grow.State (plan.data sel Z).cfg}
    (sol : Count.Solution A F (plan.rates sel Z factor) (sel.Y.card/3) loss volume) :
    Nonempty (D.Chosen sol.keep) := by
  have h : sol.keep ⊆ sel.Y := sol.active.trans (filter_subset _ _)
  exact D.choose_rows q hb (sel.sub.trans sel.inside) h report.data.mlo sol.enough

namespace Chosen

variable {H : Proposal z sc B (Inherit.width M) (Inherit.choices M)}
    {D : H.Delivery cost target} {K : Finset ℕ} (e : D.Chosen K)

theorem stock_frame (stock : Parents.FrameStock ξ β k g D.frame) :
    Parents.FrameStock ξ β k g e.frame := stock

theorem fixed_frame (fixed : ∀ rev, ((Reserve.fixed D.frame rev).card : ℝ) ≤ (k : ℝ)^(β+1/10))
    (rev : Bool) : ((Reserve.fixed e.frame rev).card : ℝ) ≤ (k : ℝ)^(β+1/10) :=
  fixed rev

theorem roots (i : Fin e.m) :
    Pattern.flip (!sc.rev) z.t.p.length (e.index i) ∈ e.frame.roots :=
  (e.position i).symm ▸ e.selected i

theorem start (plan : D.Plan J sz) (sel : plan.Pick sector n radix time budget) (Z : ℕ)
    {L : ℕ} (short : 50*g ≤ z.d.length)
    (narrow : 50*(z.d.length/prm.scale) ≤ z.d.length)
    (timed : time+z.d.length/prm.scale+2 ≤ cap)
    (length : z.t.p.length < 2^L) :
    Reserve.Start z.t e.frame (plan.data sel Z) (!sc.rev) z.d.length cap
      (z.d.length/prm.scale) L :=
  plan.start sel Z e.frame (!sc.rev) rfl (Subset.refl _) (fun _ _ => rfl)
    short narrow timed (by rw [Pattern.oriented_length]; exact length)

/-- Turn the kept coordinates into the next scene using their actual
positions in the solution. -/
def scene {L : ℕ} {plan : D.Plan J sz} {sel : plan.Pick sector n radix time budget}
    {A : Grow.State (plan.data sel Z).cfg}
    {rates : Count.Rates} {num loss volume : ℕ}
    (sol : Count.Solution A F rates num loss volume)
    (rows : D.Chosen sol.keep)
    (st : Reserve.Start z.t rows.frame (plan.data sel Z) (!sc.rev) z.d.length cap
      (z.d.length/prm.scale) L)
    (safe : A.Safe (plan.data sel Z).barriers.walls) :
    Reserve.Scene z.t rows.frame rows.m g z.d.length cap (z.d.length/prm.scale) :=
  st.scene safe sol rows.index rows.index_mem rows.roots

end Chosen
end Delivery
end Proposal
end LargeTransversals.Upper.Search

end

end
