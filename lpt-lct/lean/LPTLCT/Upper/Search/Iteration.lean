module

public import LPTLCT.Upper.Search.BackRouter
public import LPTLCT.Upper.Search.PatternCheckpoint
public import LPTLCT.Upper.Search.CountPassage
public import LPTLCT.Upper.Search.NextIssuer

@[expose] public section

section

noncomputable section

/-!
# The invariant at the end of a search

The time slice gives actual rows and the inherited argument needs
their histories. We keep both on the same indexed set. Only a class
below the middle threshold is required to extend the tower.
-/

namespace LargeTransversals.Upper.Search

open SimpleGraph Finset Schedule

variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
  {F : Set (Finset V)} {X : Finset V} {b : ArmParams}
  {ξ x p : ℝ} {k M J c j m s : ℕ} {z : Arms G F X 0 b}

abbrev spacing (z : Arms G F X 0 b) := z.d.length / (100*b.scale)
abbrev radius (z : Arms G F X 0 b) := z.d.length / b.scale

/-- The quantities that must persist after choosing the roots of one
class. The charge already includes all earlier reservations. -/
structure History (z : Arms G F X 0 b) (ξ p : ℝ) (k M j : ℕ)
    (fr : Inherit.Frame z.t) : Prop where
  tower : p < a ξ / 2 → Inherit.Tower z M (allowance M z.d.length) j fr
  sealed : Reserve.Sealed z.t (spacing z) fr.reserve
  pinned : Reserve.Anchored fr
  away : Disjoint fr.reserve z.d.support.toFinset
  stock : Parents.FrameStock ξ p k (spacing z) fr
  routes : FrameRoutes z fr (logK k) (spent k j)

structure Generation (z : Arms G F X 0 b) (ξ x p : ℝ) (k M c j : ℕ) where
  fr : Inherit.Frame z.t
  past : History z ξ p k M j fr
  m : ℕ
  s : ℕ
  view : Reserve.Scene z.t fr m (spacing z) z.d.length (allowance M z.d.length) (radius z)
  cycle : view.C.D = z.d.support.toFinset
  rates : Count.Rates
  estimates : ClockBill.Report ξ x p k c s rates
  limit : view.C.Z = rates.Z
  rows : Field G F z.d.support.toFinset m s (logK k)
  level : Level ξ x p k m s rows
  time : ℕ
  attached : Reserve.Attached view rows.row time (unitCost k)
  terminals : Finset ℕ
  pool : rows.pool = terminals.image view.t.p.getVert
  positions : ∀ i ∈ terminals, i ≤ view.t.p.length
  sparse : ∀ U ⊆ terminals, U.card ≤ rates.singles + rates.first (U.image view.C.block).card
  refinement : ∀ U ⊆ terminals, (U.image view.C.block).card ≤
    (U.image (Grid.basic view.t.p.length (spacing z))).card + 2*rates.singles

namespace Generation

variable {fr : Inherit.Frame z.t} {rev : Bool} {r : Count.Rates}

/-- Both concrete grids have these same two fields. Naming them here
avoids transporting a graph linkage along equalities of finite sets. -/
abbrev fixedGrid (z : Arms G F X 0 b) {t : Track G z.P 0} (A : Grid.Data t) :
    Grid.Data t := { A with D := z.d.support.toFinset, g := spacing z }

/-- Convert any retained class in a completed search into the feedback
data for the next iteration. -/
theorem assemble (u : Context z ξ x k M J c) (depth : j ≤ M)
    (past : History z ξ p k M j fr)
    {t : Track G z.P 0} (raw : Grid.Data t)
    (st : Reserve.Start z.t fr (fixedGrid z raw) rev z.d.length
      (allowance M z.d.length) (radius z) (bits k))
    (report : ClockBill.Report ξ x p k c s r)
    {w h₀ : ℕ} (fit : (fixedGrid z raw).Fits F r w h₀)
    {U : Grow.State (fixedGrid z raw).cfg}
    (safe : U.Safe (fixedGrid z raw).barriers.walls)
    (sol : Count.Solution U F r (r.m/3) (s/10) (ClockBill.volume ξ p k))
    (pos : Fin m ↪ ℕ) (kept : ∀ i, pos i ∈ sol.keep)
    (roots : ∀ i, Pattern.flip rev z.t.p.length (pos i) ∈ fr.roots)
    (mode : p = 0 ∨ κ ξ + 3*α₀ ξ ≤ p)
    (low : p < a ξ / 2 → m = Q ξ k)
    (high : a ξ / 2 ≤ p → (k:ℝ)^(1+p-2*η ξ) ≤ m ∧ (m:ℝ) ≤ (k:ℝ)^(1+p+η ξ))
    (small : logK k * s ≤ k)
    (pay : ∀ i ∈ raw.labels, h F z.d.support.toFinset (raw.cfg.I i) = s)
    (start : ∀ i ∈ raw.labels,
      h F z.d.support.toFinset (t.span i (raw.W i).hi) ≤ unitCost k) :
    Nonempty (Generation z ξ x p k M c j) := by
  have tiny : 10 * (s/10) ≤ s := Nat.mul_div_le _ _
  have little : logK k * (s/10) ≤ τ F :=
    ((Nat.mul_le_mul_left _ (Nat.div_le_self _ _)).trans small).trans_eq u.global.tau.symm
  have conn : ∀ Y ∈ F, ConnectedOn G Y := fun _ a => (u.global.best _ a).connectedOn
  let sc := st.scene safe sol pos kept roots
  let pick := st.valid.pick st.pre safe sol pos kept tiny little conn pay start u.charge
  have tracked : Reserve.Attached sc pick.rows sol.time (unitCost k) :=
    st.attach safe sol pos kept roots tiny little conn pay start u.charge
  have retreat : BackReturns pick.rows (sol.pool.image t.p.getVert) :=
    past.routes.returns sc pick.rows tracked.base_eq tracked.kept pick.apart
      (fun _ hv => by obtain ⟨i,_,rfl⟩ := mem_image.mp hv; exact t.mem i)
      (u.fee depth le_rfl) (Nat.succ_pos _)
  let rows := pick.build retreat
  have level : Level ξ x p k m s rows :=
    pick.level retreat (st.valid.budget fit) report.data report.bounds report.spacing
      mode low high small rfl
  refine ⟨⟨fr,past,m,s,sc,rfl,r,report,fit.limit,rows,level,sol.time,tracked,sol.pool,rfl,
    fun _ hi => Slice.pool_range sol hi,sol.sparse,?_⟩⟩
  intro Y sub
  exact (Bucket.refinement t.p.length (spacing z) raw.stations sol.pool Y sub).trans
    (Nat.add_le_add_left (Nat.mul_le_mul_left _ fit.singles) _)

end Generation
end LargeTransversals.Upper.Search

end

end

section

noncomputable section

/-!
# The first generation

All the original links may be used here. The restriction to a common
class of virtual starts enters only after the first reservation.
-/

namespace LargeTransversals.Upper.Search

open SimpleGraph Finset Schedule Inherit

variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
  {F : Set (Finset V)} {X : Finset V} {b : ArmParams}
  {ξ x : ℝ} {k M J c : ℕ} {z : Arms G F X 0 b}

namespace Context

variable (u : Context z ξ x k M J c)
include u

theorem begin_history : History z ξ 0 k M 0 (Frame.initial z) where
  tower _ := Tower.initial z _ _
  sealed := Reserve.sealed_empty _ _
  pinned := Reserve.anchored_empty rfl
  away := disjoint_empty_left _
  stock := Parents.FrameStock.empty rfl rfl
  routes := (FrameRoutes.initial z _).widen u.initial_fee

theorem standard_here : Standard k b.scale b :=
  u.standard.depth.symm ▸ u.standard

theorem initial : Nonempty (Generation z ξ x 0 k M c 0) := by
  let r := Initial.rates z ξ x k (spacing z) (coefficient k)
  have report : ClockBill.Report ξ x 0 k c b.s r :=
    Initial.report z u.global u.standard_here u.clock u.density u.thresholds.coefficient_le
  have limit : 100*(r.T + spacing z + 1) ≤ z.d.length := by
    unfold spacing
    rw [u.grid]
    exact u.limit (le_refl (0:ℝ))
  have cover : r.T + radius z + 2 ≤ allowance M z.d.length :=
    u.timed (le_refl (0:ℝ))
  have width : radius z ≤ allowance M z.d.length := by omega
  have gain : 4*((z.hi-z.lo)+12*allowance M z.d.length) < z.d.length := by
    have := u.gain
    omega
  have init := Initial.prepare z r.T r.Z (spacing z) (allowance M z.d.length) (bits k)
    u.scale_le u.positive_grid limit cover u.height
  have start := init.start (by have := u.scale_le; omega) le_rfl width
  have fit := Initial.funds z ξ x k (spacing z) (coefficient k)
  obtain ⟨U,safe,⟨sol⟩⟩ := init.search (r:=r) u.global.intersect fit report.fits le_rfl gain
  obtain ⟨A,sub,num⟩ := Finset.exists_subset_card_eq (report.bounds.q.trans sol.enough)
  let i : Fin (Q ξ k) ↪ ℕ := (A.orderEmbOfFin num).toEmbedding
  have keep : ∀ j, i j ∈ sol.keep := fun j => sub (A.orderEmbOfFin_mem num j)
  have small : 0 < a ξ / 2 := by unfold a; linarith [u.global.small]
  exact Generation.assemble u (Nat.zero_le M) u.begin_history
    (Initial.data z r.T r.Z (spacing z)) start report (Initial.fits z _ _ fit)
    safe sol i keep (Initial.scene_roots sol i keep) (Or.inl rfl)
    (fun _ => rfl) (fun ge => (small.not_ge ge).elim) u.enough
    init.issue (fun _ hx => (init.spanCost _ hx).trans u.start_cost)

end Context
end LargeTransversals.Upper.Search

end

end

section

noncomputable section

/-!
# Passing from a physical terminal set to the next search

First choose separated terminals and the common lists of parents.
Only then reserve the sampled regions. The physical fan and the
certificates for subsequent order tests use this same sample.
-/

namespace LargeTransversals.Upper.Search
open SimpleGraph Finset Schedule

variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
  {F : Set (Finset V)} {X : Finset V} {b : ArmParams}
  {ξ x p β : ℝ} {k M J c j : ℕ} {z : Arms G F X 0 b}

/-- Data saved after a low phase. The set of gates is still unrestricted
by the choice of a level, which will come after changing the orientation. -/
structure Transfer (a₀ : Generation z ξ x p k M c j) (β : ℝ) where
  low : p < a ξ / 2
  positive : κ ξ + 3*α₀ ξ ≤ β
  nonneg : 0 ≤ β
  hi : β ≤ a ξ - x
  B : Bucket a₀.rows (Delta ξ β k) (maxLine ξ p k)
  H : Proposal z a₀.view B (Inherit.width M) (Inherit.choices M)
  paid : Parents.Paid ξ β k (spacing z) z.t H.wall (a₀.view.anchors H.sample)
  cost : ℕ
  budget : cost ≤ spent k (j+1)
  D : H.Delivery cost (unitCost k)

namespace Generation

variable (v : Generation z ξ x p k M c j)

theorem transfer (u : Context z ξ x k M J c) (depth : j ≤ M) :
    ∃ β, p + α₀ ξ ≤ β ∧ Nonempty (Transfer v β) := by
  obtain ⟨low,β,gain,hi,B,many,few⟩ := u.improve p v.m v.s v.rows v.level
  have move := Parents.Move.before u.global v.level gain
  have phase := Schedule.positive_phase u.global.pos v.level.phase gain
  have lower : α₀ ξ ≤ β := by linarith only [move.gain,move.plo]
  have nonneg : 0 ≤ β :=
    (show 0 ≤ α₀ ξ by unfold α₀; have := u.global.pos; positivity).trans lower
  have sub : B.gates ⊆ v.terminals.image v.view.t.p.getVert := v.pool ▸ B.sub
  have width : (GateSet.width z.d.length (spacing z):ℝ) ≤ (k:ℝ)^(η ξ/1000) :=
    u.thresholds.width _ _ u.size u.grid
  obtain ⟨H⟩ := B.prepare z v.view u.thresholds.bundle u.global v.level low gain hi many few
    v.attached.base_eq sub v.positions
    (labels:=v.rates.m) (singles:=v.rates.singles) (factor:=v.rates.factor)
    v.sparse v.refinement v.estimates.data.mhi v.estimates.singles v.estimates.sparse
    v.estimates.coef width
  have paid := H.pay u.thresholds.bundle u.global v.level gain v.past.stock
    u.positive_grid u.grid (Nat.div_le_self _ _) (v.limit.trans v.estimates.data.limit).le
  have bad : b.bad ≤ k := u.standard.bad.le.trans (Nat.div_le_self _ _)
  obtain ⟨D⟩ := H.commit u.thresholds.bundle u.global u.fit
    (H.routes v.past.routes v.attached.base_eq) v.attached.kept v.attached.cost
    (u.bill depth le_rfl move.plo) u.positive_grid (Nat.div_le_self _ _) lower
    paid.dirty bad
  exact ⟨β,move.gain,⟨⟨low,phase,nonneg,hi,B,H,paid,_,
    next_cost le_rfl (u.large.line_le _ move.plo),D⟩⟩⟩

end Generation

namespace Transfer

variable {v : Generation z ξ x p k M c j} (r : Transfer v β)

theorem history (K : Finset ℕ) (e : r.D.Chosen K) : History z ξ β k M (j+1) e.frame where
  tower low := e.next_tower v.attached.reaches low (v.past.tower r.low) v.cycle
  sealed := e.sealed v.past.sealed
  pinned := e.anchored v.past.pinned
  away := e.away v.cycle v.past.away
  stock := e.stock r.paid
  routes := by
    have fans : GateFans z e.frame.reserve (logK k) r.cost z.t e.frame.roots :=
      r.D.fans.restrict e.origins_sub
    exact (show FrameRoutes z e.frame (logK k) r.cost from Or.inr fans).widen r.budget

abbrev Plan (J : ℕ) := r.D.Plan J (levelCost k J (3*c+4))

theorem plan (u : Context z ξ x k M J c) : Nonempty (r.Plan J) :=
  r.D.next_setup u.positive_grid v.past.sealed v.past.pinned u.thresholds.arm le_rfl

end Transfer

end LargeTransversals.Upper.Search

end

end

section

noncomputable section

/-!
# A new generation in the opposite direction

Choose the level only after fixing the old wall and all its stationary
positions. The exclusion and the first-arrival test both refer to the
same inherited realization. Parent classes for the following generation
are selected after the time slice.
-/

namespace LargeTransversals.Upper.Search
open SimpleGraph Finset Schedule
universe u

variable {V : Type u} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
  {F : Set (Finset V)} {X : Finset V} {b : ArmParams}
  {ξ x p β : ℝ} {k M J c j : ℕ} {z : Arms G F X 0 b}
  {v : Generation z ξ x p k M c j}

namespace Transfer

variable (r : Transfer v β)

abbrev Selection (q : r.Plan J) :=
  q.Pick (r.D.address v.attached.reaches) (Fintype.card V) (pickRadix ξ k)
    (ClockBill.horizon ξ β k) (pickBudget ξ k)

theorem select (ctx : Context z ξ x k M J c) (q : r.Plan J) :
    Nonempty (r.Selection q) :=
  q.choose ctx.thresholds.levels ctx.global.order_cube _ _

theorem reject (ctx : Context z ξ x k M J c) (rule : Forbid.Prohibition.{u})
    (hj : j ≤ M) (q : r.Plan J) (sel : r.Selection q) :
    Forbid.Exclusion (Pattern.oriented z.t (!v.view.rev)) sel.Y (q.win sel.j)
      sel.pool sel.S z.d.support.toFinset r.H.wall q.fixed q.block (ClockBill.horizon ξ β k)
      (spacing z) (ClockBill.limit ξ x β k) 3 := by
  have width : z.d.length / b.scale ≤ allowance M z.d.length := by
    have := ctx.timed r.nonneg
    omega
  have real := (v.past.tower r.low).realization hj
  have sector := r.D.sector v.attached.reaches v.cycle q ctx.ample
  have cost := ctx.price r.positive r.hi (r.D.supply_size v.attached.reaches v.cycle)
  exact rule z v.fr (r.D.supply v.attached.reaches v.cycle) real hj
    (q.land ctx.thresholds.levels.height width) sector cost sel

include r in
theorem successor (ctx : Context z ξ x k M J c) (rule : Forbid.Prohibition.{u})
    (hj : j < M) : Nonempty (Generation z ξ x β k M c (j+1)) := by
  obtain ⟨q⟩ := r.plan ctx
  obtain ⟨sel⟩ := r.select ctx q
  let Z := ClockBill.limit ξ x β k
  have source := r.D.clockSupply ctx.thresholds.bundle.toQuant ctx.global r.nonneg r.hi r.paid
  have report := ctx.clock.next q sel source ctx.thresholds.levels ctx.thresholds.arm
    ctx.density (by have := ctx.scale_le; omega) ctx.thresholds.power le_rfl
    ctx.thresholds.coefficient_le
  have ex := r.reject ctx rule hj.le q sel
  have real := (v.past.tower r.low).realization hj.le
  obtain ⟨U,safe,⟨sol⟩⟩ := r.D.count_search v.attached.reaches v.cycle q sel Z
    ctx.short_grid ctx.short_arm (ctx.timed r.nonneg) ctx.height
    ctx.thresholds.demand (le_refl (coefficient k)) real ctx.gain
    le_rfl ctx.global.intersect report.fits ex
  obtain ⟨rows⟩ := r.D.from_report ctx.thresholds.bundle.toQuant r.nonneg q sel report sol
  have start := rows.start q sel Z ctx.short_grid ctx.short_arm (ctx.timed r.nonneg) ctx.height
  obtain ⟨pay,issued,_⟩ := q.issuing sel Z ctx.thresholds.arm ctx.global.tau
  exact Generation.assemble ctx hj (r.history sol.keep rows) (q.data sel Z)
    start report (q.fits sel Z (coefficient k) le_rfl) safe sol
    rows.index rows.index_mem rows.roots (Or.inr r.positive)
    rows.rowsSmall rows.rowsLarge (ctx.thresholds.arm.small sel.j) pay issued

end Transfer

end LargeTransversals.Upper.Search

end

end

section

noncomputable section

/-!
# Iteration

The choice of the next phase uses the physical endgame only on the
actual rows of the current generation. The phase increases by a fixed
positive amount, while the upper bound on it is unchanged.
-/

namespace LargeTransversals.Upper.Search
open SimpleGraph Finset Filter Schedule
universe u

theorem Context.impossible {V : Type u} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : Set (Finset V)} {X : Finset V} {b : ArmParams}
    {ξ x : ℝ} {k M J c : ℕ} {z : Arms G F X 0 b}
    (ctx : Context z ξ x k M J c)
    (deep : 1 < (M:ℝ) * α₀ ξ) (rule : Forbid.Prohibition.{u}) : False := by
  refine Schedule.terminate ctx.global.pos deep
    (fun j p => Nonempty (Generation z ξ x p k M c j)) ctx.initial ?_ ?_
  · rintro j _ p ⟨v⟩
    exact v.level.hi.trans (sub_le_self _ ctx.global.xlo)
  · rintro j hj p ⟨v⟩
    obtain ⟨β,inc,⟨r⟩⟩ := v.transfer ctx hj.le
    exact ⟨β,inc,r.successor ctx rule hj⟩

theorem iterate (rule : Forbid.Prohibition.{u}) (physical : Endgame.{u}) : NoArms.{u} := by
  intro ξ pos small
  obtain ⟨M,deep⟩ := Schedule.depth pos
  obtain ⟨J,c,large⟩ := uniform pos small M
  refine ⟨scale M, le_trans (by decide) (large_scale M), ?_⟩
  filter_upwards [large,physical ξ pos small,global_of_arms.{u} pos small] with k bound out use
  intro V _ _ G F X b tau order int best minimum fit standard z len
  obtain ⟨x,gl⟩ := use tau order int best minimum standard z len
  have regime : Regime z ξ x k M c := ⟨gl,standard,fit,bound.large,bound.clock⟩
  have ctx : Context z ξ x k M J c :=
    ⟨regime,bound,out G F _ X x gl⟩
  exact ctx.impossible deep rule

end LargeTransversals.Upper.Search

end

end
