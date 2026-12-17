module

public import LPTLCT.Upper.Parallel.Conflict
public import LPTLCT.Upper.Parallel.Joint
public import LPTLCT.Upper.Sectors.Return
public import LPTLCT.Upper.Parallel.Codes
public import LPTLCT.Upper.Quantitative.First

@[expose] public section

section

noncomputable section

/-! # The successive cuts and the single shared fresh search -/

namespace LargeTransversals.Upper.Poly

open Finset SimpleGraph Search Search.Schedule

variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : Set (Finset V)} {X : Finset V} {b : ArmParams} {z : Arms G F X 0 b}
    {ξ : ℝ} {k M j : ℕ} {u : Generation z ξ k M j}

namespace Ready

variable (v : Ready u)

theorem mesh_input (c : Cube.First.Context z ξ k M) (num : Cube.Number.Scale ξ k) :
    Cube.Number.Mesh ξ k (Fintype.card V) z.d.length (mesh M z.d.length) v.m := by
  have n := v.windows.mesh_input c.thresholds.ret num c.standard c.global
  rw [v.label_count] at n
  exact n

theorem survivor (num : Cube.Number.Scale ξ k) {Y : Finset ℕ}
    (many : v.m ≤ Y.card + 4*v.S^2) : Y.Nonempty := by
  have pos := num.labels_pos v.size
  have enough : 100*(4*v.S^2) ≤ v.m :=
    num.erase_scaled v.size (show 4 ≤ 100*logK k by have := num.loglo; omega)
  exact card_pos.mp (by omega)

/-- Make one common choice of private cuts and one common fresh run.
The exceptional-pair pruning uses every panel before the common clock
is started. No replay for an inactive group is needed. -/
theorem screen (c : Cube.First.Context z ξ k M) (depth : j+1 ≤ M)
    (lim : Cube.Private.Scale ξ (100*η ξ) (Cube.Private.multiplier M) k)
    (num : Cube.Number.Scale ξ k) : Nonempty (Screen v) := by
  obtain ⟨cut,cuts⟩ := v.private_cuts c depth lim
  obtain ⟨Y,sub,many,no⟩ := v.prune c depth cut cuts
  have valid : (v.data cut Y).Valid := cuts.valid.restrict sub
  have height : z.t.reverse.p.length < 2^bits k := by
    rw [Reserve.reverse_length]
    exact Cube.Global.track_bound z c.global
  obtain ⟨front,bill⟩ := valid.search no height
  obtain ⟨r⟩ := Cube.Fresh.run valid.main (v.survivor num many) bill.sep
  exact ⟨⟨cut,Y,front,sub,many,cuts,bill,r⟩⟩

end Ready

namespace Screen

variable {v : Ready u} (a : Screen v)

include a in
theorem mesh_input (c : Cube.First.Context z ξ k M) (num : Cube.Number.Scale ξ k) :
    Cube.Number.Mesh ξ k (Fintype.card V) z.d.length a.q.g v.m :=
  v.mesh_input c num

end Screen

end LargeTransversals.Upper.Poly

end

end

section

noncomputable section

/-! # Pool sparsity after removing all exceptional memberships

Only the common fixed positions may contribute several terminals to a
single refined receiver. The count is independent of the number of
panels, since all panels use the same stationary partition. -/

namespace LargeTransversals.Upper.Poly

open Finset SimpleGraph Search
open Cube (PoolBound gain)

variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : Set (Finset V)} {X : Finset V} {b : ArmParams} {z : Arms G F X 0 b}
    {ξ : ℝ} {k M j : ℕ} {u : Generation z ξ k M j} {v : Ready u}
    {a : Screen v}

namespace Screen.Pick

variable (p : a.Pick)

local notation "N" => z.t.reverse.p.length
local notation "g" => mesh M z.d.length

/-- Restricting to the ordinary terminals removes at most one exception
for each fixed position. The representative map is injective on the rest. -/
def ordinary := a.r.pool p.W \ v.fixed

theorem range : ∀ x ∈ a.r.pool p.W, x ≤ N := by
  intro x hx
  rcases mem_union.mp (mem_inter.mp hx).2 with h | h
  · exact a.r.valid.fixed_le _ h
  · obtain ⟨y,_,rfl⟩ := mem_image.mp h
    exact Nat.sub_le _ _

theorem source {x : ℕ} (hx : x ∈ p.ordinary) : N-x ∈ p.W := by
  obtain ⟨inPool,out⟩ := mem_sdiff.mp hx
  obtain ⟨y,hy,rfl⟩ := mem_image.mp ((mem_union.mp (mem_inter.mp inPool).2).resolve_left out)
  rw [Nat.sub_sub_self (a.r.E_bound (p.sparse.1 hy))]
  exact hy

theorem single : Set.InjOn a.q.target (p.ordinary : Set ℕ) := by
  intro x hx y hy eq
  have ex := p.source hx
  have ey := p.source hy
  have lx := p.range _ (mem_sdiff.mp hx).1
  have ly := p.range _ (mem_sdiff.mp hy).1
  have he : N-x = N-y := by
    apply p.sparse.2 ex ey
    rw [Cube.Fresh.target_eq (Nat.sub_le _ _) (Nat.sub_le _ _),
      Nat.sub_sub_self lx, Nat.sub_sub_self ly]
    exact eq
  omega

theorem deleted : (a.r.pool p.W \ p.ordinary).card ≤ v.fixed.card := by
  refine card_le_card ?_
  intro x hx
  obtain ⟨hy,hz⟩ := mem_sdiff.mp hx
  exact by_contra fun out => hz (mem_sdiff.mpr ⟨hy,out⟩)

theorem exceptions (c : Cube.First.Context z ξ k M) :
    ((((a.r.pool p.W \ p.ordinary).card + 2*v.fixed.card) : ℕ) : ℝ) ≤
      ((v.m/10 : ℕ) : ℝ) * (k:ℝ)^(gain ξ/2) := by
  have nonempty : (0:ℝ) < ((v.m/10 : ℕ) : ℝ) :=
    (Real.rpow_pos_of_pos c.thresholds.clock.large.kpos _).trans_le v.tenth.mlo
  have hm := Nat.cast_pos.mp nonempty
  have h : (a.r.pool p.W \ p.ordinary).card + 2*v.fixed.card ≤ v.m/10 * 240 := by
    have := p.deleted
    have := v.fixed_card
    omega
  have big : (240:ℝ) ≤ (k:ℝ)^(gain ξ/2) := c.thresholds.clock.large.fixed.trans'
    (by norm_num) |>.trans (c.thresholds.clock.large.mono (by
      unfold gain ClockBill.margin η; linarith only [c.global.pos]))
  refine (Nat.cast_le (α:=ℝ) |>.mpr h).trans ?_
  rw [Nat.cast_mul]
  exact mul_le_mul_of_nonneg_left (by norm_num; exact big) nonempty.le

theorem cardinal (c : Cube.First.Context z ξ k M) :
    ((a.r.pool p.W).card : ℝ) ≤ (k:ℝ)^(2-ξ+η ξ) := by
  let R := Cube.First.rates z ξ k g
  have total : p.ordinary.card ≤ 2*(N/g)+1+2*v.fixed.card := by
    have sub : p.ordinary ⊆ Iic N := fun x hx =>
      mem_Iic.mpr (p.range x (mem_sdiff.mp hx).1)
    rw [← card_image_of_injOn p.single]
    exact (card_le_card (image_mono a.q.target sub)).trans (Grid.refined_total N g v.fixed)
  have labels : v.m ≤ 2*(z.t.p.length/g) + 1 := by
    have inj := v.room.blocks c.positive (Nat.div_le_self _ _)
    have sub : v.fr.roots ⊆ Iic z.t.p.length := fun x hx => mem_Iic.mpr (v.room.range x hx)
    change v.fr.roots.card ≤ _
    rw [← card_image_of_injOn inj]
    exact (card_le_card (image_subset_image sub)).trans (Grid.basic_total _ _)
  have paid : 2*(z.t.p.length/g)+1 ≤ R.occupied := by
    have p1 : 1 ≤ Form.factor (bits k) 1 := by unfold Form.factor; omega
    exact (show 2*(z.t.p.length/g)+1 ≤ b.q + (2*(z.t.p.length/g)+1+6*b.q) by omega).trans
      (Nat.le_mul_of_pos_right _ p1)
  have cover := p.deleted
  rw [card_sdiff_of_subset (show p.ordinary ⊆ a.r.pool p.W from sdiff_subset)] at cover
  rw [Reserve.reverse_length] at total
  have h : (a.r.pool p.W).card ≤ 13 * R.occupied := by
    have := v.fixed_card
    omega
  have hr := Nat.cast_le (α:=ℝ) |>.mpr h
  rw [Nat.cast_mul,Nat.cast_ofNat] at hr
  apply hr.trans
  refine (mul_le_mul_of_nonneg_left c.occupied (by norm_num : (0:ℝ) ≤ 13)).trans ?_
  exact c.thresholds.clock.large.jump (by norm_num)
    (by unfold ClockBill.margin; linarith only [c.thresholds.clock.large.eta_pos])

theorem pool (c : Cube.First.Context z ξ k M)
    (R : Field G F z.d.support.toFinset (v.m/10) b.s (logK k))
    (eq : R.pool = (a.r.pool p.W).image z.t.reverse.p.getVert) :
    PoolBound z R (z.d.length/(100*b.scale)) ξ ∧
      (R.pool.card : ℝ) ≤ (k:ℝ)^(2-ξ+η ξ) := by
  constructor
  · rw [← c.mesh_eq]
    exact Cube.PoolBound.of_refined v.base v.positive z.t.reverse (Or.inr rfl) (a.r.pool p.W)
      v.fixed p.ordinary eq p.range sdiff_subset p.single (p.exceptions c)
  · rw [eq]
    exact (Nat.cast_le.mpr card_image_le).trans (p.cardinal c)

end Screen.Pick
end LargeTransversals.Upper.Poly

end

end

section

noncomputable section

/-! # Physical rows from the shared fresh search

All active groups refer to these same cells, terminal contacts, cut sets
and return paths. The parent lists used for routing need no alignment
with the primary partition. -/

namespace LargeTransversals.Upper.Poly.Screen.Pick

open Finset SimpleGraph Search Search.Schedule
open scoped Classical

variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : Set (Finset V)} {X : Finset V} {b : ArmParams} {z : Arms G F X 0 b}
    {ξ : ℝ} {k M j y : ℕ} {u : Generation z ξ k M j} {v : Ready u}
    {a : Screen v} (p : a.Pick) (c : Cube.First.Context z ξ k M)

/-- Keep exactly the requested fraction and order them by physical position. -/
def index := (p.K.orderEmbOfCardLe p.many).toEmbedding

theorem index_mem (i : Fin (v.m/10)) : p.index i ∈ p.K :=
  p.K.orderEmbOfCardLe_mem p.many i

theorem active (i : Fin (v.m/10)) : p.index i ∈ Cube.Fresh.labels a.q :=
  p.sub (p.index_mem i)

theorem roots (i : Fin (v.m/10)) : p.index i ∈ v.fr.roots := by
  have h := a.roots _ (Cube.Land.member a.r.valid (p.active i))
  rw [← Cube.Land.reverse_length z,Nat.sub_sub_self ((Cube.Fresh.mem_labels a.r.valid).mp (p.active i)).1]
    at h
  exact h

theorem val (i : Fin (v.m/10)) :
    z.t.reverse.p.length - p.index i ∈ v.labels :=
  a.sub (Cube.Land.member a.r.valid (p.active i))

include c in
theorem budget (hy : y ∈ p.K) : (a.r.cut p.W y).card + 1 ≤ b.s / 10 := by
  have u0 := c.thresholds.clock.large
  have h : (10 : ℝ) ≤ b.s := by
    refine le_trans (le_trans (by norm_num : (10:ℝ) ≤ 1000000) u0.fixed) ?_
    exact (u0.mono (by unfold ClockBill.margin η; linarith only [u0.small])).trans c.supply
  have big : 10 ≤ b.s := by exact_mod_cast h
  have le := p.cost y hy
  omega

theorem price (i : Fin (v.m/10)) :
    h F z.d.support.toFinset (Cube.ReturnRow.J a.q (p.index i)) ≤ unitCost k :=
  v.windows.budget _ (p.val i)

theorem issue (i : Fin (v.m/10)) :
    h F z.d.support.toFinset (Cube.ReturnRow.I a.q (p.index i)) = b.s :=
  v.windows.cost _ (p.val i)

include c in
theorem weighted (i : Fin (v.m/10)) :
    logK k ^ 5 * h F z.d.support.toFinset (Cube.ReturnRow.J a.q (p.index i)) ≤ τ F :=
  (Nat.mul_le_mul_left _ (p.price i)).trans
    (c.thresholds.ret.large.unit_le.trans_eq c.global.tau.symm)

def row (i : Fin (v.m/10)) : Row G F z.d.support.toFinset b.s (logK k) :=
  Cube.ReturnRow.row a.r p.W (p.active i) (p.budget c (p.index_mem i)) (p.issue i)
    (p.weighted c i) (c.small.trans_eq c.global.tau.symm)
    (fun _ hx => (c.global.best _ hx).connectedOn) (p.leave _ (p.index_mem i))

theorem row_span (i : Fin (v.m/10)) :
    (p.row c i).J = Cube.ReturnRow.J a.q (p.index i) :=
  Cube.ReturnRow.row_span a.r p.W (p.active i) (p.budget c (p.index_mem i)) (p.issue i)
    (p.weighted c i) (c.small.trans_eq c.global.tau.symm)
    (fun _ hx => (c.global.best _ hx).connectedOn) (p.leave _ (p.index_mem i))

theorem base_eq (i : Fin (v.m/10)) :
    (p.row c i).base = z.t.p.getVert (p.index i) :=
  (Cube.Land.point_rev ((Cube.Fresh.mem_labels a.r.valid).mp (p.active i)).1).symm

theorem extended (i : Fin (v.m/10)) :
    h F z.d.support.toFinset (p.row c i).J ≤ unitCost k := by
  rw [p.row_span]
  exact p.price i

theorem contained (i : Fin (v.m/10)) :
    (p.row c i).C ∪ (p.row c i).J ⊆ a.r.area (p.index i) := by
  rw [p.row_span]
  exact union_subset (a.r.cell_area _) (Cube.ReturnRow.span_in _ _)

theorem apart (i l : Fin (v.m/10)) (ne : i ≠ l) :
    Disjoint (a.r.area (p.index i)) (a.r.area (p.index l)) :=
  a.r.apart (p.active i) (p.active l) (p.index.injective.ne ne)

theorem starts : Pairwise fun i l => Disjoint (p.row c i).J (p.row c l).J :=
  fun i l ne => (p.apart _ _ ne).mono (subset_union_right.trans (p.contained c i))
    (subset_union_right.trans (p.contained c l))

theorem cells : Pairwise fun i l =>
    Disjoint (p.row c i).C ((p.row c l).C ∪ (p.row c l).J) :=
  fun i l ne => (p.apart _ _ ne).mono (subset_union_left.trans (p.contained c i))
    (p.contained c l)

theorem free (i : Fin (v.m/10)) :
    Disjoint v.fr.reserve ((p.row c i).C ∪ (p.row c i).J) :=
  (disjoint_union_right.mp ((a.input c).safe a.r (p.active i))).1.symm.mono_right
    (p.contained c i)

theorem tails (i l : Fin (v.m/10)) :
    Disjoint (v.fr.tail (p.index l)) ((p.row c i).C ∪ (p.row c i).J) := by
  rw [v.tails]
  exact disjoint_empty_left _

def field (d : j+1 ≤ M) :
    Field G F z.d.support.toFinset (v.m/10) b.s (logK k) where
  row := p.row c
  pool := Cube.ReturnRow.pool a.r p.W
  miss := Disjoint.mono_left (Cube.ReturnRow.pool_sub _ _) z.miss.symm
  external := fun _ => Cube.ReturnRow.pool_off _ _ _
  sites := fun _ => filter_subset _ _
  starts := p.starts c
  cells := p.cells c
  returns := v.routes.back c.global c.thresholds.ret d (p.row c) p.index p.index.injective
    p.roots (p.base_eq c) (p.starts c) (p.free c) (p.tails c)
    (fun _ => by rw [v.tails]; exact disjoint_empty_left _) (Cube.ReturnRow.pool_sub _ _)

theorem level (d : j+1 ≤ M) :
    Cube.Level ξ k (v.m/10) b.s (p.field c d) where
  mlo := v.tenth.mlo
  mhi := (Nat.cast_le.mpr (Nat.div_le_self v.m 10)).trans v.mhi
  supply := c.supply
  small := c.small
  volume := fun i => (Nat.cast_le.mpr
    ((card_le_card (a.r.cell_area (p.index i))).trans
      (p.volume _ (p.index_mem i)))).trans (Nat.floor_le (by positivity))
  terminals := (p.pool c (p.field c d) rfl).2

end LargeTransversals.Upper.Poly.Screen.Pick

end

end

section

noncomputable section

/-! # One new common generation for all panels

The position embedding, the physical paths, and the registrations all
come from a single choice of one tenth of the starting labels. Reversal
is confined to reading the track. The next parent signatures keep the
original physical coordinates.
-/

namespace LargeTransversals.Upper.Poly.Screen.Pick

open Finset SimpleGraph Search Search.Schedule

variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : Set (Finset V)} {X : Finset V} {b : ArmParams} {z : Arms G F X 0 b}
    {ξ : ℝ} {k M j : ℕ} {u : Generation z ξ k M j} {v : Ready u}
    {a : Screen v} (p : a.Pick) (c : Cube.First.Context z ξ k M)

theorem spaced (i l : Fin (v.m/10)) (ne : i ≠ l) :
    z.d.length ≤ 2 * Nat.dist (p.index i) (p.index l) := by
  have h := v.room.spaced _ (p.roots i) _ (p.roots l) (p.index.injective.ne ne)
  omega

include c in
theorem occupied (i : Fin (v.m/10)) :
    let g := z.d.length/(100*b.scale)
    (Reserve.blocks z.t g (a.r.area (p.index i))).card ≤
      Cube.Number.cap ξ k g + 1 + (2*((z.d.length/b.scale)/g)+3) := by
  have bound := (v.windows.bounds _ (p.val i)).2.2
  have short : a.q.last (z.t.reverse.p.length-p.index i) -
      (z.t.reverse.p.length-p.index i) ≤ z.d.length/b.scale := by
    exact Nat.sub_le_iff_le_add'.mpr bound
  have h := a.r.blocks (p.active i) short (p.cap _ (p.index_mem i))
  rw [Reserve.blocks_reverse_card] at h
  dsimp only
  rw [← c.mesh_eq]
  exact h

theorem recorded (i : Fin (v.m/10)) (x : ℕ) (hx : x ≤ z.t.p.length)
    (exit : z.t.p.getVert x ∈ (p.row c i).exits)
    (outside : z.t.p.getVert x ∉ a.r.area (p.index i)) :
    ∃ W, Inherit.Registered z.t (Cube.Land.band a.q (p.index i))
      (a.r.area (p.index i) \ v.fr.tail (p.index i))
      x (allowance M z.d.length) W :=
  Land.actual_at (a.input c) a.r (v.ladder (Sim.Data.firstPanel k)) (Nat.succ_pos _) (p.active i) hx
    (Cube.ReturnRow.contact a.r p.W exit) outside

/-- The whole atlas remains available, including inactive groups.
The same physical records work for the next step in every panel. -/
def next (d : j+1 ≤ M) : Generation z ξ k M (j+1) where
  fr := v.fr
  atlas := v.atlas
  ladder := v.ladder
  zoned := v.zoned
  reliable := v.reliable
  rankCap := by
    intro y hy
    rw [v.rank]
    have bound := card_le_univ z.P
    rw [z.t.card] at bound
    exact (v.fr.valid y hy).trans ((Nat.le_of_succ_le bound).trans c.global.cube_order)
  cap := v.cap
  m := v.m/10
  rows := p.field c d
  pos := p.index
  band := Cube.Land.band a.q
  territory := a.r.area
  roots := p.roots
  base_eq := p.base_eq c
  cost := p.extended c
  within := p.contained c
  tail := p.tails c
  apart := p.spaced
  root := fun _ => rfl
  aligned := fun i => Cube.Land.band_direction a.r.valid (p.active i)
  length := fun i => Cube.Land.band_length a.r.valid (p.active i)
  narrow := fun i => (a.input c).width_le a.r.valid (p.active i)
  short := fun i => (a.input c).short a.r.valid (p.active i)
  held := fun i => Cube.Land.band_held a.r (p.active i)
  links := fun i => by rw [v.tails]; exact empty_subset _
  away := fun i => (a.input c).safe a.r (p.active i)
  separate := p.apart
  actual := p.recorded c
  level := p.level c d
  sparse := (p.pool c (p.field c d) rfl).1
  routes := v.routes
  closed := v.closed
  pinned := v.pinned
  miss := v.miss
  budget := v.tenth.budget
  few := v.tenth.few
  blocks := p.occupied c
  anchors := v.tenth.anchors

include p c in
theorem generation (d : j+1 ≤ M) :
    ∃ w : Generation z ξ k M (j+1), w.m = v.m/10 :=
  ⟨p.next c d,rfl⟩

include p c in
theorem grow (d : j+1 ≤ M) :
    ∃ w : Generation z ξ k M (j+1),
      (u.m : ℝ) * (k:ℝ)^(Cube.gain ξ/3) ≤ w.m :=
  ⟨p.next c d,v.growth_third⟩

end LargeTransversals.Upper.Poly.Screen.Pick

end

end

section

noncomputable section

/-! # The common search inside a prepared generation

The cycle, field, and panel system are fixed before any private
separator is selected. The resulting common search consumes all the
incidences needed for the next generation in one pass.
-/

namespace LargeTransversals.Upper.Poly

open Filter Finset SimpleGraph Search

/-- These bounds are uniform in the number of active groups and in
the generation, up to the indicated number of rounds. -/
structure BackScale (k : ℕ) : Prop where
  reg : Regular k
  first : Cube.First.Scale (slack k) k (rounds k)
  privateScale : Cube.Private.Scale (slack k) (100*η (slack k))
    (Cube.Private.multiplier (rounds k)) k
  mass : Cube.Bisect.MassScale (slack k) k
  id : Twin.Identifies k

theorem eventually_back : ∀ᶠ k : ℕ in atTop, BackScale k := by
  filter_upwards [eventually_regular,eventually_first,eventually_private,eventually_bisect,
    Twin.eventually_identifies identify] with k reg first lim mass ident
  exact ⟨reg,first,lim,mass,ident⟩

variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : Set (Finset V)} {X : Finset V} {b : ArmParams} {z : Arms G F X 0 b}
    {k j : ℕ} {u : Generation z (slack k) k (rounds k) j}

include u in
/-- Complete one renewal after the atlas and reservation have been
chosen. Earlier group histories are unchanged by the common search. -/
theorem Ready.finish (v : Ready u) (c : Cube.First.Context z (slack k) k (rounds k))
    (h : BackScale k) (depth : j+1 ≤ rounds k) :
    ∃ w : Generation z (slack k) k (rounds k) (j+1),
      (u.m : ℝ) * (k:ℝ)^(Cube.gain (slack k)/3) ≤ w.m := by
  obtain ⟨a⟩ := v.screen c depth h.privateScale h.reg.number_scale
  obtain ⟨p⟩ := a.pick_parallel h.reg h.id c h.mass depth le_rfl (a.controlled c depth)
  exact p.grow c depth

end LargeTransversals.Upper.Poly

end

end
