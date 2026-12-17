module

public import LPTLCT.Upper.Sectors.ConflictPart1
public import LPTLCT.Upper.Sectors.StagePart1

@[expose] public section

section

noncomputable section

/-! # Reading windows and stationary endpoints in the physical order -/

namespace LargeTransversals.Upper.Cube.ReturnWindows

open Finset SimpleGraph Search Search.Schedule

variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : Set (Finset V)} {X : Finset V} {b : ArmParams}
    {k s x y i : ℕ}
    {z : Arms G F X 0 b} {wall : Finset V} {labels fixed : Finset ℕ}
    (q : ReturnWindows z wall k labels s)

/-- Positions on the physical track of the reverse search's labels. -/
abbrev physical (z : Arms G F X 0 b) (labels : Finset ℕ) :=
  labels.image (fun i => z.t.p.length - i)

/-- Left endpoint of the extended start, indexed by its physical base. -/
def left (y : ℕ) : ℕ := z.t.p.length - q.last (z.t.p.length-y)

theorem left_eq (hi : i ∈ labels) :
    q.left (z.t.p.length-i) = z.t.p.length - q.last i := by
  rw [left,Nat.sub_sub_self (q.room.range _ hi)]

theorem left_lt (hy : y ∈ physical z labels) : q.left y < y := by
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hy
  rw [q.left_eq hi]
  obtain ⟨lo,up,_⟩ := q.bounds i hi
  omega

theorem left_gap (hx : x ∈ physical z labels) (hy : y ∈ physical z labels)
    (ord : x < y) : x < q.left y := by
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
  obtain ⟨l,hl,rfl⟩ := mem_image.mp hy
  rw [q.left_eq hl]
  have := q.disjoint hl hi (show l < i by omega)
  have := q.room.range _ hi
  omega

theorem span_eq (hi : i ∈ labels) :
    z.t.span (q.left (z.t.p.length-i)) (z.t.p.length-i) =
      z.t.reverse.span i (q.last i) := by
  have endLe : q.last i ≤ z.t.reverse.p.length := by
    rw [Reserve.reverse_length]
    exact (q.bounds i hi).2.1
  rw [q.left_eq hi]
  ext v
  rw [z.t.mem_span_iff (Nat.sub_le _ _),z.t.reverse.mem_span_iff endLe]
  refine and_congr_right fun hp => ?_
  rw [z.t.reverse_idx hp]
  have := z.t.idx_le hp
  have := q.room.range _ hi
  have := (q.bounds _ hi).2.1
  omega

theorem span_free (hy : y ∈ physical z labels) :
    Disjoint (z.t.span (q.left y) y) wall := by
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hy
  rw [q.span_eq hi]
  exact q.free _ hi

theorem avoids (hy : y ∈ physical z labels) (hx : z.t.p.getVert x ∈ wall) :
    x < q.left y ∨ y < x := by
  by_contra! between
  exact disjoint_left.mp (q.span_free hy)
    (z.t.mem_span.mpr ⟨x,between.1,between.2,rfl⟩) hx

theorem pins_bound (hi : i ∈ q.pins) : i ≤ z.t.p.length := by
  obtain ⟨u,hu,e⟩ := Grid.mem_pins.mp hi
  change i = u ∨ i = u+1 ∨ i = q.last u at e
  obtain ⟨lo,up,_⟩ := q.bounds u hu
  omega

theorem pins_left (hy : y ∈ physical z labels) :
    z.t.p.length - q.left y ∈ q.pins := by
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hy
  rw [q.left_eq hi,Nat.sub_sub_self (q.bounds i hi).2.1]
  exact q.pins_mem hi (by simp)

theorem pins_root (hy : y ∈ physical z labels) :
    z.t.p.length - y ∈ q.pins := by
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hy
  rw [Nat.sub_sub_self (q.room.range _ hi)]
  exact q.pins_mem hi (by simp)

theorem pins_port (hy : y ∈ physical z labels) :
    z.t.p.length - (y-1) ∈ q.pins := by
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hy
  have lo := q.bounds i hi
  rw [show z.t.p.length - (z.t.p.length-i-1) = i+1 by omega]
  exact q.pins_mem hi (by simp)

theorem physical_reversed {Y : Finset ℕ} (range : ∀ y ∈ Y, y ≤ z.t.p.length) :
    physical z (reversed z Y) = Y := GateSet.flip_back true range

end LargeTransversals.Upper.Cube.ReturnWindows

end

end

section

noncomputable section

/-! # From the simultaneous physical windows to the joint search

Each group uses the same endpoints, fixed coordinates and original
reservation. Only its private separator is chosen independently.
The group function is supplied in original coordinates.
-/

namespace LargeTransversals.Upper.Cube.ReturnWindows

open Finset SimpleGraph Search Search.Schedule

variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : Set (Finset V)} {X : Finset V} {b : ArmParams}
    {k s M j : ℕ} {ξ δ : ℝ}
    {z : Arms G F X 0 b} {wall : Finset V} {labels fixed : Finset ℕ}
    {fr : Inherit.Frame z.t} {group : ℕ → ℕ}

/-- Grouping in the coordinate system of the current search. -/
def groupAt (z : Arms G F X 0 b) (group : ℕ → ℕ) (i : ℕ) :=
  group (z.t.p.length-i)

variable (q : ReturnWindows z wall k labels s)

def joint (M : ℕ) (fixed : Finset ℕ) (group : ℕ → ℕ) (cut : ℕ → Finset V) :
    Joint.Data z.t.reverse where
  labels := labels
  group := groupAt z group
  cut := cut
  wall := wall
  fixed := fixed
  D := z.d.support.toFinset
  last := q.last
  g := mesh M z.d.length

theorem joint_groups (cut : ℕ → Finset V) :
    (q.joint M fixed group cut).groups = (physical z labels).image group := by
  rw [physical,image_image]
  rfl

/-- The reverse-track partition is shared by all private cuts. -/
theorem target (sealed : Reserve.Sealed z.t (mesh M z.d.length) wall) :
    ∀ x y, x ≤ z.t.p.length → y ≤ z.t.p.length →
      Grid.refined z.t.p.length (mesh M z.d.length) fixed x =
        Grid.refined z.t.p.length (mesh M z.d.length) fixed y →
      z.t.reverse.p.getVert x ∈ wall → z.t.reverse.p.getVert y ∈ wall := by
  intro x y hx hy eq hv
  apply sealed.reverse x y _ _ _ hv
  · rwa [Reserve.reverse_length]
  · rwa [Reserve.reverse_length]
  · rw [Reserve.reverse_length]
    exact (Grid.refined_parts eq).1

theorem tail_empty
    (L : Ladder z M (allowance M z.d.length) (j+1) fr group)
    {i : ℕ} (hi : i ∈ fr.roots) : fr.tail i = ∅ := by
  let l : Fin (j+1) := ⟨0,Nat.succ_pos _⟩
  have e : L.frame l.val = fr := L.top
  have mem : i ∈ (L.frame l.val).roots := by rw [e]; exact hi
  rw [← e]
  exact (L.layer l).terminal _ mem

/-- Keep both the raw mesh-sensitive estimate and the uniform power
bound for every private cut. -/
theorem private_cuts (t : ReturnScale ξ k M) (std : Standard k (scale M) b)
    (gl : Global G F z.d.support.toFinset X ξ k)
    (lim : Private.Scale ξ δ (Private.multiplier M) k)
    (L : Ladder z M (allowance M z.d.length) (j+1) fr group)
    (depth : j+1 ≤ M)
    (sub : physical z labels ⊆ fr.roots) (old : fr.reserve ⊆ wall)
    (sealed : Reserve.Sealed z.t (mesh M z.d.length) wall)
    (pins : q.pins ⊆ fixed)
    (few : (fixed.card:ℝ) ≤ (k:ℝ)^(2-ξ+δ/2)) :
    ∃ cut : ℕ → Finset V, ∀ a : ℕ,
      (cut a).card ≤ ⌊(k:ℝ)^(2-ξ+δ)⌋₊ ∧
      (cut a).card ≤ Private.Input.amount (Fintype.card V) (mesh M z.d.length)
        labels.card fixed.card (Form.factor (bits k) 1) ∧
      Disjoint (cut a) ((wall ∪ fixed.image z.t.reverse.p.getVert) ∪ z.d.support.toFinset) ∧
      (∀ i ∈ labels, groupAt z group i = a →
        Disjoint (cut a) (z.t.reverse.span (i+1) (q.last i))) ∧
      (∀ i ∈ labels, groupAt z group i = a → ∀ l ∈ labels, groupAt z group l = a →
        ∀ u ∈ z.t.reverse.span (i+1) (q.last i),
        ∀ v ∈ z.t.reverse.span (l+1) (q.last l), ∀ p : G.Walk u v,
        Disjoint p.support.toFinset
          (((wall ∪ fixed.image z.t.reverse.p.getVert) ∪ z.d.support.toFinset) ∪ cut a) →
        i = l) := by
  let Y (a : ℕ) := labels.filter (fun i => groupAt z group i = a)
  have roots (a : ℕ) : ∀ i ∈ Y a, z.t.p.length-i ∈ (groupFrame fr group a).roots := by
    intro i hi
    obtain ⟨hi,eq⟩ := mem_filter.mp hi
    exact mem_groupFrame.mpr ⟨sub (mem_image_of_mem _ hi),eq⟩
  have tails (a : ℕ) : ∀ i ∈ Y a, (groupFrame fr group a).tail (z.t.p.length-i) ⊆ wall := by
    intro i hi
    change fr.tail (z.t.p.length-i) ⊆ wall
    rw [tail_empty L (mem_groupFrame.mp (roots a i hi)).1]
    exact empty_subset _
  let P (a : ℕ) := q.toPrivate t std gl (groupFrame fr group a)
    (L.realization depth a) (Y a) fixed wall (filter_subset _ _) (roots a)
    old old (tails a) (target sealed) pins
  choose cut result sizes using fun a => (P a).small_separator lim std gl.order rfl
    (by change 3*logK k ≤ 4*logK k; omega) few
  refine ⟨cut,fun a => ⟨sizes a,?_,(result a).fresh,?_,?_⟩⟩
  · refine (result a).small.trans ?_
    change Private.Input.amount _ _ (Y a).card _ _ ≤ _
    have h : (Y a).card ≤ labels.card := card_filter_le _ _
    unfold Private.Input.amount
    exact Nat.add_le_add_right (Nat.mul_le_mul_left _
      (Nat.mul_le_mul_right _ (Nat.add_le_add_right h _))) _
  · intro i hi eq
    exact (result a).keeps i (mem_filter.mpr ⟨hi,eq⟩)
  · intro i hi ei l hl el
    exact (result a).apart i (mem_filter.mpr ⟨hi,ei⟩) l (mem_filter.mpr ⟨hl,el⟩)

/-- Complete input to the simultaneous search, before cross-group
pruning. The inequalities on individual cuts remain available. -/
theorem joint_paid (t : ReturnScale ξ k M) (std : Standard k (scale M) b)
    (gl : Global G F z.d.support.toFinset X ξ k)
    (lim : Private.Scale ξ δ (Private.multiplier M) k)
    (L : Ladder z M (allowance M z.d.length) (j+1) fr group)
    (depth : j+1 ≤ M)
    (sub : physical z labels ⊆ fr.roots) (old : fr.reserve ⊆ wall)
    (sealed : Reserve.Sealed z.t (mesh M z.d.length) wall)
    (pins : q.pins ⊆ fixed) (range : ∀ i ∈ fixed, i ≤ z.t.p.length)
    (few : (fixed.card:ℝ) ≤ (k:ℝ)^(2-ξ+δ/2)) :
    ∃ cut : ℕ → Finset V, (q.joint M fixed group cut).Valid ∧
      (∀ a, (cut a).card ≤ ⌊(k:ℝ)^(2-ξ+δ)⌋₊) ∧
      (∀ a, Disjoint (cut a) (q.joint M fixed group cut).H) ∧
      (∀ i ∈ labels, Disjoint (cut (groupAt z group i)) ((q.joint M fixed group cut).I i)) ∧
      ∀ a, (cut a).card ≤ Private.Input.amount (Fintype.card V) (mesh M z.d.length)
        labels.card fixed.card (Form.factor (bits k) 1) := by
  obtain ⟨cut,ok⟩ := q.private_cuts t std gl lim L depth sub old sealed pins few
  refine ⟨cut,?_,fun a => (ok a).1,fun a => (ok a).2.2.1,
    fun i hi => (ok _).2.2.2.1 i hi rfl,fun a => (ok a).2.1⟩
  refine ⟨t.mesh z std,z.miss.symm,?_,?_,?_,fun _ hi _ hl => q.disjoint hi hl,
    fun _ hi => (q.pins_mem hi).trans pins,?_⟩
  · intro i hi
    rw [Reserve.reverse_length]
    exact range i hi
  · intro x y hx hy eq
    change Grid.refined z.t.reverse.p.length (mesh M z.d.length) fixed x =
      Grid.refined z.t.reverse.p.length (mesh M z.d.length) fixed y at eq
    rw [Reserve.reverse_length] at hx hy eq
    exact target sealed x y hx hy eq
  · intro i hi
    rw [Reserve.reverse_length]
    exact ⟨(q.bounds i hi).1,(q.bounds i hi).2.1⟩
  · intro i hi l hl same
    exact (ok _).2.2.2.2 i hi rfl l hl same.symm

/-- The version with just the numerical power bound. -/
theorem joint_exists (t : ReturnScale ξ k M) (std : Standard k (scale M) b)
    (gl : Global G F z.d.support.toFinset X ξ k)
    (lim : Private.Scale ξ δ (Private.multiplier M) k)
    (L : Ladder z M (allowance M z.d.length) (j+1) fr group)
    (depth : j+1 ≤ M)
    (sub : physical z labels ⊆ fr.roots) (old : fr.reserve ⊆ wall)
    (sealed : Reserve.Sealed z.t (mesh M z.d.length) wall)
    (pins : q.pins ⊆ fixed) (range : ∀ i ∈ fixed, i ≤ z.t.p.length)
    (few : (fixed.card:ℝ) ≤ (k:ℝ)^(2-ξ+δ/2)) :
    ∃ cut : ℕ → Finset V, (q.joint M fixed group cut).Valid ∧
      (∀ a, (cut a).card ≤ ⌊(k:ℝ)^(2-ξ+δ)⌋₊) ∧
      (∀ a, Disjoint (cut a) (q.joint M fixed group cut).H) ∧
      ∀ i ∈ labels, Disjoint (cut (groupAt z group i)) ((q.joint M fixed group cut).I i) := by
  obtain ⟨cut,valid,small,fresh,keeps,_⟩ :=
    q.joint_paid t std gl lim L depth sub old sealed pins range few
  exact ⟨cut,valid,small,fresh,keeps⟩

end LargeTransversals.Upper.Cube.ReturnWindows

end

end

section

noncomputable section

/-! # Using the individual frame again at contacts of one group -/

namespace LargeTransversals.Upper.Cube.ReturnWindows

open Finset SimpleGraph Search Search.Schedule

variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : Set (Finset V)} {X : Finset V} {b : ArmParams}
    {k s M j : ℕ} {ξ δ : ℝ}
    {z : Arms G F X 0 b} {wall : Finset V} {labels fixed : Finset ℕ}
    {fr : Inherit.Frame z.t} {group : ℕ → ℕ}
    (q : ReturnWindows z wall k labels s)

/-- The identical private search can be used for a later test of any
two labels of one group, without changing either time or geometry. -/
theorem same (t : ReturnScale ξ k M) (std : Standard k (scale M) b)
    (gl : Global G F z.d.support.toFinset X ξ k)
    (L : Ladder z M (allowance M z.d.length) (j+1) fr group)
    (depth : j+1 ≤ M)
    (sub : physical z labels ⊆ fr.roots) (old : fr.reserve ⊆ wall)
    (sealed : Reserve.Sealed z.t (mesh M z.d.length) wall)
    (pins : q.pins ⊆ fixed) (cut : ℕ → Finset V) :
    Conflict.Same z M (allowance M z.d.length) (j+1) (q.joint M fixed group cut) := by
  intro i hi l hl eq
  let a := groupAt z group i
  let Y := labels.filter (fun x => groupAt z group x = a)
  have roots : ∀ x ∈ Y, z.t.p.length-x ∈ (groupFrame fr group a).roots := by
    intro x hx
    obtain ⟨hx,h⟩ := mem_filter.mp hx
    exact mem_groupFrame.mpr ⟨sub (mem_image_of_mem _ hx),h⟩
  have empty : ∀ x ∈ Y, (groupFrame fr group a).tail (z.t.p.length-x) = ∅ :=
    fun x hx => tail_empty L (mem_groupFrame.mp (roots x hx)).1
  have tails : ∀ x ∈ Y, (groupFrame fr group a).tail (z.t.p.length-x) ⊆ wall :=
    fun x hx => (empty x hx).le.trans (empty_subset _)
  let r := q.toPrivate t std gl (groupFrame fr group a) (L.realization depth a)
    Y fixed wall (filter_subset _ _) roots old old tails (target sealed) pins
  have iy : i ∈ Y := mem_filter.mpr ⟨hi,rfl⟩
  have ly : l ∈ Y := mem_filter.mpr ⟨hl,eq.symm⟩
  exact ⟨r,iy,ly,rfl,le_rfl,le_rfl,rfl,rfl,empty _ iy,empty _ ly⟩

theorem total (cut : ℕ → Finset V) {amount : ℕ} (each : ∀ a, (cut a).card ≤ amount) :
    (q.joint M fixed group cut).total ≤ ((physical z labels).image group).card * amount := by
  rw [Joint.Data.total, q.joint_groups]
  refine (sum_le_sum (fun a _ => each a)).trans ?_
  rw [sum_const,smul_eq_mul]

theorem total_real (cut : ℕ → Finset V)
    (each : ∀ a, (cut a).card ≤ ⌊(k:ℝ)^(2-ξ+δ)⌋₊) :
    ((q.joint M fixed group cut).total : ℝ) ≤
      ((physical z labels).image group).card * (k:ℝ)^(2-ξ+δ) := by
  have h := Nat.cast_le (α := ℝ) |>.mpr (q.total (M := M) (fixed := fixed) (group := group) cut each)
  rw [Nat.cast_mul] at h
  exact h.trans (mul_le_mul_of_nonneg_left (Nat.floor_le (by positivity)) (Nat.cast_nonneg _))

end LargeTransversals.Upper.Cube.ReturnWindows

end

end

section

noncomputable section

/-! # Paying for retirement, waiting and region size at the first step

Retirement is charged after multiplication by the physical mesh. This
preserves the dependence on the marked cycle length even for long cycles.
-/

namespace LargeTransversals.Upper.Cube.First.Context

open Finset SimpleGraph Filter Search Search.Schedule Real

variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : Set (Finset V)} {X : Finset V} {b : ArmParams}
    {k M : ℕ} {ξ : ℝ} {z : Arms G F X 0 b}
    (u : Context z ξ k M)

local notation "g" => mesh M z.d.length
local notation "r" => rates z ξ k g
local notation "μ" => ClockBill.margin ξ

include u

theorem factor : ((r).factor : ℝ) ≤ (k : ℝ)^μ :=
  (show ((Form.factor (bits k) 1 : ℕ):ℝ) ≤ (logK k : ℝ)^Form.exponent by
    exact_mod_cast u.thresholds.factor).trans u.thresholds.clock.large.factor

theorem logs : ((r).log : ℝ) ≤ (k : ℝ)^μ :=
  u.thresholds.clock.large.logs _ u.global.cube_order

theorem start_load : g * ((r).m+(r).blocks) ≤ 10 * Fintype.card V := by
  have N : z.t.p.length ≤ Fintype.card V := by
    have := card_le_univ z.P
    rw [z.t.card] at this
    omega
  have div := (Nat.mul_div_le z.t.p.length g).trans N
  have qa : g * b.q ≤ Fintype.card V := by rw [Nat.mul_comm]; exact u.qmesh
  have one : g ≤ Fintype.card V :=
    (Nat.le_mul_of_pos_right g (by have := u.six; omega : 0 < b.q)).trans qa
  change g * (b.q+(2*(z.t.p.length/g)+1+6*b.q)) ≤ _
  linarith only [qa,one,div]

theorem schedule_load :
    ((g : ℕ):ℝ)*(r).occupied ≤ (k : ℝ)^(3-ξ+2*μ) := by
  have g0 := u.thresholds.clock.large
  have bound : ((g : ℕ):ℝ)*(((r).m+(r).blocks:ℕ):ℝ) ≤ 10*(Fintype.card V : ℝ) := by
    exact_mod_cast u.start_load
  have size : 10*(Fintype.card V : ℝ) ≤ (k : ℝ)^(3-ξ+μ) :=
    (mul_le_mul_of_nonneg_left u.global.order (by norm_num : (0 : ℝ) ≤ 10)).trans
      (g0.jump (by norm_num) le_rfl)
  unfold Count.Rates.occupied Count.Rates.first
  rw [Nat.cast_mul,← mul_assoc]
  exact (g0.prod (by positivity) (Nat.cast_nonneg _) (bound.trans size) u.factor).trans
    (g0.mono (by linarith))

theorem occupied :
    ((r).occupied:ℝ) ≤ (k : ℝ)^(2-ξ+3*μ) := by
  have g0 := u.thresholds.clock.large
  have prod : (k : ℝ) ≤ (k : ℝ)^μ * (g : ℝ) := by
    have h := (u.thresholds.ret.time z u.standard).trans
      (Nat.mul_le_mul_right _ u.thresholds.ret.large.log)
    have le : (k : ℝ) ≤ (logK k : ℝ) * (g : ℝ) := by exact_mod_cast h
    have L : (logK k : ℝ) ≤ (k : ℝ)^μ :=
      g0.logs _ (Nat.le_self_pow (by decide) _)
    exact le.trans (mul_le_mul_of_nonneg_right L (Nat.cast_nonneg _))
  apply le_of_mul_le_mul_left _ g0.kpos
  calc
    _ ≤ (k : ℝ)^μ * g * (r).occupied :=
      mul_le_mul_of_nonneg_right prod (Nat.cast_nonneg _)
    _ ≤ (k : ℝ)^μ * (k : ℝ)^(3-ξ+2*μ) := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left u.schedule_load (by positivity)
    _ = _ := by
      rw [← rpow_add g0.kpos,show μ+(3-ξ+2*μ) = 1+(2-ξ+3*μ) by ring,
          rpow_add g0.kpos 1,rpow_one]

theorem retire : 6*(r).occupied ≤ ((r).Z + 1)*(r).m := by
  have g0 := u.thresholds.clock.large
  have hZ : (k : ℝ)^(2-ξ+1000*η ξ) ≤ (g : ℝ)*((r).Z : ℝ) := by
    rw [mul_comm (g : ℝ)]
    exact (div_le_iff₀ (Nat.cast_pos.mpr u.positive)).mp (Nat.le_ceil _)
  have prod := g0.prod_lower hZ u.rows_lower
  have need : 6*((g : ℝ)*(r).occupied) ≤ (g : ℝ)*(r).Z*b.q := by
    refine (mul_le_mul_of_nonneg_left u.schedule_load (by norm_num : (0:ℝ) ≤ 6)).trans ?_
    exact (g0.jump (by norm_num) (by unfold ClockBill.margin; linarith only [g0.eta_pos])).trans prod
  rw [mul_left_comm 6,mul_assoc _ _ (b.q : ℝ)] at need
  have raw : 6*(r).occupied ≤ (r).Z*b.q :=
    by exact_mod_cast (le_of_mul_le_mul_left need (Nat.cast_pos.mpr u.positive))
  exact raw.trans (Nat.mul_le_mul_right _ (Nat.le_succ _))

theorem bulky : 6*(r).n ≤ (volume ξ k + 1)*(r).m := by
  have g0 := u.thresholds.clock.large
  have cap : (k : ℝ)^(2-ξ+gain ξ) ≤ (volume ξ k : ℝ)+1 :=
    (Nat.lt_floor_add_one _).le
  have bound : 6*(Fintype.card V : ℝ) ≤ ((volume ξ k : ℝ)+1)*b.q := by
    refine (mul_le_mul_of_nonneg_left u.global.order (by norm_num : (0:ℝ) ≤ 6)).trans ?_
    exact (g0.jump (by norm_num) (by unfold ClockBill.margin η gain; linarith only [g0.pos])).trans
      (g0.prod_lower cap u.rows_lower)
  change 6*Fintype.card V ≤ (volume ξ k+1)*b.q
  exact_mod_cast bound

theorem clearance : 100000*(((r).occupied + (r).obstacles)*(r).log^2) ≤ (r).m * b.s := by
  have g0 := u.thresholds.clock.large
  have plog : ((r).log:ℝ)^2 ≤ (k:ℝ)^(μ+μ) := by
    rw [pow_two]
    exact g0.prod (Nat.cast_nonneg _) (Nat.cast_nonneg _) u.logs u.logs
  have prod := g0.prod (Nat.cast_nonneg _) (by positivity) u.occupied plog
  have bound : 100000*(((r).occupied:ℝ)*((r).log:ℝ)^2) ≤ (b.q:ℝ)*b.s := by
    refine (mul_le_mul_of_nonneg_left prod (by norm_num : (0:ℝ) ≤ 100000)).trans ?_
    exact (g0.jump (by norm_num) (by unfold ClockBill.margin η; linarith only [g0.pos])).trans
      (g0.prod_lower u.rows_lower u.supply)
  rw [show (r).obstacles = 0 from rfl,add_zero]
  change _ ≤ b.q*b.s
  exact_mod_cast bound

theorem front : 10000*((r).log*(r).n) ≤ (r).T*((r).m*b.s) := by
  have g0 := u.thresholds.clock.large
  have small : (k:ℝ) ≤ (k:ℝ)^μ * (g:ℝ) := by
    have tm := (u.thresholds.ret.time z u.standard).trans
      (Nat.mul_le_mul_right _ u.thresholds.ret.large.log)
    have le : (k:ℝ) ≤ (logK k:ℝ) * (g:ℝ) := by exact_mod_cast tm
    exact le.trans (mul_le_mul_of_nonneg_right
      (g0.logs k (Nat.le_self_pow (by decide) _)) (Nat.cast_nonneg _))
  have lower : (k:ℝ)^(1-μ) ≤ (g:ℝ) := by
    apply le_of_mul_le_mul_left _ (rpow_pos_of_pos g0.kpos μ)
    rw [← rpow_add g0.kpos, add_sub_cancel,rpow_one]
    exact small
  have demand := g0.prod (Nat.cast_nonneg _) (Nat.cast_nonneg _) u.logs u.global.order
  have supply := g0.prod_lower lower (g0.prod_lower u.rows_lower u.supply)
  have bound : 10000*(((r).log:ℝ)*Fintype.card V) ≤ (g:ℝ)*((b.q:ℝ)*b.s) := by
    refine (mul_le_mul_of_nonneg_left demand (by norm_num : (0:ℝ) ≤ 10000)).trans ?_
    exact (g0.jump (by norm_num) (by unfold ClockBill.margin η; linarith only [g0.pos])).trans supply
  change 10000*((r).log*Fintype.card V) ≤ g*(b.q*b.s)
  exact_mod_cast bound

theorem room : ClockBill.Room r b.s (volume ξ k) where
  time := u.positive
  rows := u.six
  retire := u.retire
  bulky := u.bulky
  ban := by
    have h := (Nat.le_div_iff_mul_le (by decide : 0 < 1000)).mp
      (Initial.exclusions u.standard u.thresholds.clock)
    rw [Nat.mul_comm] at h
    exact h
  prefixes := ClockBill.prefix_le u.thresholds.clock.large.loglo u.thresholds.factor
    (Nat.zero_le _) (by
      change 1*logK k^(3*Form.exponent+3) ≤ b.s
      rw [one_mul]
      exact Initial.prefix_cost u.standard u.thresholds.clock)
  walls := by
    have g0 := u.thresholds.clock.large
    have le : (4000:ℝ) ≤ b.s := by
      refine le_trans (le_trans (by norm_num : (4000:ℝ) ≤ 1000000) g0.fixed) ?_
      exact (g0.mono (by unfold ClockBill.margin η; linarith only [g0.small])).trans u.supply
    have cap : 4000 ≤ b.s := by exact_mod_cast le
    change 1000 * (4*b.q) ≤ b.q*b.s
    exact le_trans (by ring_nf; exact le_rfl : 1000*(4*b.q) ≤ b.q*4000) (Nat.mul_le_mul_left _ cap)
  clearance := u.clearance
  front := u.front

end LargeTransversals.Upper.Cube.First.Context

end

end

section

noncomputable section

/-! # Terminal count and basic-block sparsity of the first search -/

namespace LargeTransversals.Upper.Cube.First.Context

open Finset SimpleGraph Search Search.Schedule Real

variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : Set (Finset V)} {X : Finset V} {b : ArmParams}
    {k M : ℕ} {ξ : ℝ} {z : Arms G F X 0 b}
    (u : Context z ξ k M)

local notation "g" => mesh M z.d.length
local notation "r" => rates z ξ k g
local notation "μ" => ClockBill.margin ξ
local notation "A" => Initial.data z g (limit ξ k g) g

include u

theorem terminal_bound : (((r).singles + (r).first (r).blocks : ℕ):ℝ) ≤
    (k:ℝ)^(2-ξ+η ξ) := by
  have c := u.thresholds.clock.large
  let a := 2-ξ+3*μ
  have size : (b.q:ℝ) ≤ (k:ℝ)^a := by
    refine (Nat.cast_le.mpr u.qle).trans ?_
    exact (rpow_one _).symm.le.trans (c.mono (by
      unfold a ClockBill.margin η; linarith only [c.small]))
  have single : ((r).singles : ℝ) ≤ 3*(k:ℝ)^a := by
    change ((3*b.q:ℕ):ℝ) ≤ _
    rw [Nat.cast_mul,Nat.cast_ofNat]
    exact mul_le_mul_of_nonneg_left size (by norm_num)
  rw [Nat.cast_add]
  have bound : ((r).singles:ℝ) + (r).first (r).blocks ≤ 4*(k:ℝ)^a := by
    change ((r).singles:ℝ) + (r).occupied ≤ _
    have h : ((r).occupied:ℝ) ≤ (k:ℝ)^a := u.occupied
    linarith only [single,h]
  exact bound.trans (c.jump (by norm_num) (by
    unfold a ClockBill.margin; linarith only [c.eta_pos]))

theorem sparse_num {n W : ℕ}
    (charge : n ≤ 3*b.q + (b.q + (W+2*(3*b.q)))*(r).factor) :
    (n:ℝ) ≤ W*(k:ℝ)^(η ξ/100) + ((b.q/3:ℕ):ℝ)*(k:ℝ)^(gain ξ/2) := by
  have c := u.thresholds.clock.large
  have fac := u.factor
  have ge := one_le_rpow c.base c.margin_pos.le
  have paid : 60*(k:ℝ)^μ ≤ (k:ℝ)^(gain ξ/2) :=
    c.jump (by norm_num) (by unfold ClockBill.margin η gain; linarith only [c.pos])
  have coeff : ((r).factor:ℝ) ≤ (k:ℝ)^(η ξ/100) :=
    fac.trans (c.mono (by unfold ClockBill.margin; linarith only [c.eta_pos]))
  have le : (b.q:ℝ) ≤ 6*((b.q/3:ℕ):ℝ) := by
    exact_mod_cast (by have := u.six; omega : b.q ≤ 6 * (b.q/3))
  have base : (n:ℝ) ≤ 3*b.q + ((b.q:ℝ) + (W+2*(3*(b.q:ℝ))))*(r).factor := by
    exact_mod_cast charge
  have c1 := mul_le_mul_of_nonneg_left coeff (Nat.cast_nonneg W)
  have c2 := mul_le_mul_of_nonneg_left fac (Nat.cast_nonneg b.q)
  have c3 := mul_le_mul_of_nonneg_left ge (Nat.cast_nonneg b.q)
  have c4 := mul_le_mul_of_nonneg_right le (rpow_nonneg (Nat.cast_nonneg k) μ)
  have c5 := mul_le_mul_of_nonneg_left paid (Nat.cast_nonneg (b.q/3))
  linarith only [base,c1,c2,c3,c4,c5]

variable {U : Grow.State (Initial.data z (mesh M z.d.length)
    (limit ξ k (mesh M z.d.length)) (mesh M z.d.length)).cfg}
    {R : Field G F z.d.support.toFinset (b.q/3) b.s (logK k)}

theorem sparse (sol : Count.Solution U F r (b.q/3) (b.s/10) (volume ξ k))
    (eq : R.pool = sol.pool.image z.t.p.getVert) :
    PoolBound z R (z.d.length/(100*b.scale)) ξ := by
  rw [← u.mesh_eq]
  have fit := Initial.fits z g r (funds z ξ k g)
  have incl : R.pool ⊆ sol.pool.image z.t.p.getVert := by rw [eq]
  refine ⟨(Slice.subpool sol incl).2,fun Y sub => ?_⟩
  have h := Slice.sparse sol (sub.trans incl)
  have ref : ((Y.image z.t.idx).image (A).cfg.block).card ≤
      ((Y.image z.t.idx).image (Grid.basic z.t.p.length g)).card + 2*(3*b.q) :=
    (Grid.refined_card _ _ (A).stations _).trans
      (Nat.add_le_add_left (Nat.mul_le_mul_left _ fit.singles) _)
  exact u.sparse_num (h.trans (Nat.add_le_add_left
    (Nat.mul_le_mul_right _ (Nat.add_le_add_left ref _)) _))

theorem level (sol : Count.Solution U F r (b.q/3) (b.s/10) (volume ξ k))
    (eq : R.pool = sol.pool.image z.t.p.getVert)
    (size : ∀ i, (R.row i).C.card ≤ volume ξ k) : Cube.Level ξ k (b.q/3) b.s R := by
  refine ⟨u.lower,u.upper,u.supply,u.small,fun i => ?_,?_⟩
  · exact (Nat.cast_le.mpr (size i)).trans (Nat.floor_le (by positivity))
  · rw [eq]
    have fit := Initial.fits z g r (funds z ξ k g)
    have ok := Initial.valid z g (limit ξ k g) g (by
      rw [u.standard.depth]
      exact le_trans (by decide) (large_scale M)) u.positive
    exact (Nat.cast_le.mpr (card_image_le.trans (Slice.pool_size sol (ok.budget fit)))).trans
      u.terminal_bound

end LargeTransversals.Upper.Cube.First.Context

end

end

section

noncomputable section

/-! # The initial generation

The actual time-slice rows and the histories used for subsequent cuts
are indexed by exactly the same original roots. The complete initial
linkage is available during the search, although only later sampled
links need to be reserved in the next generation.
-/

namespace LargeTransversals.Upper.Cube.First

open Finset SimpleGraph Search Search.Schedule

variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : Set (Finset V)} {X : Finset V} {b : ArmParams}
    {k M : ℕ} {ξ : ℝ} {z : Arms G F X 0 b}

/-- A complete physical field and the matching record data. -/
structure Result (z : Arms G F X 0 b) (ξ : ℝ) (k M : ℕ) where
  view : Reserve.Scene z.t (Inherit.Frame.initial z) (b.q/3)
    (mesh M z.d.length) z.d.length (allowance M z.d.length) (window M z.d.length)
  cycle : view.C.D = z.d.support.toFinset
  initial : view.rev = false
  order : StrictMono view.pos
  clock : view.C.T = mesh M z.d.length
  retirement : view.C.Z = limit ξ k (mesh M z.d.length)
  rows : Field G F z.d.support.toFinset (b.q/3) b.s (logK k)
  level : Cube.Level ξ k (b.q/3) b.s rows
  time : ℕ
  attached : Reserve.Attached view rows.row time (unitCost k)
  sparse : PoolBound z rows (z.d.length/(100*b.scale)) ξ
  routes : Routes z (Inherit.Frame.initial z) k 0

namespace Context

variable (u : Context z ξ k M)
include u

theorem initial : Nonempty (Result z ξ k M) := by
  let g := mesh M z.d.length
  let r := rates z ξ k g
  have scale_ok : 50 ≤ b.scale := by
    rw [u.standard.depth]
    exact le_trans (by decide) (large_scale M)
  have width : z.d.length/b.scale ≤ window M z.d.length := by
    rw [u.standard.depth]
    exact le_rfl
  have cap : window M z.d.length ≤ allowance M z.d.length := by
    unfold allowance
    omega
  have prep := Initial.prepare z g (limit ξ k g) g (allowance M z.d.length) (bits k)
    scale_ok u.positive u.limit_ok u.cover (Global.track_bound z u.global)
  have st := prep.start (by omega) width cap
  have ratesFit : r.Fits (b.q/3) (b.s/10) (volume ξ k) := u.room.fits
  obtain ⟨U,safe,⟨sol⟩⟩ := prep.search (r := r) u.global.intersect (funds z ξ k g)
    ratesFit le_rfl u.gain_ok
  obtain ⟨A,sub,num⟩ := Finset.exists_subset_card_eq sol.enough
  let pos : Fin (b.q/3) ↪ ℕ := (A.orderEmbOfFin num).toEmbedding
  have kept : ∀ i, pos i ∈ sol.keep := fun i => sub (A.orderEmbOfFin_mem num i)
  have roots := Initial.scene_roots sol pos kept
  let view := st.scene safe sol pos kept roots
  have tiny : 10*(b.s/10) ≤ b.s := Nat.mul_div_le _ _
  have small : logK k * (b.s/10) ≤ τ F :=
    ((Nat.mul_le_mul_left _ (Nat.div_le_self _ _)).trans u.small).trans_eq u.global.tau.symm
  have conn : ∀ Y ∈ F, ConnectedOn G Y := fun _ h => (u.global.best _ h).connectedOn
  have price : ∀ i ∈ (Initial.data z g r.Z g).labels,
      h F z.d.support.toFinset (z.t.span i (Initial.win z i).hi) ≤ unitCost k :=
    fun _ hi => (prep.spanCost _ hi).trans
      (u.thresholds.ret.start_cost u.standard u.fit.positive)
  have cost : logK k ^ 5 * unitCost k ≤ τ F :=
    u.thresholds.ret.large.unit_le.trans_eq u.global.tau.symm
  let pick := st.valid.pick st.pre safe sol pos kept tiny small conn prep.issue price cost
  have attached : Reserve.Attached view pick.rows sol.time (unitCost k) :=
    st.attach safe sol pos kept roots tiny small conn prep.issue price cost
  have routes := Routes.initial z u.standard
  have back : BackReturns pick.rows (sol.pool.image z.t.p.getVert) :=
    FrameRoutes.returns routes view pick.rows attached.base_eq attached.kept pick.apart
      (fun _ hv => by obtain ⟨i,_,rfl⟩ := mem_image.mp hv; exact z.t.mem i)
      (u.thresholds.ret.charge u.global (Nat.zero_le _)) (Nat.succ_pos _)
  let R := pick.build back
  have level : Cube.Level ξ k (b.q/3) b.s R :=
    u.level sol rfl (fun i => sol.size _ (kept i))
  have sparse : PoolBound z R (z.d.length/(100*b.scale)) ξ := u.sparse sol rfl
  exact ⟨⟨view,rfl,rfl,(A.orderEmbOfFin num).strictMono,rfl,rfl,
    R,level,sol.time,attached,sparse,routes⟩⟩

end Context

end LargeTransversals.Upper.Cube.First

end

end

section

noncomputable section

/-! # Transport the initial physical search into the common generation type -/

namespace LargeTransversals.Upper.Cube.First

open Finset SimpleGraph Search Search.Schedule

variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : Set (Finset V)} {X : Finset V} {b : ArmParams}
    {k M : ℕ} {ξ : ℝ} {z : Arms G F X 0 b}

namespace Result

variable (r : Result z ξ k M)

/-- The record can be registered at any exit off this one territory.
No assumption on the remainder of the coarser reserved block is needed. -/
theorem registered (i : Fin (b.q/3)) (y : ℕ) (hy : y ≤ z.t.p.length)
    (exit : z.t.p.getVert y ∈ (r.rows.row i).exits)
    (free : z.t.p.getVert y ∉ r.view.territory (r.view.pos i)) :
    ∃ W, Inherit.Registered z.t (r.view.band (r.view.pos i))
      (r.view.territory (r.view.pos i) \ (Inherit.Frame.initial z).tail (r.view.pos i))
      y (allowance M z.d.length) W := by
  obtain ⟨_,early,contact⟩ := r.attached.at_index i y hy exit
  have ne : r.view.flip y ≠ (r.view.W (r.view.label i)).lo := by
    intro eq
    have hit : z.t.p.getVert y ∈ r.view.t.span (r.view.label i) (r.view.W (r.view.label i)).hi := by
      refine r.view.t.mem_span.mpr ⟨r.view.flip y,?_,?_,?_⟩
      · rw [eq]
        exact (r.view.order_at i).1.le
      · rw [eq]
        exact (r.view.order_at i).2.1
      · rw [r.view.get,r.view.flip_twice hy]
    rw [r.view.territory_pos] at free
    exact free (r.view.current i (Count.area_of_start hit))
  obtain ⟨W,ok⟩ := Count.contact_registered r.view.core r.view.safe.toRecorded r.view.track
    contact early ne (r.view.timed i)
  change Inherit.Registered z.t _ _ (r.view.flip (r.view.flip y)) _ W at ok
  rw [r.view.flip_twice hy] at ok
  rw [r.view.band_pos,r.view.territory_pos]
  exact ⟨W,ok.mono (r.view.without_tail i)⟩

/-- The initial group is unique. Its rank on the cycle is inherited
from the initial frame, independently of the order on the track. -/
def generation (u : Context z ξ k M) : Cube.Generation z ξ k M 0 where
  fr := Inherit.Frame.initial z
  group := fun _ => 0
  ladder := Ladder.initial _ _ _ _
  m := b.q/3
  rows := r.rows
  pos := ⟨r.view.pos,r.view.pos_injective⟩
  band := r.view.band
  territory := r.view.territory
  roots := r.view.roots
  base_eq := r.attached.base_eq
  cost := r.attached.cost
  within := by
    intro i
    change _ ⊆ r.view.territory (r.view.pos i)
    rw [r.view.territory_pos]
    exact r.attached.within i
  tail := fun i l => (r.view.current_tail i l).symm.mono_right (r.attached.kept i)
  apart := r.view.spacing
  root := r.view.band_root
  aligned := by
    intro i
    have h := r.view.aligned i
    rw [r.initial] at h
    exact h
  length := r.view.band_length
  narrow := by
    intro i
    change 50 * ((r.view.band (r.view.pos i)).hi - (r.view.band (r.view.pos i)).lo) ≤ _
    rw [r.view.band_width]
    exact r.view.narrow i
  short := by
    intro i
    change (r.view.band (r.view.pos i)).hi - (r.view.band (r.view.pos i)).lo ≤ _
    rw [r.view.band_width]
    exact r.view.short i
  held := by
    intro i
    change _ ⊆ r.view.territory (r.view.pos i)
    rw [r.view.territory_pos]
    exact r.view.held i
  links := by
    intro i
    change _ ⊆ r.view.territory (r.view.pos i)
    rw [r.view.territory_pos]
    exact r.view.links i
  away := by
    intro i
    change Disjoint (r.view.territory (r.view.pos i)) _
    rw [r.view.territory_pos,← r.cycle]
    exact r.view.away i
  separate := by
    intro i l ne
    change Disjoint (r.view.territory (r.view.pos i)) (r.view.territory (r.view.pos l))
    rw [r.view.territory_pos,r.view.territory_pos]
    exact r.view.disjoint i l ne
  actual := r.registered
  level := r.level
  sparse := r.sparse
  routes := r.routes
  closed := Reserve.sealed_empty _ _
  pinned := Reserve.anchored_empty rfl
  miss := disjoint_empty_left _
  budget := Sampling.WallBudget.empty _ _ _ _ _
  few := by
    have one : ((univ.image ((fun _ : ℕ => 0) ∘ r.view.pos)).card : ℝ) ≤ 1 := by
      have sub : univ.image ((fun _ : ℕ => 0) ∘ r.view.pos) ⊆ ({0} : Finset ℕ) := by
        intro x hx
        obtain ⟨i,_,rfl⟩ := mem_image.mp hx
        exact mem_singleton_self _
      exact_mod_cast ((card_le_card sub).trans_eq (card_singleton _))
    exact (mul_le_of_le_one_left (by positivity) one).trans
      ((u.thresholds.clock.large.mono (by linarith only [u.thresholds.clock.large.eta_pos])).trans
        r.level.mlo)
  blocks := by
    intro i
    dsimp only
    change (Reserve.blocks z.t _ (r.view.territory (r.view.pos i))).card ≤ _
    rw [r.view.territory_pos,← u.mesh_eq,u.standard.depth]
    have h := r.view.area_blocks i
    rw [r.retirement] at h
    exact h
  anchors := by
    change 3*(∅ : Finset Inherit.Band).card ≤ _
    simp

end Result

theorem Context.generation (u : Context z ξ k M) :
    Nonempty (Cube.Generation z ξ k M 0) := by
  obtain ⟨r⟩ := u.initial
  exact ⟨r.generation u⟩

end LargeTransversals.Upper.Cube.First

end

end

section

noncomputable section

/-! # The numerical mesh from the actual separated windows -/

namespace LargeTransversals.Upper.Cube

open Finset SimpleGraph Search Search.Schedule

variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : Set (Finset V)} {X : Finset V} {b : ArmParams}
    {k s M : ℕ} {ξ : ℝ}
    {z : Arms G F X 0 b} {wall : Finset V} {labels : Finset ℕ}

theorem room_density (z : Arms G F X 0 b)
    (room : GateSet.Room z.t.p.length z.d.length labels) :
    labels.card ≤ 2*Fintype.card V/z.d.length + 1 := by
  have positive := z.cycle.three_le_length
  let code := fun i : ℕ => i / z.d.length
  have inj : Set.InjOn code ↑labels := by
    intro i hi j hj eq
    by_contra ne
    have far := room.spaced i hi j hj ne
    have near₁ := ArmPartition.same_bucket (show 0 < z.d.length by omega) eq
    have near₂ := ArmPartition.same_bucket (show 0 < z.d.length by omega) eq.symm
    unfold Nat.dist at far
    omega
  have size := card_le_univ z.P
  rw [z.t.card] at size
  have sub : labels.image code ⊆ Iic (2*Fintype.card V/z.d.length) := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    exact mem_Iic.mpr (Nat.div_le_div_right ((room.range i hi).trans (by omega)))
  rw [← card_image_of_injOn inj]
  exact (card_le_card sub).trans_eq (Nat.card_Iic _)

namespace ReturnWindows

variable (q : ReturnWindows z wall k labels s)

include q

theorem density :
    labels.card ≤ 2*Fintype.card V/z.d.length + 1 :=
  room_density z q.room

theorem mesh_input (t : ReturnScale ξ k M) (num : Number.Scale ξ k) (std : Standard k (scale M) b)
    (gl : Global G F z.d.support.toFinset X ξ k) :
    Number.Mesh ξ k (Fintype.card V) z.d.length (mesh M z.d.length) labels.card where
  order := gl.order
  small := Nat.div_le_self _ _
  length := (cycle_card z.cycle).ge.trans (card_le_univ _)
  lower := by
    have hl := num.log_le
    have h := (t.time z std).trans (Nat.mul_le_mul_right _ t.large.log)
    have v : (k:ℝ) ≤ (logK k:ℝ)*(mesh M z.d.length:ℝ) := by exact_mod_cast h
    rw [mul_comm] at v
    exact v.trans (mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg _))
  density := q.density

end ReturnWindows
end LargeTransversals.Upper.Cube

end

end
