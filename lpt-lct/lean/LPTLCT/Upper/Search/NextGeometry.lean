module

public import LPTLCT.Upper.Search.SceneStartDefs

@[expose] public section

section

noncomputable section

/-!
# Preparing a positive generation

All coordinates are in the local orientation, increasing away from the
new gates. The old reservation is already sealed in the coarse grid.
Every issuing endpoint at every eligible gate is pinned before the
common level is selected, so the selection has a fixed certificate
relation to query.
-/

namespace LargeTransversals.Upper.Search.Next

open SimpleGraph Finset Forbid

variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {P D R : Finset V} {F : Set (Finset V)} {σ : ℕ} {t : Track G P σ}
    {good old : Finset ℕ} {d w g J k c : ℕ} {s : ℕ → ℕ}

/-- The geometry of all available gates before any level is selected.
The old stationary sites are in the old reservation. -/
structure Input (t : Track G P σ) (D R : Finset V)
    (good old : Finset ℕ) (d w g : ℕ) : Prop where
  positive : 0 < g
  short : w ≤ d
  miss : Disjoint P D
  sealed : Reserve.Sealed t g R
  held : ∀ x ∈ old, t.p.getVert x ∈ R
  left : ∀ i ∈ good, 2*d ≤ i
  right : ∀ i ∈ good, i + 2*d ≤ t.p.length
  spaced : ∀ i ∈ good, ∀ j ∈ good, i ≠ j → 4*d ≤ Nat.dist i j
  free : ∀ i ∈ good, Disjoint (t.span i (i+w)) R

/-- A schedule of closed issuing intervals, including gates not retained
by the eventual selection. -/
structure Setup (t : Track G P σ) (F : Set (Finset V)) (D R : Finset V)
    (good old : Finset ℕ) (d w g J : ℕ) (s : ℕ → ℕ) extends
    Input t D R good old d w g where
  arm : ∀ i, i ∈ good → LevelArm t F D i w J s

namespace Input

omit [Fintype V] in
theorem bound (h : Input t D R good old d w g) {i : ℕ} (hi : i ∈ good) :
    i + w ≤ t.p.length := by
  have := h.right i hi
  have := h.short
  omega

theorem split (h : Input t D R good old d w g) (pos : ∀ j, 1 ≤ j → j ≤ J → 0 < s j)
    (high : ∀ i ∈ good, levelTotal s J ≤ Upper.h F D (t.span (i+1) (i+w))) :
    Nonempty (Setup t F D R good old d w g J s) :=
  ⟨⟨h,fun i hi => Classical.choice (LevelArm.exists_arm (h.bound hi) pos (high i hi))⟩⟩

theorem standard {ξ : ℝ} (h : Input t D R good old d w g) (scale : ArmScale ξ k J c)
    (high : ∀ i ∈ good, k / logK k ^ 6 ≤ Upper.h F D (t.span (i+1) (i+w))) :
    Nonempty (Setup t F D R good old d w g J (levelCost k J c)) :=
  ⟨⟨h,fun i hi => Classical.choice (LevelArm.exists_standard scale (h.bound hi) (high i hi))⟩⟩

end Input

namespace Setup

variable (q : Setup t F D R good old d w g J s)

/-- Values outside the gate set are irrelevant. -/
def win (j i : ℕ) : Window :=
  if hi : i ∈ good then ⟨(q.arm i hi).lo j,(q.arm i hi).hi j⟩ else ⟨0,0⟩

def fixed : Finset ℕ := old ∪ Grid.allPins good (Icc 1 J) q.win

def block := Grid.refined t.p.length g q.fixed

def cert (T : ℕ) := certificates t q.win D R q.fixed q.block T g

variable {sector : ℕ → ℕ} {n radix T B : ℕ}

/-- This selection uses the rightward numbering of the issuing intervals. -/
abbrev Pick (sector : ℕ → ℕ) (n radix T B : ℕ) :=
  Selection good sector (q.cert T) n radix J B

theorem exists_pick (sector : ℕ → ℕ) (T B : ℕ)
    (size : good.card ≤ n) (r : 2 ≤ radix) (steps : n < radix^J) (height : 0 < J) :
    Nonempty (q.Pick sector n radix T B) :=
  exists_selection t.p.length (fun i hi => (Nat.le_add_right i w).trans (q.toInput.bound hi))
    (certificates_mono _ _ _ _ _ _ _ _) size r steps height

def data (sel : q.Pick sector n radix T B) (Z : ℕ) : Grid.Data t where
  labels := sel.Y
  pool := sel.pool
  W := q.win sel.j
  D := D
  R := R
  key := sel.S
  extraBan := fun _ => ∅
  fixed := q.fixed
  T := T
  Z := Z
  g := g

/-- The geometric and cost bounds are explicit before a search state
has been constructed. The same n bounds the gates and graph order. -/
def rates (sel : q.Pick sector n radix T B) (Z factor : ℕ) : Count.Rates where
  n := n
  m := sel.Y.card
  T := T
  Z := Z
  blocks := 2 * (t.p.length / g) + 1 + 2*q.fixed.card
  singles := q.fixed.card
  prefixBlocks := sel.pool.card * (2 * (w/g) + 3 + 2*(3*J))
  factor := factor
  obstacles := sel.Y.card * (B * logK n)
  wall := R.card + q.fixed.card + sel.Y.card * (B * logK n)
  banCost := sel.Y.card * (B * logK n) + sel.Y.card * (1 + levelTotal s (sel.j-1))
  prefixCost := 1 + levelTotal s (sel.j-1)

end Setup
end LargeTransversals.Upper.Search.Next

end

end

section

/-!
# Windows and stationary positions before choosing a level

The old sites lie on the reservation and therefore cannot occur on
any new prefix. Sites at any other gate are excluded by the spacing.
-/

namespace LargeTransversals.Upper.Search.Next.Setup

open Finset SimpleGraph Forbid

variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {P D R : Finset V} {F : Set (Finset V)} {σ : ℕ} {t : Track G P σ}
    {good old : Finset ℕ} {d w g J : ℕ} {s : ℕ → ℕ}
    {i y x j cap : ℕ}
    (q : Setup t F D R good old d w g J s)

theorem lo_eq (hi : i ∈ good) (j : ℕ) : (q.win j i).lo = (q.arm i hi).lo j := by
  simp only [win,dite_eq_left hi]

theorem hi_eq (hi : i ∈ good) (j : ℕ) : (q.win j i).hi = (q.arm i hi).hi j := by
  simp only [win,dite_eq_left hi]

theorem limits (hi : i ∈ good) (hj : 1 ≤ j) (lim : j ≤ J) :
    i < (q.win j i).lo ∧ (q.win j i).lo ≤ (q.win j i).hi ∧
      (q.win j i).hi ≤ i+w ∧ (q.win j i).hi ≤ t.p.length := by
  rw [q.lo_eq hi,q.hi_eq hi]
  let a := q.arm i hi
  exact ⟨Nat.lt_succ_of_le (a.bounds (j := j-1) (by omega)).1, a.nonempty hj lim,
    (a.bounds lim).2,a.hi_le lim⟩

theorem adjacent (hi : i ∈ good) (j : ℕ) :
    (q.win (j-1) i).hi + 1 = (q.win j i).lo := by
  rw [q.hi_eq hi,q.lo_eq hi]
  rfl

theorem window_clear (hi : i ∈ good) (lim : j ≤ J) :
    Disjoint (t.span i (q.win j i).hi) R := by
  rw [q.hi_eq hi]
  exact (q.free i hi).mono_left (walkSpan_mono _ le_rfl ((q.arm i hi).bounds lim).2)

theorem before (hi : i ∈ good) (hy : y ∈ good) (lt : i < y) (lim : j ≤ J) :
    (q.win j i).hi < y := by
  have dist := q.spaced i hi y hy lt.ne
  have short := q.short
  unfold Nat.dist at dist
  rw [q.hi_eq hi]
  have ub := ((q.arm i hi).bounds lim).2
  omega

theorem no_old_pin (hi : i ∈ good) (lim : j ≤ J) (hx : x ∈ old)
    (ix : i ≤ x) (xh : x ≤ (q.win j i).hi) : False :=
  disjoint_left.mp (q.window_clear hi lim) (t.mem_span.mpr ⟨x,ix,xh,rfl⟩) (q.held x hx)

theorem old_subset : old ⊆ q.fixed := subset_union_left

theorem all_pins : Grid.allPins good (Icc 1 J) q.win ⊆ q.fixed := subset_union_right

theorem at_level {U : Finset ℕ} (sub : U ⊆ good) (hj : 1 ≤ j) (lim : j ≤ J) :
    Grid.pins U (q.win j) ⊆ q.fixed :=
  (Grid.pins_subset_allPins sub (mem_Icc.mpr ⟨hj,lim⟩) q.win).trans q.all_pins

theorem root_pin (height : 0 < J) (hi : i ∈ good) : i ∈ q.fixed :=
  q.at_level (Subset.refl good) le_rfl height (Grid.mem_pins.mpr ⟨i,hi,Or.inl rfl⟩)

theorem ends (hi : i ∈ good) (hj : 1 ≤ j) (lim : j ≤ J) :
    (q.win j i).lo ∈ q.fixed ∧ (q.win j i).hi ∈ q.fixed :=
  ⟨q.at_level (Subset.refl good) hj lim (Grid.mem_pins.mpr ⟨i,hi,Or.inr (Or.inl rfl)⟩),
   q.at_level (Subset.refl good) hj lim (Grid.mem_pins.mpr ⟨i,hi,Or.inr (Or.inr rfl)⟩)⟩

theorem fixed_card : q.fixed.card ≤ old.card + 3*J*good.card := by
  have all := Grid.allPins_card good (Icc 1 J) q.win
  rw [Nat.card_Icc,Nat.add_sub_cancel] at all
  exact (card_union_le _ _).trans (Nat.add_le_add_left all _)

theorem fixed_local (hi : i ∈ good) (hj : 1 ≤ j) (lim : j ≤ J) :
    (q.fixed ∩ Ico i (q.win j i).lo).card ≤ 3*J := by
  have sub : q.fixed ∩ Ico i (q.win j i).lo ⊆
      Grid.allPins good (Icc 1 J) q.win ∩ Ico i (q.win j i).lo := by
    intro x hx
    obtain ⟨hf,pre⟩ := mem_inter.mp hx
    refine mem_inter.mpr ⟨(mem_union.mp hf).resolve_left ?_,pre⟩
    obtain ⟨ix,xl⟩ := mem_Ico.mp pre
    exact fun hx => q.no_old_pin hi lim hx ix (xl.le.trans (q.limits hi hj lim).2.1)
  have local_count := Grid.allPins_local (u := w) (win := q.win) hi
    (mem_Icc.mpr ⟨hj,lim⟩)
  rw [Nat.card_Icc,Nat.add_sub_cancel] at local_count
  refine (card_le_card sub).trans (local_count ?_ ?_)
  · intro l hl y hy
    obtain ⟨ll,ub⟩ := mem_Icc.mp hl
    obtain ⟨a,b,c,_⟩ := q.limits hy ll ub
    exact ⟨a.le,b,c⟩
  · intro b hb ne
    have spacing := q.spaced i hi b hb ne.symm
    have narrow := q.short
    unfold Nat.dist at spacing ⊢
    omega

theorem station (hx : x ∈ q.fixed) : Station q.block t.p.length x :=
  fun _ _ eq => (Grid.refined_single hx eq.symm).symm

theorem land (height : 0 < J) (size : w ≤ cap) :
    Land t R good q.fixed q.win q.block cap J where
  convex := Grid.refined_convex _ _ _
  station _ hx _ := q.station hx
  root _ hi := q.root_pin height hi
  pins _ hi _ hj lim := q.ends hi hj lim
  limits i hi j hj lim := by
    obtain ⟨a,b,c,e⟩ := q.limits hi hj lim
    exact ⟨a,b,e,by omega⟩
  adjacent _ hi _ _ _ := q.adjacent hi _
  off _ hi _ _ lim x ix xh :=
    disjoint_left.mp (q.window_clear hi lim) (t.mem_span.mpr ⟨x,ix,xh,rfl⟩)
  separate _ hi _ hy lt _ _ lim := q.before hi hy lt lim

end LargeTransversals.Upper.Search.Next.Setup

end

section

noncomputable section

/-!
# The actual grid and current geometry

Taking the selected starts adds no new cuts to the preselected grid.
In particular the certificate relation queried by the level choice
uses exactly the block function of the eventual search.
-/

namespace LargeTransversals.Upper.Search.Next.Setup

open SimpleGraph Finset Forbid

variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {P D R : Finset V} {F : Set (Finset V)} {σ : ℕ} {t : Track G P σ}
    {good old : Finset ℕ} {d w g J : ℕ} {s : ℕ → ℕ}
    {sector : ℕ → ℕ} {n radix T B : ℕ} {i x cap k : ℕ}
    (q : Setup t F D R good old d w g J s) (sel : q.Pick sector n radix T B) (Z : ℕ)

theorem labels : (q.data sel Z).cfg.labels ⊆ good := sel.sub.trans sel.inside

theorem bases : (q.data sel Z).bases = sel.pool := union_eq_right.mpr sel.sub

theorem inside : (q.data sel Z).bases ⊆ good := by rw [q.bases]; exact sel.inside

theorem pins : Grid.pins (q.data sel Z).bases (q.data sel Z).W ⊆ (q.data sel Z).fixed :=
  q.at_level (q.inside sel Z) sel.level.1 sel.level.2

theorem stations : (q.data sel Z).stations = q.fixed :=
  Grid.Data.stations_eq (q.pins sel Z)

theorem block_eq : (q.data sel Z).block = q.block :=
  Grid.Data.block_eq (q.pins sel Z)

theorem cert_eq :
    certificates t q.win D R (q.data sel Z).fixed (q.data sel Z).cfg.block T g =
      q.cert T := by
  change certificates t q.win D R q.fixed (q.data sel Z).block T g = _
  rw [q.block_eq]
  rfl

theorem valid : (q.data sel Z).Valid where
  positive := q.positive
  miss := q.miss
  bounds i hi := by
    obtain ⟨a,b,_,c⟩ := q.limits (q.inside sel Z hi) sel.level.1 sel.level.2
    exact ⟨a,b,c⟩
  disjoint i hi y hy x ix xh yx xk := by
    have ig := q.inside sel Z hi
    have yg := q.inside sel Z hy
    rcases lt_trichotomy i y with lt | eq | gt
    · exact False.elim ((q.before ig yg lt sel.level.2).not_ge (yx.trans xh))
    · exact eq
    · exact False.elim ((q.before yg ig gt sel.level.2).not_ge (ix.trans xk))
  old := q.sealed.closed
  extra _ _ := empty_subset _

theorem old_station (hx : x ∈ old) : x ∈ (q.data sel Z).stations := by
  rw [q.stations]
  exact q.old_subset hx

theorem old_single (hx : x ∈ old) : Count.SingleBlock (q.data sel Z).cfg x :=
  Grid.Data.singleBlock (q.old_station sel Z hx)

theorem disjoint : ∀ i ∈ (q.data sel Z).cfg.labels,
    Disjoint (t.span i ((q.data sel Z).W i).hi) R :=
  fun _ hi => q.window_clear (q.labels sel Z hi) sel.level.2

theorem reserved : R ⊆ (q.data sel Z).cfg.stop :=
  fun _ hv => Grid.Data.old_stop (A := q.data sel Z) hv

theorem core : Count.Core (q.data sel Z).cfg (q.data sel Z).barriers (q.data sel Z).W g :=
  (q.valid sel Z).core (fun _ hi => Or.inl (sel.sub hi))

theorem width (hi : i ∈ (q.data sel Z).cfg.labels) :
    ((q.data sel Z).W i).hi - i ≤ w :=
  Nat.sub_le_iff_le_add'.mpr (q.limits (q.labels sel Z hi) sel.level.1 sel.level.2).2.2.1

theorem narrow (narrow : 50*w ≤ d) (hi : i ∈ (q.data sel Z).cfg.labels) :
    50 * (((q.data sel Z).W i).hi - i) ≤ d :=
  (Nat.mul_le_mul_left 50 (q.width sel Z hi)).trans narrow

theorem timed (time : T+w+2 ≤ cap) (hi : i ∈ (q.data sel Z).cfg.labels) :
    (q.data sel Z).cfg.T + (((q.data sel Z).W i).hi - ((q.data sel Z).W i).lo) + 2 ≤ cap := by
  change T + ((q.win sel.j i).hi - (q.win sel.j i).lo) + 2 ≤ cap
  obtain ⟨a,_,b,_⟩ := q.limits (q.labels sel Z hi) sel.level.1 sel.level.2
  omega

theorem geometry (shortBlock : 50*g ≤ d) (narrow : 50*w ≤ d)
    (time : T+w+2 ≤ cap) (length : t.p.length < 2^k) :
    Count.Geometry (q.data sel Z).cfg (q.data sel Z).barriers (q.data sel Z).W g d cap k :=
  (q.valid sel Z).geometry (fun _ hi => Or.inl (sel.sub hi)) shortBlock
    (fun _ hi => q.narrow sel Z narrow hi) (fun _ hi => q.timed sel Z time hi) length

theorem spacing {j : ℕ} (hi : i ∈ (q.data sel Z).cfg.labels)
    (hj : j ∈ (q.data sel Z).cfg.labels) (ne : i ≠ j) : d ≤ 2*Nat.dist i j := by
  have := q.spaced i (q.labels sel Z hi) j (q.labels sel Z hj) ne
  omega

theorem issue_eq (hi : i ∈ good) :
    (q.data sel Z).cfg.I i = (q.arm i hi).I sel.j := by
  change t.span (q.win sel.j i).lo (q.win sel.j i).hi = _
  rw [q.lo_eq hi,q.hi_eq hi]
  rfl

theorem extended_eq (hi : i ∈ good) :
    t.span i ((q.data sel Z).W i).hi = (q.arm i hi).extended sel.j := by
  change t.span i (q.win sel.j i).hi = _
  rw [q.hi_eq hi]
  rfl

theorem prefix_eq (hi : i ∈ good) :
    ((q.data sel Z).pre i).image t.p.getVert = (q.arm i hi).prefix sel.j := by
  change (Ico i (q.win sel.j i).lo).image t.p.getVert = _
  rw [q.lo_eq hi,LevelArm.adjacent]
  have intervals : Ico i ((q.arm i hi).hi (sel.j-1)+1) =
      Icc i ((q.arm i hi).hi (sel.j-1)) := by
    ext x
    simp only [mem_Ico,mem_Icc,Nat.lt_succ_iff]
  rw [intervals]
  rfl

theorem issue_cost (hi : i ∈ (q.data sel Z).cfg.labels) :
    h F D ((q.data sel Z).cfg.I i) = s sel.j := by
  rw [q.issue_eq sel Z (q.labels sel Z hi)]
  exact (q.arm _ (q.labels sel Z hi)).cost sel.level.1 sel.level.2

theorem start_cost (hi : i ∈ (q.data sel Z).cfg.labels) :
    h F D (t.span i ((q.data sel Z).W i).hi) ≤ 1 + levelTotal s sel.j := by
  rw [q.extended_eq sel Z (q.labels sel Z hi)]
  exact (q.arm _ (q.labels sel Z hi)).extended_cost sel.level.2

end LargeTransversals.Upper.Search.Next.Setup

end

end
