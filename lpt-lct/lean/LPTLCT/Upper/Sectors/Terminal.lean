module

public import LPTLCT.Upper.Sectors.Twin

@[expose] public section

section

noncomputable section

/-!
# Cost of a single group at the physical mesh

The common target map depends only on the fixed stations. Its count
does not have a term for the part of the reservation inside the track.
-/

namespace LargeTransversals.Upper.Cube.Terminal

open Finset Search Real

variable {ξ : ℝ} {k m s n N d g h b f u : ℕ}

theorem factor_zero (h : ℕ) : Form.factor h 0 ≤ Form.factor h 1 := by
  have r : Form.reserve 0 ≤ Form.reserve 1 := by
    unfold Form.reserve
    exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (by decide)) _
  have d : Form.demand h 0 ≤ Form.demand h 1 :=
    Nat.add_le_add_right (Nat.mul_le_mul_right _ r) _
  exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ d)) _

theorem groupCost_le (a : Number.Scale ξ k) (layer : Number.Layer ξ k m s)
    (mesh : Number.Mesh ξ k n d g m) (len : N ≤ n) (fixed : f ≤ 10*m)
    (coeff : (Form.factor h 1:ℝ) ≤ (k:ℝ)^(100*η ξ)) :
    (groupCost k N g f h:ℝ) ≤ (k:ℝ)^(2-ξ+500*η ξ) := by
  have grid := a.receivers layer mesh len fixed
  have one : (k:ℝ) ≤ (k:ℝ)^(2-ξ+5*η ξ) := by
    nth_rw 1 [← rpow_one (k:ℝ)]
    exact a.mono (by linarith only [a.small,a.eta_pos])
  have sum : (k:ℝ)+(Bisect.receivers N g f:ℝ) ≤ (k:ℝ)^(2-ξ+6*η ξ) := by
    apply (add_le_add one grid).trans
    rw [← two_mul]
    exact a.jump (by norm_num) (by unfold ClockBill.margin; linarith only [a.eta_pos])
  unfold groupCost
  rw [Nat.cast_mul,Nat.cast_add]
  apply le_trans (mul_le_mul sum ((Nat.cast_le.mpr (factor_zero h)).trans coeff)
    (Nat.cast_nonneg _) (by positivity))
  rw [← rpow_add a.kpos]
  exact a.mono (by linarith only [a.eta_pos])

end LargeTransversals.Upper.Cube.Terminal

end

end

section

/-!
# Restricting the group map to the labels used by a test

The original and the twice-reflected group maps agree at every label
in the table. They need not agree outside the physical track.
-/

namespace LargeTransversals.Upper.Cube.Terminal

open Finset

variable {E : Table} {group other target : ℕ → ℕ} {d b r : ℕ}
    (align : ∀ i ∈ labels E, group i = other i)

include align

theorem first_align (p : FirstBound E group target b) : FirstBound E other target b := by
  intro u Q sub g ind
  apply p u Q sub _ ind
  exact fun e he => (align _ (mem_image_of_mem _ (sub he))).trans (g e he)

theorem direct_align (p : Direct E group target) : Direct E other target := by
  intro i j ne g x y u v l k e f h ix jy ju iv
  have eq := (align i (mem_image.mpr ⟨_,ix,rfl⟩)).trans
    (g.trans (align j (mem_image.mpr ⟨_,jy,rfl⟩)).symm)
  exact p i j ne eq x y u v l k e f h ix jy ju iv

theorem crossed_label {n i : ℕ} (h : Bisect.Cross E target d n i) :
    group i = other i := by
  obtain ⟨_,_,e,_⟩ := h
  exact align i (mem_image.mpr ⟨_,e,rfl⟩)

theorem matching_align (p : Bisect.NoMatching (Bisect.Cross E target d) group r) :
    Bisect.NoMatching (Bisect.Cross E target d) other r := by
  intro a b ne x i j inj hi hj hits
  apply p a b ne x i j inj hi hj
  intro v
  obtain ⟨le,ri,l,r⟩ := hits v
  exact ⟨le,ri,(crossed_label align le).trans l,(crossed_label align ri).trans r⟩

def occurrence_align (A : Slot.Occurrence E group target) : Slot.Occurrence E other target where
  x := A.x
  y := A.y
  lt := A.lt
  same := A.same
  first := A.first
  second := A.second
  increasing := A.increasing
  increasing' := A.increasing'
  separate := A.separate
  left := A.left
  right := A.right
  classL i := (align _ (mem_image.mpr ⟨_,A.left i,rfl⟩)).symm.trans
    ((A.classL i).trans (align _ (mem_image.mpr ⟨_,A.left 0,rfl⟩)))
  classR i := (align _ (mem_image.mpr ⟨_,A.right i,rfl⟩)).symm.trans
    ((A.classR i).trans (align _ (mem_image.mpr ⟨_,A.right 0,rfl⟩)))

def twin_align {c w : ℕ} {X : ℕ → Fin c → ℕ} {T : ℕ → ℕ → Fin w → ℕ}
    (Z : Slot.Twin E group target X T) : Slot.Twin E other target X T where
  atTarget b := occurrence_align align (Z.atTarget b)
  earlier := Z.earlier
  different := Z.different
  anchorL := Z.anchorL
  anchorR := Z.anchorR
  compare := Z.compare
  inside := Z.inside
  pairs := Z.pairs
  boundary := Z.boundary

end LargeTransversals.Upper.Cube.Terminal

end

section

noncomputable section

/-!
# Selecting physical terminals of a fresh search

The comparison code is obtained from the actual ladder. A repeated
code is excluded by replaying the two earlier roles and then using
the four arrivals. For the bisection charge it suffices to exclude
three pairs of crossings of independent sites.
-/

namespace LargeTransversals.Upper.Cube.Screen

open Finset Search Terminal

variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : Set (Finset V)} {X : Finset V} {b : ArmParams} {z : Arms G F X 0 b}
    {ξ : ℝ} {k M j H B : ℕ} {u : Generation z ξ k M j}
    {v : Slot.Ready u} (a : Screen v)

theorem terminal_track (z : Arms G F X 0 b) : z.t.p.length ≤ Fintype.card V :=
  (Nat.le_succ _).trans (z.t.card.ge.trans (card_le_univ _))

theorem terminal_pins (y : ℕ) (hy : y ∈ Terminal.labels a.r.E) :
    z.t.p.length-y ∈ a.q.fixed := by
  rw [← Land.reverse_length z]
  exact (a.r.valid.pin (Land.member a.r.valid (a.r.E_labels hy))).1

theorem terminal_first (c : First.Context z ξ k M) (num : Number.Scale ξ k) (depth : j+1 ≤ M) :
    FirstBound a.r.E (Fresh.group a.q) (Fresh.target a.q)
      (groupCost k z.t.p.length a.q.g a.q.fixed.card (bits k)) := by
  have size : 50*a.q.g ≤ z.d.length := by
    change 50*mesh M z.d.length ≤ _
    have := c.limit_ok
    omega
  have len : z.t.p.length < 2^bits k :=
    Form.depth ((terminal_track z).trans (num.order_cube c.global.order))
  have got := first_ladder (a.resources c) (Nat.succ_pos j) len a.r.valid.pos size
    v.ladder depth (c.thresholds.ret.charge_cap z c.standard) a.terminal_pins v.cap
  have same : Fresh.target a.q =
      physical z.t.p.length (Grid.refined z.t.p.length a.q.g a.q.fixed) := by
    rw [← Land.reverse_length z]
    rfl
  rw [same]
  exact first_align (fun i hi => (a.land_group i hi).symm) got

theorem terminal_cost (c : First.Context z ξ k M) (num : Number.Scale ξ k)
    (mesh : Number.Mesh ξ k (Fintype.card V) z.d.length a.q.g v.m) :
    (groupCost k z.t.p.length a.q.g a.q.fixed.card (bits k):ℝ) ≤
      (k:ℝ)^(2-ξ+500*η ξ) := by
  have coeff := c.thresholds.clock.factor c.thresholds.factor
  exact groupCost_le num v.size mesh (terminal_track z)
    (show a.q.fixed.card ≤ 10*v.m from v.fixed_card.trans (by omega))
    (coeff.trans (num.mono (by linarith only [num.eta_pos])))

theorem terminal_code (c : First.Context z ξ k M) (depth : j+1 ≤ M) :
    Slot.Twin a.r.E (Fresh.group a.q) (Fresh.target a.q)
      (Twin.coordinates v.ladder (Land.left a.q)) Twin.emptyTargets → False := by
  intro repeated
  have pos : 0 < a.q.g := a.r.valid.pos
  have upper : a.q.g ≤ allowance M z.d.length := by
    change mesh M z.d.length ≤ _
    exact (Nat.le_add_right _ _).trans ((Nat.le_add_right _ _).trans c.cover)
  exact Twin.noRepeat_fresh v.ladder a.r (a.input c) v.pinned subset_union_right
    (Nat.succ_pos j) depth (c.thresholds.ret.charge_cap z c.standard) (pos.trans_le upper)
    upper (twin_align a.land_group repeated)

theorem terminal_matching
    (direct : Terminal.Direct a.r.E v.group (Fresh.target a.q))
    (no : Land.NoThree a.r.E v.group (Fresh.target a.q) (Land.left a.q)
      z.t.p.length a.q.g) (d : ℕ) :
    Bisect.NoMatching (Bisect.Cross a.r.E (Fresh.target a.q) d) (Fresh.group a.q) 12 :=
  matching_align (fun i hi => (a.land_group i hi).symm)
    (Land.controlled a.land_rows direct no d).small

/-- The label deletion bound retains its exact integer coefficient.
The two costs and the number of retained terminal positions are fields
of the returned objects. -/
theorem terminals (c : First.Context z ξ k M) (num : Number.Scale ξ k)
    (mesh : Number.Mesh ξ k (Fintype.card V) z.d.length a.q.g v.m)
    (stop : ((Fresh.stop a.q a.front).card:ℝ) ≤ v.m*(k:ℝ)^(1-ξ/10))
    (depth : j+1 ≤ M) (scale : Slot.ScalePair (Twin.width M) 0 k H B (η ξ))
    (direct : Terminal.Direct a.r.E v.group (Fresh.target a.q))
    (no : Land.NoThree a.r.E v.group (Fresh.target a.q) (Land.left a.q)
      z.t.p.length a.q.g)
    (ext : Bisect.Controlled (fun x i => (i,x) ∈ a.r.O) (Fresh.group a.q) 3) :
    ∃ sel : Terminal.Selection a.r.E (Fresh.target a.q) ξ k v.m,
      ∃ out : Terminal.Exterior a.r.O ξ k v.m,
      sel.del.card ≤ 24*v.groupsSet.card^2*(3*logK k) ∧ out.del.card ≤ 6*v.groupsSet.card^2 := by
  have few := card_le_card a.groups
  have fixed : a.q.fixed.card ≤ 10*v.m := v.fixed_card.trans (by omega)
  have small := (terminal_track z).trans (num.order_cube mesh.order)
  obtain ⟨sel,first⟩ := num.select v.size mesh a.r few a.labels fixed stop
    (direct_align (fun i hi => (a.land_group i hi).symm) direct)
    (fun d _ => a.terminal_matching direct no d)
    (a.terminal_first c num depth) (a.terminal_cost c num mesh) scale
    (Twin.fresh_small v.ladder a.r small) (a.terminal_code c depth)
  obtain ⟨out,second⟩ := num.exterior v.size a.r few stop ext
  have sq := Nat.pow_le_pow_left few 2
  exact ⟨sel,out,first.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ sq)),
    second.trans (Nat.mul_le_mul_left _ sq)⟩

end LargeTransversals.Upper.Cube.Screen

end

end

section

noncomputable section

/-!
# From the fresh search to the surviving rows

All heights in this application use the same binary depth. The bounds
on the contribution of each individual separator keep the actual mesh,
so the final pruning also controls the number of occupied targets.
-/

namespace LargeTransversals.Upper.Cube.Screen

open Finset Search Terminal

variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : Set (Finset V)} {X : Finset V} {b : ArmParams} {z : Arms G F X 0 b}
    {ξ : ℝ} {k M j H B : ℕ} {u : Generation z ξ k M j}
    {v : Slot.Ready u} (a : Screen v)

/-- The physical group name may be used throughout the three-pair
test. It agrees with the search name at every requested endpoint. -/
theorem terminal_three (c : First.Context z ξ k M) (depth : j+1 ≤ M) :
    Land.NoThree a.r.E v.group (Fresh.target a.q) (Land.left a.q)
      z.t.p.length a.q.g := by
  have bound : mesh M z.d.length ≤ allowance M z.d.length :=
    (Nat.le_add_right _ _).trans ((Nat.le_add_right _ _).trans c.cover)
  exact Land.noThree (a.resources c) v.ladder (Nat.succ_pos j) depth
    (c.thresholds.ret.charge_cap z c.standard) (c.positive.trans_le bound) bound
    (fun _ _ => rfl) (a.land_points c) (Fresh.target_mono _) v.pinned a.land_anchors

theorem pick_terminals (c : First.Context z ξ k M) (num : Number.Scale ξ k)
    (mass : Bisect.MassScale ξ k) (paid : a.Paid) (depth : j+1 ≤ M)
    (scale : Slot.ScalePair (Twin.width M) 0 k H B (η ξ))
    (direct : Terminal.Direct a.r.E (Fresh.group a.q) (Fresh.target a.q)) :
    Nonempty a.Pick := by
  have budget := a.freshBudget c num mass paid.sep paid.cut
  obtain ⟨sel,out,_,_⟩ := a.terminals c num budget.mesh budget.stops depth scale
    (direct_align a.land_group direct) (a.terminal_three c depth) paid.exterior
  exact a.pick_of_budget budget c.global.intersect c.supply sel out

end LargeTransversals.Upper.Cube.Screen

end

end
