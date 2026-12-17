module

public import LPTLCT.Upper.Sampling.Menu

@[expose] public section

section

noncomputable section

/-!
# Keeping the same panels after intersecting with the good gates

The error allowance is measured against the original number of panels,
independently of the set of gates. All the panel counts use the actual
number of binary digits at this scale.
-/

namespace LargeTransversals.Upper.Poly

open Finset Search Real

variable {k j n : ℕ} {Y Z : Finset ℕ} {A : Atlas k j}

theorem Atlas.Regular.restrict (r : Atlas.Regular A Y n) (sub : Z ⊆ Y) :
    Atlas.Regular A Z n :=
  ⟨fun x hx => r.point x (sub hx), fun x hx => r.single x (sub hx),
    fun x hx y hy => r.pair x (sub hx) y (sub hy)⟩

private theorem small_fee (digits : 10 ≤ logK k) (depth : j ≤ logK k) :
    8 * Atlas.pairFee k j ≤ 1 := by
  have hL : (10 : ℝ) ≤ logK k := by exact_mod_cast digits
  have hj : (j : ℝ) ≤ logK k := by exact_mod_cast depth
  have hp : 0 < (logK k : ℝ) := by linarith
  have hh : (8000 : ℝ) ≤ (logK k : ℝ)^6 :=
    (by norm_num : (8000:ℝ) ≤ 10^6).trans (pow_le_pow_left₀ (by norm_num) hL _)
  unfold Atlas.pairFee Atlas.tol
  rw [← mul_assoc, ← div_eq_mul_inv, div_le_iff₀ (by positivity), one_mul]
  calc
    _ = (j:ℝ)^2 * 8000 := by ring
    _ ≤ (logK k:ℝ)^2 * (logK k:ℝ)^6 :=
      mul_le_mul (pow_le_pow_left₀ (by positivity) hj _) hh (by norm_num) (by positivity)
    _ = _ := by rw [← pow_add]

theorem Atlas.Regular.plenty (r : Atlas.Regular A Y n)
    (digits : 10 ≤ logK k) (depth : j ≤ logK k) : Atlas.Plenty A Y := by
  have low := small_fee digits depth
  have fee (v : ℕ) (le : (v:ℝ) ≤ (panels k:ℝ) * Atlas.pairFee k j) :
      8*v ≤ panels k := by
    have cap : 8*(v:ℝ) ≤ panels k := by
      refine (mul_le_mul_of_nonneg_left le (by norm_num : (0:ℝ) ≤ 8)).trans ?_
      rw [mul_left_comm]
      exact mul_le_of_le_one_right (Nat.cast_nonneg _) low
    exact_mod_cast cap
  exact ⟨fun x hx => fee _ (r.single x hx), fun x hx y hy ne => fee _ (r.pair x hx y hy ne)⟩

namespace Renew

theorem size_le (A : Atlas k j) (sub : Z ⊆ Y) : Atlas.size A Z ≤ Atlas.size A Y :=
  sum_le_sum (fun _ _ => card_le_card (image_mono _ sub))

/-- The product of panel count and group codes for each pivot costs
at most one fifth of the exponent η. -/
theorem panel_cost (r : Regular k) :
    ((panels k * logK k ^ 288 : ℕ) : ℝ) ≤ (k:ℝ)^(0.2 * η (slack k)) := by
  have hD : (10:ℝ)^6 ≤ D := by exact_mod_cast D_ge
  have one : (1:ℝ) ≤ logK k := by exact_mod_cast (Nat.succ_pos _ : 1 ≤ logK k)
  rw [panels_eq, ← pow_add, Nat.cast_pow, r.rpow, ← rpow_natCast]
  apply rpow_le_rpow_of_exponent_le one
  have bound (d : ℝ) (hd : (10:ℝ)^6 ≤ d) : ((40+288:ℕ) : ℝ) ≤ 0.2*d := by
    norm_num at hd ⊢
    linarith
  exact bound _ hD

/-- All repeated group names, over all panels, are counted in this
bound. The sampled row bound uses the initial raw gates. -/
theorem atlas_cost (r : Regular k) {n H R : ℕ}
    (upper : R ≤ H)
    (sample : (n:ℝ) * k ≤ (R:ℝ) * (k:ℝ)^(0.8 * η (slack k)))
    (count : Atlas.size A Y ≤ panels k * n * logK k ^ 288) :
    (Atlas.size A Y:ℝ) * k ≤ (H:ℝ) * (k:ℝ)^(η (slack k)) := by
  have hp : 0 < (k:ℝ) := Nat.cast_pos.mpr (by have := r.big; omega)
  calc
    _ ≤ ((panels k * n * logK k ^ 288 : ℕ) : ℝ) * k :=
      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr count) hp.le
    _ = (n * (k:ℝ)) * ((panels k * logK k ^ 288 : ℕ) : ℝ) := by push_cast; ring
    _ ≤ ((H:ℝ) * (k:ℝ)^(0.8 * η (slack k))) * (k:ℝ)^(0.2 * η (slack k)) :=
      mul_le_mul (sample.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr upper)
        (by positivity))) (panel_cost r) (Nat.cast_nonneg _) (by positivity)
    _ = _ := by
      rw [mul_assoc, ← rpow_add hp, show 0.8 * η (slack k) + 0.2 * η (slack k) =
        η (slack k) by ring]

end Renew
end LargeTransversals.Upper.Poly

end

end

section

noncomputable section

/-!
# Paying for the union of all panels

The physical sample is a single set of old rows. Its weighted estimate
already accounts for repeated draws. The charge for a row includes the
cost of completing every basic block that meets its territory.
-/

namespace LargeTransversals.Upper.Poly.Renew

open Finset SimpleGraph Search Real Cube.Sampling

variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : Set (Finset V)} {X : Finset V} {b : ArmParams} {z : Arms G F X 0 b}
    {ξ : ℝ} {k M j Δ h m : ℕ}
    (s : Cube.Sampling.Scale ξ k)

include s

/-- Before sampling, all old territories are disjoint. -/
theorem charge (c : Cube.First.Context z ξ k M) (u : Generation z ξ k M j) :
    (∑ i, u.charge i) ≤ (u.m : ℝ) * (k : ℝ)^(2-ξ/3) := by
  have card : (univ.biUnion u.area).card = ∑ i, (u.area i).card :=
    card_biUnion (fun i _ l _ ne => u.separate i l ne)
  have le : (∑ i, ((u.area i).card : ℝ)) ≤ Fintype.card V := by
    exact_mod_cast (card.symm.le.trans (card_le_univ _))
  have mass : (∑ i, ((u.area i).card : ℝ)) ≤ 5 * (k : ℝ)^(3-ξ) :=
    (le.trans c.global.order).trans (le_mul_of_one_le_left (by positivity) (by norm_num))
  exact s.charge_mesh z c.thresholds.ret.large c.standard c.global c.order rfl u.area
    u.level.mlo mass (Z := Cube.Number.cap ξ k (z.d.length/(100*b.scale))) le_rfl
    (Nat.div_le_self z.d.length b.scale) u.blocks

/-- The two terms in each wall estimate have a common multiplicative
margin over the minimum final row count. -/
private theorem absorb_wall (growth : (m : ℝ) * (k : ℝ)^(Cube.gain ξ) ≤ h)
    {y x : ℝ} (hx : 1 - ξ/8 ≤ x)
    (bound : y ≤ (m : ℝ) * (k : ℝ)^x + h * (k : ℝ)^(1 - ξ/3 + η ξ)) :
    y * (k : ℝ)^(Cube.gain ξ/2) ≤ h * (k : ℝ)^x := by
  have hp := zero_lt_one.trans s.big
  have old : 16 * (m : ℝ) * (k : ℝ)^(Cube.gain ξ/2) ≤ h := by
    rw [mul_comm 16, mul_assoc]
    exact (mul_le_mul_of_nonneg_left (s.absorb (by unfold Cube.gain η; linarith [s.pos]))
      (Nat.cast_nonneg _)).trans growth
  have extra : 16 * (k : ℝ)^(1 - ξ/3 + η ξ) * (k : ℝ)^(Cube.gain ξ/2) ≤ (k : ℝ)^x := by
    rw [mul_assoc, ← rpow_add hp]
    exact s.absorb (by unfold Cube.gain η; linarith [s.pos])
  have add := mul_le_mul_of_nonneg_right bound (rpow_pos_of_pos hp (Cube.gain ξ/2)).le
  have first := mul_le_mul_of_nonneg_right old (rpow_pos_of_pos hp x).le
  have last := mul_le_mul_of_nonneg_left extra (Nat.cast_nonneg h)
  linarith only [add,first,last,show 0 ≤ (h : ℝ) * (k : ℝ)^x by positivity]

variable (c : Cube.First.Context z ξ k M) (u : Generation z ξ k M j)
    {B : Bucket u.rows Δ (Cube.width ξ k)} (raw : Cube.Raw z B) (q : Selection u raw)

include c

/-- The selected rows are priced directly by the common charge inequality.
The comparison is with the full bucket, before the physical thinning. -/
theorem sampled :
    (∑ i ∈ q.sample, u.charge i) ≤ (B.gates.card : ℝ) * (k : ℝ)^(1-ξ/3 + η ξ) := by
  have hp := zero_lt_one.trans s.big
  have hm : 0 < (u.m : ℝ) := (rpow_pos_of_pos hp _).trans_le u.level.mlo
  apply le_of_mul_le_mul_right _ hm
  apply le_of_mul_le_mul_right _ hp
  calc
    _ ≤ (∑ i, u.charge i) * raw.raw.card * (k : ℝ)^(0.8 * η ξ) := q.cost
    _ ≤ ((u.m : ℝ) * (k : ℝ)^(2 - ξ/3)) * B.gates.card * (k : ℝ)^(0.8 * η ξ) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul (charge s c u) (Nat.cast_le.mpr raw.upper) (Nat.cast_nonneg _)
          (by positivity)) (by positivity)
    _ ≤ ((u.m : ℝ) * (k : ℝ)^(2 - ξ/3)) * B.gates.card * (k : ℝ)^(η ξ) :=
      mul_le_mul_of_nonneg_left
        (rpow_le_rpow_of_exponent_le s.big.le (by linarith only [s.eta_pos])) (by positivity)
    _ = (B.gates.card : ℝ) * (k : ℝ)^(2 - ξ/3 + η ξ) * u.m :=
      by rw [rpow_add hp]; ring
    _ = _ := by
      rw [show 2 - ξ/3 + η ξ = 1 - ξ/3 + η ξ + 1 by ring, rpow_add hp, rpow_one]
      ring

/-- The old reserve and the new sampled territories are paid for exactly
once, with enough room both for the discarded doors and for renewal. -/
theorem pay (growth : (u.m : ℝ) * (k : ℝ)^(Cube.gain ξ) ≤ B.gates.card) :
    ((Reserve.blocks z.t (z.d.length/(100*b.scale)) (u.wall q.sample)).card : ℝ)
        * (k : ℝ)^(η ξ) ≤ B.gates.card ∧
      ∀ m' : ℕ, (B.gates.card : ℝ) ≤ (m' : ℝ) * (k : ℝ)^(Cube.gain ξ/2) →
        WallBudget ξ k m' z.t (z.d.length/(100*b.scale)) (u.wall q.sample) := by
  have hp := zero_lt_one.trans s.big
  have price := sampled s c u raw q
  obtain ⟨vertices,blocks⟩ := nextWall_bill z.t u.fr.reserve
    (c.thresholds.ret.mesh_pos z c.standard) k u.area q.sample
  have sized : ((u.wall q.sample).card : ℝ) * (k : ℝ)^(Cube.gain ξ/2) ≤
      B.gates.card * (k : ℝ)^(1 - ξ/8) :=
    absorb_wall s growth le_rfl (vertices.trans (add_le_add u.budget.size price))
  have counted : ((Reserve.blocks z.t (z.d.length/(100*b.scale)) (u.wall q.sample)).card : ℝ)
      * (k : ℝ)^(Cube.gain ξ/2) ≤ B.gates.card := by
    have dirty := mul_le_mul_of_nonneg_right
      (Nat.cast_le (α := ℝ) |>.mpr u.budget.dirty) hp.le
    have v := blocks.trans (add_le_add dirty price)
    have v' : ((Reserve.blocks z.t (z.d.length/(100*b.scale)) (u.wall q.sample)).card : ℝ)
        * k ≤ (u.m : ℝ) * (k : ℝ)^(1 : ℝ) + B.gates.card * (k : ℝ)^(1 - ξ/3 + η ξ) := by
      rw [rpow_one]
      exact v
    have a := absorb_wall s growth (show 1 - ξ/8 ≤ 1 by linarith [s.pos]) v'
    rw [rpow_one] at a
    apply le_of_mul_le_mul_right _ hp
    rw [mul_right_comm]
    exact a
  constructor
  · exact (mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_le s.big.le
      (show η ξ ≤ Cube.gain ξ/2 by unfold Cube.gain η; linarith [s.pos]))
      (Nat.cast_nonneg _)).trans counted
  intro m' large
  have hs := rpow_pos_of_pos hp (Cube.gain ξ/2)
  refine ⟨Nat.cast_le.mp (le_of_mul_le_mul_right (counted.trans large) hs), ?_⟩
  apply le_of_mul_le_mul_right _ hs
  refine sized.trans ?_
  rw [mul_right_comm (m' : ℝ)]
  exact mul_le_mul_of_nonneg_right large (by positivity)

end LargeTransversals.Upper.Poly.Renew

end

end

section

noncomputable section

/-!
# The common return on all raw coordinates

A single panel provides enough distinct sampled rows for a return. The
whole menu remains available when subsequent tests choose their own
panels. The number of discarded coordinates is paid for directly from the
raw cardinality and the new wall.
-/

namespace LargeTransversals.Upper.Poly.Renew

open Finset SimpleGraph Search Real

variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : Set (Finset V)} {X : Finset V} {b : ArmParams} {z : Arms G F X 0 b}
    {ξ : ℝ} {k M j Δ m h R y d a : ℕ}

private theorem returned_half (t : Cube.ReturnScale ξ k M) (positive : 0 < ξ)
    (rows : (k : ℝ)^(1-η ξ) ≤ m)
    (growth : (m : ℝ)*(k : ℝ)^(Cube.gain ξ) ≤ h)
    (many : (h : ℝ) ≤ (k : ℝ)^(η ξ/64)*R)
    (dirty : (d : ℝ)*(k : ℝ)^(η ξ) ≤ h)
    (bad : a ≤ k) (loss : R ≤ y + 3*d + 1 + a) :
    R ≤ 2*y := by
  have hp := t.positive
  have he : 0 < η ξ := by unfold η; positivity
  have H : (k : ℝ)^(1-η ξ+Cube.gain ξ) ≤ h := by
    rw [rpow_add hp]
    exact (mul_le_mul_of_nonneg_right rows (by positivity)).trans growth
  have K : 32*(k : ℝ) ≤ R := by
    apply le_of_mul_le_mul_left _ (rpow_pos_of_pos hp (η ξ/64))
    have eq : (k : ℝ)^(η ξ/64) * k = (k : ℝ)^(η ξ/64+1) := by
      rw [rpow_add hp,rpow_one]
    rw [mul_left_comm,eq]
    refine (t.grow ?_).trans (H.trans many)
    unfold η Cube.gain
    linarith
  have J : 32*(d : ℝ) ≤ R := by
    apply le_of_mul_le_mul_left _ (rpow_pos_of_pos hp (η ξ/64))
    rw [mul_left_comm,mul_comm ((k : ℝ)^(η ξ/64)),← mul_assoc]
    have cap := t.grow (show η ξ/64 + η ξ/1000 ≤ η ξ by linarith)
    refine le_trans ?_ (dirty.trans many)
    linarith only [mul_le_mul_of_nonneg_left cap (Nat.cast_nonneg d)]
  have p : 1 ≤ k := by exact_mod_cast t.base
  have kq : 32*k ≤ R := by exact_mod_cast K
  have dq : 32*d ≤ R := by exact_mod_cast J
  omega

/-- The tenth uses integer division. The first conclusion covers even
the full list of anchors, the second pays for the wall and the atlas. -/
private theorem tenth_scale (t : Cube.ReturnScale ξ k M) (positive : 0 < ξ)
    (rows : (k : ℝ)^(1-η ξ) ≤ m)
    (growth : (m : ℝ)*(k : ℝ)^(Cube.gain ξ) ≤ h)
    (many : (h : ℝ) ≤ (k : ℝ)^(η ξ/64)*R)
    (half : R ≤ 2*y) {m' : ℕ} (later : y/10 ≤ m') :
    4*m ≤ m' ∧ (h : ℝ) ≤ (m' : ℝ) * (k : ℝ)^(99*η ξ) := by
  have hp := t.positive
  have he : 0 < η ξ := by unfold η; positivity
  have hm : 0 < m := Nat.cast_pos.mp ((rpow_pos_of_pos hp _).trans_le rows)
  have widen : 128 * (k:ℝ)^(η ξ/64) ≤ (k:ℝ)^(Cube.gain ξ) := by
    calc
      _ ≤ 32 * (32 * (k:ℝ)^(η ξ/64)) := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
      _ ≤ 32 * (k:ℝ)^(η ξ/32) :=
        mul_le_mul_of_nonneg_left (t.grow (by linarith)) (by norm_num)
      _ ≤ _ := t.grow (by unfold Cube.gain η; linarith)
  have rows128 : (128:ℝ)*m ≤ R := by
    apply le_of_mul_le_mul_left _ (rpow_pos_of_pos hp (η ξ/64))
    refine le_trans ?_ (growth.trans many)
    linarith only [mul_le_mul_of_nonneg_left widen (Nat.cast_nonneg m)]
  have lo : 128*m ≤ R := by exact_mod_cast rows128
  have upper : (R : ℝ) ≤ (m' : ℝ)*32 := by exact_mod_cast (show R ≤ m'*32 by omega)
  refine ⟨by omega, many.trans ?_⟩
  rw [mul_comm]
  refine (mul_le_mul_of_nonneg_right upper (by positivity)).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (t.grow (by linarith)) (Nat.cast_nonneg _)

private theorem list_length {L n : ℕ} (hl : 2 ≤ L) (hn : 2 ≤ n) : 2 * L ≤ L^n := by
  have sqle : 2 * L ≤ L^2 := by rw [sq]; exact Nat.mul_le_mul_right _ hl
  exact sqle.trans (Nat.pow_le_pow_right (by omega) hn)

variable (c : Cube.First.Context z ξ k M) (u : Generation z ξ k M j)
    {B : Bucket u.rows Δ (Cube.width ξ k)} (raw : Cube.Raw z B) (q : Selection u raw)

include c

/-- The entire supply from a single panel can be used in a return. -/
theorem fan_count (y : ℕ) (hy : y ∈ raw.raw) :
    2 * logK k ≤ (B.parents (z.t.p.getVert y) ∩ q.sample).card := by
  let w : Index k := ⟨0,panels_pos _⟩
  have sub : q.supply w y ⊆ ((raw.parents y) ∩ q.sample).image u.pos := by
    intro p hp
    obtain ⟨i,hi,rfl⟩ := mem_image.mp (q.source w y hy hp)
    obtain ⟨l,hl,eq⟩ := mem_image.mp (q.chosen w y hy hp)
    exact mem_image.mpr ⟨i,mem_inter.mpr ⟨hi,u.pos.injective eq ▸ hl⟩,rfl⟩
  refine le_trans ?_ ((card_le_card sub).trans card_image_le)
  rw [q.card w y hy]
  exact list_length c.thresholds.ret.two (by decide : 2 ≤ 740)

theorem extract (depth : j ≤ M) :
    Nonempty (Cube.Returned z (u.wall q.sample) k j raw.raw) :=
  (u.support q.sample).extract B c.global c.fit c.standard c.thresholds.ret depth
    (c.thresholds.ret.mesh_pos z c.standard) raw.room raw.gate (fan_count c u raw q)

/-- The estimate for any row count down to a tenth of the returned set. -/
theorem retained (growth : (u.m : ℝ) * (k : ℝ)^(Cube.gain ξ) ≤ B.gates.card)
    (dirty : ((Reserve.blocks z.t (z.d.length/(100*b.scale)) (u.wall q.sample)).card : ℝ)
        * (k : ℝ)^(η ξ) ≤ B.gates.card)
    (e : Cube.Returned z (u.wall q.sample) k j raw.raw)
    {m' : ℕ} (later : e.good.card/10 ≤ m') :
    4*u.m ≤ m' ∧ (B.gates.card : ℝ) ≤ (m' : ℝ) * (k : ℝ)^(99*η ξ) := by
  have bad : b.bad ≤ k := c.standard.bad.le.trans (Nat.div_le_self _ _)
  have half := returned_half c.thresholds.ret c.global.pos u.level.mlo growth
    raw.lower dirty bad e.loss
  exact tenth_scale c.thresholds.ret c.global.pos u.level.mlo growth raw.lower half later

end LargeTransversals.Upper.Poly.Renew

end

end

section

noncomputable section

/-!
# Preparing the next search on the full family of panels

All panels have the same physical gates, reverse windows and reservation.
Only the assignment of groups and earlier choices varies. The estimates
are renewed even if just a tenth of the current gates become rows.
-/

namespace LargeTransversals.Upper.Poly.Renew

open Finset SimpleGraph Search Real

variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : Set (Finset V)} {X : Finset V} {b : ArmParams} {z : Arms G F X 0 b}
    {k M j Δ h t m : ℕ}

/-- Comparing the cardinality of the complete atlas with the retained
row count cancels the cardinality of the original bucket. -/
private theorem groups (s : Cube.Sampling.Scale (slack k) k)
    (cost : (t : ℝ) * k ≤ (h : ℝ) * (k : ℝ)^(η (slack k)))
    (kept : (h : ℝ) ≤ (m : ℝ) * (k : ℝ)^(99*η (slack k))) :
    (t : ℝ) * (k : ℝ)^(1 - 100*η (slack k)) ≤ m := by
  have hp := zero_lt_one.trans s.big
  apply le_of_mul_le_mul_right _ (rpow_pos_of_pos hp (100*η (slack k)))
  rw [mul_assoc, ← rpow_add hp, sub_add_cancel, rpow_one]
  refine cost.trans ((mul_le_mul_of_nonneg_right kept (by positivity)).trans_eq ?_)
  rw [mul_assoc, ← rpow_add hp, show 99*η (slack k) + η (slack k) = 100*η (slack k) by ring]

theorem later (reg : Regular k) (s : Cube.Sampling.Scale (slack k) k)
    (c : Cube.First.Context z (slack k) k M) (u : Generation z (slack k) k M j)
    {B : Bucket u.rows Δ (Cube.width (slack k) k)} (raw : Cube.Raw z B)
    (growth : (u.m : ℝ) * (k : ℝ)^(Cube.gain (slack k)) ≤ B.gates.card)
    (sel : Selection u raw) (e : Cube.Returned z (u.wall sel.sample) k j raw.raw)
    (m' : ℕ) (size : (frame u e).roots.card / 10 ≤ m') :
    Renew u (frame u e) sel.atlas m' := by
  obtain ⟨dirty,renew⟩ := pay s c u raw sel growth
  obtain ⟨anchors,kept⟩ := retained c u raw sel growth dirty e size
  have wall := s.retained_for_wall kept
  have fee := atlas_cost reg raw.upper sel.size
    ((sel.nextCount e).trans_eq (Nat.mul_assoc _ _ _).symm)
  have low : (k : ℝ)^(1 - η (slack k)) ≤ m' :=
    u.level.mlo.trans (Nat.cast_le.mpr (by omega : u.m ≤ m'))
  exact ⟨renew _ wall,(nextAnchors u e).trans anchors,groups s fee kept,
    s.next_growth growth wall,low⟩

/-- The sample has already been chosen for every raw gate. No further
choice of a common signature or of an individual panel is made here. -/
theorem ready (reg : Regular k) (s : Cube.Sampling.Scale (slack k) k)
    (digits : 10 ≤ logK k) (c : Cube.First.Context z (slack k) k M)
    (u : Generation z (slack k) k M j) (depth : j ≤ M)
    {B : Bucket u.rows Δ (Cube.width (slack k) k)} (raw : Cube.Raw z B)
    (growth : (u.m : ℝ) * (k : ℝ)^(Cube.gain (slack k)) ≤ B.gates.card)
    (limit : ∀ i, (B.gates.filter (fun y => i ∈ B.parents y)).card ≤ k)
    (sel : Selection u raw) : Nonempty (Ready u) := by
  obtain ⟨e⟩ := extract c u raw sel depth
  obtain ⟨windows⟩ := e.standard_windows (Subset.refl _) c.thresholds.ret c.standard c.fit
  have reliable := sel.stable.restrict e.sub
  have next : j+1 ≤ logK k := by have := c.thresholds.ret.large.log_min; omega
  have few := (card_le_card e.sub).trans (raw.upper.trans (card_le_card B.sub))
  exact ⟨{
    positive := reg.pos
    base := s.big.le
    fr := frame u e
    atlas := sel.atlas
    ladder := sel.nextLadder e
    zoned := sel.nextZoned e
    reliable := reliable
    plenty := reliable.plenty digits next
    cap := sel.nextCap e limit
    windows := windows
    routes := nextRoutes u e
    room := e.room
    rank := rfl
    tails := fun _ => rfl
    closed := nextSealed u e
    pinned := nextPinned u e
    miss := nextMiss u e
    mhi := (Nat.cast_le.mpr few).trans u.level.terminals
    renew := later reg s c u raw growth sel e
  }⟩

end LargeTransversals.Upper.Poly.Renew

end

end
