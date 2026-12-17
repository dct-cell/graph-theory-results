module

public import LPTLCT.Upper.Search.BackRouter
public import LPTLCT.Upper.Sectors.Sample
public import LPTLCT.Upper.Search.SceneStart
public import LPTLCT.Upper.Sectors.Separation

@[expose] public section

section

noncomputable section

/-! # Separated gates and simultaneous physical returns -/

namespace LargeTransversals.Upper.Cube

open Finset SimpleGraph Search Search.Schedule

variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : Set (Finset V)} {X D : Finset V} {b : ArmParams}
    {k m s Δ M j : ℕ} {ξ : ℝ}

/-- A uniform threshold for the return argument. -/
structure ReturnScale (ξ : ℝ) (k M : ℕ) : Prop where
  large : Schedule.Large ξ k M
  line : Cube.width ξ k ≤ unitCost k
  rounding : 32 ≤ (k : ℝ) ^ (η ξ / 1000)
  spread : ∀ d g : ℕ, 100 * scale M ≤ d → g = d / (100 * scale M) →
    (GateSet.width d g : ℝ) ≤ (k : ℝ) ^ (η ξ / 1000)

/-- The raw gates use the original track numbering.  Their incidence
lists may be restricted by the subsequent sampling. -/
structure Raw (z : Arms G F X 0 b) {R : Field G F z.d.support.toFinset m s (logK k)}
    (B : Bucket R Δ (Cube.width ξ k)) where
  raw : Finset ℕ
  room : GateSet.Room z.t.p.length z.d.length raw
  gate : ∀ y ∈ raw, z.t.p.getVert y ∈ B.gates
  away : ∀ y ∈ raw, ∀ i, z.t.p.getVert y ≠ (R.row i).base
  lower : (B.gates.card : ℝ) ≤ (k : ℝ) ^ (η ξ / 64) * raw.card
  upper : raw.card ≤ B.gates.card

/-- A local sparsity estimate allowing an additive exception set. -/
def PoolBound (z : Arms G F X 0 b) (R : Field G F z.d.support.toFinset m s (logK k))
    (g : ℕ) (ξ : ℝ) : Prop :=
  R.pool ⊆ z.P ∧ ∀ U ⊆ R.pool,
    (U.card : ℝ) ≤ ((U.image z.t.idx).image (Grid.basic z.t.p.length g)).card *
      (k : ℝ) ^ (η ξ / 100) + m * (k : ℝ) ^ (gain ξ / 2)

/-- The output of the physical step.  In particular all issuing
intervals point forward on the reverse track, while the physical
gate names remain in the original numbering. -/
structure Returned (z : Arms G F X 0 b) (wall : Finset V)
    (k j : ℕ) (keep : Finset ℕ) where
  good : Finset ℕ
  sub : good ⊆ keep
  room : GateSet.Room z.t.p.length z.d.length good
  clear : GateSet.Clear z.t wall z.d.length good
  fans : GateFans z wall (logK k) (spent k (j+1)) z.t good
  forward : ForwardGates z wall (logK k) (spent k (j+1)) (unitCost k) z.t.reverse
    (good.image (Pattern.flip true z.t.p.length))
  loss : keep.card ≤ good.card + 3*(Reserve.blocks z.t
    (z.d.length/(100*b.scale)) wall).card + 1 + b.bad

end LargeTransversals.Upper.Cube

end

end

section

noncomputable section

/-! # Uniform threshold and numerical losses at one physical step -/

namespace LargeTransversals.Upper.Cube

open Filter Search Search.Schedule Real

variable {ξ : ℝ} {k M j : ℕ}

theorem eventually_returnScale (pos : 0 < ξ) (small : ξ ≤ 1/1000) (M : ℕ) :
    ∀ᶠ k : ℕ in atTop, ReturnScale ξ k M := by
  have ep : 0 < η ξ / 1000 := by unfold η; positivity
  have loss : 0 < ξ - 2*gain ξ := by unfold gain; linarith
  have lo : 0 ≤ 1-ξ+2*gain ξ := by unfold gain; linarith
  filter_upwards [Schedule.eventually_large pos M,
    GateSet.eventually_width pos (show 0 < scale M by have := large_scale M; omega),
    ClockBill.eventually_polylog 6 2 loss,Parents.eventually_power ep 32,
    eventually_ge_atTop (1 : ℕ)] with k l sp extra big base
  refine ⟨l,?_,big,sp⟩
  have hk : (1 : ℝ) ≤ k := by exact_mod_cast base
  have hp := zero_lt_one.trans_le hk
  have le : (Cube.width ξ k : ℝ) ≤ (k : ℝ)^(1-ξ+2*gain ξ)*2 := by
    have one := one_le_rpow hk lo
    have ce := Nat.ceil_lt_add_one (rpow_pos_of_pos hp (1-ξ+2*gain ξ)).le
    unfold Cube.width
    linarith
  have bound : (Cube.width ξ k : ℝ)*(logK k : ℝ)^6 ≤ k := by
    calc
      _ ≤ (k : ℝ)^(1-ξ+2*gain ξ)*2*(logK k : ℝ)^6 :=
        mul_le_mul_of_nonneg_right le (by positivity)
      _ ≤ (k : ℝ)^(1-ξ+2*gain ξ)*(k : ℝ)^(ξ-2*gain ξ) := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left extra (by positivity)
      _ = (k : ℝ) := by
        rw [← rpow_add hp,show 1-ξ+2*gain ξ+(ξ-2*gain ξ) = 1 by ring,rpow_one]
  exact (Nat.le_div_iff_mul_le (Nat.pow_pos (Nat.succ_pos _))).mpr (by exact_mod_cast bound)

namespace ReturnScale

variable (t : ReturnScale ξ k M)
include t

theorem base : (1 : ℝ) ≤ k := by
  have huge := t.large.huge
  have := large_scale M
  exact_mod_cast (by omega : 1 ≤ k)

theorem positive : (0 : ℝ) < k := zero_lt_one.trans_le t.base

theorem two : 2 ≤ logK k := by have := t.large.log_min; omega

theorem bill (hj : j ≤ M) :
    2*(spent k j + unitCost k + Cube.width ξ k) + unitCost k ≤ k / logK k ^ 3 :=
  t.large.bill hj le_rfl t.line

theorem next (j : ℕ) :
    spent k j + unitCost k + Cube.width ξ k ≤ spent k (j+1) :=
  Schedule.next_cost le_rfl t.line

theorem log_weight : 1 ≤ (k : ℝ)^(η ξ / 1000) :=
  le_trans (by norm_num) t.rounding

theorem grow {a b : ℝ} (h : a + η ξ/1000 ≤ b) :
    32*(k : ℝ)^a ≤ (k : ℝ)^b := by
  have hp := t.positive
  rw [mul_comm]
  refine (mul_le_mul_of_nonneg_left t.rounding (rpow_pos_of_pos hp a).le).trans ?_
  rw [← rpow_add hp]
  exact rpow_le_rpow_of_exponent_le t.base h

end ReturnScale

end LargeTransversals.Upper.Cube

end

end

section

noncomputable section

/-! # From a dispersed bucket to separated gate coordinates

The support of the pool in any collection of blocks is enough. The
exceptional part of the pool is paid for by the growth in gate count,
and the loss factor on the raw gates is much smaller.
-/

namespace LargeTransversals.Upper.Cube

open Real Finset SimpleGraph Search Search.Schedule

variable {ξ : ℝ} {k M m h w y Δ s g : ℕ}

private theorem raw_bound (t : ReturnScale ξ k M) (pos : 0 < ξ)
    (hm : 1 ≤ m) (hw : (w : ℝ) ≤ (k : ℝ)^(η ξ/1000))
    (many : (m : ℝ)*(k : ℝ)^(gain ξ) ≤ h)
    (sparse : (h : ℝ) ≤ ((w*(y+2)+m : ℕ) : ℝ)*(k : ℝ)^(η ξ/100) +
      m*(k : ℝ)^(gain ξ/2)) :
    (h : ℝ) ≤ (k : ℝ)^(η ξ/64)*y := by
  have hp := t.positive
  have pη : 0 < η ξ := by unfold η; positivity
  have mp : (1 : ℝ) ≤ m := by exact_mod_cast hm
  let a := η ξ/1000 + η ξ/100
  have le : a ≤ gain ξ/2 := by unfold a η gain; linarith
  have shrink : 32*(m : ℝ)*(k : ℝ)^(gain ξ/2) ≤ h := by
    rw [mul_assoc, mul_left_comm]
    exact (mul_le_mul_of_nonneg_left
      (t.grow (show gain ξ/2 + η ξ/1000 ≤ gain ξ by unfold gain η; linarith))
        (Nat.cast_nonneg _)).trans many
  have product : (w : ℝ)*(k : ℝ)^(η ξ/100) ≤ (k : ℝ)^a := by
    unfold a
    rw [rpow_add hp]
    exact mul_le_mul_of_nonneg_right hw (by positivity)
  have term : (m : ℝ)*(k : ℝ)^(η ξ/100) ≤ (m : ℝ)*(k : ℝ)^(gain ξ/2) :=
    mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_le t.base
      (le_trans (by unfold a; linarith) le)) (Nat.cast_nonneg _)
  have small : (w : ℝ)*(k : ℝ)^(η ξ/100) ≤ (m : ℝ)*(k : ℝ)^(gain ξ/2) :=
    (product.trans (rpow_le_rpow_of_exponent_le t.base le)).trans
      (le_mul_of_one_le_left (by positivity) mp)
  have main := mul_le_mul_of_nonneg_right product (Nat.cast_nonneg y)
  have bill := mul_le_mul_of_nonneg_right
    (t.grow (show a + η ξ/1000 ≤ η ξ/64 by unfold a; linarith))
    (Nat.cast_nonneg y)
  push_cast at sparse
  linarith only [sparse,shrink,term,small,main,bill,Nat.cast_nonneg (α := ℝ) h]

variable {V ι : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : Set (Finset V)} {X D : Finset V} {b : ArmParams}
    {z : Arms G F X 0 b} {R : Field G F z.d.support.toFinset m s (logK k)}
    {B : Bucket R Δ (Cube.width ξ k)}

/-- Thin to distinct, well-spaced real positions, excluding all old bases. -/
theorem raw_of_pool (z : Arms G F X 0 b)
    {R : Field G F z.d.support.toFinset m s (logK k)} (B : Bucket R Δ (Cube.width ξ k))
    (t : ReturnScale ξ k M) (pos : 0 < ξ) (hm : 1 ≤ m)
    (hw : (GateSet.width z.d.length g : ℝ) ≤ (k : ℝ)^(η ξ/1000))
    (many : (m : ℝ)*(k : ℝ)^(gain ξ) ≤ B.gates.card)
    (pool : PoolBound z R g ξ) : Nonempty (Raw z B) := by
  obtain ⟨Y,room,gate,away,cover⟩ := B.spread z.t (B.sub.trans pool.1) g z.d.length
  have pay := (pool.2 _ B.sub).trans (add_le_add_left
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr cover)
      (rpow_nonneg (Nat.cast_nonneg k) (η ξ/100))) _)
  have upper : Y.card ≤ B.gates.card :=
    card_le_card_of_injOn z.t.p.getVert gate (fun i hi j hj eq =>
      z.t.hp.getVert_injOn (room.range i hi) (room.range j hj) eq)
  exact ⟨⟨Y,room,gate,away,raw_bound t pos hm hw many pay,upper⟩⟩

namespace Raw

variable (r : Raw z B)

abbrev parents (_r : Raw z B) (y : ℕ) := B.parents (z.t.p.getVert y)

theorem inj : Set.InjOn z.t.p.getVert ↑r.raw :=
  fun i hi j hj eq => z.t.hp.getVert_injOn (r.room.range i hi) (r.room.range j hj) eq

theorem row_degree (degrees : ∀ i, (B.gates.filter (fun y => i ∈ B.parents y)).card ≤ k)
    (i : Fin m) : (r.raw.filter (fun y => i ∈ r.parents y)).card ≤ k := by
  refine (card_le_card_of_injOn z.t.p.getVert (t := B.gates.filter (fun y => i ∈ B.parents y))
    ?_ ?_).trans (degrees i)
  · intro y hy
    exact mem_filter.mpr ⟨r.gate _ (mem_filter.mp hy).1,(mem_filter.mp hy).2⟩
  · exact r.inj.mono (show (↑(r.raw.filter (fun y => i ∈ r.parents y)) : Set ℕ) ⊆ ↑r.raw from
      fun _ h => (mem_filter.mp h).1)

/-- Feed the physical degree and incidence bounds directly into the
two-stage sampling procedure. -/
theorem samplingData [DecidableEq ι] (gl : Global G F z.d.support.toFinset X ξ k)
    (lv : Level ξ k m s R)
    (mass : (m : ℝ)*(k : ℝ)^(1-η ξ/4) ≤ (Δ : ℝ)*B.gates.card)
    (degree : ∀ y ∈ B.gates, (B.parents y).card = Δ)
    (group : Fin m → ι)
    (few : ((univ.image group).card : ℝ)*(k : ℝ)^(1-100*η ξ) ≤ m) :
    Sampling.Data ξ k Δ r.raw r.parents group := by
  have hk : (1 : ℝ) ≤ k := by exact_mod_cast (le_trans (by decide : 1 ≤ 2) gl.big)
  have hp := zero_lt_one.trans_le hk
  have many : 0 < (m : ℝ) := (rpow_pos_of_pos hp _).trans_le lv.mlo
  have hξ := gl.pos
  have bound : (m : ℝ) ≤ (k : ℝ)^(3 : ℝ) :=
    lv.mhi.trans (rpow_le_rpow_of_exponent_le hk (by unfold η; linarith))
  norm_num at bound
  refine ⟨by exact_mod_cast many,by exact_mod_cast bound,
    (Nat.cast_le.mpr (r.upper.trans (card_le_card B.sub))).trans lv.terminals,
    fun i h => degree _ (r.gate i h),?_,few⟩
  apply le_of_mul_le_mul_left _ (rpow_pos_of_pos hp (η ξ/64))
  rw [mul_left_comm,← rpow_add hp,mul_left_comm]
  exact (mul_le_mul_of_nonneg_left
    (rpow_le_rpow_of_exponent_le hk (by unfold η; linarith)) many.le).trans
      (mass.trans (mul_le_mul_of_nonneg_left r.lower (Nat.cast_nonneg _)))

end Raw

end LargeTransversals.Upper.Cube

end

end

section

noncomputable section

/-! # Simultaneous returns to the stable cycle and high-cost reverse windows

The starting set, the parent lists and the final gate coordinates all use
the original numbering.  The physical windows of every positive generation
are read along the reverse track. No choice of earlier cuts is needed.
-/

namespace LargeTransversals.Upper.Cube

open Finset SimpleGraph Search Search.Schedule

variable {V ι : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : Set (Finset V)} {X D : Finset V} {b : ArmParams}
    {k m s Δ M j : ℕ} {ξ : ℝ}
    {z : Arms G F X 0 b} {R : Field G F z.d.support.toFinset m s (logK k)}
    {B : Bucket R Δ (Cube.width ξ k)}
    {wall wall' : Finset V} {keep : Finset ℕ} {sample : Finset (Fin m)}

/-- The old return paths need to avoid only the sampled rows. Initially
only the corresponding original links need to be protected. -/
structure ReturnSupport (z : Arms G F X 0 b)
    (R : Field G F z.d.support.toFinset m s (logK k)) (j : ℕ)
    (sample : Finset (Fin m)) (wall' : Finset V) where
  earlier : Finset V
  paths : BackNet z earlier (logK k) (spent k j) (fun i : ↥sample => (R.row i.val).base)
  extend : earlier ⊆ wall'
  free : ∀ i ∈ sample, Disjoint earlier ((R.row i).C ∪ (R.row i).J)
  cover : ∀ i ∈ sample, (R.row i).C ∪ (R.row i).J ⊆ wall'
  start : ∀ i ∈ sample, h F z.d.support.toFinset (R.row i).J ≤ unitCost k

namespace ReturnSupport

variable (A : ReturnSupport z R j sample wall')

include A in
theorem extract (B : Bucket R Δ (Cube.width ξ k))
    (gl : Global G F z.d.support.toFinset X ξ k)
    (fit : b.Fits k (Fintype.card V) 0)
    (std : Standard k (scale M) b) (t : ReturnScale ξ k M)
    (depth : j ≤ M) (gp : 0 < z.d.length/(100*b.scale))
    (room : GateSet.Room z.t.p.length z.d.length keep)
    (gate : ∀ y ∈ keep, z.t.p.getVert y ∈ B.gates)
    (many : ∀ y ∈ keep, 2*logK k ≤ (B.parents (z.t.p.getVert y) ∩ sample).card) :
    Nonempty (Returned z wall' k j keep) := by
  let dirty := Reserve.blocks z.t (z.d.length/(100*b.scale)) wall'
  have marked : ∀ i ≤ z.t.p.length, z.t.p.getVert i ∈ wall' →
      Grid.basic z.t.p.length (z.d.length/(100*b.scale)) i ∈ dirty :=
    fun i hi h => Reserve.mem_blocks.mpr ⟨i,hi,h,rfl⟩
  have fit' : b.Fits (τ F) (Fintype.card V) 0 := by rw [gl.tau]; exact fit
  have bill := (t.bill depth).trans_eq std.w.symm
  obtain ⟨good,sub,N,loss⟩ := BackNet.next_clean fit' gl.intersect
    (fun _ h => (gl.best _ h).connectedOn) R B sample z.t keep dirty
    A.paths A.extend A.free A.cover A.start (Nat.succ_pos _) bill gp
    (Nat.div_le_self _ _) marked room gate many
  let Fwd : ForwardGates z wall' (logK k) (spent k j + unitCost k + Cube.width ξ k)
      (unitCost k) z.t.reverse (good.image (Pattern.flip true z.t.p.length)) := by
    have f := (NewGates.forward (z := z) (Y := good) false N).2.2.2
    change ForwardGates _ _ _ _ _ _ ((good.image id).image (Pattern.flip true _)) at f
    rwa [image_id] at f
  refine ⟨⟨good,sub,N.room,N.clear,FanNet.widen N.fans le_rfl (t.next j),
    ⟨Fwd.room,Fwd.clear,FanNet.widen Fwd.fans le_rfl (t.next j),Fwd.cost⟩,loss⟩⟩

theorem sampled [DecidableEq ι] (r : Raw z B)
    {group : Fin m → ι} {weight : Fin m → ℝ}
    (U : Sampling.Reserved ξ k r.raw r.parents group weight)
    (A : ReturnSupport z R j U.sample wall')
    (gl : Global G F z.d.support.toFinset X ξ k)
    (fit : b.Fits k (Fintype.card V) 0)
    (std : Standard k (scale M) b) (t : ReturnScale ξ k M)
    (depth : j ≤ M) (gp : 0 < z.d.length/(100*b.scale)) :
    Nonempty (Returned z wall' k j U.keep) := by
  refine A.extract B gl fit std t depth gp (r.room.subset U.sub)
    (fun i hi => r.gate i (U.sub hi)) ?_
  intro y hy
  have sub : U.options y ⊆ B.parents (z.t.p.getVert y) ∩ U.sample :=
    subset_inter (U.source _ hy) (U.chosen _ hy)
  have enough : 2*logK k ≤ logK k ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right _ t.two
  exact enough.trans ((U.supply y hy).trans (card_le_card sub))

end ReturnSupport

namespace Returned

variable (e : Returned z wall k j keep)

theorem outside : ∀ y ∈ e.good, z.t.p.getVert y ∉ wall :=
  e.clear.outside e.room.range

theorem fee {S : Inherit.Frame z.t}
    (reserve : S.reserve = wall) (sub : S.roots ⊆ e.good) :
    FrameRoutes z S (logK k) (spent k (j+1)) := by
  right
  rw [reserve]
  exact e.fans.restrict sub

theorem routes {f : ι → ℕ} (base : ι → V)
    (hf : ∀ i, f i ∈ e.good) (eq : ∀ i, z.t.p.getVert (f i) = base i) :
    FanNet z wall (logK k) (spent k (j+1)) base := by
  have same : (fun i => z.t.p.getVert (f i)) = base := funext eq
  rw [← same]
  exact FanNet.reindex e.fans (fun i => ⟨f i,hf i⟩)

theorem reverse_card :
    (e.good.image (Pattern.flip true z.t.p.length)).card = e.good.card :=
  GateSet.flip_card _ e.room.range

theorem kept (Y : Finset ℕ) (sub : Y ⊆ e.good) :
    ForwardGates z wall (logK k) (spent k (j+1)) (unitCost k) z.t.reverse
      (Y.image (Pattern.flip true z.t.p.length)) :=
  e.forward.subset (image_mono _ sub)

end Returned
end LargeTransversals.Upper.Cube

end

end

section

noncomputable section

/-! # Counting the usable next generation

The gain of the physical bucket pays for the discarded reference gates,
the old reserved blocks and the low-arm exceptions.  The estimate also
keeps the incidence lower bound for later classification by parent groups.
-/

namespace LargeTransversals.Upper.Cube

open Real Finset SimpleGraph Search Search.Schedule

variable {V ι : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : Set (Finset V)} {X : Finset V} {b : ArmParams}
    {k m s Δ M j n d q y h a : ℕ} {ξ : ℝ}
    {z : Arms G F X 0 b} {R : Field G F z.d.support.toFinset m s (logK k)}
    {B : Bucket R Δ (Cube.width ξ k)} {wall : Finset V}

private theorem discard (t : ReturnScale ξ k M) (pos : 0 < ξ)
    (rows : (k : ℝ)^(1-η ξ) ≤ m)
    (growth : (m : ℝ)*(k : ℝ)^(gain ξ) ≤ h)
    (survive : (h : ℝ) ≤ (k : ℝ)^(η ξ/32)*q)
    (dirty : (d : ℝ)*(k : ℝ)^(η ξ) ≤ h)
    (bad : a ≤ k) (loss : q ≤ y + 3*d + 1 + a) :
    q ≤ 2*y := by
  have hp := t.positive
  have hη : 0 < η ξ := by unfold η; positivity
  have H : (k : ℝ)^(1-η ξ+gain ξ) ≤ h := by
    rw [rpow_add hp]
    exact (mul_le_mul_of_nonneg_right rows (by positivity)).trans growth
  have K : 32*(k : ℝ) ≤ q := by
    apply le_of_mul_le_mul_left _ (rpow_pos_of_pos hp (η ξ/32))
    have eq : (k : ℝ) ^ (η ξ/32) * k = (k : ℝ)^(η ξ/32+1) := by
      rw [rpow_add hp,rpow_one]
    rw [mul_left_comm,eq]
    refine (t.grow ?_).trans (H.trans survive)
    unfold η gain
    linarith
  have D : 32*(d : ℝ) ≤ q := by
    apply le_of_mul_le_mul_left _ (rpow_pos_of_pos hp (η ξ/32))
    rw [mul_left_comm,mul_comm ((k : ℝ) ^ (η ξ/32)),← mul_assoc]
    have cap := t.grow (show η ξ/32 + η ξ/1000 ≤ η ξ by linarith)
    refine le_trans ?_ (dirty.trans survive)
    linarith only [mul_le_mul_of_nonneg_left cap (Nat.cast_nonneg d)]
  have p : 1 ≤ k := by exact_mod_cast t.base
  have kq : 32*k ≤ q := by exact_mod_cast K
  have dq : 32*d ≤ q := by exact_mod_cast D
  omega

namespace Raw

variable (r : Raw z B) {group : Fin m → ι} {weight : Fin m → ℝ}
    (U : Sampling.Reserved ξ k r.raw r.parents group weight)

theorem survive (t : ReturnScale ξ k M) :
    (B.gates.card : ℝ) ≤ (k : ℝ)^(η ξ/32)*U.keep.card := by
  have h := r.lower.trans (mul_le_mul_of_nonneg_left U.gates
    (rpow_pos_of_pos t.positive _).le)
  rw [← mul_assoc,← rpow_add t.positive, show η ξ/64 + η ξ/64 = η ξ/32 by ring] at h
  exact h

theorem half (t : ReturnScale ξ k M) (pos : 0 < ξ)
    (lv : Level ξ k m s R)
    (growth : (m : ℝ)*(k : ℝ)^(gain ξ) ≤ B.gates.card)
    (dirty : ((Reserve.blocks z.t (z.d.length/(100*b.scale)) wall).card : ℝ)*
      (k : ℝ)^(η ξ) ≤ B.gates.card)
    (bad : b.bad ≤ k) (e : Returned z wall k j U.keep) :
    U.keep.card ≤ 2*e.good.card :=
  discard t pos lv.mlo growth (r.survive U t) dirty bad e.loss

/-- The full loss from the original bucket to the cleaned gate set
is bounded by a factor of k to the power η/16. -/
theorem many (t : ReturnScale ξ k M) (pos : 0 < ξ)
    (lv : Level ξ k m s R)
    (growth : (m : ℝ)*(k : ℝ)^(gain ξ) ≤ B.gates.card)
    (dirty : ((Reserve.blocks z.t (z.d.length/(100*b.scale)) wall).card : ℝ)*
      (k : ℝ)^(η ξ) ≤ B.gates.card)
    (bad : b.bad ≤ k) (e : Returned z wall k j U.keep) :
    (B.gates.card : ℝ) ≤ (k : ℝ)^(η ξ/16)*e.good.card := by
  have hl := r.half U t pos lv growth dirty bad e
  have h : (U.keep.card : ℝ) ≤ 2 * e.good.card := by exact_mod_cast hl
  have gain := t.grow (show η ξ/32 + η ξ/1000 ≤ η ξ/16 by unfold η; linarith)
  refine ((r.survive U t).trans (mul_le_mul_of_nonneg_left h (by positivity))).trans ?_
  have p := (rpow_pos_of_pos t.positive (η ξ/32)).le
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by linarith only [p,gain]) (Nat.cast_nonneg _)

/-- The number of gates at this point grows by a fixed power. -/
theorem growth_good (t : ReturnScale ξ k M) (pos : 0 < ξ)
    (lv : Level ξ k m s R)
    (growth : (m : ℝ)*(k : ℝ)^(gain ξ) ≤ B.gates.card)
    (dirty : ((Reserve.blocks z.t (z.d.length/(100*b.scale)) wall).card : ℝ)*
      (k : ℝ)^(η ξ) ≤ B.gates.card)
    (bad : b.bad ≤ k) (e : Returned z wall k j U.keep) :
    (m : ℝ)*(k : ℝ)^(gain ξ - η ξ/16) ≤ e.good.card := by
  apply le_of_mul_le_mul_left _ (rpow_pos_of_pos t.positive (η ξ/16))
  rw [mul_left_comm,← rpow_add t.positive, add_sub_cancel]
  exact growth.trans (r.many U t pos lv growth dirty bad e)

end Raw

end LargeTransversals.Upper.Cube

end

end

section

noncomputable section

/-! # The return invariant on a common physical frame

The ordering data of separate classes are not needed for physical returns.
At generation zero only the sampled initial tails are used in the new wall.
At each positive generation the fan property holds on the whole gate set.
-/

namespace LargeTransversals.Upper.Cube

open SimpleGraph Finset Search Search.Schedule

variable {V ι : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : Set (Finset V)} {X : Finset V} {b : ArmParams}
    {k m s Δ M j g cap w time : ℕ} {ξ : ℝ}
    {z : Arms G F X 0 b} {R : Field G F z.d.support.toFinset m s (logK k)}
    {B : Bucket R Δ (Cube.width ξ k)}
    {wall wall' : Finset V} {keep : Finset ℕ} {sample : Finset (Fin m)}
    {S : Inherit.Frame z.t}

/-- Simultaneous return information independent of the ordering data
used in each individual group. -/
abbrev Routes (z : Arms G F X 0 b) (S : Inherit.Frame z.t) (k j : ℕ) :=
  FrameRoutes z S (logK k) (spent k j)

namespace Routes

theorem initial (z : Arms G F X 0 b) (std : Standard k (scale M) b) :
    Routes z (Inherit.Frame.initial z) k 0 := by
  apply (FrameRoutes.initial z _).widen
  simpa only [spent,unitCost,Nat.mul_zero,zero_add,one_mul] using
    std.f.trans (log_power k (by decide : 6 ≤ 12))

theorem restrict (h : Routes z S k j) (Y : Finset ℕ) (sub : Y ⊆ S.roots) :
    Routes z (S.restrict Y sub) k j := FrameRoutes.restrict h _ _

/-- Route all rows, including the initial case where the available
paths are the original links and the terminal pool lies on the track. -/
theorem back (h : Routes z S k j) (gl : Global G F z.d.support.toFinset X ξ k)
    (t : ReturnScale ξ k M) (depth : j ≤ M)
    (rows : Fin m → Row G F z.d.support.toFinset s (logK k))
    (pos : Fin m → ℕ) (distinct : Function.Injective pos)
    (roots : ∀ i, pos i ∈ S.roots)
    (base : ∀ i, (rows i).base = z.t.p.getVert (pos i))
    (apart : Pairwise fun i l => Disjoint (rows i).J (rows l).J)
    (free : ∀ i, Disjoint S.reserve ((rows i).C ∪ (rows i).J))
    (tail : ∀ i l, Disjoint (S.tail (pos l)) ((rows i).C ∪ (rows i).J))
    (off : ∀ l, Disjoint (S.tail (pos l)) z.P)
    {pool : Finset V} (onP : pool ⊆ z.P) : BackReturns rows pool := by
  have price : logK k ^ 5 * spent k j ≤ τ F :=
    (t.large.spent_le depth le_rfl).trans_eq gl.tau.symm
  have same : (fun i => (rows i).base) = (fun i => z.t.p.getVert (pos i)) := funext base
  rcases h with ⟨ground,le⟩ | net
  · let tails := univ.biUnion (fun i => S.tail (pos i))
    have paths : BackNet z tails (logK k) (spent k j) (fun i => (rows i).base) := by
      rw [same]
      exact FrameRoutes.ground ground le pos distinct roots (fun i =>
        subset_biUnion_of_mem (fun l => S.tail (pos l)) (mem_univ i)) _
    apply BackNet.returns rows paths price _ _ (Nat.succ_pos _)
    · intro i
      refine Finset.disjoint_left.mpr ?_
      intro v hv hi
      obtain ⟨l,_,hl⟩ := mem_biUnion.mp hv
      exact Finset.disjoint_left.mp (tail i l) hl hi
    · refine disjoint_union_right.mpr
        ⟨Finset.disjoint_left.mpr ?_,Disjoint.mono_left onP z.miss.symm⟩
      intro v hv ht
      obtain ⟨l,_,hl⟩ := mem_biUnion.mp ht
      exact Finset.disjoint_left.mp (off l) hl (onP hv)
  · have fans : FanNet z S.reserve (logK k) (spent k j) (fun i => (rows i).base) := by
      rw [same]
      exact FanNet.reindex net (fun i => ⟨pos i,roots i⟩)
    exact FanNet.returns rows fans price free apart pool

/-- Only the current sample is pulled back across the older choices. -/
def support (h : Routes z S k j)
    (R : Field G F z.d.support.toFinset m s (logK k)) (sample : Finset (Fin m))
    (pos : Fin m → ℕ) (distinct : Function.Injective pos)
    (roots : ∀ i, pos i ∈ S.roots)
    (base : ∀ i, (R.row i).base = z.t.p.getVert (pos i))
    (free : ∀ i ∈ sample, Disjoint S.reserve ((R.row i).C ∪ (R.row i).J))
    (tail : ∀ i ∈ sample, ∀ l ∈ sample, Disjoint (S.tail (pos l)) ((R.row i).C ∪ (R.row i).J))
    (old : S.reserve ⊆ wall') (tails : ∀ i ∈ sample, S.tail (pos i) ⊆ wall')
    (includeRows : ∀ i ∈ sample, (R.row i).C ∪ (R.row i).J ⊆ wall')
    (price : ∀ i ∈ sample, Upper.h F z.d.support.toFinset (R.row i).J ≤ unitCost k) :
    ReturnSupport z R j sample wall' where
  earlier := S.reserve ∪ sample.biUnion fun i => S.tail (pos i)
  paths := by
    let f := fun i : ↥sample => pos i.val
    have eq : (fun i : ↥sample => (R.row i.val).base) =
        (fun i : ↥sample => z.t.p.getVert (f i)) := funext (fun i => base i.val)
    rw [eq]
    exact h.supply f (fun _ _ e => Subtype.ext (distinct e)) (fun i => roots i.val)
      subset_union_left (fun i => (subset_biUnion_of_mem (fun l => S.tail (pos l))
        i.property).trans subset_union_right)
  extend := by
    refine union_subset old ?_
    intro v hv
    obtain ⟨i,hi,hv⟩ := mem_biUnion.mp hv
    exact tails i hi hv
  free := by
    intro i hi
    refine disjoint_union_left.mpr ⟨free i hi, Finset.disjoint_left.mpr ?_⟩
    intro v hv hv'
    obtain ⟨l,hl,hv⟩ := mem_biUnion.mp hv
    exact Finset.disjoint_left.mp (tail i hi l hl) hv hv'
  cover := includeRows
  start := price

/-- Use an actual scene with the enlarged wall already defined by its
basic-block closure. -/
def scene (h : Routes z S k j)
    (sc : Reserve.Scene z.t S m g z.d.length cap w)
    (att : Reserve.Attached sc R.row time (unitCost k))
    (sample : Finset (Fin m)) : ReturnSupport z R j sample (sc.wall sample) :=
  h.support R sample sc.pos sc.pos_injective sc.roots att.base_eq
    (fun i _ => att.free i) (fun i _ l _ =>
      (sc.current_tail i l).symm.mono_right (att.kept i))
    (sc.extend _) (fun i hi => (sc.links i).trans (sc.cover hi))
    (fun i hi => (att.within i).trans (sc.cover hi)) (fun i _ => att.cost i)

end Routes

end LargeTransversals.Upper.Cube

end

end

section

noncomputable section

/-! # Terminal sparsity in both track orientations -/

namespace LargeTransversals.Upper.Cube

open Finset SimpleGraph Search Search.Schedule

variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : Set (Finset V)} {X D : Finset V} {b : ArmParams}
    {k m s M g : ℕ} {ξ : ℝ}
    {z : Arms G F X 0 b} {R : Field G F z.d.support.toFinset m s (logK k)}

namespace PoolBound

/-- It suffices to bound the collisions on the whole pool. Taking
subsets cannot increase the excess over the number of represented blocks. -/
theorem of_total (hk : (1 : ℝ) ≤ k) (hξ : 0 < ξ) (onP : R.pool ⊆ z.P)
    (total : (R.pool.card : ℝ) ≤ (Reserve.blocks z.t g R.pool).card +
      m * (k : ℝ)^(gain ξ / 2)) :
    PoolBound z R g ξ := by
  let f := Grid.basic z.t.p.length g ∘ z.t.idx
  have eq (Q : Finset V) (sub : Q ⊆ z.P) : Reserve.blocks z.t g Q = Q.image f := by
    rw [Reserve.blocks,inter_eq_left.mpr sub,image_image]
  rw [eq R.pool onP] at total
  refine ⟨onP,fun U sub => ?_⟩
  have cover : R.pool ⊆ U ∪ (R.pool \ U) := by
    intro y hy
    by_cases h : y ∈ U
    · exact mem_union_left _ h
    · exact mem_union_right _ (mem_sdiff.mpr ⟨hy,h⟩)
  have bound := card_le_card (image_mono f cover)
  rw [image_union] at bound
  have le := bound.trans ((card_union_le _ _).trans (Nat.add_le_add_left card_image_le _))
  rw [card_sdiff_of_subset sub] at le
  have ne := card_le_card sub
  have less : (R.pool.image f).card + U.card ≤ (U.image f).card + R.pool.card := by omega
  have cast : ((R.pool.image f).card : ℝ) + U.card ≤ (U.image f).card + (R.pool.card : ℝ) := by
    exact_mod_cast less
  have ge : (1 : ℝ) ≤ (k : ℝ)^(η ξ/100) :=
    Real.one_le_rpow hk (by unfold η; positivity)
  rw [image_image]
  exact le_trans (by linarith only [total,cast] :
    (U.card : ℝ) ≤ (U.image f).card + m*(k : ℝ)^(gain ξ/2))
      (add_le_add_left (le_mul_of_one_le_right (Nat.cast_nonneg _) ge) _)

/-- Terminal coordinates can be read on the reverse track without
changing the number of represented basic blocks. -/
theorem of_positions (hk : (1 : ℝ) ≤ k) (hξ : 0 < ξ)
    (t : Track G z.P 0) (track : t = z.t ∨ t = z.t.reverse)
    (pool : Finset ℕ) (eq : R.pool = pool.image t.p.getVert)
    (range : ∀ i ∈ pool, i ≤ t.p.length)
    (total : (pool.card : ℝ) ≤ (pool.image (Grid.basic t.p.length g)).card +
      m * (k : ℝ)^(gain ξ / 2)) : PoolBound z R g ξ := by
  have onP : R.pool ⊆ z.P := by
    rw [eq]
    intro v hv
    obtain ⟨i,_,rfl⟩ := mem_image.mp hv
    exact t.mem i
  have idx : R.pool.image t.idx = pool := by
    rw [eq,image_image]
    exact (image_congr (g := id) (fun i hi => t.idx_getVert (range i hi))).trans image_id
  have card : (Reserve.blocks t g R.pool).card = (Reserve.blocks z.t g R.pool).card := by
    rcases track with rfl | rfl
    · rfl
    · exact Reserve.blocks_reverse_card _ _ _
  refine of_total hk hξ onP ?_
  rw [← card,Reserve.blocks,inter_eq_left.mpr onP,idx]
  have small : R.pool.card ≤ pool.card := by rw [eq]; exact card_image_le
  exact (Nat.cast_le.mpr small).trans total

/-- A refined receiver can carry one ordinary terminal. Private and
stationary exceptions cost just their cardinality. -/
theorem of_refined (hk : (1 : ℝ) ≤ k) (hξ : 0 < ξ)
    (t : Track G z.P 0) (track : t = z.t ∨ t = z.t.reverse)
    (pool fixed ordinary : Finset ℕ) (eq : R.pool = pool.image t.p.getVert)
    (range : ∀ i ∈ pool, i ≤ t.p.length)
    (sub : ordinary ⊆ pool)
    (inj : Set.InjOn (Grid.refined t.p.length g fixed) (ordinary : Set ℕ))
    (few : (((pool \ ordinary).card + 2*fixed.card : ℕ) : ℝ) ≤
      m * (k : ℝ)^(gain ξ / 2)) : PoolBound z R g ξ := by
  have cap := (card_le_card (image_mono (Grid.refined t.p.length g fixed) sub)).trans
    (Grid.refined_card _ _ _ _)
  rw [card_image_of_injOn inj] at cap
  have total : pool.card ≤ (pool.image (Grid.basic t.p.length g)).card +
      ((pool \ ordinary).card + 2*fixed.card) := by
    rw [card_sdiff_of_subset sub]
    omega
  refine of_positions hk hξ t track pool eq range ?_
  have cast := Nat.cast_le (α := ℝ) |>.mpr total
  rw [Nat.cast_add] at cast
  exact cast.trans (add_le_add_right few _)

end PoolBound
end LargeTransversals.Upper.Cube

end

end

section

noncomputable section

/-! # The concrete mesh and cost parameters on the original stable cycle -/

namespace LargeTransversals.Upper.Cube

open Finset SimpleGraph Search Search.Schedule

variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : Set (Finset V)} {X D : Finset V} {b : ArmParams}
    {k m s M Δ : ℕ} {ξ : ℝ}
    {z : Arms G F X 0 b} {R : Field G F z.d.support.toFinset m s (logK k)}

namespace ReturnScale

variable (t : ReturnScale ξ k M)
include t

theorem wide (z : Arms G F X 0 b) (std : Standard k (scale M) b) :
    100*b.scale ≤ z.d.length := by
  have enough := t.large.huge
  have old := z.toAnchored.length
  rw [std.r] at old
  rw [std.depth]
  omega

theorem mesh_pos (z : Arms G F X 0 b) (std : Standard k (scale M) b) :
    0 < z.d.length/(100*b.scale) := by
  have h := large_scale M
  exact Nat.div_pos (t.wide z std) (by rw [std.depth]; omega)

theorem mesh_bound (z : Arms G F X 0 b) (std : Standard k (scale M) b) :
    (GateSet.width z.d.length (z.d.length/(100*b.scale)) : ℝ) ≤
      (k : ℝ)^(η ξ/1000) := by
  have large := t.wide z std
  rw [std.depth] at large ⊢
  exact t.spread _ _ large rfl

theorem charge (gl : Global G F D X ξ k) {j : ℕ} (depth : j ≤ M) :
    logK k^5 * spent k j ≤ τ F := (t.large.spent_le depth le_rfl).trans_eq gl.tau.symm

theorem raw (z : Arms G F X 0 b) (std : Standard k (scale M) b)
    {R : Field G F z.d.support.toFinset m s (logK k)}
    (gl : Global G F z.d.support.toFinset X ξ k) (lv : Level ξ k m s R)
    (B : Bucket R Δ (Cube.width ξ k))
    (many : (m : ℝ)*(k : ℝ)^(gain ξ) ≤ B.gates.card)
    (pool : PoolBound z R (z.d.length/(100*b.scale)) ξ) : Nonempty (Raw z B) := by
  have hm : (0 : ℝ) < m := (Real.rpow_pos_of_pos t.positive _).trans_le lv.mlo
  exact raw_of_pool z B t gl.pos (Nat.cast_pos.mp hm) (t.mesh_bound z std) many pool

end ReturnScale

end LargeTransversals.Upper.Cube

end

end

section

noncomputable section

/-! # Trimming the reverse windows to a common issuing cost -/

namespace LargeTransversals.Upper.Cube

open Finset SimpleGraph Search Search.Schedule

variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : Set (Finset V)} {X : Finset V} {b : ArmParams}
    {k s M j i : ℕ} {ξ : ℝ}
    {z : Arms G F X 0 b} {wall : Finset V} {keep Y labels : Finset ℕ}

/-- Coordinates used for the actual search. -/
def reversed (z : Arms G F X 0 b) (Y : Finset ℕ) :=
  Y.image (Pattern.flip true z.t.p.length)

/-- All starts are chosen simultaneously before making any private
search. The same endpoint function works for every subfamily of labels. -/
structure ReturnWindows (z : Arms G F X 0 b) (wall : Finset V) (k : ℕ)
    (labels : Finset ℕ) (s : ℕ) where
  last : ℕ → ℕ
  room : GateSet.Room z.t.p.length z.d.length labels
  bounds : ∀ i ∈ labels, i < last i ∧ last i ≤ z.t.p.length ∧
    last i ≤ i + z.d.length/b.scale
  cost : ∀ i ∈ labels, h F z.d.support.toFinset (z.t.reverse.span (i+1) (last i)) = s
  budget : ∀ i ∈ labels, h F z.d.support.toFinset (z.t.reverse.span i (last i)) ≤ unitCost k
  free : ∀ i ∈ labels, Disjoint (z.t.reverse.span i (last i)) wall

theorem ReturnScale.start_cost (t : ReturnScale ξ k M) (std : Standard k (scale M) b)
    (pos : 1 ≤ b.s) : b.s+1 ≤ unitCost k := by
  have left : b.s+1 ≤ logK k ^ 2 * b.s := by
    have le := Nat.mul_le_mul_right b.s (t.two.trans (Nat.le_self_pow (by decide : (2:ℕ) ≠ 0) _))
    omega
  apply left.trans
  apply (Nat.le_div_iff_mul_le (show 0 < logK k^6 from Nat.pow_pos (Nat.succ_pos _))).mpr
  rw [mul_comm,← mul_assoc,← pow_add,std.s]
  exact Nat.mul_div_le _ _

namespace Returned

variable (e : Returned z wall k j keep)

theorem label_original (hi : i ∈ reversed z Y) (sub : Y ⊆ e.good) :
    z.t.p.length - i ∈ Y := by
  obtain ⟨l,hl,rfl⟩ := mem_image.mp hi
  change z.t.p.length - (z.t.p.length-l) ∈ Y
  rw [Nat.sub_sub_self (e.room.range _ (sub hl))]
  exact hl

theorem label_count (sub : Y ⊆ e.good) : (reversed z Y).card = Y.card :=
  GateSet.flip_card _ (e.room.subset sub).range

theorem windows (sub : Y ⊆ e.good) (pos : 1 ≤ s) (price : s+1 ≤ unitCost k) :
    Nonempty (ReturnWindows z wall k (reversed z Y) s) := by
  let q := e.kept Y sub
  have room : GateSet.Room z.t.p.length z.d.length (reversed z Y) :=
    (e.room.subset sub).turn true
  have take (i : ℕ) (hi : i ∈ reversed z Y) :
      ∃ u, i+1 ≤ u ∧ u ≤ i+z.d.length/b.scale ∧
        h F z.d.support.toFinset (z.t.reverse.span (i+1) u) = s := by
    have high := q.cost i hi
    have ord : i + 1 ≤ i + z.d.length / b.scale := by
      by_contra! short
      have empty : z.t.reverse.span (i+1) (i+z.d.length/b.scale) = ∅ := by
        apply eq_empty_of_forall_notMem
        intro v hv
        obtain ⟨x,lo,up,_⟩ := z.t.reverse.mem_span.mp hv
        omega
      rw [empty,h_empty] at high
      omega
    exact trim_span z.t.reverse.p ord pos ((Nat.le_of_succ_le price).trans high)
  choose! last hlast using take
  have bound (i : ℕ) (hi : i ∈ reversed z Y) : last i ≤ z.t.p.length := by
    have := room.right _ hi
    have := Nat.div_le_self z.d.length b.scale
    have := (hlast _ hi).2.1
    omega
  refine ⟨⟨last,room,fun i hi => ⟨(hlast _ hi).1,bound i hi,(hlast _ hi).2.1⟩,
    fun i hi => (hlast _ hi).2.2,?_,?_⟩⟩
  · intro i hi
    have le : i ≤ last i := Nat.le_of_succ_le (hlast i hi).1
    rw [z.t.reverse.span_split le_rfl le]
    have one : h F z.d.support.toFinset (z.t.reverse.span i i) ≤ 1 := by
      refine (h_le_card _ _ _).trans ?_
      rw [Track.span,walkSpan_singleton,card_singleton]
    exact (h_union_le _ _ _ _).trans ((Nat.add_le_add one (hlast i hi).2.2.le).trans (by omega))
  · intro i hi
    refine Finset.disjoint_left.mpr ?_
    intro v hv
    obtain ⟨x,lo,up,rfl⟩ := z.t.reverse.mem_span.mp hv
    have small := Nat.div_le_self z.d.length b.scale
    have cap := (hlast _ hi).2.1
    exact q.clear i hi x (by rw [Reserve.reverse_length]; exact up.trans (bound _ hi))
      (by unfold Nat.dist; omega)

theorem standard_windows (sub : Y ⊆ e.good) (t : ReturnScale ξ k M)
    (std : Standard k (scale M) b) (fit : b.Fits k (Fintype.card V) 0) :
    Nonempty (ReturnWindows z wall k (reversed z Y) b.s) :=
  e.windows sub fit.positive (t.start_cost std fit.positive)

end Returned

namespace ReturnWindows

variable (q : ReturnWindows z wall k labels s)

def W (i : ℕ) : Forbid.Window := ⟨i+1,q.last i⟩

abbrev pins := Grid.pins labels q.W

theorem pins_card : q.pins.card ≤ 3 * labels.card := Grid.pins_card _ _

theorem pins_mem (hi : i ∈ labels) :
    ({i,i+1,q.last i} : Finset ℕ) ⊆ q.pins :=
  subset_biUnion_of_mem (fun l => {l,(q.W l).lo,(q.W l).hi}) hi

theorem disjoint {l : ℕ} (hi : i ∈ labels) (hl : l ∈ labels) (lt : i < l) :
    q.last i < l := by
  have far := q.room.spaced i hi l hl lt.ne
  rw [Nat.dist_eq_sub_of_le lt.le] at far
  have := (q.bounds _ hi).2.2
  have := Nat.div_le_self z.d.length b.scale
  have := z.cycle.three_le_length
  omega

def restrict (U : Finset ℕ) (sub : U ⊆ labels) : ReturnWindows z wall k U s :=
  ⟨q.last,q.room.subset sub,fun i hi => q.bounds i (sub hi),fun i hi => q.cost i (sub hi),
    fun i hi => q.budget i (sub hi),fun i hi => q.free i (sub hi)⟩

theorem window (std : Standard k (scale M) b) (hi : i ∈ labels) :
    i < q.last i ∧ q.last i ≤ z.t.p.length ∧ 50*(q.last i-i) ≤ z.d.length ∧
      mesh M z.d.length + (q.last i-(i+1)) + 2 ≤ allowance M z.d.length := by
  obtain ⟨lo,up,cap⟩ := q.bounds i hi
  rw [std.depth] at cap
  change q.last i ≤ i + Search.window M z.d.length at cap
  have := Regime.thin M z.d.length
  have := Regime.compare M z.d.length
  unfold allowance
  exact ⟨lo,up,by omega,by omega⟩

end ReturnWindows
end LargeTransversals.Upper.Cube

end

end

section

noncomputable section

/-! # The same truncated windows in each private group search -/

namespace LargeTransversals.Upper.Cube

open Finset SimpleGraph Search Search.Schedule

variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : Set (Finset V)} {X D : Finset V} {b : ArmParams}
    {k s M j : ℕ} {ξ : ℝ}
    {z : Arms G F X 0 b} {wall extra : Finset V} {Y labels fixed : Finset ℕ}

theorem Global.cube_order (gl : Global G F D X ξ k) : Fintype.card V ≤ k^3 := by
  have hk : (1 : ℝ) ≤ k := by exact_mod_cast (le_trans (by decide : 1 ≤ 2) gl.big)
  have h := gl.order.trans (Real.rpow_le_rpow_of_exponent_le hk
    (show 3-ξ ≤ (3 : ℝ) by linarith only [gl.pos]))
  norm_num at h
  exact_mod_cast h

theorem Global.track_bound (z : Arms G F X 0 b)
    (gl : Global G F z.d.support.toFinset X ξ k) : z.t.p.length < 2^bits k := by
  have le := card_le_univ z.P
  rw [z.t.card] at le
  exact (Nat.le_of_succ_le le).trans_lt (Form.depth gl.cube_order)

namespace ReturnScale

variable (t : ReturnScale ξ k M)
include t

theorem mesh (z : Arms G F X 0 b) (std : Standard k (scale M) b) :
    0 < Search.mesh M z.d.length := by
  simpa only [Search.mesh,std.depth] using t.mesh_pos z std

theorem charge_cap (z : Arms G F X 0 b) (std : Standard k (scale M) b) :
    4*((z.hi-z.lo)+12*M*allowance M z.d.length+12*allowance M z.d.length) < z.d.length := by
  have lead : z.hi-z.lo ≤ Search.window M z.d.length := by
    apply (Nat.le_div_iff_mul_le (show 0 < scale M by have := large_scale M; omega)).mpr
    rw [← std.depth,mul_comm]
    exact (Nat.mul_le_mul_right _ (show b.scale ≤ 10*b.scale by omega)).trans z.pieceWidth
  have := Regime.thin M z.d.length
  have := Regime.compare M z.d.length
  have := t.mesh z std
  unfold allowance
  rw [show 12*M*(4*Search.window M z.d.length) = 48*(M*Search.window M z.d.length) by ring]
  omega

/-- The right side depends only on the fixed depth and the coarse width. -/
theorem time (z : Arms G F X 0 b) (std : Standard k (scale M) b) :
    k ≤ (10^7*scale M)*Search.mesh M z.d.length := by
  have low := std.r.ge.trans z.toAnchored.length
  have large := t.wide z std
  rw [std.depth] at large
  have := large_scale M
  have less : k ≤ 10000*z.d.length := by omega
  have hi : z.d.length < 200*scale M*Search.mesh M z.d.length :=
    (Density.widths (by omega : 0 < scale M) large rfl).2.2
  have fact : 10^7*scale M*Search.mesh M z.d.length =
      50000*(200*scale M*Search.mesh M z.d.length) := by ring
  omega

end ReturnScale

namespace ReturnWindows
variable (q : ReturnWindows z wall k labels s)

/-- Old sealed blocks and additional isolated stationary sites are
constant on each refined receiver. -/
theorem blocks {g : ℕ} (sealed : Reserve.Sealed z.t g wall)
    (pins : ∀ v ∈ extra, v ∈ z.P → z.t.reverse.idx v ∈ fixed) :
    ∀ x y, x ≤ z.t.p.length → y ≤ z.t.p.length →
      Grid.refined z.t.p.length g fixed x = Grid.refined z.t.p.length g fixed y →
      z.t.reverse.p.getVert x ∈ wall ∪ extra → z.t.reverse.p.getVert y ∈ wall ∪ extra := by
  intro x y hx hy eq hv
  have x' : x ≤ z.t.reverse.p.length := by rw [Reserve.reverse_length]; exact hx
  have y' : y ≤ z.t.reverse.p.length := by rw [Reserve.reverse_length]; exact hy
  rcases mem_union.mp hv with h | h
  · exact mem_union_left _ (sealed.reverse _ _ x' y'
      (by rw [Reserve.reverse_length]; exact (Grid.refined_parts eq).1) h)
  · have p := pins _ h (z.t.reverse.mem x)
    rw [z.t.reverse.idx_getVert x'] at p
    have same := Grid.refined_single p eq
    exact mem_union_right _ (same ▸ h)

/-- The endpoint function is inherited from the common set of labels,
without changing any costs or projections in the individual groups. -/
def toPrivate (t : ReturnScale ξ k M) (std : Standard k (scale M) b)
    (gl : Global G F z.d.support.toFinset X ξ k)
    (frame : Inherit.Frame z.t)
    (tree : Inherit.Realization z M (allowance M z.d.length) j frame)
    (Y fixed : Finset ℕ) (stop : Finset V)
    (sub : Y ⊆ labels) (roots : ∀ i ∈ Y, z.t.p.length-i ∈ frame.roots)
    (old : frame.reserve ⊆ wall) (reserved : frame.reserve ⊆ stop)
    (tails : ∀ i ∈ Y, frame.tail (z.t.p.length-i) ⊆ stop)
    (blocks : ∀ x y, x ≤ z.t.p.length → y ≤ z.t.p.length →
      Grid.refined z.t.p.length (mesh M z.d.length) fixed x =
        Grid.refined z.t.p.length (mesh M z.d.length) fixed y →
      z.t.reverse.p.getVert x ∈ stop → z.t.reverse.p.getVert y ∈ stop)
    (pins : q.pins ⊆ fixed) :
    Private.Input z M (allowance M z.d.length) j where
  frame := frame
  tree := tree
  wall := stop
  fixed := fixed
  labels := Y
  last := q.last
  g := mesh M z.d.length
  depth := bits k
  pos := t.mesh z std
  depth_ok := Global.track_bound z gl
  limited := by
    have := Regime.thin M z.d.length
    have := Regime.compare M z.d.length
    omega
  time := by
    have := Regime.compare M z.d.length
    have := t.mesh z std
    unfold allowance
    omega
  gain := t.charge_cap z std
  roots := roots
  reserved := reserved
  tails := tails
  blocks := blocks
  window := fun _ hi => q.window std (sub hi)
  disjoint := fun _ hi _ hl => q.disjoint (sub hi) (sub hl)
  pins := fun _ hi => (q.pins_mem (sub hi)).trans pins
  free := fun _ hi => Disjoint.mono_right old (q.free _ (sub hi))

end ReturnWindows

end LargeTransversals.Upper.Cube

end

end

section

noncomputable section

/-! # Sizes and data of the initial search at the cubic threshold -/

namespace LargeTransversals.Upper.Cube.First

open Finset SimpleGraph Filter Search Search.Schedule Real

variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : Set (Finset V)} {X : Finset V} {b : ArmParams}
    {k M g : ℕ} {ξ : ℝ} {z : Arms G F X 0 b}

/-- The time horizon is the actual mesh. The retirement allowance
retains the dependence on that same physical mesh. -/
def limit (ξ : ℝ) (k g : ℕ) :=
  ⌈(k : ℝ)^(2-ξ+1000*η ξ)/(g : ℝ)⌉₊

def volume (ξ : ℝ) (k : ℕ) :=
  ⌊(k : ℝ)^(2-ξ+gain ξ)⌋₊

def rates (z : Arms G F X 0 b) (ξ : ℝ) (k g : ℕ) : Count.Rates :=
  { n := Fintype.card V
    m := b.q
    T := g
    Z := limit ξ k g
    blocks := 2 * (z.t.p.length/g) + 1 + 6*b.q
    singles := 3*b.q
    prefixBlocks := 0
    factor := Form.factor (bits k) 1
    obstacles := 0
    wall := 4*b.q
    banCost := b.q*(b.f+b.q) + b.q
    prefixCost := 1 }

theorem funds (z : Arms G F X 0 b) (ξ : ℝ) (k g : ℕ) :
    Initial.Funds z g (rates z ξ k g) :=
  by
    refine ⟨le_rfl,rfl,le_rfl,le_rfl,le_rfl,le_rfl,?_⟩
    change b.q*(b.f+b.q)+b.q*1 ≤ b.q*(b.f+b.q)+b.q
    rw [Nat.mul_one]

/-- Uniform over the track, the linkage and the marked cycle. -/
structure Scale (ξ : ℝ) (k M : ℕ) : Prop where
  ret : ReturnScale ξ k M
  clock : ClockBill.Scale ξ k Form.exponent
  rows : (k:ℝ)^(1-η ξ/2) ≤ ((k / logK k ^ 28 : ℕ) : ℝ)
  factor : Form.factor (bits k) 1 ≤ logK k ^ Form.exponent

theorem eventually_scale (pos : 0 < ξ) (small : ξ ≤ 1/1000) (M : ℕ) :
    ∀ᶠ k : ℕ in atTop, Scale ξ k M := by
  have ep : 0 < η ξ / 2 := by unfold η; positivity
  have tiny : η ξ / 2 ≤ 1 := by unfold η; linarith
  filter_upwards [eventually_returnScale pos small M,
    ClockBill.eventually_scale pos small Form.exponent,
    ArmScale.eventually_div ep tiny 28, Form.eventually 1] with k t sched rows fac
  exact ⟨t,sched,rows,(fac (bits k) (by unfold bits; omega)).1⟩

/-- The inputs from the stable cycle and its family. -/
structure Context (z : Arms G F X 0 b) (ξ : ℝ) (k M : ℕ) : Prop where
  thresholds : Scale ξ k M
  global : Cube.Global G F z.d.support.toFinset X ξ k
  standard : Standard k (scale M) b
  fit : b.Fits k (Fintype.card V) 0
  order : k*z.d.length ≤ 10^7*Fintype.card V

namespace Context

variable (u : Context z ξ k M)
include u

theorem positive : 0 < mesh M z.d.length := u.thresholds.ret.mesh z u.standard

theorem mesh_eq : mesh M z.d.length = z.d.length/(100*b.scale) := by
  rw [u.standard.depth]
  rfl

theorem limit_ok : 100*(mesh M z.d.length + mesh M z.d.length + 1) ≤ z.d.length := by
  have := Regime.thin M z.d.length
  have := Regime.compare M z.d.length
  have := u.positive
  omega

theorem cover : mesh M z.d.length + z.d.length/b.scale + 2 ≤ allowance M z.d.length := by
  rw [u.standard.depth]
  change mesh M z.d.length + Search.window M z.d.length + 2 ≤ 4 * Search.window M z.d.length
  have := Regime.compare M z.d.length
  have := u.positive
  omega

theorem gain_ok :
    4*((z.hi-z.lo)+12*allowance M z.d.length) < z.d.length := by
  have := u.thresholds.ret.charge_cap z u.standard
  omega

theorem rows_lower : (k : ℝ)^(1-η ξ/2) ≤ b.q := by
  rw [u.standard.q]
  exact u.thresholds.rows

theorem six : 6 ≤ b.q := by
  have g := u.thresholds.clock.large
  have room : (6:ℝ) ≤ (k:ℝ)^ClockBill.margin ξ :=
    (by norm_num : (6:ℝ) ≤ 1000000).trans g.fixed
  have n : (6:ℝ) ≤ b.q := room.trans ((g.mono (by
    unfold ClockBill.margin η
    linarith only [g.small])).trans u.rows_lower)
  exact_mod_cast n

theorem lower : (k : ℝ)^(1-η ξ) ≤ ((b.q/3 : ℕ) : ℝ) := by
  have g := u.thresholds.clock.large
  have size : b.q ≤ 6 * (b.q/3) := by have := u.six; omega
  have mul : (b.q:ℝ) ≤ 6 * ((b.q/3 : ℕ) : ℝ) := by exact_mod_cast size
  apply le_of_mul_le_mul_left _ (by norm_num : (0:ℝ) < 6)
  exact (g.jump (by norm_num) (by unfold ClockBill.margin; linarith only [g.eta_pos])).trans
    (u.rows_lower.trans mul)

theorem qle : b.q ≤ k := u.standard.q.le.trans (Nat.div_le_self _ _)

theorem upper : (((b.q/3 : ℕ)) : ℝ) ≤ (k : ℝ)^(2-ξ+η ξ) := by
  have le := (Nat.div_le_self b.q 3).trans u.qle
  refine (Nat.cast_le.mpr le).trans ?_
  exact (rpow_one _).symm.le.trans (u.thresholds.clock.large.mono (by
    unfold η; linarith only [u.global.small]))

theorem supply : (k:ℝ)^(1-η ξ/1000) ≤ b.s := by
  rw [u.standard.s]
  exact u.thresholds.clock.firstSupply

theorem small : logK k * b.s ≤ k := by
  rw [u.standard.s]
  exact (Nat.mul_le_mul_right _ (Nat.le_self_pow (by decide : (8:ℕ) ≠ 0) _)).trans
    (Nat.mul_div_le _ _)

theorem qmesh : b.q * mesh M z.d.length ≤ Fintype.card V := by
  have lg : 10^7 ≤ logK k := by
    have := u.thresholds.ret.large.log
    have := large_scale M
    omega
  have line : 10^7 * b.q ≤ k := by
    rw [u.standard.q]
    exact (Nat.mul_le_mul_right _ (lg.trans (Nat.le_self_pow (by decide : (28:ℕ) ≠ 0) _))).trans
      (Nat.mul_div_le _ _)
  apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 10^7)
  rw [← Nat.mul_assoc]
  exact (Nat.mul_le_mul line (Nat.div_le_self _ _)).trans u.order

end Context

end LargeTransversals.Upper.Cube.First

end

end
