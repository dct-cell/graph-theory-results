module

public import LPTLCT.Upper.Sectors.Terminal

@[expose] public section

section

noncomputable section

/-! # Growth through a fixed number of generations -/

namespace LargeTransversals.Upper.Cube

open Finset SimpleGraph Filter Search Search.Schedule

variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : Set (Finset V)} {X : Finset V} {b : ArmParams} {z : Arms G F X 0 b}
    {ξ : ℝ} {k M j : ℕ}

/-- All thresholds are fixed before the graph and its marked cycle are
chosen. The two signature alphabets are allowed to have different sizes. -/
structure SearchScale (ξ : ℝ) (k M : ℕ) : Prop where
  initial : First.Scale ξ k M
  number : Number.Scale ξ k
  joint : Bisect.MassScale ξ k
  privateCost : Private.Scale ξ (100*η ξ) (Private.multiplier M) k
  slots : Slot.Threshold ξ k M
  pair : ∃ H B : ℕ, Slot.ScalePair (Twin.width M) 0 k H B (η ξ)

theorem eventually_searchScale (pos : 0 < ξ) (small : ξ ≤ 1/1000) (M : ℕ) :
    ∀ᶠ k : ℕ in atTop, SearchScale ξ k M := by
  have epos : 0 < η ξ := by unfold η; positivity
  obtain ⟨H,hH⟩ := Slot.eventually_scale 4 (Slot.pairSize (Twin.width M)) 2 epos
  filter_upwards [First.eventually_scale pos small M, Number.eventually_scale pos small,
    Bisect.eventually_mass pos,
    Private.eventually_scale pos small (by positivity : 0 < 100*η ξ) (Private.multiplier M),
    Slot.eventually_threshold pos small M,hH] with k first num joint cost slots pair
  exact ⟨first,num,joint,cost,slots,H,pair⟩

theorem SearchScale.context (sc : SearchScale ξ k M)
    (pos : 0 < ξ) (small : ξ ≤ 1/1000)
    (z : Arms G F X 0 b) (size : τ F = k)
    (order : (Fintype.card V:ℝ) ≤ (k:ℝ)^(3-ξ))
    (inter : Intersecting F) (best : ∀ A ∈ F, Deficit G A 0)
    (minimum : Pairs.Minimum 1 k F X) (fit : b.Fits k (Fintype.card V) 0)
    (std : Standard k (scale M) b)
    (paid : k*z.d.length ≤ 10^7*Fintype.card V) :
    First.Context z ξ k M := by
  have base : (1:ℝ) < k := by
    have ht : (1000000:ℝ) ≤ (k:ℝ)^(ClockBill.margin ξ) := sc.number.fixed
    by_contra! h
    have smallpow := Real.rpow_le_one sc.number.kpos.le h sc.number.margin_pos.le
    linarith only [ht,smallpow]
  have big : 2 ≤ k := by exact_mod_cast base
  exact ⟨sc.initial,⟨pos,small,big,order,inter,best,size,minimum,
    ⟨z.base,z.d,z.cycle,rfl⟩,std.r ▸ z.toAnchored.marked,z.cheap.trans_eq size⟩,std,fit,paid⟩

/-- The number of iterations depends only on the requested gap in the
order exponent. Even retaining one tenth of the separated gates at each
stage gives more rows than the uniform upper bound allows. -/
theorem iteration (c : First.Context z ξ k M)
    (deep : 1000 ≤ (M:ℝ) * ξ)
    (step : ∀ j, j+1 ≤ M → ∀ u : Generation z ξ k M j,
      ∃ w : Generation z ξ k M (j+1), (u.m:ℝ)*(k:ℝ)^(gain ξ/2) ≤ w.m) : False := by
  have base : (1:ℝ) < k := by exact_mod_cast (show 1 < k from c.global.big)
  have pos := zero_lt_one.trans base
  have reach (j : ℕ) (hj : j ≤ M) :
      ∃ u : Generation z ξ k M j, (k:ℝ)^(1-η ξ+(j:ℝ)*(gain ξ/2)) ≤ u.m := by
    induction j with
    | zero =>
      obtain ⟨u⟩ := c.generation
      exact ⟨u,by simpa only [Nat.cast_zero, zero_mul, add_zero] using u.level.mlo⟩
    | succ j ih =>
      obtain ⟨u,hu⟩ := ih (Nat.le_of_succ_le hj)
      obtain ⟨w,hw⟩ := step j hj u
      refine ⟨w,?_⟩
      rw [Nat.cast_succ,add_mul,one_mul,← add_assoc,Real.rpow_add pos]
      exact (mul_le_mul_of_nonneg_right hu (Real.rpow_pos_of_pos pos _).le).trans hw
  obtain ⟨w,hw⟩ := reach M le_rfl
  have lt : 2-ξ+η ξ < 1-η ξ+(M:ℝ)*(gain ξ/2) := by
    unfold gain η
    linarith only [deep,c.global.pos]
  exact (Real.rpow_lt_rpow_of_exponent_lt base lt).not_ge (hw.trans w.level.mhi)

end LargeTransversals.Upper.Cube

end

end

section

noncomputable section

/-! # Terminal accounting for the next field -/

namespace LargeTransversals.Upper.Cube

open Finset SimpleGraph Search

variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : Set (Finset V)} {X : Finset V} {b : ArmParams} {z : Arms G F X 0 b}
    {ξ : ℝ} {k M j : ℕ} {u : Generation z ξ k M j} {v : Slot.Ready u}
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
    rw [Fresh.target_eq (Nat.sub_le _ _) (Nat.sub_le _ _),
      Nat.sub_sub_self lx, Nat.sub_sub_self ly]
    exact eq
  omega

theorem deleted : (a.r.pool p.W \ p.ordinary).card ≤ v.fixed.card := by
  refine card_le_card ?_
  intro x hx
  obtain ⟨hy,hz⟩ := mem_sdiff.mp hx
  exact by_contra fun out => hz (mem_sdiff.mpr ⟨hy,out⟩)

theorem exceptions (c : First.Context z ξ k M) :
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

theorem cardinal (c : First.Context z ξ k M) :
    ((a.r.pool p.W).card : ℝ) ≤ (k:ℝ)^(2-ξ+η ξ) := by
  let R := First.rates z ξ k g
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

theorem pool (c : First.Context z ξ k M)
    (R : Field G F z.d.support.toFinset (v.m/10) b.s (logK k))
    (eq : R.pool = (a.r.pool p.W).image z.t.reverse.p.getVert) :
    PoolBound z R (z.d.length/(100*b.scale)) ξ ∧
      (R.pool.card : ℝ) ≤ (k:ℝ)^(2-ξ+η ξ) := by
  constructor
  · rw [← c.mesh_eq]
    exact PoolBound.of_refined v.base v.positive z.t.reverse (Or.inr rfl) (a.r.pool p.W)
      v.fixed p.ordinary eq p.range sdiff_subset p.single (p.exceptions c)
  · rw [eq]
    exact (Nat.cast_le.mpr card_image_le).trans (p.cardinal c)

end Screen.Pick
end LargeTransversals.Upper.Cube

end

end
