module

public import LPTLCT.Upper.Search.RamseyTrim
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Union
public import Mathlib.Data.Finset.Prod
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.Choose
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity

@[expose] public section

section

/-!
# Selecting a common level in the left search

Gate names are their positions in the linear order. Rank starts at zero
inside each sector. No comparison between ranks in different sectors
is used. A certificate is indexed by level, earlier gate, later gate,
and the forbidden set, in this order.
-/

namespace LargeTransversals.Upper.Search

open Finset

abbrev LevelCert (V : Type*) := ℕ → ℕ → ℕ → Finset V → Prop

variable {V : Type*}

/-- Forgetting an obstacle preserves a certificate. -/
def LevelCert.Mono (C : LevelCert V) : Prop :=
  ∀ ⦃j a y : ℕ⦄ ⦃U W : Finset V⦄, U ⊆ W → C j a y W → C j a y U

def gateIndex (X : Finset ℕ) (sector : ℕ → ℕ) (y : ℕ) : ℕ :=
  (X.filter fun z => sector z = sector y ∧ z < y).card

theorem gateIndex_le (X : Finset ℕ) (sector : ℕ → ℕ) (y : ℕ) :
    gateIndex X sector y ≤ X.card :=
  card_filter_le _ _

theorem gateIndex_strict {X : Finset ℕ} {sector : ℕ → ℕ} {a y : ℕ}
    (ha : a ∈ X) (ay : a < y) (same : sector a = sector y) :
    gateIndex X sector a < gateIndex X sector y := by
  apply card_lt_card
  constructor
  · intro b hb
    obtain ⟨h, e, l⟩ := mem_filter.mp hb
    exact mem_filter.mpr ⟨h, e.trans same, l.trans ay⟩
  · intro sub
    exact lt_irrefl a (mem_filter.mp (sub (mem_filter.mpr ⟨ha,same,ay⟩))).2.2

/-- The selected gates, their full pool of possible earlier partners,
and the private obstacles. Only pairs in a common sector use this test. -/
structure LevelPick (X : Finset ℕ) (sector : ℕ → ℕ)
    (C : LevelCert V) (n R J B : ℕ) where
  Y : Finset ℕ
  pool : Finset ℕ
  j : ℕ
  w : ℕ
  S : ℕ → Finset V
  sub : Y ⊆ pool
  inside : pool ⊆ X
  level : 1 ≤ j ∧ j ≤ J
  dyadic : ∃ l < Nat.log 2 n + 1, w = 2^l
  many : X.card ≤ 128 * R * (Nat.log 2 n + 1)^3 * Y.card
  few : pool.card ≤ 36 * (Nat.log 2 n + 1)^3 * Y.card
  small : ∀ y, (S y).card ≤ B * (Nat.log 2 n + 1)
  residue : ∀ a ∈ Y, ∀ y ∈ Y,
    (4 * gateIndex X sector a / w) % (32 * R) =
      (4 * gateIndex X sector y / w) % (32 * R)
  gap : ∀ a ∈ Y, ∀ y ∈ Y, a < y → sector a = sector y →
    2 * (gateIndex X sector y - gateIndex X sector a) < w ∨
      4 * R * w < gateIndex X sector y - gateIndex X sector a
  close : ∀ a ∈ Y, ∀ y ∈ Y, a < y → sector a = sector y → C j a y (S y) →
    2 * (gateIndex X sector y - gateIndex X sector a) < w
  robust : ∀ y ∈ Y, 1 < w → 2 ≤ j ∧ ∀ W : Finset V, W.card ≤ B →
    ∀ e : ℕ, ∃ b ∈ pool, b < y ∧ sector b = sector y ∧ b ≠ e ∧
      w ≤ gateIndex X sector y - gateIndex X sector b ∧
      gateIndex X sector y - gateIndex X sector b < 2 * w ∧ C (j-1) b y W

namespace LevelPick

variable {X : Finset ℕ} {sector : ℕ → ℕ} {C : LevelCert V} {n R J B : ℕ}

/-- Application to the three-gate test. The earlier partner is strictly
before both gates, even though it is chosen after the obstacles. -/
theorem resolve (p : LevelPick X sector C n R J B) :
    ∀ a ∈ p.Y, ∀ y ∈ p.Y, a < y → sector a = sector y → C p.j a y (p.S y) →
      2 ≤ p.j ∧ ∀ W : Finset V, W.card ≤ B → ∀ e : ℕ,
        ∃ b ∈ p.pool, b < a ∧ sector b = sector y ∧ b ≠ e ∧ C (p.j-1) b y W := by
  intro a ha y hy ay same cert
  have close := p.close a ha y hy ay same cert
  have lt := gateIndex_strict (p.inside (p.sub ha)) ay same
  obtain ⟨j, pick⟩ := p.robust y hy (by omega)
  refine ⟨j, ?_⟩
  intro W hw e
  obtain ⟨b, hb, _, sec, ne, lo, _, old⟩ := pick W hw e
  refine ⟨b,hb,?_,sec,ne,old⟩
  rcases lt_trichotomy b a with h | h | h
  · exact h
  · subst b
    omega
  · have ab := gateIndex_strict (p.inside (p.sub ha)) h (same.trans sec.symm)
    omega

end LevelPick
end LargeTransversals.Upper.Search

end

section

noncomputable section

/-!
# Rounding the level step and charging the partner pool

Choose a fixed height before fixing the constant in the replay count.
All estimates are uniform in n ≤ k³. In particular they apply without
any change to the reflected numbering of the gates.
-/

namespace LargeTransversals.Upper.Search

open Finset Filter Real

def pickRadix (ξ : ℝ) (k : ℕ) : ℕ := ⌈(k:ℝ)^(η ξ/2)⌉₊
def pickBudget (ξ : ℝ) (k : ℕ) : ℕ := ⌊(k:ℝ)^(1-α₀ ξ)⌋₊

/-- Parameters shared by the choice of gates, the replay bound and
the private obstacles. C is the fixed order-counting multiplier. -/
structure PickScale (ξ : ℝ) (k J C : ℕ) : Prop where
  pos : 0 < ξ
  large : 1 < (k:ℝ)
  log : 2000 ≤ logK k
  height : 0 < J
  radix : 2 ≤ pickRadix ξ k
  width : k^3 < pickRadix ξ k ^ J
  factor : 440 * (C : ℝ) ≤ (k:ℝ)^(η ξ)
  logs : ∀ n : ℕ, n ≤ k^3 → (logK n : ℝ) ≤ (k:ℝ)^(α₀ ξ/2)
  gap : 2000 ≤ (k:ℝ)^(α₀ ξ/2 - η ξ/1000)

namespace PickScale

variable {ξ : ℝ} {k J C n m N B : ℕ}

theorem exists_height (pos : 0 < ξ) :
    ∃ J : ℕ, 0 < J ∧ 3 < η ξ / 2 * J := by
  have ep : 0 < η ξ / 2 := by unfold η; positivity
  obtain ⟨J,hJ⟩ := exists_nat_gt (3 / (η ξ / 2))
  have jp : (0:ℝ) < J := lt_trans (by positivity) hJ
  exact ⟨J,by exact_mod_cast jp, by rw [mul_comm]; exact (div_lt_iff₀ ep).mp hJ⟩

theorem eventually_scale (pos : 0 < ξ) (height : 3 < η ξ / 2 * J) (C : ℕ) :
    ∀ᶠ k : ℕ in atTop, PickScale ξ k J C := by
  have ep : 0 < η ξ := by unfold η; positivity
  have ap : 0 < α₀ ξ / 2 := by unfold α₀; positivity
  have gp : 0 < α₀ ξ / 2 - η ξ / 1000 := by unfold α₀ η; linarith
  have jp : 0 < J := by
    by_contra bad
    rw [show J = 0 by omega,Nat.cast_zero,mul_zero] at height
    norm_num at height
  filter_upwards [eventually_gt_atTop (1:ℕ),eventually_ge_atTop (2^2000 : ℕ),
    Parents.eventually_power (half_pos ep) 2,Parents.eventually_power ep (440 * C),
    Parents.eventually_log ap,Parents.eventually_power gp 2000] with k hb hl h2 hf hn hg
  have big : 1 < (k:ℝ) := by exact_mod_cast hb
  have kp := zero_lt_one.trans big
  have lower : (k:ℝ)^(η ξ/2) ≤ pickRadix ξ k := Nat.le_ceil _
  have rad : 2 ≤ pickRadix ξ k := by exact_mod_cast h2.trans lower
  have logs : 2000 ≤ logK k :=
    (Nat.le_log_of_pow_le (by decide) hl).trans (Nat.le_succ _)
  refine ⟨pos,big,logs,jp,rad,?_,hf,hn,hg⟩
  have width : (k:ℝ)^3 < (pickRadix ξ k : ℝ)^J := by
    calc
      (k:ℝ)^3 = (k:ℝ)^(3:ℝ) := by norm_num
      _ < (k:ℝ)^(η ξ / 2 * (J:ℝ)) := rpow_lt_rpow_of_exponent_lt big height
      _ = ((k:ℝ)^(η ξ / 2))^J := rpow_mul_natCast kp.le _ _
      _ ≤ _ := pow_le_pow_left₀ (rpow_nonneg kp.le _) lower J
  exact_mod_cast width

theorem choose_level_count (pos : 0 < ξ) :
    ∃ J : ℕ, 0 < J ∧ ∀ C : ℕ, ∀ᶠ k : ℕ in atTop, PickScale ξ k J C := by
  obtain ⟨J,jp,big⟩ := exists_height pos
  exact ⟨J,jp,eventually_scale pos big⟩

theorem log_le (hn : n ≤ k^3) : Nat.log 2 n + 1 ≤ 3 * logK k := by
  by_cases zero : n = 0
  · rw [zero,show Nat.log 2 0 = 0 by decide]
    have : 0 < logK k := Nat.succ_pos _
    omega
  have upper := Nat.pow_lt_pow_left (Nat.lt_pow_succ_log_self (by decide : 1 < 2) k)
    (by decide : (3:ℕ) ≠ 0)
  rw [← pow_mul,Nat.mul_comm] at upper
  exact Nat.log_lt_of_lt_pow zero (hn.trans_lt upper)

variable (g : PickScale ξ k J C)

include g

theorem steps (hn : n ≤ k^3) : n < pickRadix ξ k ^ J := hn.trans_lt g.width

theorem pool_le (hn : n ≤ k^3) (size : N ≤ 36 * (Nat.log 2 n + 1)^3 * m) :
    N ≤ m * logK k ^ 4 := by
  have log := g.log
  calc
    N ≤ 36 * (Nat.log 2 n + 1)^3 * m := size
    _ ≤ 36 * (3 * logK k)^3 * m :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (log_le hn) 3))
    _ = m * (972 * logK k ^ 3) := by ring
    _ ≤ m * (logK k * logK k ^ 3) := Nat.mul_le_mul_left _
      (Nat.mul_le_mul_right _ (show 972 ≤ logK k by omega))
    _ = m * logK k ^ 4 := by ring

theorem obstacle_le (hn : n ≤ k^3) (cap : B ≤ pickBudget ξ k)
    (small : N ≤ B * (Nat.log 2 n + 1)) :
    (N : ℝ) ≤ (k:ℝ)^(1-α₀ ξ/2) := by
  have kp := zero_lt_one.trans g.large
  have power : (B:ℝ) ≤ (k:ℝ)^(1-α₀ ξ) :=
    (Nat.cast_le.mpr cap).trans (Nat.floor_le (rpow_nonneg kp.le _))
  calc
    (N:ℝ) ≤ (B:ℝ) * logK n := by exact_mod_cast small
    _ ≤ (k:ℝ)^(1-α₀ ξ) * (k:ℝ)^(α₀ ξ/2) :=
      mul_le_mul power (g.logs n hn) (Nat.cast_nonneg _) (rpow_nonneg kp.le _)
    _ = (k:ℝ)^(1-α₀ ξ/2) := by rw [← rpow_add kp]; congr 1; ring

theorem total_obstacles (hn : n ≤ k^3) (cap : B ≤ pickBudget ξ k)
    (small : N ≤ m * (B * (Nat.log 2 n + 1))) :
    (N:ℝ) ≤ m * (k:ℝ)^(1-α₀ ξ/2) := by
  have raw := g.obstacle_le hn cap (Nat.le_refl (B*(Nat.log 2 n+1)))
  exact (Nat.cast_le.mpr small).trans
    ((Nat.cast_mul _ _).trans_le (mul_le_mul_of_nonneg_left raw (Nat.cast_nonneg _)))

theorem private_cost {s : ℕ} (hn : n ≤ k^3) (cap : B ≤ pickBudget ξ k)
    (small : N ≤ B * (Nat.log 2 n + 1)) (supply : (k:ℝ)^(1-η ξ/1000) ≤ s) :
    2000 * N ≤ s := by
  have kp := zero_lt_one.trans g.large
  have le : (2000:ℝ)*N ≤ s := by
    calc
      _ ≤ (k:ℝ)^(α₀ ξ/2-η ξ/1000) * (k:ℝ)^(1-α₀ ξ/2) :=
        mul_le_mul g.gap (g.obstacle_le hn cap small) (Nat.cast_nonneg _) (rpow_nonneg kp.le _)
      _ = (k:ℝ)^(1-η ξ/1000) := by rw [← rpow_add kp]; congr 1; ring
      _ ≤ _ := supply
  exact_mod_cast le

end PickScale
end LargeTransversals.Upper.Search

end

end

section

/-!
# The obstacle budget for all hypothetical replay orders

Only the number of basic blocks represented by the current records
enters the budget. The constant C includes all fixed replay orders and
any fixed choices at earlier generations.
-/

namespace LargeTransversals.Upper.Search.PickScale

open Finset Real

variable {ξ β x : ℝ} {k J C Z T u : ℕ}

theorem ceil_bound {e : ℝ} {m : ℕ} (big : 1 ≤ (k:ℝ)) (nonneg : 0 ≤ e)
    (bound : m ≤ ⌈(k:ℝ)^e⌉₊) : (m:ℝ) ≤ 2*(k:ℝ)^e := by
  have one := one_le_rpow big nonneg
  have raw := Nat.ceil_lt_add_one (rpow_nonneg (Nat.cast_nonneg k) e)
  exact (Nat.cast_le.mpr bound).trans (by linarith)

/-- All three scale variables are allowed to vary with k. -/
theorem branch_bound (g : PickScale ξ k J C)
    (xlo : 0 ≤ x) (lo : κ ξ + 3*α₀ ξ ≤ β) (hi : β ≤ a ξ-x)
    (parents : (u:ℝ) ≤ (k:ℝ)^(β+2*η ξ))
    (time : T ≤ ⌈(k:ℝ)^(a ξ-β+4*η ξ)⌉₊)
    (slots : Z ≤ ⌈(k:ℝ)^(a ξ-x-β+4*η ξ)⌉₊) :
    u * ((2*(Z+1)+4)*C) * (12*T+20) ≤ pickBudget ξ k := by
  have kp := zero_lt_one.trans g.large
  have ep : 0 < η ξ := by unfold η; have := g.pos; positivity
  let w := β+2*η ξ
  let z := a ξ-x-β+4*η ξ
  let t := a ξ-β+4*η ξ
  have zp : 0 ≤ z := by unfold z; linarith
  have tp : 0 ≤ t := by unfold t; linarith
  have zle : (2:ℝ)*(Z+1)+4 ≤ 10*(k:ℝ)^z := by
    have ceil := ceil_bound g.large.le zp slots
    linarith [one_le_rpow g.large.le zp]
  have tle : (12:ℝ)*T+20 ≤ 44*(k:ℝ)^t := by
    have ceil := ceil_bound g.large.le tp time
    linarith [one_le_rpow g.large.le tp]
  have exponent : η ξ + (w+z+t) ≤ 1-α₀ ξ := by
    unfold w z t
    simp only [κ,a,α₀,η] at lo ⊢
    linarith [g.pos]
  have total : (u:ℝ) * ((2*(Z+1)+4)*C) * (12*T+20) ≤ (k:ℝ)^(1-α₀ ξ) := by
    calc
      _ ≤ (k:ℝ)^w * ((10*(k:ℝ)^z)*C) * (44*(k:ℝ)^t) := by
        have base : (u:ℝ) ≤ (k:ℝ)^w := parents
        gcongr
      _ = (440*C) * ((k:ℝ)^w * (k:ℝ)^z * (k:ℝ)^t) := by ring
      _ ≤ (k:ℝ)^(η ξ) * ((k:ℝ)^w * (k:ℝ)^z * (k:ℝ)^t) :=
        mul_le_mul_of_nonneg_right g.factor (by positivity)
      _ = (k:ℝ)^(η ξ + (w+z+t)) := by
        rw [rpow_add kp (η ξ) (w+z+t),rpow_add kp (w+z) t,rpow_add kp w z]
      _ ≤ _ := rpow_le_rpow_of_exponent_le g.large.le exponent
  apply Nat.le_floor
  exact_mod_cast total

theorem replay_budget {ι : Type*} (g : PickScale ξ k J C)
    (xlo : 0 ≤ x) (lo : κ ξ + 3*α₀ ξ ≤ β) (hi : β ≤ a ξ-x)
    (U : Finset ι) (parents : (U.card:ℝ) ≤ (k:ℝ)^(β+2*η ξ))
    (time : T = ⌈(k:ℝ)^(a ξ-β+4*η ξ)⌉₊)
    (slots : Z = ⌈(k:ℝ)^(a ξ-x-β+4*η ξ)⌉₊) :
    U.card * ((2*(Z+1)+4)*C) * (12*T+20) ≤ pickBudget ξ k :=
  g.branch_bound xlo lo hi parents time.le slots.le

end LargeTransversals.Upper.Search.PickScale

end

section

/-!
# Consecutive issuing intervals at one gate

Coordinates increase away from the gate after orienting the track.
The upper endpoint of level zero is the gate. The start of level j
is one edge after the upper endpoint of level j−1. All intervals are
closed, so the entire older interval is in the next prefix.
-/

namespace LargeTransversals.Upper.Search

open Finset SimpleGraph

variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {P D : Finset V} {F : Set (Finset V)} {σ : ℕ} {t : Track G P σ}
    {y width J : ℕ} {s : ℕ → ℕ}

def levelTotal (s : ℕ → ℕ) (j : ℕ) : ℕ := ∑ i ∈ range j, s (i+1)

@[simp] theorem levelTotal_zero (s : ℕ → ℕ) : levelTotal s 0 = 0 := by
  simp [levelTotal]

theorem levelTotal_step (s : ℕ → ℕ) (j : ℕ) :
    levelTotal s (j+1) = levelTotal s j + s (j+1) := by
  simp only [levelTotal,sum_range_succ]

/-- First attainment of the cost prescribed at each level. -/
structure LevelArm (t : Track G P σ) (F : Set (Finset V)) (D : Finset V)
    (y width J : ℕ) (s : ℕ → ℕ) where
  hi : ℕ → ℕ
  zero : hi 0 = y
  limit : y + width ≤ t.p.length
  step : ∀ i < J,
    hi i < hi (i+1) ∧ hi (i+1) ≤ y + width ∧
    h F D (t.span (hi i + 1) (hi (i+1))) = s (i+1) ∧
    ∀ z, hi i < z → z < hi (i+1) → h F D (t.span (hi i + 1) z) < s (i+1)

namespace LevelArm

variable (p : LevelArm t F D y width J s) {i j z : ℕ}

def lo (j : ℕ) := p.hi (j-1) + 1
def I (j : ℕ) : Finset V := t.span (p.lo j) (p.hi j)
def «prefix» (j : ℕ) : Finset V := t.span y (p.hi (j-1))
def extended (j : ℕ) : Finset V := t.span y (p.hi j)

theorem adjacent (j : ℕ) : p.lo j = p.hi (j-1) + 1 := rfl

theorem first : p.lo 1 = y+1 := by
  change p.hi 0 + 1 = _
  rw [p.zero]

theorem next (j : ℕ) : p.lo (j+1) = p.hi j + 1 := by
  rw [lo,Nat.add_sub_cancel]

theorem bounds (hj : j ≤ J) : y ≤ p.hi j ∧ p.hi j ≤ y + width := by
  induction j with
  | zero => rw [p.zero]; omega
  | succ j ih =>
    obtain ⟨lt,ub,_⟩ := p.step j hj
    exact ⟨(ih (Nat.le_of_succ_le hj)).1.trans lt.le,ub⟩

theorem hi_le (hj : j ≤ J) : p.hi j ≤ t.p.length := (p.bounds hj).2.trans p.limit

theorem ordered (ij : i ≤ j) (hj : j ≤ J) : p.hi i ≤ p.hi j := by
  induction j,ij using Nat.le_induction with
  | base => exact le_rfl
  | succ j ij ih => exact (ih (Nat.le_of_succ_le hj)).trans (p.step j hj).1.le

theorem nonempty (hj : 1 ≤ j) (lim : j ≤ J) : p.lo j ≤ p.hi j := by
  cases j with
  | zero => omega
  | succ j =>
    rw [p.next]
    exact (p.step j lim).1

theorem strict (ij : i < j) (hj : j ≤ J) : p.hi i < p.lo j :=
  Nat.lt_succ_of_le (p.ordered (by omega : i ≤ j-1) (by omega))

theorem cost (hj : 1 ≤ j) (lim : j ≤ J) : h F D (p.I j) = s j := by
  cases j with
  | zero => omega
  | succ j =>
    rw [I,p.next]
    exact (p.step j lim).2.2.1

theorem first_hit (hj : 1 ≤ j) (lim : j ≤ J) (loz : p.lo j ≤ z) (zhi : z < p.hi j) :
    h F D (t.span (p.lo j) z) < s j := by
  cases j with
  | zero => omega
  | succ j =>
    rw [p.next] at loz ⊢
    exact (p.step j lim).2.2.2 z loz zhi

theorem width_le (hj : 1 ≤ j) (lim : j ≤ J) : s j ≤ p.hi j + 1 - p.lo j := by
  rw [← p.cost hj lim]
  exact (h_le_card _ _ _).trans (t.span_card (p.lo j) (p.hi_le lim)).le

theorem split (hj : 1 ≤ j) (lim : j ≤ J) :
    p.extended j = p.prefix j ∪ p.I j :=
  t.span_split (p.bounds (by omega : j-1 ≤ J)).1 (p.ordered (by omega) lim)

theorem previous (j : ℕ) : p.prefix (j+1) = p.extended j := by
  rw [«prefix»,Nat.add_sub_cancel,extended]

theorem old_inside (ij : i < j) (hj : j ≤ J) : p.I i ⊆ p.prefix j :=
  walkSpan_mono _ (Nat.le_succ_of_le (p.bounds (by omega : i-1 ≤ J)).1)
    (p.ordered (by omega : i ≤ j-1) (by omega))

theorem disjoint (hj : j ≤ J) : Disjoint (p.prefix j) (p.I j) :=
  t.span_disjoint _ (Nat.lt_succ_self _) (p.hi_le hj)

theorem separated (ij : i < j) (hj : j ≤ J) : Disjoint (p.I i) (p.I j) :=
  (p.disjoint hj).mono_left (p.old_inside ij hj)

theorem body_cost (hj : j ≤ J) :
    h F D (t.span (y+1) (p.hi j)) ≤ levelTotal s j := by
  induction j with
  | zero =>
    rw [p.zero,levelTotal_zero]
    have b := h_le_card F D (t.span (y+1) y)
    rw [t.span_card _ (by have := p.limit; omega), Nat.sub_self] at b
    exact b
  | succ j ih =>
    have sub : t.span (y+1) (p.hi (j+1)) ⊆ t.span (y+1) (p.hi j) ∪ p.I (j+1) := by
      intro v hv
      obtain ⟨z,lz,zh,eq⟩ := t.mem_span.mp hv
      rcases le_or_gt z (p.hi j) with le | gt
      · exact mem_union_left _ (t.mem_span.mpr ⟨z,lz,le,eq⟩)
      · apply mem_union_right
        rw [I,p.next]
        exact t.mem_span.mpr ⟨z,gt,zh,eq⟩
    rw [levelTotal_step]
    exact (h_mono F D sub).trans ((h_union_le _ _ _ _).trans
      (Nat.add_le_add (ih (by omega)) (p.cost (Nat.succ_pos _) hj).le))

theorem extended_cost (hj : j ≤ J) : h F D (p.extended j) ≤ 1 + levelTotal s j := by
  rw [extended,t.span_split (le_refl y) (p.bounds hj).1]
  have one := h_le_card F D (t.span y y)
  rw [Track.span,walkSpan_singleton,card_singleton] at one
  rw [Track.span,walkSpan_singleton]
  exact (h_union_le _ _ _ _).trans (Nat.add_le_add one (p.body_cost hj))

theorem prefix_cost (hj : j ≤ J) : h F D (p.prefix j) ≤ 1 + levelTotal s (j-1) :=
  p.extended_cost (j := j-1) (by omega)

end LevelArm
end LargeTransversals.Upper.Search

end

section

/-!
# Splitting a costly span

Stopping at the first attainment makes each cost exact. For extension
to the next level, subadditivity leaves at least the unused budget in
the suffix. The argument does not assume additivity on disjoint spans.
-/

namespace LargeTransversals.Upper.Search.LevelArm

open Finset SimpleGraph

variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {P D : Finset V} {F : Set (Finset V)} {σ : ℕ} {t : Track G P σ}
    {y width J : ℕ} {s : ℕ → ℕ}

theorem firstCut {l r b : ℕ} (cap : r ≤ t.p.length) (pos : 0 < b)
    (room : b ≤ h F D (t.span l r)) :
    ∃ i, l ≤ i ∧ i ≤ r ∧ h F D (t.span l i) = b ∧
      ∀ z, l ≤ z → z < i → h F D (t.span l z) < b := by
  classical
  have possible : ∃ i, i ≤ r ∧ b ≤ h F D (t.span l i) := ⟨r,le_rfl,room⟩
  let i := Nat.find possible
  obtain ⟨ir,high⟩ : i ≤ r ∧ b ≤ h F D (t.span l i) := Nat.find_spec possible
  have card := h_le_card F D (t.span l i)
  rw [t.span_card _ (ir.trans cap)] at card
  have li : l ≤ i := by omega
  have first (z : ℕ) (_ : l ≤ z) (zi : z < i) : h F D (t.span l z) < b :=
    lt_of_not_ge (fun bad => Nat.find_min possible zi ⟨zi.le.trans ir,bad⟩)
  refine ⟨i,li,ir,le_antisymm ?_ high,first⟩
  rcases li.eq_or_lt with eq | lt
  · omega
  have prev := first (i-1) (by omega) (by omega)
  have step : t.span l i = insert (t.p.getVert i) (t.span l (i-1)) := by
    have add := walkSpan_step t.p (show l ≤ i-1 by omega)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ i)] at add
    exact add
  rw [step]
  exact (h_insert_le _ _ _ _).trans prev

/-- Split a single gate interval with an arbitrary schedule of positive
integer costs. Index zero has no prescribed cost. -/
theorem exists_arm (bound : y + width ≤ t.p.length)
    (pos : ∀ j, 1 ≤ j → j ≤ J → 0 < s j)
    (high : levelTotal s J ≤ h F D (t.span (y+1) (y+width))) :
    Nonempty (LevelArm t F D y width J s) := by
  induction J with
  | zero =>
    exact ⟨⟨fun _ => y,rfl,bound,fun _ bad => False.elim (Nat.not_lt_zero _ bad)⟩⟩
  | succ J ih =>
    rw [levelTotal_step] at high
    obtain ⟨p⟩ := ih (fun j hj jl => pos j hj (Nat.le_succ_of_le jl))
      ((Nat.le_add_right _ _).trans high)
    have sub : t.span (y+1) (y+width) ⊆
        t.span (y+1) (p.hi J) ∪ t.span (p.hi J + 1) (y+width) := by
      intro v hv
      obtain ⟨z,lz,zh,hv⟩ := t.mem_span.mp hv
      rcases le_or_gt z (p.hi J) with le | gt
      · exact mem_union_left _ (t.mem_span.mpr ⟨z,lz,le,hv⟩)
      · exact mem_union_right _ (t.mem_span.mpr ⟨z,gt,zh,hv⟩)
    have total := high.trans ((h_mono F D sub).trans (h_union_le _ _ _ _))
    have body := p.body_cost le_rfl
    have rest : s (J+1) ≤ h F D (t.span (p.hi J + 1) (y+width)) := by omega
    obtain ⟨z,lz,zh,cost,first⟩ :=
      firstCut bound (pos _ (Nat.succ_pos J) le_rfl) rest
    let finish (i : ℕ) := if i ≤ J then p.hi i else z
    refine ⟨⟨finish,?_,bound,?_⟩⟩
    · rw [show finish 0 = p.hi 0 by exact ite_eq_left (Nat.zero_le _),p.zero]
    · intro i hi
      rcases (Nat.le_of_lt_succ hi).eq_or_lt with eq | lt
      · subst i
        simp only [finish,ite_eq_left le_rfl,ite_eq_right (Nat.not_succ_le_self J)]
        exact ⟨lz,zh,cost,first⟩
      · simp only [finish,ite_eq_left lt.le,ite_eq_left (show i+1 ≤ J from lt)]
        exact p.step i lt

end LargeTransversals.Upper.Search.LevelArm

end

section

noncomputable section

/-!
# Costs for the successive issuing intervals

The level schedule is integral. Successive costs differ by at least
a factor of L^c, with L = logK k. The smallest cost uses only a fixed
power of L in its denominator for every fixed choice of J and c.
-/

namespace LargeTransversals.Upper.Search

open Finset Filter

def levelCost (k J c j : ℕ) : ℕ := k / logK k ^ ((J+1-j)*c + 8)

/-- Conditions sufficient for the integer calculations. Index zero
is a lower bound and need not be assigned to an issuing interval. -/
structure ArmScale (ξ : ℝ) (k J c : ℕ) : Prop where
  growth : 1 ≤ c
  depth : J+1 ≤ logK k
  pos : 0 < levelCost k J c 0
  lower : (k:ℝ)^(1-η ξ/1000) ≤ levelCost k J c 0

namespace ArmScale

variable {k J c i j : ℕ} {ξ : ℝ}

theorem log_pos (k : ℕ) : 0 < logK k := Nat.succ_pos _

theorem cost_mono (k J c : ℕ) (ij : i ≤ j) :
    levelCost k J c i ≤ levelCost k J c j := by
  unfold levelCost
  apply (Nat.le_div_iff_mul_le (Nat.pow_pos (log_pos _))).mpr
  rw [Nat.mul_comm]
  have le : (J+1-j)*c + 8 ≤ (J+1-i)*c + 8 :=
    Nat.add_le_add_right (Nat.mul_le_mul_right c (by omega)) 8
  exact (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (log_pos _) le)).trans
    (Nat.mul_div_le _ _)

theorem ratio (k c : ℕ) (hj : j < J) :
    logK k ^ c * levelCost k J c j ≤ levelCost k J c (j+1) := by
  unfold levelCost
  apply (Nat.le_div_iff_mul_le (Nat.pow_pos (log_pos _))).mpr
  have exponent : c + ((J+1-(j+1))*c + 8) = (J+1-j)*c + 8 := by
    rw [show J+1-j = (J+1-(j+1))+1 by omega,Nat.add_mul,Nat.one_mul]
    omega
  rw [mul_right_comm,← pow_add,exponent]
  exact Nat.mul_div_le _ _

theorem cost_small (k J c j : ℕ) : logK k ^ 8 * levelCost k J c j ≤ k :=
  (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (log_pos _)
    (show 8 ≤ (J+1-j)*c+8 by omega))).trans (Nat.mul_div_le _ _)

theorem total_le (k J c j : ℕ) :
    levelTotal (levelCost k J c) j ≤ j * levelCost k J c j := by
  calc
    _ ≤ ∑ _i ∈ range j, levelCost k J c j := by
      apply sum_le_sum
      intro i hi
      exact cost_mono k J c (mem_range.mp hi)
    _ = _ := by rw [sum_const,card_range,nsmul_eq_mul,Nat.cast_id]

variable (g : ArmScale ξ k J c)

include g

theorem positive (j : ℕ) : 0 < levelCost k J c j :=
  g.pos.trans_le (cost_mono k J c (Nat.zero_le j))

theorem supply (j : ℕ) : (k:ℝ)^(1-η ξ/1000) ≤ levelCost k J c j :=
  g.lower.trans (by exact_mod_cast cost_mono k J c (Nat.zero_le j))

theorem small (j : ℕ) : logK k * levelCost k J c j ≤ k := by
  have lp : 0 < logK k := (Nat.succ_pos J).trans_le g.depth
  have le : logK k ≤ logK k ^ 8 :=
    (pow_one _).symm.le.trans (Nat.pow_le_pow_right lp (by decide))
  exact (Nat.mul_le_mul_right _ le).trans (cost_small k J c j)

theorem sum_le (hj : j ≤ J) :
    1 + levelTotal (levelCost k J c) j ≤ logK k * levelCost k J c j := by
  have depth := g.depth
  calc
    _ ≤ levelCost k J c j + j * levelCost k J c j :=
      Nat.add_le_add (g.positive j) (total_le _ _ _ _)
    _ = (j+1) * levelCost k J c j := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (by omega)

theorem total_small (hj : j ≤ J) :
    logK k ^ 7 * (1 + levelTotal (levelCost k J c) j) ≤ k := by
  calc
    _ ≤ logK k ^ 7 * (logK k * levelCost k J c j) :=
      Nat.mul_le_mul_left _ (g.sum_le hj)
    _ = logK k ^ 8 * levelCost k J c j := by rw [← mul_assoc,← pow_succ]
    _ ≤ k := cost_small k J c j

theorem room (hj : j ≤ J) :
    1 + levelTotal (levelCost k J c) j ≤ k / logK k ^ 6 := by
  apply (Nat.le_div_iff_mul_le (Nat.pow_pos (log_pos _))).mpr
  rw [mul_comm]
  exact (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (log_pos k) (by decide : 6 ≤ 7))).trans
    (g.total_small hj)

theorem drop (hj : 1 ≤ j) (cap : j ≤ J) :
    logK k ^ (c-1) * (1 + levelTotal (levelCost k J c) (j-1)) ≤ levelCost k J c j := by
  cases j with
  | zero => omega
  | succ j =>
    rw [Nat.add_sub_cancel]
    calc
      _ ≤ logK k ^ (c-1) * (logK k * levelCost k J c j) :=
        Nat.mul_le_mul_left _ (g.sum_le (Nat.le_of_succ_le cap))
      _ = logK k ^ c * levelCost k J c j := by
        rw [← mul_assoc,← pow_succ,Nat.sub_add_cancel g.growth]
      _ ≤ _ := ratio k c cap

omit g in
theorem eventually_div {δ : ℝ} (pos : 0 < δ) (small : δ ≤ 1) (d : ℕ) :
    ∀ᶠ k : ℕ in atTop, (k:ℝ)^(1-δ) ≤ ((k / logK k ^ d : ℕ) : ℝ) := by
  let u := δ / ((d+1 : ℕ) : ℝ)
  have du : 0 < u := by unfold u; positivity
  filter_upwards [eventually_ge_atTop (2 : ℕ),Parents.eventually_log du] with k hk logs
  have hk' : (1:ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
  have kp := zero_lt_one.trans_le hk'
  have low : 2 ≤ logK k :=
    Nat.succ_le_succ (Nat.le_log_of_pow_le (by decide) (show 2^1 ≤ k by simpa using hk))
  have two : (2:ℝ) ≤ logK k := by exact_mod_cast low
  have lu : (logK k : ℝ) ≤ (k : ℝ)^u := logs k (Nat.le_self_pow (by decide) _)
  have margin : 2*(logK k : ℝ)^d ≤ (k : ℝ)^δ := by
    calc
      _ ≤ (logK k : ℝ)*(logK k : ℝ)^d :=
        mul_le_mul_of_nonneg_right two (by positivity)
      _ = (logK k : ℝ)^(d+1) := (pow_succ' _ _).symm
      _ ≤ ((k : ℝ)^u)^(d+1) := pow_le_pow_left₀ (by positivity) lu _
      _ = (k : ℝ)^δ := by
        rw [← Real.rpow_mul_natCast kp.le,show u * ((d+1 : ℕ) : ℝ) = δ by
          exact div_mul_cancel₀ _ (by positivity)]
  have target : ((k:ℝ)^(1-δ)+1)*(logK k : ℝ)^d ≤ k := by
    have one := Real.one_le_rpow hk' (by linarith : 0 ≤ 1-δ)
    calc
      _ ≤ ((k:ℝ)^(1-δ)*2)*(logK k : ℝ)^d :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ ≤ (k:ℝ)^(1-δ) * (k:ℝ)^δ := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left margin (Real.rpow_nonneg kp.le _)
      _ = _ := by rw [← Real.rpow_add kp,sub_add_cancel,Real.rpow_one]
  have roundNat : k < (k / logK k ^ d + 1) * logK k ^ d := by
    rw [Nat.mul_comm]
    exact Nat.lt_mul_div_succ k (Nat.pow_pos (log_pos k))
  have rounded : (k:ℝ) < (((k / logK k ^ d : ℕ) : ℝ)+1)*(logK k : ℝ)^d := by
    exact_mod_cast roundNat
  have lp : 0 < (logK k : ℝ) := by linarith
  have add := lt_of_mul_lt_mul_right (target.trans_lt rounded) (by positivity)
  exact (lt_of_add_lt_add_right add).le

omit g in
theorem eventually_scale (ξ : ℝ) (pos : 0 < ξ) (small : ξ ≤ 1/1000)
    (J c : ℕ) (growth : 1 ≤ c) :
    ∀ᶠ k : ℕ in atTop, ArmScale ξ k J c := by
  have dpos : 0 < η ξ / 1000 := by unfold η; positivity
  have dsmall : η ξ / 1000 ≤ 1 := by unfold η; linarith
  filter_upwards [eventually_ge_atTop (2^J : ℕ),
    eventually_div dpos dsmall ((J+1-0)*c+8)] with k hk lower
  have depth : J+1 ≤ logK k := Nat.succ_le_succ (Nat.le_log_of_pow_le (by decide) hk)
  have kp : (0 : ℝ) < k := by exact_mod_cast (Nat.pow_pos (by decide : 0 < 2)).trans_le hk
  have supply : (k:ℝ)^(1-η ξ/1000) ≤ levelCost k J c 0 := lower
  have costpos := (Real.rpow_pos_of_pos kp _).trans_le supply
  exact ⟨growth,depth,by exact_mod_cast costpos,supply⟩

end ArmScale
end LargeTransversals.Upper.Search

end

end

section

/-!
# The arms used in the level selection

The same scale works for all starts simultaneously. No choice of
the common level is needed to make the cuts. The estimates below
also control a union of prefixes over the full partner pool.
-/

namespace LargeTransversals.Upper.Search

open Finset SimpleGraph Filter

namespace LevelArm

variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {P D : Finset V} {F : Set (Finset V)} {σ : ℕ} {t : Track G P σ}
    {y width J k c j : ℕ} {ξ : ℝ}

theorem exists_standard (g : ArmScale ξ k J c) (bound : y + width ≤ t.p.length)
    (high : k / logK k ^ 6 ≤ h F D (t.span (y+1) (y+width))) :
    Nonempty (LevelArm t F D y width J (levelCost k J c)) := by
  apply exists_arm bound (fun i _ _ => g.positive i)
  exact (Nat.le_add_left _ 1).trans ((g.room (j := J) le_rfl).trans high)

variable (p : LevelArm t F D y width J (levelCost k J c))

theorem margin (g : ArmScale ξ k J c)
    (high : k / logK k ^ 6 ≤ h F D (t.span (y+1) (y+width))) (lim : j ≤ J) :
    p.hi j < y + width := by
  rcases (p.bounds lim).2.eq_or_lt with eq | lt
  · have bound := p.body_cost lim
    rw [eq] at bound
    have room := (g.room lim).trans high
    omega
  · exact lt

theorem issue_large (g : ArmScale ξ k J c) (hj : 1 ≤ j) (lim : j ≤ J) :
    (k:ℝ)^(1 - η ξ / 1000) ≤ h F D (p.I j) := by
  rw [p.cost hj lim]
  exact g.supply j

theorem issue_small (g : ArmScale ξ k J c) (hj : 1 ≤ j) (lim : j ≤ J) :
    logK k * h F D (p.I j) ≤ k := by
  rw [p.cost hj lim]
  exact g.small j

theorem prefix_drop (g : ArmScale ξ k J c) (hj : 1 ≤ j) (lim : j ≤ J) :
    logK k ^ (c-1) * h F D (p.prefix j) ≤ levelCost k J c j :=
  (Nat.mul_le_mul_left _ (p.prefix_cost lim)).trans (g.drop hj lim)

theorem extended_small (g : ArmScale ξ k J c) (lim : j ≤ J) :
    logK k ^ 7 * h F D (p.extended j) ≤ k :=
  (Nat.mul_le_mul_left _ (p.extended_cost lim)).trans (g.total_small lim)

theorem start_small (g : ArmScale ξ k J c) (lim : j ≤ J) :
    logK k ^ 5 * h F D (p.extended j) ≤ k :=
  (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (ArmScale.log_pos _) (by decide : 5 ≤ 7))).trans
    (p.extended_small g lim)

theorem start_room (g : ArmScale ξ k J c) (lim : j ≤ J) :
    h F D (p.extended j) ≤ k / logK k ^ 6 :=
  (p.extended_cost lim).trans (g.room lim)

/-- Subadditivity with a common integer multiplier. -/
theorem scaled_union {ι : Type*} (U : Finset ι) (f : ι → Finset V)
    {n b : ℕ} (single : ∀ u ∈ U, n * h F D (f u) ≤ b) :
    n * h F D (U.biUnion f) ≤ U.card * b := by
  classical
  induction U using Finset.induction_on with
  | empty => simp
  | @insert u S hu ih =>
    have rest := ih (fun z hz => single z (mem_insert_of_mem hz))
    rw [biUnion_insert,card_insert_of_notMem hu,add_mul,one_mul,add_comm (S.card * b)]
    calc
      _ ≤ n * (h F D (f u) + h F D (S.biUnion f)) :=
        Nat.mul_le_mul_left _ (h_union_le _ _ _ _)
      _ ≤ _ := by
        rw [Nat.mul_add]
        exact Nat.add_le_add (single u (mem_insert_self _ _)) rest

/-- The stop set uses the full pool, including unselected gates that may
serve as earlier partners. -/
theorem prefixes_drop (g : ArmScale ξ k J c) (hj : 1 ≤ j) (lim : j ≤ J)
    (pool : Finset ℕ) (W : ℕ → ℕ)
    (arms : ∀ z : pool, LevelArm t F D z.val (W z.val) J (levelCost k J c)) :
    logK k ^ (c-1) * h F D (pool.attach.biUnion fun z => (arms z).prefix j) ≤
      pool.card * levelCost k J c j := by
  have bound := scaled_union (F := F) (D := D) pool.attach
    (fun z => (arms z).prefix j) (fun z _ => (arms z).prefix_drop g hj lim)
  rwa [card_attach] at bound

end LevelArm

/-- Choose the numerical scale once, then split every eligible gate in
every graph at that scale. -/
theorem eventually_level_arms {ξ : ℝ} (pos : 0 < ξ) (small : ξ ≤ 1/1000)
    (J c : ℕ) (growth : 1 ≤ c) :
    ∀ᶠ k : ℕ in atTop, ArmScale ξ k J c ∧
      ∀ {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
        {P : Finset V} {σ : ℕ} (t : Track G P σ) (F : Set (Finset V))
        (D : Finset V) (y width : ℕ), y+width ≤ t.p.length →
        k / logK k ^ 6 ≤ h F D (t.span (y+1) (y+width)) →
        Nonempty (LevelArm t F D y width J (levelCost k J c)) := by
  filter_upwards [ArmScale.eventually_scale ξ pos small J c growth] with k g
  refine ⟨g,?_⟩
  intro V dec fin G P σ t F D y width bound high
  exact LevelArm.exists_standard g bound high

end LargeTransversals.Upper.Search

end

section

/-!
# Costs of private obstacles and the protected prefixes

A private ban pays for one prefix and one obstruction set, whereas the
stopping rule pays for all the prefixes in the larger partner pool.
The latter are charged by block, with the smaller prefix cost at the
selected level.
-/

namespace LargeTransversals.Upper.Search

open Finset SimpleGraph

namespace PickScale

variable {ξ : ℝ} {k J C n m N B c s : ℕ} (g : PickScale ξ k J C)

include g

/-- Any bounded multiplier per partner can be included in the exponent
for the number of blocks. -/
theorem pool_blocks {p b : ℕ} (hn : n ≤ k^3)
    (few : p ≤ 36*(Nat.log 2 n + 1)^3*m)
    (blocks : N ≤ b*p) (hc : 4 ≤ c) (factor : b ≤ logK k ^ (c-4)) :
    N ≤ m * logK k ^ c := by
  calc
    N ≤ b*p := blocks
    _ ≤ logK k ^ (c-4) * (m*logK k^4) := Nat.mul_le_mul factor (g.pool_le hn few)
    _ = m * logK k ^ c := by
      rw [mul_left_comm,← pow_add,Nat.sub_add_cancel hc]

/-- This covers either the private sets themselves or their injective
coordinate projections onto the track. -/
theorem summed_obstacles {ι : Type*} (hn : n ≤ k^3) (cap : B ≤ pickBudget ξ k)
    (Y : Finset ι) (cost : ι → ℕ)
    (small : ∀ i ∈ Y, cost i ≤ B*(Nat.log 2 n + 1)) :
    ((∑ i ∈ Y, cost i : ℕ) : ℝ) ≤ Y.card * (k:ℝ)^(1-α₀ ξ/2) := by
  apply g.total_obstacles hn cap
  exact (sum_le_sum small).trans (by rw [sum_const,nsmul_eq_mul,Nat.cast_id])

theorem union_obstacles {ι V : Type*} [DecidableEq V] (hn : n ≤ k^3)
    (cap : B ≤ pickBudget ξ k) (Y : Finset ι) (S : ι → Finset V)
    (small : ∀ i ∈ Y, (S i).card ≤ B*(Nat.log 2 n + 1)) :
    ((Y.biUnion S).card : ℝ) ≤ Y.card * (k:ℝ)^(1-α₀ ξ/2) :=
  g.total_obstacles hn cap (card_biUnion_le_card_mul Y S _ small)

/-- Private bans satisfy the integer budget used by the time slice.
In particular one can take the private ban to be exactly S i ∪ pre i. -/
theorem exclusions {ι V : Type*} [DecidableEq V] [Fintype V]
    (F : Set (Finset V)) (D : Finset V) (hn : n ≤ k^3) (cap : B ≤ pickBudget ξ k)
    (supply : (k:ℝ)^(1-η ξ/1000) ≤ s)
    (Y : Finset ι) (ban S pre : ι → Finset V)
    (sub : ∀ i ∈ Y, ban i ⊆ S i ∪ pre i)
    (small : ∀ i ∈ Y, (S i).card ≤ B*(Nat.log 2 n + 1))
    (light : ∀ i ∈ Y, logK k * h F D (pre i) ≤ s) :
    ∑ i ∈ Y, h F D (ban i) ≤ Y.card * s / 1000 := by
  apply (Nat.le_div_iff_mul_le (by decide : 0 < 1000)).mpr
  rw [sum_mul]
  calc
    _ ≤ ∑ _i ∈ Y, s := by
      apply sum_le_sum
      intro i hi
      have union := (h_mono F D (sub i hi)).trans (h_union_le _ _ _ _)
      have first := g.private_cost hn cap (small i hi) supply
      have one := h_le_card F D (S i)
      have second := (Nat.mul_le_mul_right _ g.log).trans (light i hi)
      omega
    _ = _ := by rw [sum_const,nsmul_eq_mul,Nat.cast_id]

end PickScale

namespace ArmScale

variable {ξ : ℝ} {k J c e j : ℕ} (g : ArmScale ξ k J e)

include g

/-- Take e at least 3c+4 when c is the logarithmic exponent allowed in
the count of receivers. -/
theorem prefix_budget (hc : 3*c+4 ≤ e) (hj : 1 ≤ j) (lim : j ≤ J) :
    (1 + levelTotal (levelCost k J e) (j-1)) * logK k ^ (3*c+3) ≤ levelCost k J e j := by
  rw [mul_comm]
  exact (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (log_pos _) (by omega))).trans
    (g.drop hj lim)

end ArmScale

namespace LevelArm

variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {P D : Finset V} {F : Set (Finset V)} {σ : ℕ} {t : Track G P σ}
    {y width J k e j : ℕ} {ξ : ℝ} (p : LevelArm t F D y width J (levelCost k J e))

theorem light (g : ArmScale ξ k J e) (he : 2 ≤ e) (hj : 1 ≤ j) (lim : j ≤ J) :
    logK k * h F D (p.prefix j) ≤ levelCost k J e j := by
  have le : logK k ≤ logK k^(e-1) :=
    (pow_one _).symm.le.trans (Nat.pow_le_pow_right (ArmScale.log_pos _) (by omega))
  exact (Nat.mul_le_mul_right _ le).trans (p.prefix_drop g hj lim)

theorem charge {U : Finset V} (lim : j ≤ J) (sub : U ⊆ p.prefix j) :
    h F D U ≤ 1 + levelTotal (levelCost k J e) (j-1) :=
  (h_mono F D sub).trans (p.prefix_cost lim)

end LevelArm

end LargeTransversals.Upper.Search

end

section

/-!
# Finite counting for the choice of gates

First keep a large level and width class. To control the pool of possible
partners at the same time as the size of a residue, charge each residue a
constant and the actual size of its pool and average the resulting weights.
Obstructions point only to earlier gates, so a descending greedy choice
costs a factor of at most one plus the outdegree.
-/

namespace LargeTransversals.Upper.Search.LevelPick

open Finset

theorem largeFiber {α β : Type*} [DecidableEq β] (X : Finset α) (T : Finset β)
    (f : α → β) (nonempty : T.Nonempty) (into : ∀ a ∈ X, f a ∈ T) :
    ∃ t ∈ T, X.card ≤ T.card * (X.filter fun a => f a = t).card := by
  obtain ⟨t,ht,top⟩ := exists_max_image T (fun b => (X.filter fun a => f a = b).card)
    nonempty
  refine ⟨t,ht,?_⟩
  calc
    X.card = ∑ b ∈ T, (X.filter fun a => f a = b).card :=
      card_eq_sum_card_fiberwise (f := f) (fun _ ha => into _ ha)
    _ ≤ ∑ _b ∈ T, (X.filter fun a => f a = t).card := sum_le_sum top
    _ = _ := by rw [sum_const, nsmul_eq_mul, Nat.cast_id]

/-- Each member of X contributes to at most nine pools. -/
theorem ninePools (X : Finset ℕ) (M : ℕ) (f : ℕ → ℕ) :
    (∑ q ∈ range M, (X.filter fun z =>
        q ∈ (range 9).image (fun i => (f z + i) % M)).card) ≤ 9 * X.card := by
  let slots (z : ℕ) := (range 9).image (fun i => (f z + i) % M)
  have estimate (q : ℕ) :
      (X.filter fun z => q ∈ slots z).card =
        ∑ z ∈ X, if q ∈ slots z then (1 : ℕ) else 0 := by
    rw [sum_boole, Nat.cast_id]
  change (∑ q ∈ range M, (X.filter fun z => q ∈ slots z).card) ≤ _
  simp_rw [estimate]
  rw [sum_comm]
  calc
    _ ≤ ∑ _z ∈ X, 9 := by
      apply sum_le_sum
      intro z _
      rw [sum_boole, Nat.cast_id]
      have sub : {q ∈ range M | q ∈ slots z} ⊆ slots z :=
        fun _ hq => (mem_filter.mp hq).2
      exact (card_le_card sub).trans (card_image_le.trans (card_range 9).le)
    _ = _ := by rw [sum_const, nsmul_eq_mul, Nat.cast_id, mul_comm]

/-- One residue keeps at least half its expected number of gates,
with a simultaneous bound on the partner pool. -/
theorem richResidue {M K : ℕ} (A X : Finset ℕ) (f : ℕ → ℕ)
    (mpos : 0 < M) (kpos : 0 < K) (large : X.card ≤ K * A.card) :
    ∃ q ∈ range M,
      A.card ≤ 2 * M * (A.filter fun y => f y % M = q).card ∧
      (X.filter fun z => q ∈ (range 9).image (fun i => (f z + i) % M)).card ≤
        18 * K * (A.filter fun y => f y % M = q).card := by
  let pool (q : ℕ) := (X.filter fun z =>
    q ∈ (range 9).image (fun i => (f z + i) % M)).card
  let size (q : ℕ) := (A.filter fun y => f y % M = q).card
  have sizes : ∑ q ∈ range M, size q = A.card :=
    (card_eq_sum_card_fiberwise (f := fun y => f y % M)
      (fun _ _ => mem_range.mpr (Nat.mod_lt _ mpos))).symm
  have pools : ∑ q ∈ range M, pool q ≤ 9 * (K * A.card) :=
    (ninePools X M f).trans (Nat.mul_le_mul_left 9 large)
  have average :
      (∑ q ∈ range M, (9*K*A.card + M*pool q)) ≤
        ∑ q ∈ range M, M*(18*K)*size q := by
    rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul, Nat.cast_id, ← mul_sum, ← mul_sum, sizes]
    calc
      _ ≤ M * (9*K*A.card) + M * (9 * (K * A.card)) :=
        Nat.add_le_add_left (Nat.mul_le_mul_left M pools) _
      _ = _ := by ring
  obtain ⟨q,hq,h⟩ := exists_le_of_sum_le (nonempty_range_iff.mpr mpos.ne') average
  refine ⟨q,hq,?_,?_⟩
  · apply Nat.le_of_mul_le_mul_left (c := 9*K) _ (by positivity)
    calc
      9*K*A.card ≤ M*(18*K)*size q := (Nat.le_add_right _ _).trans h
      _ = 9*K * (2*M*size q) := by ring
  · apply Nat.le_of_mul_le_mul_left (c := M) _ mpos
    calc
      M*pool q ≤ M*(18*K)*size q := (Nat.le_add_left _ _).trans h
      _ = M*(18*K*size q) := by ring

/-- Descending order makes only the earlier forbidden partners relevant.
No bound on the indegree of a gate is needed. -/
theorem thinEarlier (A : Finset ℕ) (F : ℕ → Finset ℕ) {L : ℕ}
    (cap : ∀ y, (F y).card ≤ L) :
    ∃ Y ⊆ A, A.card ≤ (L+1)*Y.card ∧
      ∀ a ∈ Y, ∀ y ∈ Y, a < y → a ∉ F y := by
  induction A using Finset.strongInductionOn with
  | _ A ih =>
    rcases A.eq_empty_or_nonempty with h | h
    · subst A
      exact ⟨∅,Subset.rfl, by simp⟩
    let t := A.max' h
    have ht : t ∈ A := A.max'_mem h
    let drop := insert t (F t)
    have ht' : t ∈ drop := mem_insert_self _ _
    have ss : A \ drop ⊂ A := by
      refine ⟨sdiff_subset,fun bad => ?_⟩
      exact (mem_sdiff.mp (bad ht)).2 ht'
    obtain ⟨Y,sub,large,good⟩ := ih _ ss
    have ts : t ∉ Y := fun z => (mem_sdiff.mp (sub z)).2 ht'
    have ys : Y ⊆ A := sub.trans sdiff_subset
    refine ⟨insert t Y,insert_subset ht ys,?_,?_⟩
    · have size : drop.card ≤ L+1 := (card_insert_le t _).trans (Nat.succ_le_succ (cap t))
      rw [card_insert_of_notMem ts, mul_add, mul_one]
      exact card_le_card_sdiff_add_card.trans (Nat.add_le_add large size)
    · intro a ha y hy ay
      have ya := insert_subset ht ys hy
      rcases mem_insert.mp ha with rfl | ha
      · exact False.elim ((Nat.not_lt_of_ge (le_max' A _ ya)) ay)
      rcases mem_insert.mp hy with rfl | hy
      · exact fun bad => (mem_sdiff.mp (sub ha)).2 (mem_insert_of_mem bad)
      · exact good a ha y hy ay

end LargeTransversals.Upper.Search.LevelPick

end

section

noncomputable section

/-!
# The dyadic level with slow growth

The code of a level is the exponent of its largest robust width.
The default code is zero, also used at level zero. A positive code
therefore always supplies a genuine earlier certificate.
-/

namespace LargeTransversals.Upper.Search.LevelPick

open Finset

variable {V : Type*} (X : Finset ℕ) (sector : ℕ → ℕ) (C : LevelCert V)
    (n B : ℕ)

/-- Success is against a small obstacle set and one additional
forbidden gate. Both are chosen before the earlier partner. -/
def Success (B y j w : ℕ) : Prop :=
  ∀ W : Finset V, W.card ≤ B → ∀ e : ℕ,
    ∃ z ∈ X, z < y ∧ sector z = sector y ∧ z ≠ e ∧
      w ≤ gateIndex X sector y - gateIndex X sector z ∧
      gateIndex X sector y - gateIndex X sector z < 2*w ∧ C j z y W

def bins (y j : ℕ) : Finset ℕ := by
  classical
  exact insert 0 ((range (Nat.log 2 n + 1)).filter fun l =>
    0 < j ∧ Success X sector C B y j (2^l))

theorem bins_nonempty (y j : ℕ) : (bins X sector C n B y j).Nonempty := by
  classical
  exact ⟨0,mem_insert_self _ _⟩

theorem bins_iff {y j l : ℕ} :
    l ∈ bins X sector C n B y j ↔ l = 0 ∨
      l < Nat.log 2 n + 1 ∧ 0 < j ∧ Success X sector C B y j (2^l) := by
  classical
  simp only [bins,mem_insert,mem_filter,mem_range]

def code (y j : ℕ) : ℕ :=
  (bins X sector C n B y j).max' (bins_nonempty X sector C n B y j)

theorem code_mem (y j : ℕ) :
    code X sector C n B y j ∈ bins X sector C n B y j :=
  max'_mem _ _

theorem code_lt (y j : ℕ) : code X sector C n B y j < Nat.log 2 n + 1 := by
  rcases (bins_iff X sector C n B).mp (code_mem X sector C n B y j) with h | h
  · omega
  · exact h.1

theorem code_zero (y : ℕ) : code X sector C n B y 0 = 0 := by
  rcases (bins_iff X sector C n B).mp (code_mem X sector C n B y 0) with h | h
  · exact h
  · exact False.elim (Nat.lt_irrefl 0 h.2.1)

theorem success_of_code {y j : ℕ} (large : 1 < 2^code X sector C n B y j) :
    0 < j ∧ Success X sector C B y j (2^code X sector C n B y j) := by
  rcases (bins_iff X sector C n B).mp (code_mem X sector C n B y j) with h | h
  · rw [h,pow_zero] at large
    exact False.elim (Nat.lt_irrefl 1 large)
  · exact h.2

theorem no_success_above {y j l : ℕ} (level : 0 < j) (small : l < Nat.log 2 n + 1)
    (high : 2^code X sector C n B y j < 2^l) :
    ¬ Success X sector C B y j (2^l) := by
  intro good
  have mem : l ∈ bins X sector C n B y j :=
    (bins_iff X sector C n B).mpr (Or.inr ⟨small, level, good⟩)
  have le : l ≤ code X sector C n B y j := le_max' _ _ mem
  exact Nat.not_lt_of_ge (Nat.pow_le_pow_right (by decide) le) high

/-- At most log₂(n)+1 trials are needed even if the list of levels
is longer. This keeps the final estimates independent of J. -/
theorem slowStep {R J : ℕ} (r : 2 ≤ R) (steps : n < R^J) (jpos : 0 < J)
    (y : ℕ) :
    ∃ i, i < J ∧ i < Nat.log 2 n + 1 ∧
      2^code X sector C n B y (i+1) ≤ R * 2^code X sector C n B y i := by
  let L := Nat.log 2 n + 1
  let d := min J L
  have dp : 0 < d := lt_min jpos (Nat.succ_pos _)
  have span : n < R^d := by
    rcases le_total J L with h | h
    · rwa [show d = J by exact min_eq_left h]
    · rw [show d = L by exact min_eq_right h]
      exact (Nat.lt_pow_succ_log_self (by decide : 1 < 2) n).trans_le
        (Nat.pow_le_pow_left r L)
  by_contra bad
  have grow : ∀ i, i < d →
      R * 2^code X sector C n B y i < 2^code X sector C n B y (i+1) := by
    intro i hi
    exact lt_of_not_ge (fun h => bad ⟨i, (lt_min_iff.mp hi).1, (lt_min_iff.mp hi).2, h⟩)
  have telescope (j : ℕ) (hj : j ≤ d) : R^j ≤ 2^code X sector C n B y j := by
    induction j with
    | zero => rw [code_zero,pow_zero,pow_zero]
    | succ j ih =>
      rw [pow_succ']
      exact (Nat.mul_le_mul_left R (ih (Nat.le_of_succ_le hj))).trans (grow j hj).le
  have upper : R^d ≤ 2^(Nat.log 2 n) :=
    (telescope d le_rfl).trans
      (Nat.pow_le_pow_right (by decide) (Nat.le_of_lt_succ (code_lt X sector C n B y d)))
  by_cases hn : n = 0
  · have low : 2 ≤ R^d :=
      r.trans ((pow_one R).symm.le.trans (Nat.pow_le_pow_right (by omega) dp))
    rw [hn,show Nat.log 2 0 = 0 by decide,pow_zero] at upper
    omega
  · exact (Nat.not_lt_of_ge (upper.trans (Nat.pow_log_le_self 2 hn))) span

/-- A common level and width on a large class, with all larger bins
known to fail. The retained set may be empty only if X was empty. -/
theorem commonStep {R J : ℕ} (r : 2 ≤ R) (steps : n < R^J) (jpos : 0 < J) :
    ∃ (A : Finset ℕ) (j w : ℕ), A ⊆ X ∧
      X.card ≤ (Nat.log 2 n + 1)^2 * A.card ∧ 1 ≤ j ∧ j ≤ J ∧
      (∃ l < Nat.log 2 n + 1, w = 2^l) ∧
      (∀ y ∈ A, 2^code X sector C n B y j ≤ R*w) ∧
      ∀ y ∈ A, 1 < w → 2 ≤ j ∧ Success X sector C B y (j-1) w := by
  let L := Nat.log 2 n + 1
  choose i hi using slowStep X sector C n B r steps jpos
  let f (y : ℕ) := (i y, code X sector C n B y (i y))
  let T := range (min L J) ×ˢ range L
  have positive : 0 < L := Nat.succ_pos _
  have nonempty : T.Nonempty :=
    (nonempty_range_iff.mpr (lt_min positive jpos).ne').product
      (nonempty_range_iff.mpr positive.ne')
  have into (y : ℕ) (_ : y ∈ X) : f y ∈ T :=
    mem_product.mpr ⟨mem_range.mpr (lt_min (hi y).2.1 (hi y).1),
      mem_range.mpr (code_lt X sector C n B y (i y))⟩
  obtain ⟨⟨u,l⟩,mem,large⟩ := largeFiber X T f nonempty into
  obtain ⟨hu,hl⟩ := mem_product.mp mem
  have hu' : u < J := (lt_min_iff.mp (mem_range.mp hu)).2
  have hl' : l < L := mem_range.mp hl
  have cap : T.card ≤ L^2 := by
    unfold T
    rw [card_product,card_range,card_range,pow_two]
    exact Nat.mul_le_mul_right L (min_le_left _ _)
  let A := X.filter fun y => f y = (u,l)
  have fixed (y : ℕ) (hy : y ∈ A) : i y = u ∧ code X sector C n B y (i y) = l :=
    Prod.mk.inj (mem_filter.mp hy).2
  refine ⟨A,u+1,2^l,filter_subset _ _,large.trans (Nat.mul_le_mul_right _ cap),
    Nat.succ_pos _, hu', ⟨l,hl',rfl⟩,?_,?_⟩
  · intro y hy
    obtain ⟨first,second⟩ := fixed y hy
    rw [← first, ← second]
    exact (hi y).2.2
  · intro y hy high
    obtain ⟨first,second⟩ := fixed y hy
    rw [← second] at high
    obtain ⟨pos,good⟩ := success_of_code X sector C n B high
    rw [← first,← second,Nat.add_sub_cancel]
    exact ⟨Nat.succ_le_succ pos,good⟩

end LargeTransversals.Upper.Search.LevelPick

end

end
