module

public import LPTLCT.Upper.Closing.Interface
public import LPTLCT.Upper.Search.RamseyScene
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

@[expose] public section

section

noncomputable section

/-!
# A variable exponent for the iteration
-/

namespace LargeTransversals.Upper.Poly
open SimpleGraph Finset Filter Search
universe u

def D : ℕ := 10^6 * (Form.exponent + 1)

theorem D_eq : D = 10^6 * (Form.exponent + 1) := rfl

theorem D_ge : 10^6 ≤ D :=
  Nat.le_mul_of_pos_right _ (Nat.succ_pos Form.exponent)

theorem D_room : 10^6 * (Form.exponent+1) ≤ D := D_eq.ge

def rounds (k : ℕ) := logK k / 10^14

def slack (k : ℕ) : ℝ := 10^8 * (D:ℝ) * Real.log (logK k) / Real.log k

/-- The exit bound only at the scale in use. -/
def Endgame : Prop :=
  ∀ᶠ k : ℕ in atTop, ∀ {V : Type u} [DecidableEq V] [Fintype V]
      (G : SimpleGraph V) (F : Set (Finset V)) (C X : Finset V),
    Cube.Global G F C X (slack k) k → ∀ (m s : ℕ) (R : Field G F C m s (logK k)),
      Cube.Level (slack k) k m s R → Cube.Advance (slack k) k R

/-- The quantitative obstruction. -/
def NoArms : Prop :=
  ∀ᶠ k : ℕ in atTop, ∀ {V : Type u} [DecidableEq V] [Fintype V]
    (G : SimpleGraph V) (F : Set (Finset V)) (X : Finset V) (b : ArmParams),
    τ F = k → (Fintype.card V:ℝ) ≤ (k:ℝ)^(3-slack k) →
    Intersecting F → (∀ A ∈ F, Deficit G A 0) → Pairs.Minimum 1 k F X →
    b.Fits k (Fintype.card V) 0 → Standard k (Schedule.scale (rounds k)) b →
    ∀ z : Arms G F X 0 b, k*z.d.length ≤ 10^7*Fintype.card V → False

end LargeTransversals.Upper.Poly

end

end

section

noncomputable section

/-!
# A uniform scale for the logarithmic iteration

The number of rounds is chosen as a small fixed fraction of the binary
digit count. Multiplying by the slack leaves a factor growing like the
logarithm of that digit count.
-/

namespace LargeTransversals.Upper.Poly
open Filter Search

structure Regular (k : ℕ) : Prop where
  pos : 0 < slack k
  small : slack k ≤ 1/1000
  big : 2 ≤ k
  deep : 1000 ≤ (rounds k:ℝ) * slack k
  scale : 10^7 * Schedule.scale (rounds k) ≤ logK k
  power : (k:ℝ)^(η (slack k)) = (logK k:ℝ)^D

theorem tendsto_logK : Tendsto logK atTop atTop := by
  apply tendsto_atTop.mpr
  intro r
  filter_upwards [eventually_ge_atTop (2^r:ℕ)] with k large
  exact (Nat.le_log_of_pow_le (by decide : 1 < 2) large).trans (Nat.le_succ _)

private theorem grow_digits : Tendsto (fun k : ℕ => (logK k:ℝ)) atTop atTop :=
  tendsto_natCast_atTop_atTop.comp tendsto_logK

private theorem logK_bounds {k : ℕ} (hk : 2 ≤ k) :
    (logK k:ℝ) ≤ 4 * Real.log k ∧ Real.log k ≤ (logK k:ℝ) := by
  have kp : 0 < k := by omega
  have rp : (0:ℝ) < k := Nat.cast_pos.mpr kp
  have one : 1 ≤ Nat.log 2 k :=
    Nat.le_log_of_pow_le (by decide) (by simpa using hk)
  have half : 1/2 ≤ Real.log 2 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < (2:ℝ)⁻¹)
    rw [Real.log_inv] at h
    linarith
  have top : Real.log 2 ≤ 1 := by
    linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  have lower : (2:ℝ)^(Nat.log 2 k) ≤ k := by exact_mod_cast Nat.pow_log_le_self 2 kp.ne'
  have upper : (k:ℝ) ≤ (2:ℝ)^(logK k) := by
    exact_mod_cast (Nat.lt_pow_succ_log_self (by decide : 1 < 2) k).le
  have a := Real.log_le_log (by positivity) lower
  have b := Real.log_le_log rp upper
  rw [Real.log_pow] at a b
  refine ⟨?_, b.trans (mul_le_of_le_one_right (Nat.cast_nonneg _) top)⟩
  have low : (1:ℝ) ≤ Nat.log 2 k := by exact_mod_cast one
  have weighted := mul_le_mul_of_nonneg_left half (Nat.cast_nonneg (α:=ℝ) (Nat.log 2 k))
  unfold logK
  push_cast
  linarith only [low,weighted,a]

private theorem power_eq (x z y : ℝ) (hx : 0 < x) :
    x * ((10^8 * z * y / x)/10^8) = y*z := by
  field_simp

private theorem power_formula {k : ℕ} (hk : 2 ≤ k) :
    (k:ℝ)^(η (slack k)) = (logK k:ℝ)^D := by
  have big : (1:ℝ) < k := by exact_mod_cast hk
  have pk := zero_lt_one.trans big
  have pL : (0:ℝ) < logK k := Nat.cast_pos.mpr (Nat.succ_pos _)
  have lp := Real.log_pos big
  rw [Real.rpow_def_of_pos pk, ← Real.rpow_natCast, Real.rpow_def_of_pos pL]
  apply congrArg Real.exp
  exact power_eq _ _ _ lp

private theorem slack_control (C : ℝ) (hc : 1 ≤ C) :
    ∀ᶠ k : ℕ in atTop,
      0 < C * Real.log (logK k) / Real.log k ∧
      C * Real.log (logK k) / Real.log k ≤ 1/1000 ∧
      1000 ≤ (rounds k:ℝ) * (C * Real.log (logK k) / Real.log k) := by
  have cp := zero_lt_one.trans_le hc
  have small := Real.isLittleO_log_id_atTop.def
    (show (0:ℝ) < 1 / (4000*C) by positivity)
  have large := Real.tendsto_log_atTop.comp grow_digits
  filter_upwards [eventually_ge_atTop (2:ℕ), tendsto_logK.eventually_ge_atTop (2*10^14),
    grow_digits.eventually small, large.eventually_ge_atTop (2*10^17:ℝ)]
    with k hk hL estimate high
  have big : (1:ℝ) < k := by exact_mod_cast hk
  have pos := Real.log_pos big
  have bound : (2:ℝ)*10^17 ≤ Real.log (logK k) := high
  have huge : 0 < Real.log (logK k) := lt_of_lt_of_le (by norm_num) bound
  obtain ⟨lower,upper⟩ := logK_bounds hk
  refine ⟨div_pos (mul_pos cp huge) pos, ?_, ?_⟩
  · change ‖Real.log (logK k)‖ ≤ 1/(4000*C)*‖(logK k:ℝ)‖ at estimate
    rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos huge,abs_of_nonneg (Nat.cast_nonneg _),
      one_div,inv_mul_eq_div] at estimate
    have price := (le_div_iff₀ (by positivity : 0 < 4000*C)).mp estimate
    rw [div_le_iff₀ pos]
    linarith only [price,lower]
  · have count : (logK k:ℝ) ≤ 2*10^14*(rounds k:ℝ) := by
      have b : logK k ≤ 2*10^14*rounds k := by unfold rounds; omega
      exact_mod_cast b
    have weight : (2:ℝ)*10^17 ≤ C * Real.log (logK k) :=
      bound.trans (le_mul_of_one_le_left huge.le hc)
    rw [← mul_div_assoc,le_div_iff₀ pos]
    calc
      _ ≤ 1000 * (2*10^14*(rounds k:ℝ)) :=
        mul_le_mul_of_nonneg_left (upper.trans count) (by norm_num)
      _ = (rounds k:ℝ) * (2*10^17) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left weight (Nat.cast_nonneg _)

private theorem coefficient : 1 ≤ 10^8 * (D:ℝ) := by
  have bound : (10:ℝ)^6 ≤ D := by exact_mod_cast D_ge
  exact (show (1:ℝ) ≤ 10^8 * 10^6 by norm_num).trans
    (mul_le_mul_of_nonneg_left bound (by norm_num))

private theorem rounds_bound {b : ℕ} (h : 2*10^14 ≤ b) :
    10^7 * Schedule.scale (b / 10^14) ≤ b := by
  unfold Schedule.scale
  have lt := Nat.mul_div_le b (10^14)
  linarith only [h,lt]

theorem eventually_regular : ∀ᶠ k : ℕ in atTop, Regular k := by
  filter_upwards [eventually_ge_atTop (2:ℕ), tendsto_logK.eventually_ge_atTop (2*10^14),
    slack_control _ coefficient] with k hk hL h
  exact ⟨h.1,h.2.1,hk,h.2.2,rounds_bound hL,power_formula hk⟩

private theorem use_power {k b : ℕ} (c : ℝ) {x : ℝ}
    (one : (0:ℝ) < logK k) (base : (0:ℝ) < k)
    (power : (k:ℝ)^x = (logK k:ℝ)^b) :
    (k:ℝ)^(c*x) = (logK k:ℝ)^(c*b) := by
  rw [mul_comm c x,Real.rpow_mul base.le,power,← Real.rpow_natCast,
    ← Real.rpow_mul one.le,mul_comm (b:ℝ)]

theorem Regular.rpow {k : ℕ} (r : Regular k) (c : ℝ) :
    (k:ℝ)^(c * η (slack k)) = (logK k:ℝ)^(c*D) :=
  use_power c (Nat.cast_pos.mpr (Nat.succ_pos _))
    (Nat.cast_pos.mpr ((show 0 < 2 by decide).trans_le r.big)) r.power

/-- Only a strict exponent gap is needed. Neither the multiplier nor
the degree of the logarithm is required to be small. -/
theorem log_absorb (c C : ℝ) (d : ℕ) (lt : (d:ℝ) < c * D) :
    ∀ᶠ k : ℕ in atTop, C * (logK k:ℝ)^d ≤ (k:ℝ)^(c * η (slack k)) := by
  have size := (tendsto_rpow_atTop (sub_pos.mpr lt)).comp grow_digits
  filter_upwards [eventually_regular,size.eventually_ge_atTop C] with k r le
  have p : (0:ℝ) < logK k := Nat.cast_pos.mpr (Nat.succ_pos _)
  rw [r.rpow c]
  calc
    _ ≤ (logK k:ℝ)^(c*D-d) * (logK k:ℝ)^d := mul_le_mul_of_nonneg_right le (by positivity)
    _ = _ := by rw [← Real.rpow_natCast,← Real.rpow_add p,sub_add_cancel]

end LargeTransversals.Upper.Poly

end

end
