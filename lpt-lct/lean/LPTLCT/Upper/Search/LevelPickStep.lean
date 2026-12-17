module

public import LPTLCT.Upper.Search.Interface
public import LPTLCT.Upper.Search.RamseyTrim

@[expose] public section

section

noncomputable section

/-! # Binary length at the cubic scale -/

namespace LargeTransversals.Upper.Search.PickScale

variable {k n : ℕ}

theorem log_le (hn : n ≤ k^3) : Nat.log 2 n + 1 ≤ 3 * logK k := by
  by_cases zero : n = 0
  · rw [zero,show Nat.log 2 0 = 0 by decide]
    have : 0 < logK k := Nat.succ_pos _
    omega
  have upper := Nat.pow_lt_pow_left (Nat.lt_pow_succ_log_self (by decide : 1 < 2) k)
    (by decide : (3:ℕ) ≠ 0)
  rw [← pow_mul,Nat.mul_comm] at upper
  exact Nat.log_lt_of_lt_pow zero (hn.trans_lt upper)

end LargeTransversals.Upper.Search.PickScale

end

end

section

noncomputable section

/-! # A lower bound after integer division by a logarithmic power -/

namespace LargeTransversals.Upper.Search.ArmScale

open Filter

theorem log_pos (k : ℕ) : 0 < logK k := Nat.succ_pos _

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

end LargeTransversals.Upper.Search.ArmScale

end

end
