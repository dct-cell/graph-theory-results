module

public import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Elementary estimates for the normalization and the distance record. -/

@[expose] public section

namespace Six

/-- Exact integer division in the list bound is harmless after taking
logarithms. Both the logarithm and its base are positive powers of `q`. -/
theorem alphabet_logb_lt {D q : ℕ} (hD : 0 < D) (hq : 1 < q) :
    Real.logb (↑(q ^ (D ^ 4)) : ℝ) (↑(q ^ (D ^ 2 / 8)) : ℝ) < 1 / (D : ℝ) ^ 2 := by
  have hp : 0 < Real.log (q : ℝ) := Real.log_pos (by exact_mod_cast hq)
  have hD' : 0 < (D : ℝ) := by exact_mod_cast hD
  have hlt : ((D ^ 2 / 8 : ℕ) : ℝ) < (D : ℝ) ^ 2 := by
    exact_mod_cast (Nat.div_lt_self (Nat.pow_pos hD : 0 < D ^ 2) (by decide : 1 < 8))
  rw [Real.logb, Nat.cast_pow, Nat.cast_pow, Real.log_pow, Real.log_pow,
    Nat.cast_pow, div_lt_div_iff₀ (by positivity) (by positivity)]
  calc
    _ < (D : ℝ) ^ 2 * Real.log (q : ℝ) * (D : ℝ) ^ 2 :=
      mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right hlt hp) (by positivity)
    _ = 1 * ((D : ℝ) ^ 4 * Real.log (q : ℝ)) := by ring

/-- One common distance record costs at most one grid alphabet. -/
theorem alphabet_distance_le {D d E r : ℕ} (hr : 1 < r) (her : E < r)
    (hcost : 3 * 2 ^ d * (D + 1) ^ 2 ≤ E) :
    (E * r ^ 2 + 1) ^ (2 ^ d * (D + 1) ^ 2) ≤ r ^ E := by
  have hbase : E * r ^ 2 + 1 ≤ r ^ 3 := by
    calc
      _ ≤ E * r ^ 2 + r ^ 2 := Nat.add_le_add_left (Nat.pow_pos (Nat.zero_lt_of_lt hr)) _
      _ = (E + 1) * r ^ 2 := by ring
      _ ≤ r * r ^ 2 := Nat.mul_le_mul_right _ her
      _ = r ^ 3 := by ring
  refine (Nat.pow_le_pow_left hbase _).trans ?_
  rw [← Nat.pow_mul, ← Nat.mul_assoc]
  exact Nat.pow_le_pow_right (Nat.zero_lt_of_lt hr) hcost

end Six
