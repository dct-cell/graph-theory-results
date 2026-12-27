module

public import Six.UniformDefs
public import LongHoles.Lists

/-! The arithmetic budget for simultaneous lists in the equal-alphabet model. -/

@[expose] public section

namespace Six

/-- The rank savings pay for the complete list of certificates.
All default choices are kept outside the inequality so that a larger
exception bound or a different position budget can be used. -/
theorem uniformCost_of_powers {D sMax W B k r e : ℕ}
    (hD : 0 < D) (hr : 0 < r)
    (hB : (r ^ (1000 * D * e)) ^ (W * 2 ^ sMax + 1) ≤ B)
    (hN : ((sMax + 1) * 2 ^ D) * 2 ^ (2 * 2 ^ (2 ^ D)) < (r ^ (1000 * D * e)) ^ (D ^ 4))
    (hk : r ^ e * k ≤ r ^ (1000 * D * e)) :
    UniformCost sMax D W ((r ^ (1000 * D * e)) ^ (D ^ 4)) (r ^ (1000 * D * e))
      B (4000 * D ^ 6) k := by
  have save :
      ((r ^ (1000 * D * e)) ^ (D ^ 4)) ^ (D * B + D * B) ≤
        (r ^ e) ^ (B * (4000 * D ^ 6)) := by
    rw [← Nat.pow_mul, ← Nat.pow_mul, ← Nat.pow_mul]
    apply Nat.pow_le_pow_right hr
    calc
      _ = e * (B * (2000 * D ^ 6)) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by decide)))
  unfold UniformCost
  by_cases hz : k ^ (B * (4000 * D ^ 6)) = 0
  · rw [hz, Nat.mul_zero]
    exact Nat.pow_pos (Nat.pow_pos hr)
  refine lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right
    (LongHoles.Lists.certificate_lt hD (Nat.pow_pos hr) hB hN) (Nat.pos_of_ne_zero hz)) ?_
  refine le_trans (Nat.mul_le_mul_right _ save) ?_
  rw [← Nat.mul_pow]
  exact Nat.pow_le_pow_left hk _

/-- The explicit exception threshold with the floor and the standard list length. -/
theorem uniformCost_standard {D sMax W r e : ℕ}
    (hD : 0 < D) (hr : 0 < r)
    (hwidth : W * 2 ^ sMax + 1 ≤ D ^ 2 / 8)
    (hN : ((sMax + 1) * 2 ^ D) * 2 ^ (2 * 2 ^ (2 ^ D)) < (r ^ (1000 * D * e)) ^ (D ^ 4)) :
    UniformCost sMax D W ((r ^ (1000 * D * e)) ^ (D ^ 4)) (r ^ (1000 * D * e))
      ((r ^ (1000 * D * e)) ^ (D ^ 2 / 8)) (4000 * D ^ 6) (r ^ (1000 * D * e) / r ^ e) := by
  exact uniformCost_of_powers hD hr
    (Nat.pow_le_pow_right (Nat.pow_pos hr) hwidth) hN
    (by rw [Nat.mul_comm]; exact Nat.div_mul_le_self _ _)

end Six
