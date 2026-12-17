module

public import LPTLCT.Upper.Search.RamseyScene
public import LPTLCT.Upper.Search.FormGrowth

@[expose] public section

noncomputable section

/-!
# A common scale for the whole search

Windows, the coarse grid and the length available to replay an earlier
search are independent of the generation. The initial horizon is one coarse interval.
-/

namespace LargeTransversals.Upper.Search

open Schedule

def mesh (M d : ℕ) := d / (100 * scale M)
def window (M d : ℕ) := d / scale M
def allowance (M d : ℕ) := 4 * window M d
def bits (k : ℕ) := 3 * logK k

namespace Regime

theorem compare (M d : ℕ) : 100 * mesh M d ≤ window M d := by
  apply (Nat.le_div_iff_mul_le (show 0 < scale M by have := large_scale M; omega)).mpr
  rw [mul_comm 100, mul_assoc]
  exact Nat.div_mul_le_self d (100 * scale M)

theorem thin (M d : ℕ) : 10000 * window M d + 10000*(M*window M d) ≤ d := by
  have bound := Nat.mul_div_le d (scale M)
  unfold window
  convert bound using 1
  unfold scale
  ring

theorem small_cap (M d : ℕ) : 50 * allowance M d ≤ d := by
  have := thin M d
  unfold allowance
  omega

end Regime
end LargeTransversals.Upper.Search

end
