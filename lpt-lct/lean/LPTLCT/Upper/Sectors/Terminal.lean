module

public import LPTLCT.Upper.Sectors.TerminalPart2

@[expose] public section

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
