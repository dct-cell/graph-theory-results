module

public import Six.RootMasksPack
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Numerical estimates for the construction of the root masks. -/

@[expose] public section
namespace Six.RootMasks

variable {a k B g : ℕ}

theorem scale (ha : 0 < a) (hk : 2000 * (a+1)^2 ≤ k) :
    100 * a < k ∧ 2 ≤ k := by
  constructor <;> nlinarith

theorem width (k : ℕ) {R : ℕ} (hk : 2 ≤ k) (hr : 1 ≤ R) : k^2 ≤ wt (k^3) R 0 := by
  have h : 20 ≤ (20 : ℕ)^R := by
    simpa using Nat.pow_le_pow_right (show 0 < 20 by omega) hr
  unfold wt
  rw [← Nat.pow_mul]
  apply Nat.pow_le_pow_right (by omega)
  rw [Nat.pow_zero]
  omega

private theorem bound_real {a k B g δ : ℝ}
    (ha : 0 < a) (hk : 2 ≤ k) (hK : 2000 * (a+1)^2 ≤ k)
    (hB : k^2 ≤ B) (hδ : 0 ≤ δ)
    (hs : δ * (k^2 - 1) ≤ 2 * ((2*a+2)*B))
    (hg : 1 / (100*a) * g ≤ 2 * (2 * (1 / (k^3)^2) * (k^3 * B)) + 2 + δ) :
    k*g ≤ B := by
  have hkp : 0 < k := by linarith
  have hb : 0 ≤ B := (sq_nonneg k).trans hB
  have hd : k^2 * δ ≤ 4*((2*a+2)*B) := by
    have hkk : k^2 ≤ 2 * (k^2 - 1) := by nlinarith
    linarith only [hs,mul_le_mul_of_nonneg_right hkk hδ]
  have hY : k^2 * (2 * (1 / (k^3)^2) * (k^3 * B)) ≤ 2 * B := by
    calc
      _ = (2 * B) / k := by field_simp
      _ ≤ _ := div_le_self (by positivity) (by linarith)
  have hcost : k^2 * (1 / (100*a) * g) ≤ (8*a+14)*B := by
    linarith only [mul_le_mul_of_nonneg_left hg (sq_nonneg k),hd,hY,hB]
  have hcoeff : 100*a*(8*a+14) ≤ k := by nlinarith
  apply le_of_mul_le_mul_left _ hkp
  calc
    k * (k * g) = 100*a * (k^2 * (1 / (100*a) * g)) := by field_simp
    _ ≤ 100*a * ((8*a+14)*B) := mul_le_mul_of_nonneg_left hcost (by positivity)
    _ ≤ k*B := by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hcoeff hb

theorem small_mask {δ : ℝ}
    (ha : 0 < a) (hk : 2000 * (a+1)^2 ≤ k) (hB : k^2 ≤ B) (hδ : 0 ≤ δ)
    (hs : δ * ((k^2 - 1 : ℕ) : ℝ) ≤ 2 * ((2*(a:ℝ)+2)*B))
    (hg : 1 / (100*(a:ℝ)) * g ≤
      2 * (2 * (1 / ((k^3 : ℕ) : ℝ)^2) * ((k^3 * B : ℕ) : ℝ)) + 2 + δ) :
    k*g ≤ B := by
  have hkp := (scale ha hk).2
  have ht : 1 ≤ k^2 := by nlinarith
  rw [Nat.cast_sub ht, Nat.cast_pow, Nat.cast_one] at hs
  push_cast at hg
  have hn := bound_real (g := (g : ℝ)) (k := (k : ℝ)) (a := (a : ℝ))
    (B := (B : ℝ)) (by exact_mod_cast ha) (by exact_mod_cast hkp)
    (by exact_mod_cast hk) (by exact_mod_cast hB) hδ hs hg
  exact_mod_cast hn

end Six.RootMasks
