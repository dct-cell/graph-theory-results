module

public import Six.ParamsDefs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Elementary bounds for the number of labels and the two coding budgets. -/

@[expose] public section
namespace Six.OuterBounds

theorem grow (R : ℕ) : 27 * 20^R + 1 ≤ 100^(R+1) := by
  have ht := Nat.pow_le_pow_left (by decide : 20 ≤ 100) R
  have hp : 0 < 20^R := Nat.pow_pos (by decide)
  rw [Nat.pow_succ]
  omega

/-- Multiplying by the positive integer 2^h h! avoids division or asymptotics. -/
theorem choose_bound {k h e D : ℕ} (hk : 0 < k) (hh : 4*h ≤ k)
    (hbig : 8000 * (2^h * h.factorial) < k)
    (he : 27*e + 1 ≤ h) (hD : D = (k^3)^e) :
    4000*D^6*(D+1)*D^2 < k.choose h := by
  have hpos : 0 < D := by rw [hD]; positivity
  have hsmall : 4000*D^6*(D+1)*D^2 ≤ 8000*D^9 := by
    calc
      _ ≤ 4000*D^6*(2*D)*D^2 := Nat.mul_le_mul_right _
        (Nat.mul_le_mul_left _ (by omega))
      _ = _ := by ring
  have hpow : D^9 = k^(27*e) := by
    rw [hD, ← Nat.pow_mul, ← Nat.pow_mul]
    congr 1
    ring
  have hfac := Nat.pow_sub_le_descFactorial k h
  rw [Nat.descFactorial_eq_factorial_mul_choose] at hfac
  refine lt_of_le_of_lt hsmall ?_
  apply Nat.lt_of_mul_lt_mul_left (a := 2^h * h.factorial)
  calc
    _ = (8000 * (2^h * h.factorial)) * k^(27*e) := by rw [hpow]; ring
    _ < k * k^(27*e) := Nat.mul_lt_mul_of_pos_right hbig (Nat.pow_pos hk)
    _ = k^(27*e+1) := by rw [Nat.pow_succ, Nat.mul_comm]
    _ ≤ k^h := Nat.pow_le_pow_right hk he
    _ ≤ (2 * (k + 1 - h))^h := Nat.pow_le_pow_left (by omega) _
    _ = 2^h * (k + 1 - h)^h := Nat.mul_pow _ _ _
    _ ≤ 2^h * (h.factorial * k.choose h) := Nat.mul_le_mul_left _ hfac
    _ = _ := (Nat.mul_assoc _ _ _).symm

theorem list_width {D s : ℕ} (hD : 32 * 2^s ≤ D) :
    (D+1)*2^s + 1 ≤ D^2 / 8 := by
  have h : 1 ≤ 2^s := Nat.pow_pos (by decide)
  have h1 : 1 ≤ D := by omega
  have h2 : 1 ≤ D * 2^s := Nat.mul_pos h1 h
  apply (Nat.le_div_iff_mul_le (by decide : 0 < 8)).2
  nlinarith [Nat.mul_le_mul_left D hD]

theorem decoder_bound {d e D : ℕ} (hd : 100 ≤ d) (he : 3*e+20 ≤ d)
    (hD : D = d^e) :
    12*(D+1)^3*(2^d+1) < 2^(d^2) := by
  have hp : D + 1 ≤ 2^(d*e + 1) := by
    have hpow : D ≤ 2^(d*e) := by
      rw [hD, Nat.pow_mul]
      exact Nat.pow_le_pow_left Nat.lt_two_pow_self.le _
    have h1 : 0 < 2^(d*e) := Nat.pow_pos (by decide)
    rw [Nat.pow_succ]
    omega
  have hq : 2^d + 1 ≤ 2^(d+1) := by
    have h1 : 0 < 2^d := Nat.pow_pos (by decide)
    rw [Nat.pow_succ]
    omega
  calc
    _ ≤ 2^4 * (2^(d*e+1))^3 * 2^(d+1) :=
      Nat.mul_le_mul (Nat.mul_le_mul (by decide) (Nat.pow_le_pow_left hp _)) hq
    _ = 2^(4 + (d*e+1)*3 + (d+1)) := by rw [← Nat.pow_mul, ← Nat.pow_add, ← Nat.pow_add]
    _ < _ := Nat.pow_lt_pow_right (by decide) (by nlinarith [Nat.mul_le_mul_left d he])

theorem controls_small {d : ℕ} (hd : 100 ≤ d) : 16*d^2 ≤ d^5 := by
  have h : 16 ≤ d^3 := le_trans (by omega) (Nat.le_self_pow (by decide) d)
  calc
    _ ≤ d^3 * d^2 := Nat.mul_le_mul_right _ h
    _ = _ := by ring

end Six.OuterBounds

