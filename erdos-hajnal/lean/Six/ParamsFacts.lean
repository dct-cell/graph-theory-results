module

public import Six.ParamsDefs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section
namespace Six.Outer
variable {ε : ℝ} (p : Outer ε)

theorem R_pos : 0 < p.R := by have := p.H_ge; rw [p.R_eq]; omega

theorem d_pos : 0 < p.d := by have := p.d_ge; omega

theorem k_pos : 0 < p.k := by have := p.h_pos; have := p.h_small; omega

theorem B_pos : 0 < p.B := by
  rw [p.B_eq, wt]
  exact Nat.pow_pos p.d_pos

theorem D_pos : 0 < p.D := by
  rw [p.D_eq, num]
  exact Nat.pow_pos p.d_pos

theorem d_le_D : p.d ≤ p.D := by
  rw [p.D_eq, num]
  exact Nat.le_self_pow (Nat.pow_pos (by decide)).ne' _

theorem D_mul : p.D = p.d * p.B := by
  rw [p.D_eq, p.B_eq, num, wt, Nat.pow_zero, Nat.mul_comm, ← Nat.pow_succ]
  congr 1
  exact (Nat.sub_add_cancel (Nat.pow_pos (by decide : 0 < 20))).symm

theorem B_big : p.k^2 ≤ p.B := by
  have he : 20 ≤ 20^p.R := Nat.le_self_pow p.R_pos.ne' _
  calc
    _ ≤ p.k^3 := Nat.pow_le_pow_right p.k_pos (by decide)
    _ = p.d := p.d_eq.symm
    _ ≤ p.B := by
      rw [p.B_eq, wt, Nat.pow_zero]
      exact Nat.le_self_pow (by omega) _

theorem D_ge : 100 ≤ p.D := p.d_ge.trans p.d_le_D

theorem decoder_of_le {L : ℕ} (hl : L ≤ 2^p.d) :
    12*(p.D+1)^3*(L+1) < 2^p.c :=
  lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.add_le_add_right hl _)) p.decoder

theorem enough_slots {n : ℕ} (hn : p.d ≤ n) : 8*(2*p.c) ≤ n^5 := by
  rw [← Nat.mul_assoc]
  exact p.c_small.trans (Nat.pow_le_pow_left hn _)

theorem enough_hits : p.M * (p.D+1) * p.D^2 < p.k.choose p.h :=
  p.hit_count

theorem h_le_a : p.h ≤ p.a := by
  rw [p.a_eq]
  exact Nat.le_mul_of_pos_left _ (by have := p.H_ge; omega)

theorem h_le_s : p.h ≤ p.s := by
  rw [p.s_eq]
  exact Nat.le_mul_of_pos_left _ p.R_pos

theorem a_large : 100*p.h ≤ p.a := by
  rw [p.a_eq]
  exact Nat.mul_le_mul_right _ (by have := p.H_ge; omega)

theorem s_large : 5*p.a = p.s := by rw [p.s_eq, p.a_eq, p.R_eq, Nat.mul_assoc]

end Six.Outer

