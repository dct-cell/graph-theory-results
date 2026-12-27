module

public import Six.ParamsBounds
public import Six.ParamsFacts
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Choose all forest parameters before the independent choice of a letter alphabet. -/

@[expose] public section
namespace Six
namespace OuterBounds

/-- The factorial and power terms are fixed before the number of candidate rows. -/
theorem get_k (a s h e minimum : ℕ) :
    ∃ k : ℕ, minimum ≤ k ∧ 100 ≤ k ∧ 4*a+1 < k ∧ s < k ∧ 4*h ≤ k ∧
      2000*(a+1)^2 ≤ k ∧ 8000*(2^h*h.factorial) < k ∧
      3*e+20 ≤ k ∧ 32*2^s ≤ k := by
  refine ⟨minimum + 101 + (4*a+1) + s + 4*h + 2000*(a+1)^2 +
    8000*(2^h*h.factorial) + (3*e+20) + 32*2^s, ?_⟩
  omega

theorem exp_bound {ε : ℝ} {H h : ℕ} (hH : 7 ≤ ε * (H:ℝ)) (hh : 5 ≤ h) :
    3*(h:ℝ)+2 < ε*((H*h:ℕ):ℝ)/2 := by
  have hp : (5:ℝ) ≤ h := by exact_mod_cast hh
  have ht := mul_le_mul_of_nonneg_right hH (Nat.cast_nonneg (α := ℝ) h)
  push_cast
  linarith

end OuterBounds

/-- The independence bound is fixed before choosing any alphabet. -/
theorem outer_with_height {ε : ℝ} (H minimum : ℕ)
    (hH : 200 ≤ H) (hexp : 7 ≤ ε * (H:ℝ)) :
    ∃ p : Outer ε, minimum ≤ p.k ∧ p.R = 5 * H := by
  let R := 5*H
  let h := 100^(R+1)
  let a := H*h
  let s := R*h
  let e := 20^R
  have hR : 0 < R := by dsimp [R]; omega
  have hh5 : 5 ≤ h := (show 5 ≤ 100 by decide).trans
    (Nat.le_self_pow (Nat.succ_ne_zero R) _)
  have hh : 0 < h := by omega
  have ha : 0 < a := Nat.mul_pos (by omega) hh
  have he : 20 ≤ e := Nat.le_self_pow hR.ne' _
  obtain ⟨k,hmin,hk,hka,hks,hkh,hkb,hkfac,hke,hkl⟩ :=
    OuterBounds.get_k a s h e minimum
  let d := k^3
  let D := num d R
  have hkd : k ≤ d := Nat.le_self_pow (by decide) _
  have hd : 100 ≤ d := hk.trans hkd
  have hd0 : 0 < d := by omega
  have hdd : d ≤ D := Nat.le_self_pow (by omega : e ≠ 0) _
  have hc : d^2 ≤ D := Nat.pow_le_pow_right hd0 (show 2 ≤ e by omega)
  refine ⟨{
    H := H
    R := R
    h := h
    a := a
    s := s
    k := k
    d := d
    D := D
    B := wt d R 0
    c := d^2
    R_eq := rfl
    h_eq := rfl
    a_eq := rfl
    s_eq := rfl
    d_eq := rfl
    D_eq := rfl
    B_eq := rfl
    c_eq := rfl
    H_ge := hH
    h_pos := hh
    a_pos := ha
    d_ge := hd
    a_small := hka.trans_le hkd
    s_small := hks.trans_le hkd
    h_small := hkh
    k_big := hkb
    exponent := OuterBounds.exp_bound hexp hh5
    hit_count := OuterBounds.choose_bound (by omega) hkh hkfac (OuterBounds.grow R) rfl
    uniform_width := OuterBounds.list_width (hkl.trans (hkd.trans hdd))
    c_le := hc
    c_small := OuterBounds.controls_small hd
    decoder := OuterBounds.decoder_bound hd (hke.trans hkd) rfl
  },hmin,rfl⟩

/-- One may impose a lower bound on k in addition to the budgets. -/
theorem outer_exists_ge {ε : ℝ} (hε : 0 < ε) (minimum : ℕ) :
    ∃ p : Outer ε, minimum ≤ p.k := by
  obtain ⟨H₀,hH₀⟩ := exists_nat_gt ((7:ℝ) / ε)
  let H := max H₀ 200
  have hH : 200 ≤ H := le_max_right _ _
  have hexp : 7 / ε < (H:ℝ) := hH₀.trans_le (Nat.cast_le.mpr (le_max_left _ _))
  have he : 7 ≤ ε * (H:ℝ) := by
    rw [mul_comm]
    exact ((div_lt_iff₀ hε).mp hexp).le
  obtain ⟨p,hk,_⟩ := outer_with_height H minimum hH he
  exact ⟨p,hk⟩

theorem outer_exists {ε : ℝ} (hε : 0 < ε) : Nonempty (Outer ε) := by
  obtain ⟨p,_⟩ := outer_exists_ge hε 0
  exact ⟨p⟩

end Six

