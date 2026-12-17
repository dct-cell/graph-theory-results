module

public import LPTLCT.Upper.Search.ReserveAnchor
public import Mathlib.Tactic.Ring

@[expose] public section

section

noncomputable section

/-! # Mesh sizes and cumulative physical return costs -/

namespace LargeTransversals.Upper.Search.Schedule

open Filter

variable {ξ : ℝ} {k M j c T : ℕ}

def scale (M : ℕ) := 10000*(M+1)
def unitCost (k : ℕ) := k / logK k ^ 6
def spent (k j : ℕ) := (2*j+1)*unitCost k

theorem large_scale (M : ℕ) : 10000 ≤ scale M := by unfold scale; omega

structure Large (ξ : ℝ) (k M : ℕ) : Prop where
  huge : 10^9 * scale M ≤ k
  log : 10^7 * scale M ≤ logK k
  positive : 0 < ξ

theorem eventually_large (pos : 0 < ξ) (M : ℕ) :
    ∀ᶠ k : ℕ in atTop, Large ξ k M := by
  filter_upwards [eventually_ge_atTop (10^9 * scale M),
    eventually_ge_atTop ((2:ℕ)^(10^7 * scale M))] with k huge logs
  exact ⟨huge,(Nat.le_log_of_pow_le (by decide) logs).trans (Nat.le_succ _),pos⟩

theorem log_power (k : ℕ) {i j : ℕ} (h : i ≤ j) :
    k / logK k ^ j ≤ k / logK k ^ i := by
  have lp : 0 < logK k := Nat.succ_pos _
  apply (Nat.le_div_iff_mul_le (Nat.pow_pos lp)).mpr
  rw [mul_comm]
  exact (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right lp h)).trans (Nat.mul_div_le _ _)

namespace Large

variable (h : Large ξ k M)
include h

theorem log_min : 20 + 4*M ≤ logK k := by
  have l := h.log
  unfold scale at l
  omega

theorem spent_le (d : j ≤ M) (hc : c ≤ spent k j) : logK k ^ 5 * c ≤ k := by
  have le : c ≤ logK k * unitCost k :=
    hc.trans (Nat.mul_le_mul_right _ (by have := h.log_min; omega))
  calc
    _ ≤ logK k ^ 5 * (logK k * unitCost k) := Nat.mul_le_mul_left _ le
    _ = logK k ^ 6 * unitCost k := by rw [← mul_assoc,← pow_succ]
    _ ≤ _ := Nat.mul_div_le _ _

theorem unit_le : logK k ^ 5 * unitCost k ≤ k :=
  h.spent_le (Nat.zero_le M) (by simp [spent])

theorem bill (d : j ≤ M) (hc : c ≤ spent k j) (ht : T ≤ unitCost k) :
    2 * (c + unitCost k + T) + unitCost k ≤ k / logK k ^ 3 := by
  have le : 4*j+7 ≤ logK k := by have := h.log_min; omega
  calc
    _ ≤ (4*j+7)*unitCost k := by unfold spent at hc; nlinarith
    _ ≤ logK k * unitCost k := Nat.mul_le_mul_right _ le
    _ ≤ k / logK k ^ 5 := by
      apply (Nat.le_div_iff_mul_le (Nat.pow_pos (Nat.succ_pos _))).mpr
      change logK k * unitCost k * logK k ^ 5 ≤ k
      rw [mul_comm,← mul_assoc,← pow_succ]
      exact Nat.mul_div_le _ _
    _ ≤ k / logK k ^ 3 := log_power _ (by decide)

end Large

theorem next_cost (hc : c ≤ spent k j) (ht : T ≤ unitCost k) :
    c + unitCost k + T ≤ spent k (j+1) := by
  unfold spent at *
  nlinarith

end LargeTransversals.Upper.Search.Schedule

end

end

section

namespace LargeTransversals.Upper.Search.Parents

variable {g w d scale : ℕ}

/-- A fixed allowance works even when the start is only known to have
length at most the current circumference. -/
theorem overhead (h : g = d/(100*scale)) (hw : w ≤ d) :
    1 + (2*(w/g)+3) ≤ 400*scale + 4 := by
  by_cases hz : g = 0
  · rw [hz, Nat.div_zero]
    omega
  have hg : 0 < g := Nat.pos_of_ne_zero hz
  have hp : 0 < 100*scale := by
    by_contra! bad
    have h0 := Nat.eq_zero_of_le_zero bad
    rw [h0, Nat.div_zero] at h
    exact hz h
  have lt : d < 100*scale * (g+1) := by
    have hmod := Nat.mod_lt d hp
    have he := Nat.mod_add_div d (100*scale)
    rw [← h] at he
    rw [Nat.mul_add, Nat.mul_one]
    omega
  have small : w/g < 200*scale := by
    apply (Nat.div_lt_iff_lt_mul hg).mpr
    calc
      w < 100*scale * (g + 1) := hw.trans_lt lt
      _ ≤ 100*scale * (g + g) := Nat.mul_le_mul_left _ (by omega)
      _ = _ := by ring
  omega

end LargeTransversals.Upper.Search.Parents

end
