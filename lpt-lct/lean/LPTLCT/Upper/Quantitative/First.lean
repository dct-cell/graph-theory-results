module

public import LPTLCT.Upper.Quantitative.Scale
public import LPTLCT.Upper.Sectors.ReturnPart1

@[expose] public section

section

noncomputable section

/-!
# Rounding and logarithmic costs at the entry to the iteration

The clock's smallest exponent pays for both the order-counting
polynomial and an additional thirty-two powers of the logarithm.
This is a pointwise consequence of the chosen slack.
-/

namespace LargeTransversals.Upper.Poly
open Filter Search Real

variable {k d : ℕ}

private theorem exponent_room {e a : ℕ} (h : 10^6 * (e + 1) ≤ a) :
    ((e + 32 : ℕ) : ℝ) ≤ (a : ℝ) * (1/10000) := by
  have h' : (10:ℝ)^6 * (e + 1) ≤ a := by exact_mod_cast h
  push_cast
  linarith only [h',Nat.cast_nonneg (α := ℝ) e]

theorem entry_digits (g : Regular k) : 1000000 ≤ logK k := by
  have h : 1 ≤ Schedule.scale (rounds k) :=
    (by decide : 1 ≤ 10000).trans (Schedule.large_scale _)
  exact (by decide : 1000000 ≤ 10^7).trans
    ((Nat.le_mul_of_pos_right _ h).trans g.scale)

theorem entry_pay (g : Regular k) (hd : d ≤ Form.exponent + 32) :
    (logK k : ℝ)^d ≤ (k : ℝ)^ClockBill.margin (slack k) := by
  have one : (1:ℝ) ≤ logK k := by exact_mod_cast (Nat.succ_pos _ : 1 ≤ logK k)
  have hp : (0:ℝ) ≤ k := Nat.cast_nonneg _
  calc
    _ ≤ (logK k : ℝ)^(Form.exponent + 32) := pow_le_pow_right₀ one hd
    _ = (logK k : ℝ)^((Form.exponent + 32 : ℕ) : ℝ) := (rpow_natCast _ _).symm
    _ ≤ (logK k : ℝ)^((D:ℝ) * (1/10000:ℝ)) :=
      rpow_le_rpow_of_exponent_le one (exponent_room D_room)
    _ = ((logK k : ℝ)^D)^(1/10000:ℝ) := rpow_natCast_mul (by positivity) _ _
    _ = _ := by
      rw [← g.power,← rpow_mul hp]
      congr 1
      unfold ClockBill.margin
      ring

theorem entry_clock_large (g : Regular k) : ClockBill.Large (slack k) k Form.exponent := by
  have big := entry_digits g
  have lg := entry_pay g (d := 2) (by omega)
  have sq : 3 * logK k ≤ logK k ^ 2 := by
    rw [pow_two]
    exact Nat.mul_le_mul_right _ (by omega)
  have cover : 3 * (logK k : ℝ) ≤ (k : ℝ)^ClockBill.margin (slack k) :=
    le_trans (by exact_mod_cast sq) lg
  refine ⟨g.pos,g.small,by exact_mod_cast (Nat.le_of_succ_le g.big),by omega,?_,
    entry_pay g (by omega),?_⟩
  · exact (by exact_mod_cast (show 1000000 ≤ 3 * logK k by omega) :
      (1000000:ℝ) ≤ 3 * (logK k : ℝ)).trans cover
  · intro n hn
    exact (by exact_mod_cast PickScale.log_le hn :
      ((Nat.log 2 n + 1 : ℕ) : ℝ) ≤ 3 * (logK k : ℝ)).trans cover

/-- A common lower bound for the numbers left after each logarithmic
division. This includes the powers eight, twelve and twenty-eight. -/
theorem entry_div (g : Regular k) (hd : d ≤ 28) :
    (k:ℝ)^(1-η (slack k)/1000) ≤ ((k/logK k^d:ℕ):ℝ) := by
  have large := entry_clock_large g
  have low : 2 * (logK k : ℝ)^d ≤ (k : ℝ)^(η (slack k)/1000) := by
    have two : (2:ℝ) ≤ logK k := by
      exact_mod_cast (show 2 ≤ logK k from (by decide : 2 ≤ 1000000).trans (entry_digits g))
    calc
      _ ≤ (logK k:ℝ)^(d+1) := by
        rw [pow_succ']
        exact mul_le_mul_of_nonneg_right two (by positivity)
      _ ≤ _ := (entry_pay g (by omega)).trans (large.mono (by
        unfold ClockBill.margin
        linarith only [large.eta_pos]))
  have price : 2 * (logK k)^d ≤ k := by
    have bound : (k : ℝ)^(η (slack k)/1000) ≤ k :=
      (large.mono (show η (slack k)/1000 ≤ 1 by unfold η; linarith only [g.small])).trans_eq
        (rpow_one _)
    exact_mod_cast low.trans bound
  have floor := ArmNumbers.rounded (Nat.pow_pos (Nat.succ_pos _) : 0 < logK k ^ d)
    (show logK k ^ d ≤ k by omega)
  have floor' : (k : ℝ) ≤ 2 * (logK k:ℝ)^d * ((k / logK k ^ d : ℕ) : ℝ) := by
    exact_mod_cast floor
  rw [rpow_sub large.kpos,rpow_one,div_le_iff₀ (rpow_pos_of_pos large.kpos _),mul_comm]
  exact floor'.trans (mul_le_mul_of_nonneg_right low (by positivity))

end LargeTransversals.Upper.Poly

end

end

section

noncomputable section

/-!
# Initial search and sampling with a variable number of rounds

The gate width is estimated from the actual schedule scale. The
exponential sampling bound follows by dominating the logarithm of
the polynomial test count with two powers of the binary digit count.
-/

namespace LargeTransversals.Upper.Poly
open Filter Search Real

variable {k : ℕ}

namespace Regular

variable (g : Regular k)
include g

private theorem entry_schedule : Schedule.Large (slack k) k (rounds k) := by
  have a := entry_clock_large g
  have d := entry_digits g
  have pay : logK k ^ 2 ≤ k := by
    have h := (entry_pay g (d := 2) (by omega)).trans (a.mono
      (show ClockBill.margin (slack k) ≤ 1 by
        unfold ClockBill.margin η
        linarith only [g.small]))
    rw [rpow_one] at h
    exact_mod_cast h
  refine ⟨?_,g.scale,g.pos⟩
  · calc
      _ = 100 * (10^7 * Schedule.scale (rounds k)) := by ring
      _ ≤ 100 * logK k := Nat.mul_le_mul_left _ g.scale
      _ ≤ logK k ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right _ (by omega)
      _ ≤ _ := pay

theorem entry_return : Cube.ReturnScale (slack k) k (rounds k) := by
  have a := entry_clock_large g
  have mon := a.mono (show ClockBill.margin (slack k) ≤ η (slack k)/1000 by
    unfold ClockBill.margin
    linarith only [a.eta_pos])
  refine ⟨g.entry_schedule,?_,(le_trans (by norm_num : (32:ℝ) ≤ 1000000) a.fixed).trans mon,?_⟩
  · apply Nat.ceil_le.mpr
    refine (a.mono ?_).trans (entry_div g (by decide : 6 ≤ 28))
    unfold Cube.gain η
    linarith only [g.pos]
  · intro d b big eq
    have scale := Schedule.large_scale (rounds k)
    have bound := Density.covering_width
      (by omega : 0 < Schedule.scale (rounds k)) big eq 8
    have width : GateSet.width d b ≤ logK k :=
      bound.trans (le_trans (by omega) g.scale)
    exact (Nat.cast_le.mpr width).trans
      ((a.logs k (Nat.le_self_pow (by decide) _)).trans mon)

private theorem entry_prefix : logK k ^ (3*Form.exponent+11) ≤ k := by
  have a := entry_clock_large g
  have one : (1:ℝ) ≤ logK k := by exact_mod_cast (Nat.succ_pos _ : 1 ≤ logK k)
  have bound : (logK k:ℝ)^(3*Form.exponent+11) ≤ k := by
    calc
      _ ≤ (logK k:ℝ)^((Form.exponent+32)*3) :=
        pow_le_pow_right₀ one (by omega)
      _ = ((logK k:ℝ)^(Form.exponent+32))^3 := pow_mul _ _ _
      _ ≤ ((k:ℝ)^ClockBill.margin (slack k))^3 :=
        pow_le_pow_left₀ (by positivity) (entry_pay g le_rfl) _
      _ ≤ _ := by
        rw [← rpow_mul_natCast a.kpos.le]
        refine (a.mono ?_).trans_eq (rpow_one _)
        unfold ClockBill.margin η
        norm_num
        linarith only [g.small]
  exact_mod_cast bound

theorem entry_clock : ClockBill.Scale (slack k) k Form.exponent := by
  have a := entry_clock_large g
  refine ⟨a,(by decide : 2000 ≤ 1000000).trans (entry_digits g),g.entry_prefix,?_,
    entry_div g (by decide)⟩
  · exact (a.mono (by linarith only [a.eta_pos])).trans (entry_div g (by decide))

theorem sampling_scale : Cube.Sampling.Scale (slack k) k := by
  have a := entry_clock_large g
  have big : (2:ℝ) ≤ k := by exact_mod_cast g.big
  have mon := a.mono (show ClockBill.margin (slack k) ≤ η (slack k)/128 by
    unfold ClockBill.margin
    linarith only [a.eta_pos])
  refine ⟨g.pos,g.small,by linarith only [big],
    ((by norm_num : (16:ℝ) ≤ 1000000).trans a.fixed).trans mon,
    fun _ h => (a.logs _ h).trans mon,?_⟩
  have log : Real.log k ≤ (logK k:ℝ) := by
    have h : (k:ℝ) ≤ (2:ℝ)^logK k := by
      exact_mod_cast (Nat.lt_pow_succ_log_self (by decide : 1 < 2) k).le
    have p := log_le_log a.kpos h
    rw [log_pow] at p
    exact p.trans (mul_le_of_le_one_right (by positivity)
      (by linarith only [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]))
  have pay : 1000 * (logK k:ℝ) ≤ Cube.Sampling.expectation (slack k) k := by
    have d : (1000:ℝ) ≤ logK k := by
      exact_mod_cast ((by decide : 1000 ≤ 1000000).trans (entry_digits g))
    calc
      _ ≤ (logK k:ℝ)^2 := by rw [sq]; exact mul_le_mul_of_nonneg_right d (by positivity)
      _ ≤ _ := (entry_pay g (by omega)).trans (a.mono (by
        unfold ClockBill.margin
        linarith only [a.eta_pos]))
  calc
    _ ≤ 4 * (k:ℝ)^15 := by linarith only [one_le_pow₀ a.base (n := 15)]
    _ ≤ (k:ℝ)^2 * (k:ℝ)^15 :=
      mul_le_mul_of_nonneg_right (by nlinarith only [big]) (by positivity)
    _ = (k:ℝ)^17 := (pow_add _ 2 15).symm
    _ < _ := by
      apply (log_lt_iff_lt_exp (by positivity : 0 < (k:ℝ)^17)).mp
      rw [log_pow]
      have d : (0:ℝ) < logK k := Nat.cast_pos.mpr (Nat.succ_pos _)
      norm_num
      linarith only [log,pay,d]

end Regular

theorem eventually_sampling : ∀ᶠ k : ℕ in atTop, Cube.Sampling.Scale (slack k) k :=
  eventually_regular.mono (fun _ g => g.sampling_scale)

theorem eventually_first : ∀ᶠ k : ℕ in atTop, Cube.First.Scale (slack k) k (rounds k) := by
  filter_upwards [eventually_regular,Form.eventually 1] with k g form
  have a := entry_clock_large g
  refine ⟨g.entry_return,g.entry_clock,?_,(form (bits k) (by unfold bits; omega)).1⟩
  exact (a.mono (by linarith only [a.eta_pos])).trans (entry_div g (by decide))

end LargeTransversals.Upper.Poly

end

end
