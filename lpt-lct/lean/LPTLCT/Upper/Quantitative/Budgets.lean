module

public import LPTLCT.Upper.Quantitative.Scale
public import LPTLCT.Upper.Sectors.BisectPart2

@[expose] public section

section

noncomputable section

/-!
# Uniform bounds for the clock and the integer supply

The allowed error power is exactly a power of the number of digits.
Raising the two sides to the ten-thousandth power suffices to check
the smaller margin used in the clock estimates.
-/

namespace LargeTransversals.Upper.Poly
open Real Search

variable {k c : ℕ} {ξ : ℝ}

private theorem margin_mul (u : ℝ) :
    ClockBill.margin u * ((10000 : ℕ) : ℝ) = η u := by
  unfold ClockBill.margin
  norm_num

/-- The clock estimates for any logarithmic power fitting in the margin. -/
theorem Regular.bill_large (a : Regular k) (hl : 10^6 ≤ logK k)
    (hc : 2 ≤ c) (room : c * 10000 ≤ D) :
    ClockBill.Large (slack k) k c := by
  have one : (1:ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k from (by decide : 1 ≤ 2).trans a.big)
  have big : (10:ℝ)^6 ≤ logK k := by exact_mod_cast hl
  have low : (1:ℝ) ≤ logK k := by linarith only [big]
  have pay : (logK k:ℝ)^c ≤ (k:ℝ)^ClockBill.margin (slack k) := by
    apply le_of_pow_le_pow_left₀ (by decide : (10000:ℕ) ≠ 0) (by positivity)
    rw [← rpow_mul_natCast (Nat.cast_nonneg k),margin_mul,a.power,← pow_mul]
    exact pow_le_pow_right₀ low room
  have logs : 3 * (logK k:ℝ) ≤ (k:ℝ)^ClockBill.margin (slack k) := by
    calc
      _ ≤ (logK k:ℝ) * logK k :=
        mul_le_mul_of_nonneg_right (by linarith only [big]) (by positivity)
      _ ≤ (logK k:ℝ)^c := by rw [← sq]; exact pow_le_pow_right₀ low hc
      _ ≤ _ := pay
  refine ⟨a.pos,a.small,one,(by decide : 20 ≤ 10^6).trans hl,?_,pay,?_⟩
  · exact le_trans (by linarith only [big] : (1000000:ℝ) ≤ 3 * logK k) logs
  intro n hn
  exact le_trans (by exact_mod_cast PickScale.log_le hn :
    ((Nat.log 2 n + 1 : ℕ):ℝ) ≤ 3 * logK k) logs

/-- The spare margin also pays for rounding down the initial supply. -/
theorem number_of_bill (a : ClockBill.Large ξ k 8) : Cube.Number.Scale ξ k := by
  have room : 2 * (logK k:ℝ)^8 ≤ (k:ℝ)^(η ξ / 1000) := by
    have two : (2:ℝ) ≤ (k:ℝ)^ClockBill.margin ξ :=
      (by norm_num : (2:ℝ) ≤ 1000000).trans a.fixed
    apply (mul_le_mul two a.factor (by positivity) (by positivity)).trans
    rw [← rpow_add a.kpos]
    exact a.mono (by unfold ClockBill.margin; linarith only [a.eta_pos])
  have target : ((k:ℝ)^(1-η ξ/1000) + 1) * (logK k:ℝ)^8 ≤ k := by
    have one := one_le_rpow a.base (show 0 ≤ 1-η ξ/1000 by unfold η; linarith only [a.small])
    calc
      _ ≤ (k:ℝ)^(1-η ξ/1000) * 2 * (logK k:ℝ)^8 :=
        mul_le_mul_of_nonneg_right (by linarith only [one]) (by positivity)
      _ ≤ (k:ℝ)^(1-η ξ/1000) * (k:ℝ)^(η ξ/1000) := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left room (by positivity)
      _ = _ := by rw [← rpow_add a.kpos,sub_add_cancel,rpow_one]
  have roundNat : k < (k / logK k ^ 8 + 1) * logK k ^ 8 := by
    rw [Nat.mul_comm]
    exact Nat.lt_mul_div_succ k (Nat.pow_pos (ArmScale.log_pos k))
  have rounded : (k:ℝ) < (((k / logK k ^ 8 : ℕ) : ℝ)+1)*(logK k : ℝ)^8 := by
    exact_mod_cast roundNat
  have add := lt_of_mul_lt_mul_right (target.trans_lt rounded) (by positivity)
  exact ⟨a,(lt_of_add_lt_add_right add).le⟩

theorem terminal_of_number (a : Cube.Number.Scale ξ k) : Cube.Terminal.Large ξ k :=
  ⟨a.pos,a.base,a.constant (by norm_num),a.log_le⟩

end LargeTransversals.Upper.Poly

end

end

section

/-!
# Row counts and terminal estimates at the logarithmic scale
-/

namespace LargeTransversals.Upper.Poly
open Filter Search

/-- The same numerical assumptions cover every number of current groups. -/
theorem Regular.number_scale {k : ℕ} (a : Regular k) :
    Cube.Number.Scale (slack k) k := by
  have hl : 10^6 ≤ logK k := by
    have := a.scale
    have := Schedule.large_scale (rounds k)
    omega
  exact number_of_bill (a.bill_large hl (by decide) ((by decide : 8 * 10000 ≤ 10^6).trans D_ge))

theorem eventually_number : ∀ᶠ k : ℕ in atTop, Cube.Number.Scale (slack k) k :=
  eventually_regular.mono fun _ r => r.number_scale

theorem eventually_terminal : ∀ᶠ k : ℕ in atTop, Cube.Terminal.Large (slack k) k :=
  eventually_number.mono fun _ h => terminal_of_number h

end LargeTransversals.Upper.Poly

end

section

/-! # Uniform costs for the private separations and the bisection

The multiplier grows at most linearly in the binary digit count. One
extra power of that count therefore suffices for both separator bounds.
-/

namespace LargeTransversals.Upper.Poly
open Filter Search Cube

private theorem two_more {e d : ℕ} (h : 10^6 * (e+1) ≤ d) :
    e+1+1 ≤ d := by omega

private theorem digit_charge {L : ℝ} {e d : ℕ} (big : 25000 ≤ L)
    (enough : 10^6 * (e+1) ≤ d) :
    25000 * L^(e+1) ≤ L^d := by
  have one : 1 ≤ L := by linarith
  calc
    _ ≤ L * L^(e+1) := mul_le_mul_of_nonneg_right big (by positivity)
    _ = L^(e+1+1) := (pow_succ' _ _).symm
    _ ≤ L^d := pow_le_pow_right₀ one (two_more enough)

variable {k : ℕ}

/-- Both bounds use the same estimate at exponent η. -/
theorem Regular.separator_cost (q : Regular k) :
    25000 * (logK k:ℝ)^(Form.exponent+1) ≤ (k:ℝ)^(η (slack k)) := by
  have base := Schedule.large_scale (rounds k)
  have big : 25000 ≤ logK k := by have := q.scale; omega
  rw [q.power]
  exact digit_charge (by exact_mod_cast big) D_room

/-- The bisection accounts for the two-front costs at every level. -/
theorem Regular.mass_scale (q : Regular k)
    (factor : ∀ l ≤ 4*logK k, Form.factor l 1 ≤ logK k^Form.exponent) :
    Bisect.MassScale (slack k) k := by
  refine ⟨factor,q.separator_cost.trans (Real.rpow_le_rpow_of_exponent_le ?_ ?_)⟩
  · exact_mod_cast (show 1 ≤ k by have := q.big; omega)
  · have pos := q.pos
    unfold η
    linarith

/-- The extra digit factor also pays for the number of generations
appearing in the reciprocal mesh size. -/
theorem Regular.private_scale (q : Regular k)
    (factor : ∀ l ≤ 4*logK k, Form.factor l 1 ≤ logK k^Form.exponent) :
    Cube.Private.Scale (slack k) (100*η (slack k)) (Cube.Private.multiplier (rounds k)) k := by
  have one : (1:ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by have := q.big; omega)
  have digits : (1:ℝ) ≤ logK k := by
    exact_mod_cast (show 1 ≤ logK k from Nat.succ_pos _)
  have pos : 0 < η (slack k) := div_pos q.pos (by norm_num)
  have cost := q.separator_cost.trans
    (Real.rpow_le_rpow_of_exponent_le one (show η (slack k) ≤ 100*η (slack k)/2 by linarith))
  refine ⟨one,q.pos,q.small,by positivity,?_,factor,?_⟩
  · exact le_trans ((by norm_num : (2:ℝ) ≤ 25000).trans
      (le_mul_of_one_le_right (by norm_num) (one_le_pow₀ digits))) cost
  have cap : Cube.Private.multiplier (rounds k) ≤ logK k := by
    unfold Cube.Private.multiplier
    exact (Nat.mul_le_mul_right _ (by decide : 2000000 ≤ 10^7)).trans q.scale
  have price : 100 * ((Cube.Private.multiplier (rounds k):ℝ) + 1) ≤ 25000 * logK k := by
    linarith only [digits, (Nat.cast_le.mpr cap :
      (Cube.Private.multiplier (rounds k):ℝ) ≤ (logK k:ℝ))]
  apply le_trans _ cost
  rw [pow_succ',← mul_assoc]
  exact mul_le_mul_of_nonneg_right price (by positivity)

end LargeTransversals.Upper.Poly

end

section

/-! # The two separation budgets at the logarithmic scale -/

namespace LargeTransversals.Upper.Poly
open Filter Search

/-- A uniform budget for any group in any generation of this search. -/
theorem eventually_private :
    ∀ᶠ k : ℕ in atTop, Cube.Private.Scale (slack k) (100*η (slack k))
      (Cube.Private.multiplier (rounds k)) k := by
  filter_upwards [eventually_regular, Form.eventually 1] with k q bound
  exact q.private_scale (fun l hl => (bound l hl).1)

/-- The bisection can be performed at the same value of k. -/
theorem eventually_bisect :
    ∀ᶠ k : ℕ in atTop, Cube.Bisect.MassScale (slack k) k := by
  filter_upwards [eventually_regular, Form.eventually 1] with k q bound
  exact q.mass_scale (fun l hl => (bound l hl).1)

end LargeTransversals.Upper.Poly

end
