module

public import LPTLCT.Upper.Quantitative.Initial
public import LPTLCT.Upper.Conclusion
public import LPTLCT.Upper.Parallel.Iteration
public import LPTLCT.Upper.Quantitative.Closing
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

@[expose] public section

section

noncomputable section

/-!
# A fixed power of the logarithm

Converting the moving exponent back to integer arithmetic gives a
bound with a single absolute exponent for all sufficiently large orders.
-/

namespace LargeTransversals.Upper.Poly

open Real Filter SimpleGraph Search

private theorem at_power (k L c : ℕ) (hk : 1 < k) (hl : 0 < L) :
    (k:ℝ) ^ (10^8 * (c:ℝ) * Real.log L / Real.log k) = (L:ℝ)^(10^8*c) := by
  have big : (1 : ℝ) < k := by exact_mod_cast hk
  have kp : (0 : ℝ) < k := zero_lt_one.trans big
  have lp : (0 : ℝ) < L := by exact_mod_cast hl
  rw [← Real.rpow_natCast (L:ℝ) (10^8*c),Real.rpow_def_of_pos kp,Real.rpow_def_of_pos lp]
  congr 1
  rw [mul_div_cancel₀ _ (Real.log_pos big).ne',mul_comm]
  rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]

private theorem precise {n k b : ℕ} {u : ℝ} (hk : 0 < k) (kn : k ≤ n)
    (ord : (k:ℝ)^(3-u) < n) (power : (k:ℝ)^u = (logK k:ℝ)^b) :
    k^3 < n*(logK n)^b := by
  have le : logK k ≤ logK n :=
    Nat.add_le_add_right (Nat.log_mono_right kn) _
  have pos : (0:ℝ) < k := by exact_mod_cast hk
  have aux : (k:ℝ)^3 < (n:ℝ)*(logK k:ℝ)^b := by
    have q := mul_lt_mul_of_pos_right ord (rpow_pos_of_pos pos u)
    rw [← rpow_add pos,sub_add_cancel,power] at q
    norm_num at q
    exact q
  exact lt_of_lt_of_le (by exact_mod_cast aux : k^3 < n*(logK k)^b)
    (Nat.mul_le_mul_left n (Nat.pow_le_pow_left le _))

def Cubic (b : ℕ) : Prop :=
  ∃ N : ℕ, ∀ {V : Type} [DecidableEq V] [Fintype V],
    N ≤ Fintype.card V → ∀ (G : SimpleGraph V) (F : Set (Finset V)),
      Intersecting F → (∀ A ∈ F, Deficit G A 0) →
      (τ F)^3 < Fintype.card V * (logK (Fintype.card V))^b

/-- The integer form retains the explicit logarithmic exponent. -/
theorem fixed_cubic (ok : NoArms.{0}) : Cubic (10^8*D) := by
  obtain ⟨B,ready⟩ := eventually_atTop.mp ((no_small ok).and eventually_regular)
  refine ⟨B^3+1,?_⟩
  intro V _ _ n G F inter opt
  have less := τ_le_univ inter.empty_notMem
  rcases lt_or_ge (τ F) B with low|high
  · have nz : 0 < logK (Fintype.card V) := Nat.succ_pos _
    exact lt_of_lt_of_le ((Nat.pow_le_pow_left low.le 3).trans_lt n)
      (Nat.le_mul_of_pos_right _ (Nat.pow_pos nz))
  obtain ⟨no,r⟩ := ready _ high
  have eq : ((τ F):ℝ)^slack (τ F) = (logK (τ F):ℝ)^(10^8*D) := by
    exact at_power (τ F) _ D r.big (Nat.succ_pos _)
  exact precise (lt_of_lt_of_le (by decide : 0 < 2) r.big) less
    (lt_of_not_ge (no G F rfl inter opt)) eq

theorem cube_of_iteration (ok : NoArms.{0}) : ∃ b : ℕ, Cubic b :=
  ⟨_,fixed_cubic ok⟩

end LargeTransversals.Upper.Poly

end

end

section

noncomputable section

namespace LargeTransversals.Upper.Poly
open Finset SimpleGraph Filter Real

def curve (b : ℕ) (x : ℝ) : ℝ := x ^ (1/3:ℝ) * (log x)^b

def Estimate (b : ℕ) : Prop :=
  ∃ N : ℕ, ∀ {V : Type} [DecidableEq V] [Fintype V],
    N ≤ Fintype.card V → ∀ (G : SimpleGraph V) (F : Set (Finset V)),
      Intersecting F → (∀ A ∈ F, Deficit G A 0) →
      (τ F:ℝ) < curve b (Fintype.card V)

end LargeTransversals.Upper.Poly

end

end

section

noncomputable section

/-!
# Passing from the cubic inequality to the bound in natural logarithms

For large n, the square of the natural logarithm dominates the
number of binary digits. Taking cube roots leaves room for a
further logarithmic factor in the packing estimate.
-/

namespace LargeTransversals.Upper.Poly

open Real Filter Search

private theorem digits_le_square {n : ℕ} (hn : 1 ≤ n) (high : 4 ≤ Real.log n) :
    (logK n : ℝ) ≤ (Real.log n)^2 := by
  have half : (1:ℝ) / 2 ≤ Real.log 2 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < (2:ℝ)⁻¹)
    rw [Real.log_inv] at h
    linarith
  have le : (2:ℝ)^(Nat.log 2 n) ≤ n := by
    exact_mod_cast Nat.pow_log_le_self 2 (by omega : n ≠ 0)
  have raw := Real.log_le_log (by positivity) le
  rw [Real.log_pow] at raw
  have binary := (mul_le_mul_of_nonneg_left half
    (Nat.cast_nonneg (α:=ℝ) (Nat.log 2 n))).trans raw
  unfold logK
  push_cast
  nlinarith only [binary,high]

private theorem curve_cube (b : ℕ) (x : ℝ) (nonneg : 0 ≤ x) :
    (curve b x)^3 = x * ((Real.log x)^3)^b := by
  have root : (x^(1/3:ℝ))^3 = x := by
    rw [← Real.rpow_mul_natCast nonneg]
    norm_num
  rw [curve,mul_pow,root,← pow_mul,← pow_mul,Nat.mul_comm b]

/-- A strict cubic bound implies the uniform estimate in natural logarithms. -/
theorem to_curve_of_le {a b : ℕ} (c : Cubic b) (le : 2*b ≤ 3*a) : Estimate a := by
  obtain ⟨N,bound⟩ := c
  obtain ⟨n₀,big⟩ := eventually_atTop.mp
    ((Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop 4)
  refine ⟨max N (max 1 n₀),?_⟩
  intro V _ _ size G F inter opt
  obtain ⟨large,more⟩ := max_le_iff.mp size
  obtain ⟨one,logSize⟩ := max_le_iff.mp more
  let n := Fintype.card V
  have high : 4 ≤ Real.log n := big n logSize
  have h : (τ F:ℝ)^3 < (n:ℝ) * (logK n:ℝ)^b := by
    exact_mod_cast bound large G F inter opt
  have cubed : (τ F:ℝ)^3 < (curve a n)^3 := by
    rw [curve_cube _ _ (Nat.cast_nonneg _)]
    apply h.trans_le
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    apply le_trans (pow_le_pow_left₀ (Nat.cast_nonneg _) (digits_le_square one high) b)
    rw [← pow_mul,← pow_mul]
    exact pow_le_pow_right₀ (by linarith) le
  have nonneg : 0 ≤ curve a n :=
    mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (pow_nonneg (by linarith) _)
  by_contra! le
  exact cubed.not_ge (pow_le_pow_left₀ nonneg le 3)

theorem to_curve {b : ℕ} (c : Cubic b) : Estimate b :=
  to_curve_of_le c (by omega)

/-- Every fixed power of the logarithm is eventually absorbed by any
prescribed positive exponent loss. -/
theorem to_power {b : ℕ} (c : Estimate b) (ε : ℝ) (small : 0 < ε) :
    Exponent (1/3+ε) := by
  obtain ⟨N,bound⟩ := c
  have tiny := (isLittleO_log_rpow_rpow_atTop (b:ℝ) small).def (show (0:ℝ) < 1 by norm_num)
  obtain ⟨M,hm⟩ := eventually_atTop.mp
    ((tendsto_natCast_atTop_atTop (R := ℝ)).eventually tiny)
  refine ⟨max N (max 1 M),?_⟩
  intro V _ _ size G F inter opt
  obtain ⟨large,more⟩ := max_le_iff.mp size
  obtain ⟨one,enough⟩ := max_le_iff.mp more
  let n := Fintype.card V
  have hn : (1:ℝ) ≤ n := by exact_mod_cast one
  have pos : 0 < (n:ℝ) := zero_lt_one.trans_le hn
  have low : ‖(Real.log n)^(b:ℝ)‖ ≤ 1 * ‖(n:ℝ)^ε‖ := hm n enough
  rw [one_mul,Real.rpow_natCast,Real.norm_of_nonneg (pow_nonneg (Real.log_nonneg hn) _),
    Real.norm_of_nonneg (Real.rpow_nonneg pos.le _)] at low
  apply (bound large G F inter opt).trans_le
  rw [Real.rpow_add pos]
  exact mul_le_mul_of_nonneg_left low (Real.rpow_nonneg pos.le _)

end LargeTransversals.Upper.Poly

end

end

section

namespace LargeTransversals.Upper.Poly

/-- The estimate for a fixed positive exponent loss follows before the
general packing argument is needed. -/
theorem direct_power (ε : ℝ) (pos : 0 < ε) : Exponent (1/3+ε) := by
  obtain ⟨_,c⟩ := cube_of_iteration (noArms endgame)
  exact to_power (to_curve c) ε pos

end LargeTransversals.Upper.Poly

end
