module

public import LPTLCT.Lower.Foundation
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

@[expose] public section

section

/-! # Finite Bernoulli sampling and exponential bounds

The sample is a subset of a finite ground set. Expanding a product computes
its exponential moments exactly. Two exponential terms then bound the risk
of either tail of a factor-two estimate. -/

namespace LargeTransversals.Upper.Physical.Sampling

open Finset

open Real

noncomputable section

variable {V : Type*} [DecidableEq V] {W S U : Finset V} {ρ : ℝ}

/-- Probability that the exact subset chosen is `U`. -/
def prob (W : Finset V) (ρ : ℝ) (U : Finset V) : ℝ :=
  ρ ^ U.card * (1 - ρ) ^ (W \ U).card

theorem prob_nonneg (lo : 0 ≤ ρ) (hi : ρ ≤ 1) (W U : Finset V) :
    0 ≤ prob W ρ U :=
  mul_nonneg (pow_nonneg lo _) (pow_nonneg (sub_nonneg.mpr hi) _)

theorem total (W : Finset V) (ρ : ℝ) : ∑ U ∈ W.powerset, prob W ρ U = 1 := by
  have e : ρ + (1 - ρ) = 1 := by ring
  simpa only [e,prod_const,one_pow,prob] using
    (prod_add (fun _ : V => ρ) (fun _ => 1 - ρ) W).symm

private theorem marked_product (U S : Finset V) (a : ℝ) :
    (∏ v ∈ U, if v ∈ S then a else 1) = a ^ (U ∩ S).card := by
  rw [← prod_filter,filter_mem_eq_inter,prod_const]

theorem exponential_moment (sub : S ⊆ W) (ρ a : ℝ) :
    ∑ U ∈ W.powerset, prob W ρ U * exp ((U ∩ S).card * a) =
      (1 + ρ * (exp a - 1)) ^ S.card := by
  let f : V → ℝ := fun v => ρ * (if v ∈ S then exp a else 1)
  have sum : (∏ v ∈ W, (f v + (1 - ρ))) = (1 + ρ * (exp a - 1)) ^ S.card := by
    calc
      _ = ∏ v ∈ W, if v ∈ S then (1 + ρ * (exp a - 1)) else 1 := by
        refine prod_congr rfl fun v _ => ?_
        by_cases h : v ∈ S <;> simp only [f,h,ite_true,ite_false] <;> ring
      _ = _ := by rw [marked_product,inter_eq_right.mpr sub]
  rw [← sum,prod_add f (fun _ => 1 - ρ)]
  refine sum_congr rfl fun U _ => ?_
  dsimp [f,prob]
  rw [prod_mul_distrib,marked_product,prod_const,prod_const,exp_nat_mul]
  ring

theorem moment_bound (sub : S ⊆ W) (lo : 0 ≤ ρ) (hi : ρ ≤ 1)
    (a z : ℝ) :
    ∑ U ∈ W.powerset, prob W ρ U * exp ((U ∩ S).card * a + z) ≤
      exp (ρ * S.card * (exp a - 1) + z) := by
  have ne : 0 ≤ 1 + ρ * (exp a - 1) := by
    linarith [mul_nonneg lo (exp_pos a).le]
  have base : 1 + ρ * (exp a - 1) ≤ exp (ρ * (exp a - 1)) := by
    rw [add_comm]
    exact add_one_le_exp _
  simp only [exp_add,← mul_assoc,← sum_mul,exponential_moment sub]
  apply mul_le_mul_of_nonneg_right _ (exp_pos z).le
  rw [show ρ * (S.card : ℝ) * (exp a - 1) = (S.card : ℝ) * (ρ * (exp a - 1)) by ring,
    exp_nat_mul]
  exact pow_le_pow_left₀ ne base _

/-- The two terms exceed one at the lower and upper failures respectively. -/
def risk (ρ : ℝ) (S U : Finset V) : ℝ :=
  exp ((U ∩ S).card * (-1 / 2 : ℝ) + ρ * S.card / 4) +
  exp ((U ∩ S).card * (1 / 4 : ℝ) + -(ρ * S.card / 2))

theorem risk_nonneg (ρ : ℝ) (S U : Finset V) : 0 ≤ risk ρ S U :=
  add_nonneg (exp_pos _).le (exp_pos _).le

theorem risk_safe (ok : risk ρ S U < 1) :
    ρ * S.card / 2 ≤ ((U ∩ S).card : ℝ) ∧
      ((U ∩ S).card : ℝ) ≤ 2 * ρ * S.card := by
  have small := exp_lt_one_iff.mp
    (lt_of_le_of_lt (le_add_of_nonneg_right (exp_pos _).le) ok)
  have large := exp_lt_one_iff.mp
    (lt_of_le_of_lt (le_add_of_nonneg_left (exp_pos _).le) ok)
  constructor <;> linarith

private theorem lower_factor : exp (-1 / 2) ≤ 2 / 3 := by
  rw [neg_div,exp_neg,inv_le_iff_one_le_mul₀ (exp_pos _)]
  linarith [add_one_le_exp (1/2)]

private theorem upper_factor : exp (1 / 4) ≤ 4 / 3 := by
  apply (exp_bound_div_one_sub_of_interval (by norm_num : (0:ℝ) ≤ 1 / 4)
    (by norm_num)).trans
  norm_num

theorem mean_risk (sub : S ⊆ W) (lo : 0 ≤ ρ) (hi : ρ ≤ 1) :
    ∑ U ∈ W.powerset, prob W ρ U * risk ρ S U ≤
      2 * exp (-(ρ * S.card / 12)) := by
  have pos : 0 ≤ ρ * S.card := mul_nonneg lo (Nat.cast_nonneg _)
  simp only [risk,mul_add,sum_add_distrib]
  rw [two_mul]
  apply add_le_add
  · refine (moment_bound sub lo hi _ _).trans (exp_le_exp.mpr ?_)
    linarith [mul_le_mul_of_nonneg_left lower_factor pos]
  · refine (moment_bound sub lo hi _ _).trans (exp_le_exp.mpr ?_)
    linarith [mul_le_mul_of_nonneg_left upper_factor pos]

end

end LargeTransversals.Upper.Physical.Sampling

end

section

/-! # A polynomial number of tests

A positive power of the ambient parameter dominates the logarithm of the
number of sections. This threshold is uniform in the ground set, the
probability and the tested family. -/

namespace LargeTransversals.Upper.Physical.Sampling

open Finset

open Real Filter

theorem polynomial_tests (η : ℝ) (hη : 0 < η) :
    ∃ k₀ : ℕ, ∀ k ≥ k₀, 2 ≤ k ∧ 1000 ≤ (k : ℝ) ^ (η / 2) ∧
      2 * ((k : ℝ) ^ 15 + 1) < exp ((k : ℝ) ^ (η / 2) / 12) := by
  have half : 0 < η / 2 := by linarith
  have small := (isLittleO_log_rpow_atTop half).def (by norm_num : (0 : ℝ) < 1 / 1000)
  have large : ∀ᶠ x : ℝ in atTop, 1000 ≤ x ^ (η / 2) :=
    (tendsto_rpow_atTop half).eventually (eventually_ge_atTop _)
  obtain ⟨t,ht⟩ := eventually_atTop.mp (small.and large)
  obtain ⟨n,hn⟩ := exists_nat_gt t
  refine ⟨max 2 n,fun k hk => ?_⟩
  obtain ⟨k2,kn⟩ := max_le_iff.mp hk
  have k2' : (2 : ℝ) ≤ k := by exact_mod_cast k2
  have kp : 0 < (k : ℝ) := by linarith
  have k1 : (1 : ℝ) ≤ k := by linarith
  obtain ⟨low,high⟩ := ht k (hn.le.trans (Nat.cast_le.mpr kn))
  change ‖log (k : ℝ)‖ ≤ (1 / 1000 : ℝ) * ‖(k : ℝ) ^ (η / 2)‖ at low
  rw [norm_eq_abs,norm_eq_abs,abs_of_nonneg (log_nonneg k1),
    abs_of_nonneg (rpow_pos_of_pos kp _).le] at low
  refine ⟨k2,high,?_⟩
  calc
    2 * ((k : ℝ) ^ 15 + 1) ≤ 4 * (k : ℝ) ^ 15 := by linarith [one_le_pow₀ k1 (n := 15)]
    _ ≤ (k : ℝ) ^ 2 * (k : ℝ) ^ 15 :=
      mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
    _ = (k : ℝ) ^ 17 := (pow_add _ 2 15).symm
    _ < _ := by
      apply (log_lt_iff_lt_exp (by positivity : 0 < (k : ℝ) ^ 17)).mp
      rw [log_pow]
      norm_num
      linarith

end LargeTransversals.Upper.Physical.Sampling

end
