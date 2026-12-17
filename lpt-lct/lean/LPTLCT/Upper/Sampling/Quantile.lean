module

public import LPTLCT.Upper.Sampling.Draws

@[expose] public section

noncomputable section

/-! # Sampling a large subset of low-cost rows

Weights are arbitrary nonnegative reals on the eligible set. The statement
uses the same tolerance for the multiplicative cost increase as for the
additive errors in the test frequencies. -/

namespace LargeTransversals.Upper.Poly

open Finset Search

variable {k : ℕ}

/-- Enough room to count the tests indexed by a gate and a query. -/
theorem ten_le_of_logK (hL : 10 ≤ logK k) : 10 ≤ k := by
  unfold logK at hL
  by_contra! small
  have h := Nat.log_mono_right (b := 2) (show k ≤ 9 by omega)
  have t : Nat.log 2 9 = 3 := by decide
  omega

/-- Two fixed tests, one test per coordinate and three per row suffice.
The second summand allows a separate load test for every coordinate. -/
theorem queries_card {j N : ℕ} (A : Panel j) {Y U : Finset ℕ}
    (hk : 10 ≤ k) (hN : N ≤ k^3) (hY : Y.card ≤ k^3) (hU : U.card ≤ k^3) :
    Y.card * ((queries A U N).card + (Iic N).card) ≤ k^12 := by
  have crude : (queries A U N).card ≤ 2 + (Iic N).card + U.card + U.card + U.card := by
    unfold queries
    iterate 4
      refine (card_union_le _ _).trans (Nat.add_le_add ?_ card_image_le)
    exact (card_insert_le _ _).trans (by simp)
  have h3 : 10 ≤ k^3 := (by decide : 10 ≤ 10^3).trans (Nat.pow_le_pow_left hk 3)
  have tests : (queries A U N).card + (Iic N).card ≤ 6*k^3 := by
    rw [Nat.card_Iic] at crude ⊢
    omega
  calc
    _ ≤ k^3 * (k^3 * k^3) :=
      Nat.mul_le_mul hY (tests.trans (Nat.mul_le_mul_right _ (by omega)))
    _ = k^9 := by ring
    _ ≤ _ := Nat.pow_le_pow_right (by omega) (by decide)

/-- Keep all points at or below the multiplicatively inflated mean. The
complement has fewer than `logK k ^ 8` times as many points as the kept
set if it is nonempty, even when the mean might a priori be zero. -/
theorem quantile_mul (hL : 10 ≤ logK k) {V : Finset ℕ} (hV : V.Nonempty)
    (u : ℕ → ℝ) (hu : ∀ i ∈ V, 0 ≤ u i) :
    ∃ Q ⊆ V, V.card ≤ Q.card * (2 * logK k ^ 8) ∧
      ∀ i ∈ Q, u i ≤ (1 + Atlas.tol k) * ((∑ p ∈ V, u p) / (V.card : ℝ)) := by
  let m : ℝ := (∑ p ∈ V, u p) / (V.card : ℝ)
  let Q := V.filter fun i => u i ≤ (1 + Atlas.tol k) * m
  let H := V \ Q
  have sub : Q ⊆ V := filter_subset _ _
  have split : H.card + Q.card = V.card := card_sdiff_add_card_eq_card sub
  refine ⟨Q, sub, ?_, fun _ h => (mem_filter.mp h).2⟩
  have large : H.card ≤ Q.card * logK k ^ 8 := by
    rcases H.eq_empty_or_nonempty with e | ne
    · rw [e, card_empty]
      exact Nat.zero_le _
    have hm : 0 ≤ m := div_nonneg (sum_nonneg hu) (Nat.cast_nonneg _)
    have hv : 0 < (V.card : ℝ) := Nat.cast_pos.mpr (card_pos.mpr hV)
    have strict : (H.card : ℝ) * (1 + Atlas.tol k) * m < (V.card : ℝ) * m := by
      calc
        _ = ∑ _ ∈ H, (1 + Atlas.tol k) * m := by rw [sum_const, nsmul_eq_mul, mul_assoc]
        _ < ∑ i ∈ H, u i := by
          apply sum_lt_sum_of_nonempty ne
          intro i hi
          obtain ⟨hiV, hiQ⟩ := mem_sdiff.mp hi
          exact lt_of_not_ge fun bad => hiQ (mem_filter.mpr ⟨hiV,bad⟩)
        _ ≤ ∑ i ∈ V, u i := sum_le_sum_of_subset_of_nonneg sdiff_subset
          (fun i hi _ => hu i hi)
        _ = _ := (mul_div_cancel₀ _ hv.ne').symm
    have card : (H.card : ℝ) + (Q.card : ℝ) = V.card := by exact_mod_cast split
    have bound : (H.card : ℝ) * Atlas.tol k < Q.card := by
      linarith only [lt_of_mul_lt_mul_right strict hm, card]
    have hpos : 0 < logK k := by omega
    have hreal : (H.card : ℝ) < (Q.card : ℝ) * (logK k : ℝ) ^ 8 :=
      (mul_inv_lt_iff₀ (by positivity)).mp bound
    exact_mod_cast hreal.le
  have pos : 0 < logK k ^ 8 := Nat.pow_pos (by omega)
  rw [← split, mul_left_comm Q.card, two_mul]
  exact Nat.add_le_add large (Nat.le_mul_of_pos_right _ pos)

/-- The integer quota used for the eligible parent list. -/
theorem quantile (hL : 10 ≤ logK k) {V : Finset ℕ} (hV : V.Nonempty)
    (u : ℕ → ℝ) (hu : ∀ i ∈ V, 0 ≤ u i) :
    ∃ Q ⊆ V, V.card / (2 * logK k ^ 8) ≤ Q.card ∧
      ∀ i ∈ Q, u i ≤ (1 + Atlas.tol k) * ((∑ p ∈ V, u p) / (V.card : ℝ)) := by
  obtain ⟨Q, sub, many, small⟩ := quantile_mul hL hV u hu
  exact ⟨Q, sub, Nat.div_le_of_le_mul (by rwa [mul_comm] at many), small⟩

end LargeTransversals.Upper.Poly

end
