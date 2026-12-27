module

public import Six.Base
public import Six.EntropyAtoms
public import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Entropy of projections of a uniform finite word

The logarithmic inequality is applied to the fibre ratios before averaging.
This gives the support bound and submodularity from finite sums alone.
-/

@[expose] public section
noncomputable section

open Finset Real

namespace Six

variable {Ω α : Type} [DecidableEq α] [Fintype α]

/-- Shannon entropy relative to the alphabet size. The empty sample is
never used in the rank construction. -/
def wordEntropy (W : Finset (Ω → α)) (S : Finset Ω) : ℝ :=
  logb (Fintype.card α) W.card -
    (∑ x ∈ W, logb (Fintype.card α) (wordFiber W S x).card) / W.card

variable {W : Finset (Ω → α)} {S T : Finset Ω}

namespace Entropy

omit [DecidableEq α] [Fintype α] in
theorem sum_logb_nonpos {b : ℝ} (hb : 1 < b)
    (W : Finset (Ω → α)) (f : (Ω → α) → ℝ)
    (hpos : ∀ x ∈ W, 0 < f x) (hsum : ∑ x ∈ W, f x ≤ (#W : ℝ)) :
    ∑ x ∈ W, logb b (f x) ≤ 0 := by
  simp only [logb, div_eq_mul_inv, ← sum_mul]
  rw [← div_eq_mul_inv]
  apply div_nonpos_of_nonpos_of_nonneg _ (log_pos hb).le
  calc
    _ ≤ ∑ x ∈ W, (f x - 1) :=
      sum_le_sum fun x hx => log_le_sub_one_of_pos (hpos x hx)
    _ ≤ 0 := by simpa [sum_sub_distrib] using sub_nonpos.mpr hsum

theorem empty (hW : W.Nonempty) : wordEntropy W ∅ = 0 := by
  have hw : (0 : ℝ) < W.card := by exact_mod_cast card_pos.mpr hW
  rw [wordEntropy]
  simp only [wordFiber_empty, sum_const, nsmul_eq_mul, mul_div_cancel_left₀ _ hw.ne', sub_self]

omit [DecidableEq α] in
theorem real_base (ha : 1 < Fintype.card α) : 1 < (Fintype.card α : ℝ) := by
  exact_mod_cast ha

theorem mono (ha : 1 < Fintype.card α) (hst : S ⊆ T) :
    wordEntropy W S ≤ wordEntropy W T := by
  rw [wordEntropy, wordEntropy]
  apply sub_le_sub_left
  apply div_le_div_of_nonneg_right _ (by positivity)
  refine sum_le_sum fun x hx => ?_
  exact logb_le_logb_of_le (real_base ha) (wordFiber_pos hx T)
    (by exact_mod_cast card_le_card (wordFiber_subset hst W x))

variable [DecidableEq Ω]

theorem submod (ha : 1 < Fintype.card α) (W : Finset (Ω → α)) (S T : Finset Ω) :
    wordEntropy W (S ∪ T) + wordEntropy W (S ∩ T) ≤
      wordEntropy W S + wordEntropy W T := by
  have h := sum_logb_nonpos (real_base ha) W _ (fun y hy => by
    have h1 := wordFiber_pos hy S
    have h2 := wordFiber_pos hy T
    have h3 := wordFiber_pos hy (S ∩ T)
    have h4 := wordFiber_pos hy (S ∪ T)
    exact mul_pos (div_pos h1 h3) (div_pos h2 h4)) (normalized_submod_bound W S T)
  rw [sum_congr rfl (g := fun y =>
        (logb (Fintype.card α) (wordFiber W S y).card -
         logb (Fintype.card α) (wordFiber W (S ∩ T) y).card) +
        (logb (Fintype.card α) (wordFiber W T y).card -
         logb (Fintype.card α) (wordFiber W (S ∪ T) y).card))
      (by
        intro y hy
        have h1 := wordFiber_pos hy S
        have h2 := wordFiber_pos hy T
        have h3 := wordFiber_pos hy (S ∩ T)
        have h4 := wordFiber_pos hy (S ∪ T)
        rw [logb_mul (by positivity) (by positivity), logb_div h1.ne' h3.ne',
          logb_div h2.ne' h4.ne']) ] at h
  rw [sum_add_distrib, sum_sub_distrib, sum_sub_distrib] at h
  have hd := div_nonpos_of_nonpos_of_nonneg h (by positivity : (0 : ℝ) ≤ W.card)
  simp only [add_div, sub_div] at hd
  simp only [wordEntropy]
  linarith

theorem cond_le (ha : 1 < Fintype.card α) (hW : W.Nonempty)
    {l : ℕ} (hl : 0 < l)
    (hc : ∀ x ∈ W, #((wordFiber W S x).image (wordView T)) ≤ l) :
    wordEntropy W (S ∪ T) - wordEntropy W S ≤ logb (Fintype.card α) l := by
  have hw : (0 : ℝ) < W.card := by exact_mod_cast card_pos.mpr hW
  have hlr : (0 : ℝ) < l := by exact_mod_cast hl
  have h := sum_logb_nonpos (real_base ha) W _ (fun y hy => by
    exact mul_pos (div_pos (wordFiber_pos hy S) hlr)
      (div_pos one_pos (wordFiber_pos hy (S ∪ T)))) (normalized_conditional_bound hl hc)
  rw [sum_congr rfl (g := fun y =>
        (logb (Fintype.card α) (wordFiber W S y).card -
         logb (Fintype.card α) l) +
        (0 - logb (Fintype.card α) (wordFiber W (S ∪ T) y).card))
      (by
        intro y hy
        have h1 := wordFiber_pos hy S
        have h2 := wordFiber_pos hy (S ∪ T)
        rw [logb_mul (by positivity) (by positivity), logb_div h1.ne' hlr.ne',
          logb_div one_ne_zero h2.ne', logb_one])] at h
  simp only [sum_add_distrib, sum_sub_distrib, sum_const, nsmul_eq_mul, mul_zero] at h
  have hd := div_nonpos_of_nonpos_of_nonneg h hw.le
  simp only [add_div, sub_div, mul_div_cancel_left₀ _ hw.ne', zero_div] at hd
  simp only [wordEntropy]
  linarith

theorem le_card (ha : 1 < Fintype.card α) (hW : W.Nonempty) (S : Finset Ω) :
    wordEntropy W S ≤ (S.card : ℝ) := by
  have hbase := real_base ha
  have hp : 0 < Fintype.card α ^ S.card := pow_pos (by omega) _
  have h := cond_le (S := ∅) (T := S) ha hW hp (fun x _ => by
    rw [← Fintype.card_coe S, ← Fintype.card_fun]
    exact card_le_univ _)
  have hb : logb (Fintype.card α) (Fintype.card α) = 1 :=
    div_self (log_pos hbase).ne'
  simpa only [empty_union, empty hW, sub_zero, Nat.cast_pow, logb_pow, hb, mul_one] using h

end Entropy

variable [DecidableEq Ω]

/-- The rank obtained from the uniform distribution on a nonempty family of words. -/
def entropyRank (W : Finset (Ω → α)) (hW : W.Nonempty) (ha : 1 < Fintype.card α) :
    Rank Ω where
  toFun := wordEntropy W
  empty := Entropy.empty hW
  mono := fun h => Entropy.mono ha h
  submod := Entropy.submod ha W
  le_card := Entropy.le_card ha hW

theorem entropyRank_full [Fintype Ω] (hW : W.Nonempty) (ha : 1 < Fintype.card α) :
    entropyRank W hW ha univ = logb (Fintype.card α) W.card := by
  change wordEntropy W univ = _
  unfold wordEntropy
  have hzero : ∑ x ∈ W, logb (Fintype.card α) (wordFiber W univ x).card = 0 := by
    refine sum_eq_zero fun x hx => ?_
    rw [wordFiber_univ hx, card_singleton, Nat.cast_one, logb_one]
  rw [hzero, zero_div, sub_zero]

theorem entropyRank_cond_le (hW : W.Nonempty) (ha : 1 < Fintype.card α)
    {l : ℕ} (hl : 0 < l)
    (hc : ∀ x ∈ W, #((wordFiber W S x).image (wordView T)) ≤ l) :
    (entropyRank W hW ha).cond T S ≤ logb (Fintype.card α) l :=
  Entropy.cond_le ha hW hl hc

theorem entropyRank_ge (hW : W.Nonempty) (ha : 1 < Fintype.card α)
    {c : ℝ} (h : ∀ x ∈ W,
      (#(wordFiber W S x) : ℝ) * (Fintype.card α : ℝ) ^ c ≤ W.card) :
    c ≤ entropyRank W hW ha S := by
  have hb := Entropy.real_base ha
  have hw : (0 : ℝ) < W.card := by exact_mod_cast card_pos.mpr hW
  have hs : ∑ x ∈ W, logb (Fintype.card α) (wordFiber W S x).card ≤
      ∑ _x ∈ W, (logb (Fintype.card α) W.card - c) := by
    refine sum_le_sum fun x hx => ?_
    have hy := wordFiber_pos hx S
    have hbase : (0 : ℝ) < Fintype.card α := by linarith
    have hh := logb_le_logb_of_le hb (mul_pos hy (rpow_pos_of_pos hbase c)) (h x hx)
    rw [logb_mul hy.ne' (rpow_pos_of_pos hbase c).ne', logb_rpow hbase hb.ne'] at hh
    linarith
  rw [sum_const, nsmul_eq_mul] at hs
  have he := div_le_div_of_nonneg_right hs hw.le
  rw [mul_div_cancel_left₀ _ hw.ne'] at he
  change c ≤ wordEntropy W S
  unfold wordEntropy
  linarith

end Six

