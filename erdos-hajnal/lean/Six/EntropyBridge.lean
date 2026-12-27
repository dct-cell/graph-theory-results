module

public import Six.Entropy
public import Six.EntropyClean
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Passing from integer concentration bounds to the rank estimates

The losses from discarding a small fraction of the words and fixing the
common hit pattern are grouped into a single multiplicative factor.
-/

@[expose] public section

open Finset Real
namespace Six

variable {Ω α : Type} [DecidableEq Ω] [Fintype Ω] [DecidableEq α] [Fintype α]
variable {W W₀ X : Finset (Ω → α)} {rows : Pattern Ω} {F U : Finset Ω}
    {a B C p : ℕ}

private theorem pow_logb_bound {x w n : ℕ}
    (hn : 1 < n) (hx : 0 < x) (hw : 0 < w) (hp : 0 < p) (hc : 0 < C)
    (h : x ^ p * n ^ B ≤ (C * w) ^ p) :
    (x : ℝ) * (n : ℝ) ^ (1 / (p : ℝ) * B - logb n C) ≤ w := by
  have hn' : 1 < (n : ℝ) := by exact_mod_cast hn
  have hn0 : 0 < (n : ℝ) := by linarith
  have hx' : 0 < (x : ℝ) := by exact_mod_cast hx
  have hw' : 0 < (w : ℝ) := by exact_mod_cast hw
  have hp' : 0 < (p : ℝ) := by exact_mod_cast hp
  have hc' : 0 < (C : ℝ) := by exact_mod_cast hc
  have he : (x : ℝ)^p * (n : ℝ)^B ≤ ((C : ℝ) * w)^p := by exact_mod_cast h
  have hlog := logb_le_logb_of_le hn' (by positivity) he
  have hb : logb (n : ℝ) n = 1 := div_self (log_pos hn').ne'
  rw [logb_mul (by positivity) (by positivity), logb_pow, logb_pow, hb, logb_pow,
      logb_mul hc'.ne' hw'.ne'] at hlog
  rw [mul_comm, ← le_div_iff₀ hx', ← le_logb_iff_rpow_le hn' (div_pos hw' hx'),
    logb_div hw'.ne' hx'.ne', one_div, inv_mul_eq_div, sub_le_iff_le_add, div_le_iff₀ hp']
  linarith

omit [Fintype Ω] in
/-- Entropy on the remaining free coordinates after a further restriction. -/
theorem CleanWords.lower (hclean : CleanWords W W₀ rows F a B)
    (ha : 0 < a) (hN : 1 < Fintype.card α) (hX : X.Nonempty) (hsub : X ⊆ W₀)
    (hc : 0 < C) (hloss : W₀.card ≤ C * X.card) (hUF : Disjoint U F) :
    (1 / (100 * (a : ℝ))) * U.card - logb (Fintype.card α) C ≤ entropyRank X hX hN U := by
  have hp : 0 < 100 * a := by omega
  have he : (100 * (a : ℝ)) = ↑(100 * a) := by push_cast; rfl
  rw [he]
  refine entropyRank_ge hX hN fun x hx => ?_
  have hs : wordFiber X U x ⊆ wordFiber W₀ U x := by
    intro y hy
    obtain ⟨hy,he⟩ := mem_wordFiber.mp hy
    exact mem_wordFiber.mpr ⟨hsub hy,he⟩
  apply pow_logb_bound hN (card_pos.mpr ⟨x,wordFiber_self hx U⟩) (card_pos.mpr hX) hp hc
  exact ((Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (card_le_card hs) _)).trans
    (hclean.marginal U hUF x (hsub hx))).trans (Nat.pow_le_pow_left hloss _)

/-- Entropy on the full coordinate set from an integer lower bound on the sample. -/
theorem entropyRank_full_ge (hX : X.Nonempty) (hN : 1 < Fintype.card α)
    {k : ℕ} (h : Fintype.card α ^ k ≤ X.card) :
    (k : ℝ) ≤ entropyRank X hX hN univ := by
  rw [entropyRank_full hX hN]
  have hb := Entropy.real_base hN
  have h' : (Fintype.card α : ℝ) ^ k ≤ (X.card : ℝ) := by exact_mod_cast h
  have hl := logb_le_logb_of_le hb (by positivity) h'
  have he : logb (Fintype.card α) (Fintype.card α) = 1 := div_self (log_pos hb).ne'
  rwa [logb_pow, he, mul_one] at hl

/-- A one-row allowance suffices for the additional loss after cleaning. -/
theorem CleanWords.total_deficit (hclean : CleanWords W W₀ rows F a B)
    (hN : 1 < Fintype.card α) (hX : X.Nonempty)
    (hsize : Fintype.card α ^ (Fintype.card Ω - 2 * a * B) ≤ W.card)
    (hloss : W₀.card ≤ C * X.card) (hC : C ≤ Fintype.card α ^ B) :
    (Fintype.card Ω : ℝ) - entropyRank X hX hN univ ≤ (2 * (a : ℝ) + 2) * B := by
  let N := Fintype.card α
  let k := Fintype.card Ω - (2 * a + 2) * B
  have hn : 0 < N := Nat.zero_lt_of_lt hN
  have hx : N ^ k ≤ X.card := by
    by_cases hs : Fintype.card Ω ≤ (2 * a + 2) * B
    · have hk : k = 0 := Nat.sub_eq_zero_of_le hs
      rw [hk, Nat.pow_zero]
      exact card_pos.mpr hX
    have he : Fintype.card Ω - 2 * a * B = k + B + B := by
      dsimp [k]
      rw [Nat.add_mul] at hs ⊢
      omega
    have h₀ := hsize.trans hclean.retained
    rw [he, Nat.pow_add, Nat.pow_add] at h₀
    apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos hn (n := B))
    apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos hn (n := B))
    exact h₀.trans (Nat.mul_le_mul_right _ (hloss.trans
      ((Nat.mul_le_mul_right _ hC).trans_eq (Nat.mul_comm _ _))))
  have he := entropyRank_full_ge hX hN hx
  have hcard : Fintype.card Ω ≤ k + (2*a+2)*B := by dsimp [k]; omega
  have hcard' : (Fintype.card Ω : ℝ) ≤ (k : ℝ) + (2 * (a : ℝ) + 2) * B := by
    exact_mod_cast hcard
  linarith

end Six

