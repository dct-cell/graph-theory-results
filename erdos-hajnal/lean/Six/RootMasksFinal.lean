module

public import Six.RootMasksNum
public import Six.RootMasksCharge
public import Six.RootMasksFamily
public import Six.EntropyBridge
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Root masks for a large set of words

The layer statement separates the entropy inequalities from the sampling
argument. The word-level version includes the one-row budget for the
initial loss and supplies a common root family to the mask tower.
-/

@[expose] public section

open Finset

namespace Six
variable {Ω α : Type} [DecidableEq Ω] [Fintype Ω]
variable {rows C : Pattern Ω} {F : Finset Ω}
variable {a k B d R : ℕ}

theorem rootMasksLayer (f : Rank Ω) (l : Layer rows (k^3) B)
    (ha : 0 < a) (hk : 2000 * (a+1)^2 ≤ k) (hB : k^2 ≤ B)
    (hfixed : (kids rows F).card ≤ 3*a)
    (hgap : ∀ u ∈ rows, ¬u ⊆ F → B ≤ (100*a)*(u \ F).card)
    (hF : f F = 0)
    (hlower : ∀ U, Disjoint U F → (1/(100*(a:ℝ))) * U.card - 1 ≤ f U)
    (htotal : (Fintype.card Ω : ℝ) - f univ ≤ (2*(a:ℝ)+2)*B) :
    ∃ C ⊆ rows \ kids rows F, C.card = k ∧
      ∃ masks, RootFamily f rows F C masks (k^3) k B := by
  have hs := RootMasks.scale ha hk
  have htp : 0 < k^2 - 1 := by
    have h2 := hs.2
    have h4 : 4 ≤ k^2 := by nlinarith
    omega
  have hspace : (k^2-1)*k + (kids rows F).card ≤ k^3 := by
    have hrow : (kids rows F).card ≤ k := by omega
    calc
      _ ≤ (k^2-1)*k + 1*k := Nat.add_le_add_left (by simpa using hrow) _
      _ = _ := by rw [← Nat.add_mul, Nat.sub_add_cancel (by omega), pow_succ k 2]
  let ρ := 1 / (100 * (a:ℝ))
  have hr : 0 < ρ := by dsimp [ρ]; positivity
  have hr' : ρ ≤ 1 := by
    have ha' : (1:ℝ) ≤ a := by exact_mod_cast ha
    dsimp [ρ]
    rw [div_le_iff₀ (by positivity)]
    linarith
  obtain ⟨C,hC,hkC,L,Q,hcov,hcost⟩ := selectRootRows f l F (by omega) htp hspace
  let A := cover C \ F
  let δ := RootMasks.deficit f A L Q
  have hδ : 0 ≤ δ := RootMasks.deficit_nonneg _ _ _ _
  have hcost' : δ * ((k^2 - 1 : ℕ) : ℝ) ≤ 2 * ((2*(a:ℝ)+2)*B) :=
    hcost.trans (mul_le_mul_of_nonneg_left htotal (by norm_num))
  refine ⟨C,hC,hkC,RootMasks.family l F hC hkC hgap hs.1 f ?_⟩
  intro i _
  obtain ⟨Z,hsub,hgood,hpay⟩ := fill f l (1 / ((k^3 : ℕ) : ℝ)^2) (by positivity)
    (F ∪ (A \ i))
  refine ⟨Z,hsub,hgood,RootMasks.small_mask ha hk hB hδ hcost' ?_⟩
  have hcharge := RootMasks.mask_charge hF hr hr' hlower hcov
    (show A \ i ⊆ A from sdiff_subset) hsub
  rw [l.size] at hpay
  linarith only [hcharge,hpay]

theorem rootMasks (T : Tree Ω d R) (f : Rank Ω)
    (hd : d = k^3) (hR : 1 ≤ R)
    (ha : 0 < a) (hk : 2000 * (a+1)^2 ≤ k)
    (hfixed : (kids (T.layer 0) F).card ≤ 3*a)
    (hgap : ∀ u ∈ T.layer 0, ¬u ⊆ F → wt d R 0 ≤ (100*a)*(u \ F).card)
    (hF : f F = 0)
    (hlower : ∀ U, Disjoint U F → (1/(100*(a:ℝ))) * U.card - 1 ≤ f U)
    (htotal : (Fintype.card Ω : ℝ) - f univ ≤ (2*(a:ℝ)+2)*wt d R 0) :
    ∃ C ⊆ T.layer 0 \ kids (T.layer 0) F, C.card = k ∧
      ∃ masks, RootFamily f (T.layer 0) F C masks d k (wt d R 0) := by
  subst d
  have l := T.layers 0 (Nat.zero_le _)
  rw [show num (k^3) 0 = k^3 by simp [num]] at l
  exact rootMasksLayer f l ha hk (RootMasks.width k (RootMasks.scale ha hk).2 hR)
    hfixed hgap hF hlower htotal

variable [Fintype α] [DecidableEq α]
variable {W W₀ X : Finset (Ω → α)}

omit [Fintype Ω] in
theorem CleanWords.zero (hc : CleanWords W W₀ rows F a B)
    (hN : 1 < Fintype.card α) (hX : X.Nonempty) (hsub : X ⊆ W₀) :
    entropyRank X hX hN F = 0 := by
  have h : (entropyRank X hX hN).cond F ∅ ≤ Real.logb (Fintype.card α) (1 : ℕ) := by
    apply entropyRank_cond_le hX hN (by omega)
    intro x _
    rw [wordFiber_empty]
    apply card_le_one.mpr
    intro p hp q hq
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hp
    obtain ⟨z, hz, rfl⟩ := mem_image.mp hq
    exact wordView_eq.mpr (hc.fixed _ (hsub hy) _ (hsub hz))
  rw [Rank.cond, empty_union, Rank.empty, sub_zero, Nat.cast_one, Real.logb_one] at h
  exact le_antisymm h ((entropyRank X hX hN).nonneg F)

/-- Root masks from a surviving subfamily whose loss after cleaning is
at most the size of the alphabet. -/
theorem CleanWords.rootMasks (T : Tree Ω d R)
    (hc : CleanWords W W₀ (T.layer 0) F a (wt d R 0))
    (hd : d = k^3) (hR : 1 ≤ R)
    (ha : 0 < a) (hk : 2000 * (a+1)^2 ≤ k)
    (hN : 1 < Fintype.card α) (hX : X.Nonempty) (hsub : X ⊆ W₀)
    (hsize : (Fintype.card α ^ wt d R 0) ^ (d - 2 * a) ≤ W.card)
    (hloss : W₀.card ≤ Fintype.card α * X.card) :
    ∃ C ⊆ T.layer 0 \ kids (T.layer 0) F, C.card = k ∧
      ∃ masks, RootFamily (entropyRank X hX hN) (T.layer 0) F C masks d k (wt d R 0) := by
  have l := T.layers 0 (Nat.zero_le _)
  refine Six.rootMasks T (entropyRank X hX hN) hd hR ha hk (hc.rows_card l) hc.gap
    (hc.zero hN hX hsub) ?_ ?_
  · intro U hu
    have he := hc.lower ha hN hX hsub (Nat.zero_lt_of_lt hN) hloss hu
    have hb : Real.logb (Fintype.card α) (Fintype.card α) = 1 :=
      div_self (Real.log_pos (Entropy.real_base hN)).ne'
    rwa [hb] at he
  · apply hc.total_deficit hN hX _ hloss
    · simpa using Nat.pow_le_pow_right (Nat.zero_lt_of_lt hN) l.pos
    · rw [l.size, show num d 0 = d by simp [num]]
      rw [← Nat.pow_mul, Nat.mul_comm (wt d R 0), Nat.sub_mul] at hsize
      exact hsize

end Six

