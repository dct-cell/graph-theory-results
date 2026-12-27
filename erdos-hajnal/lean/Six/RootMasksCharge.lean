module

public import Six.RootMasks
import Mathlib.Tactic.Linarith

/-! The same two orders control the cost of every enlargement of the block. -/

@[expose] public section
namespace Six.RootMasks
open Finset
variable {Ω : Type} [DecidableEq Ω] [Fintype Ω]
  {F A T L R Z : Finset Ω} {f : Rank Ω} {ρ : ℝ}

/-- The inequalities for the two sides add up, since every new exterior
leaf belongs to at least one of them. Each leaf of A costs at most one. -/
theorem mask_charge (hF : f F = 0) (hr : 0 < ρ) (hr' : ρ ≤ 1)
    (hl : ∀ U : Finset Ω, Disjoint U F → ρ * U.card - 1 ≤ f U)
    (hc : univ ⊆ A ∪ L ∪ R) (ht : T ⊆ A) (hz : F ∪ T ⊆ Z) :
    ρ * ((Z \ (F ∪ T)).card : ℝ) ≤
      2 * f.cond Z (F ∪ T) + 2 + deficit f A L R := by
  let Y := Z \ (F ∪ A)
  have side (V : Finset Ω) :
      ρ * (Y ∩ V).card - 1 + f.cond A V ≤ f Z + (A \ Z).card := by
    have hi : Disjoint (Y ∩ V) F :=
      sdiff_disjoint.mono inter_subset_left subset_union_left
    have hu : (Y ∩ V) ∪ A ⊆ Z ∪ (A \ Z) := by
      intro i h
      simp only [Y, mem_union, mem_inter, mem_sdiff] at h ⊢
      tauto
    have hle := (f.mono hu).trans (f.subadd Z (A \ Z))
    have hcond := f.cond_anti (show Y ∩ V ⊆ V from inter_subset_right) A
    change f.cond A V ≤ f ((Y ∩ V) ∪ A) - f (Y ∩ V) at hcond
    linarith only [hl (Y ∩ V) hi,hcond,hle,f.le_card (A \ Z)]
  have sub : Y ⊆ (Y ∩ L) ∪ (Y ∩ R) := by
    intro i h
    have he := hc (mem_univ i)
    simp only [Y, mem_sdiff, mem_union, mem_inter] at h he ⊢
    tauto
  have hy : (Y.card : ℝ) ≤ (Y ∩ L).card + (Y ∩ R).card := by
    exact_mod_cast (card_le_card sub).trans (card_union_le _ _)
  have split : Z \ (F ∪ T) ⊆ Y ∪ ((A ∩ Z) \ T) := by
    intro i h
    simp only [Y, mem_sdiff, mem_union, mem_inter] at h ⊢
    tauto
  have cards : ((Z \ (F ∪ T)).card : ℝ) ≤ Y.card + ((A ∩ Z) \ T).card := by
    exact_mod_cast (card_le_card split).trans (card_union_le _ _)
  have ht' : T ⊆ A ∩ Z := subset_inter ht (subset_union_right.trans hz)
  have h1 : (((A ∩ Z) \ T).card : ℝ) + T.card = (A ∩ Z).card := by
    exact_mod_cast card_sdiff_add_card_eq_card ht'
  have h2 : ((A \ Z).card : ℝ) + (A ∩ Z).card = A.card := by
    exact_mod_cast card_sdiff_add_card_inter A Z
  have hc₁ := mul_le_mul_of_nonneg_left cards hr.le
  have hc₂ := mul_le_mul_of_nonneg_left hy hr.le
  have hc₃ := mul_le_mul_of_nonneg_right hr'
    (Nat.cast_nonneg (α := ℝ) ((A ∩ Z) \ T).card)
  rw [f.cond_of_subset hz]
  unfold deficit
  linarith only [side L,side R,h1,h2,hc₁,hc₂,hc₃,
    f.subadd F T, f.le_card T, hF,Nat.cast_nonneg (α := ℝ) ((A ∩ Z) \ T).card]

end Six.RootMasks
