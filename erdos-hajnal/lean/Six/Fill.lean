module
public import Six.Rank
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

@[expose] public section
namespace Six
open Finset

variable {Ω : Type} [DecidableEq Ω] [Fintype Ω] {level : Finset (Finset Ω)} {n w : ℕ}

theorem Layer.size (l : Layer (Ω := Ω) level n w) : Fintype.card Ω = n*w := by
  have hp : (level : Set (Finset Ω)).PairwiseDisjoint id :=
    fun A ha B hb h => l.disj A ha B hb h
  calc
    _ = #(level.biUnion id) := by rw [l.cover, card_univ]
    _ = ∑ A ∈ level, w := by
      rw [card_biUnion hp]
      exact sum_congr rfl fun A ha => l.width A ha
    _ = _ := by rw [sum_const, smul_eq_mul, l.count]

/-- Maximize a potential rewarding individual leaves and completed nodes. -/
theorem fill (f : Rank Ω) (l : Layer level n w) (η : ℝ) (hη : 0 ≤ η) (Y : Finset Ω) :
    ∃ Z, Y ⊆ Z ∧ Good f level η Z ∧ f.cond Z Y ≤ 2 * η * Fintype.card Ω := by
  let score (Z : Finset Ω) := η * ((Z.card : ℝ) + (kids level Z).card * (w : ℝ))
  let pool := (univ : Finset Ω).powerset.filter (Y ⊆ ·)
  have start : Y ∈ pool := mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _), Subset.rfl⟩
  obtain ⟨Z, hz, opt⟩ := pool.exists_max_image (fun A => score A - f A) ⟨Y,start⟩
  have inc := (mem_filter.mp hz).2
  refine ⟨Z,inc,?_,?_⟩
  · have bound (U : Finset Ω) : score (Z ∪ U) - score Z ≤ f.cond U Z := by
      have h := opt (Z ∪ U) (mem_filter.mpr
        ⟨mem_powerset.mpr (subset_univ _),inc.trans subset_union_left⟩)
      unfold Rank.cond
      linarith
    have mon (U : Finset Ω) : kids level Z ⊆ kids level (Z ∪ U) := by
      intro u hu
      obtain ⟨hm, hs⟩ := mem_filter.mp hu
      exact mem_filter.mpr ⟨hm, hs.trans subset_union_left⟩
    constructor
    · intro U hd
      refine le_trans ?_ (bound U)
      dsimp [score]
      rw [← mul_sub, card_union_of_disjoint hd.symm, Nat.cast_add]
      apply mul_le_mul_of_nonneg_left _ hη
      have h : ((kids level Z).card : ℝ) ≤ (kids level (Z ∪ U)).card :=
        by exact_mod_cast card_le_card (mon U)
      linarith [mul_le_mul_of_nonneg_right h (by positivity : (0:ℝ) ≤ w)]
    · intro u hu hns
      have hc : (kids level Z).card < (kids level (Z ∪ u)).card := by
        apply card_lt_card
        refine ⟨mon _,fun rev => hns ?_⟩
        have t : u ∈ kids level (Z ∪ u) := mem_filter.mpr ⟨hu,subset_union_right⟩
        exact (mem_filter.mp (rev t)).2
      refine le_trans ?_ ((bound u).trans (f.cond_le_sdiff _ _))
      dsimp [score]
      rw [l.width u hu, ← mul_sub]
      apply mul_le_mul_of_nonneg_left _ hη
      have h : ((kids level Z).card : ℝ)+1 ≤ (kids level (Z ∪ u)).card :=
        by exact_mod_cast hc
      have h' : (Z.card : ℝ) ≤ (Z ∪ u).card :=
        by exact_mod_cast card_le_card (show Z ⊆ Z ∪ u from subset_union_left)
      linarith [mul_le_mul_of_nonneg_right h (by positivity : (0:ℝ) ≤ w)]
  · have hp := opt Y start
    have h1 : (Z.card : ℝ) ≤ Fintype.card Ω := by exact_mod_cast card_le_univ Z
    have h2 : ((kids level Z).card : ℝ) * w ≤ Fintype.card Ω := by
      rw [l.size]
      have h : (kids level Z).card ≤ n := (card_le_card (filter_subset _ _)).trans_eq l.count
      exact_mod_cast Nat.mul_le_mul_right w h
    have hs : score Z ≤ 2 * η * Fintype.card Ω := by
      unfold score
      linarith [mul_le_mul_of_nonneg_left (add_le_add h1 h2) hη]
    have hy : 0 ≤ score Y := by unfold score; positivity
    rw [f.cond_of_subset inc]
    linarith
end Six
