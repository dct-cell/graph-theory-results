module

public import Six.HitDefs
public import Six.Entropy
public import Mathlib.Data.Finset.Prod
import Six.Rank

/-! Conditional entropy consequences of a common hit pattern. -/

@[expose] public section

namespace Six

open Finset

variable {Ω α : Type} [DecidableEq Ω] [DecidableEq α] [Fintype α]
  {B M sMax : ℕ} {W : Finset (Ω → α)}
  {A : Finset (Pattern Ω × Pattern Ω)} {target : Pattern Ω → Pattern Ω → Node Ω}

/-- Conditioning on all letters on the mask, one gets the exact logarithmic
bound supplied by the number of possible target subwords. -/
theorem HitBound.cond_le (h : HitBound B M sMax W A target)
    (hne : W.Nonempty) (ha : 1 < Fintype.card α) (hB : 0 < B)
    {s : ℕ} (hs : s ≤ sMax) (Z j : Node Ω) (t : Finset (Pattern Ω))
    (ht : M ≤ t.card)
    (hh : ∀ P ∈ t, P.card = s ∧ ∃ T, (P,T) ∈ A ∧ cover T ⊆ Z ∧ target P T = j) :
    (entropyRank W hne ha).cond j Z ≤ Real.logb (Fintype.card α) B :=
  entropyRank_cond_le hne ha hB (fun x hx => (h s hs Z j t ht hh x hx).le)

/-- A good mask omitting at least one leaf of the target cannot occur with
that same target for `M` distinct labels of the same size. -/
theorem HitBound.fewerThanM (h : HitBound B M sMax W A target)
    (hne : W.Nonempty) (ha : 1 < Fintype.card α) (hB : 0 < B)
    {s : ℕ} (hs : s ≤ sMax) {Z j : Node Ω} {level : Pattern Ω} {η : ℝ}
    (hg : Good (entropyRank W hne ha) level η Z)
    (homit : ¬ j ⊆ Z)
    (hlog : Real.logb (Fintype.card α) B < η)
    (t : Finset (Pattern Ω))
    (hh : ∀ P ∈ t, P.card = s ∧ ∃ T, (P,T) ∈ A ∧ cover T ⊆ Z ∧ target P T = j) :
    t.card < M := by
  by_contra! hM
  obtain ⟨u, hu, hz⟩ := Finset.not_subset.mp homit
  have onLeaf := hg.ent {u} (Finset.disjoint_singleton_left.mpr hz)
  rw [card_singleton, Nat.cast_one, mul_one] at onLeaf
  have hle : (entropyRank W hne ha).cond {u} Z ≤ (entropyRank W hne ha).cond j Z := by
    exact (entropyRank W hne ha).cond_mono (singleton_subset_iff.mpr hu) Z
  exact (onLeaf.trans (hle.trans (h.cond_le hne ha hB hs Z j t hM hh))).not_gt hlog

/-- A single mask and a single target together account for fewer than
`M` labels. This finite counting form accepts a different micro-pattern
and a different mask for each label. -/
theorem HitBound.card_labels_le (h : HitBound B M sMax W A target)
    (hne : W.Nonempty) (ha : 1 < Fintype.card α) (hB : 0 < B)
    {s : ℕ} (hs : s ≤ sMax) {level : Pattern Ω} {η : ℝ}
    (hlog : Real.logb (Fintype.card α) B < η)
    (masks targets : Pattern Ω)
    (hg : ∀ Z ∈ masks, Good (entropyRank W hne ha) level η Z)
    (t : Finset (Pattern Ω))
    (hh : ∀ P ∈ t, P.card = s ∧ ∃ T, (P,T) ∈ A ∧ target P T ∈ targets ∧
      ∃ Z ∈ masks, cover T ⊆ Z ∧ ¬ target P T ⊆ Z) :
    t.card ≤ masks.card * targets.card * (M - 1) := by
  classical
  let U (a : Node Ω × Node Ω) := t.filter fun P =>
    ¬a.2 ⊆ a.1 ∧ ∃ T, (P,T) ∈ A ∧ cover T ⊆ a.1 ∧ target P T = a.2
  have hsub : t ⊆ (masks ×ˢ targets).biUnion U := by
    intro P hP
    obtain ⟨_, T, hT, hj, Z, hZ, hcov, hno⟩ := hh P hP
    exact mem_biUnion.mpr ⟨(Z, target P T), mem_product.mpr ⟨hZ, hj⟩,
      mem_filter.mpr ⟨hP, hno, T, hT, hcov, rfl⟩⟩
  have hsmall : ∀ a ∈ masks ×ˢ targets, (U a).card ≤ M - 1 := by
    intro a ha'
    by_cases he : (U a).Nonempty
    · obtain ⟨P,hP⟩ := he
      have hno := (mem_filter.mp hP).2.1
      have hlt := h.fewerThanM hne ha hB hs (hg a.1 (mem_product.mp ha').1)
        hno hlog (U a) (fun Q hQ =>
          ⟨(hh Q (mem_filter.mp hQ).1).1, (mem_filter.mp hQ).2.2⟩)
      exact Nat.le_sub_one_of_lt hlt
    · rw [not_nonempty_iff_eq_empty.mp he, card_empty]
      exact Nat.zero_le _
  exact (card_le_card hsub).trans ((card_biUnion_le_card_mul _ _ _ hsmall).trans_eq
    (by rw [card_product]))

end Six
