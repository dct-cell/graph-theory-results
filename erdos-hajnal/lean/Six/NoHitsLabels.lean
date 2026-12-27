module

public import Six.ParamsDepth
public import Mathlib.Data.Finset.Powerset

/-! The chosen rows give distinct admissible labels of one common depth. -/

@[expose] public section
namespace Six.HitLabels
open Finset

variable {Ω : Type} [DecidableEq Ω]

/-- Add exactly j fresh rows to the prescribed set I. -/
def labels (I C : Pattern Ω) (j : ℕ) : Finset (Pattern Ω) :=
  (C.powersetCard j).image fun J => I ∪ J

theorem mem_labels {I C P : Pattern Ω} {j : ℕ} :
    P ∈ labels I C j ↔ ∃ J ⊆ C, J.card = j ∧ I ∪ J = P := by
  constructor
  · intro h
    obtain ⟨J,hJ,hP⟩ := mem_image.mp h
    exact ⟨J, (mem_powersetCard.mp hJ).1, (mem_powersetCard.mp hJ).2, hP⟩
  · rintro ⟨J,hJ,hc,rfl⟩
    exact mem_image.mpr ⟨J,mem_powersetCard.mpr ⟨hJ,hc⟩,rfl⟩

theorem card_labels (I C : Pattern Ω) (j : ℕ) (hd : Disjoint I C) :
    (labels I C j).card = C.card.choose j := by
  rw [labels, card_image_of_injOn, card_powersetCard]
  intro J hJ U hU he
  have hj : J ⊆ C := (mem_powersetCard.mp hJ).1
  have hu : U ⊆ C := (mem_powersetCard.mp hU).1
  change I ∪ J = I ∪ U at he
  ext v
  constructor
  · intro h
    have h' : v ∈ I ∪ J := mem_union_right _ h
    rw [he] at h'
    exact (mem_union.mp h').resolve_left fun hvi => disjoint_left.mp hd hvi (hj h)
  · intro h
    have h' : v ∈ I ∪ U := mem_union_right _ h
    rw [← he] at h'
    exact (mem_union.mp h').resolve_left fun hvi => disjoint_left.mp hd hvi (hu h)

variable [Fintype Ω] {ε : ℝ} (p : Outer ε) (T : Tree Ω p.d p.R)
  {I C J : Pattern Ω} {j t : ℕ}

theorem legal (hi : I ⊆ T.layer 0) (hc : C ⊆ T.layer 0 \ I)
    (ht₀ : 1 ≤ t) (ht : t ≤ p.R)
    (he : I.card + j = t*p.h) (hj : J ⊆ C) (hcj : J.card = j) :
    (I ∪ J).card = t*p.h ∧ T.Legal p.h (I ∪ J) ∧
      heightOf p.h (I ∪ J) = t ∧ I ∪ J ≠ T.layer 0 := by
  have hd : Disjoint I J := disjoint_left.mpr fun _ hi' hj' =>
    (mem_sdiff.mp (hc (hj hj'))).2 hi'
  have hcard : (I ∪ J).card = t*p.h := by rw [card_union_of_disjoint hd, hcj, he]
  have hheight : heightOf p.h (I ∪ J) = t := by
    rw [heightOf, hcard, Nat.mul_div_cancel _ p.h_pos]
  refine ⟨hcard, ⟨union_subset hi (hj.trans (hc.trans sdiff_subset)), ?_, ?_, ?_⟩, hheight, ?_⟩
  · rwa [hheight]
  · rwa [hheight]
  · rwa [hheight]
  · intro h
    have hlt : t*p.h < p.d :=
      lt_of_le_of_lt (Nat.mul_le_mul_right _ ht) (by rw [← p.s_eq]; exact p.s_small)
    rw [h, (T.layers 0 (Nat.zero_le _)).count, show num p.d 0 = p.d by simp [num]] at hcard
    exact hlt.ne hcard.symm

end Six.HitLabels

