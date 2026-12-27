module

public import Six.MaskTowerDefs
public import Six.TreeBasic
public import Six.Fill
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

/-! Recovering exactly the chosen rows as an intersection of root masks. -/

@[expose] public section

open Finset
namespace Six

variable {Ω : Type} [DecidableEq Ω] [Fintype Ω]
variable {a d k B : ℕ} {rows C J : Pattern Ω} {F : Finset Ω}

/-- A common family supplying one intersection for every proper subfamily
of the chosen free rows. -/
structure RootFamily (f : Rank Ω) (rows : Pattern Ω) (F : Finset Ω)
    (C masks : Pattern Ω) (d k B : ℕ) : Prop where
  count : masks.card ≤ d^2
  good : ∀ Z ∈ masks, Good f rows (1 / (d:ℝ)^2) Z
  realize : ∀ J ⊆ C, J.card < k → ∃ S ⊆ masks, S.Nonempty ∧
    kids rows (maskInter S) = kids rows F ∪ J ∧
    (maskInter S \ F).card ≤ (J.card + 1) * B

namespace RootMasks

/-- An almost full mask at a row outside its base pays for the entire
free part of that row. -/
theorem rows_of_small_extra (l : Layer rows d B) (F : Finset Ω)
    (hc : C ⊆ rows \ kids rows F)
    (hgap : ∀ u ∈ rows, ¬u ⊆ F → B ≤ (100*a)*(u \ F).card)
    (hscale : 100*a < k)
    {i Z : Finset Ω} (hsize : k*(Z \ (F ∪ ((cover C \ F) \ i))).card ≤ B)
    {u : Finset Ω} (hu : u ∈ rows) (huz : u ⊆ Z) :
    u ∈ kids rows F ∨ (u ∈ C ∧ u ≠ i) := by
  by_cases hf : u ⊆ F
  · exact Or.inl (mem_filter.mpr ⟨hu,hf⟩)
  right
  by_contra hn
  have hsub : u \ F ⊆ Z \ (F ∪ ((cover C \ F) \ i)) := by
    intro x hx
    obtain ⟨hxu,hxf⟩ := mem_sdiff.mp hx
    refine mem_sdiff.mpr ⟨huz hxu, fun h => ?_⟩
    have h' := (mem_union.mp h).resolve_left hxf
    obtain ⟨hc',hi⟩ := mem_sdiff.mp h'
    obtain ⟨v,hv,hxv⟩ := mem_biUnion.mp (mem_sdiff.mp hc').1
    have huv : u = v := by
      by_contra hne
      exact disjoint_left.mp (l.disj u hu v (mem_sdiff.mp (hc hv)).1 hne) hxu hxv
    exact hn ⟨huv.symm ▸ hv, fun he => hi (he ▸ hxu)⟩
  have hle := (Nat.mul_le_mul_left k (card_le_card hsub)).trans hsize
  have hlt : 0 < (u \ F).card := by
    obtain ⟨x,hx,hxf⟩ := not_subset.mp hf
    exact card_pos.mpr ⟨x,mem_sdiff.mpr ⟨hx,hxf⟩⟩
  exact (Nat.mul_lt_mul_of_pos_right hscale hlt).not_ge (hle.trans (hgap u hu hf))

theorem intersection_rows (l : Layer rows d B) (F : Finset Ω)
    (hc : C ⊆ rows \ kids rows F)
    (hgap : ∀ u ∈ rows, ¬u ⊆ F → B ≤ (100*a)*(u \ F).card)
    (hscale : 100*a < k)
    (Z : Finset Ω → Finset Ω)
    (hinc : ∀ i ∈ C, F ∪ ((cover C \ F) \ i) ⊆ Z i)
    (hsize : ∀ i ∈ C, k*(Z i \ (F ∪ ((cover C \ F) \ i))).card ≤ B)
    (hj : J ⊆ C) (hne : (C \ J).Nonempty) :
    kids rows (maskInter ((C \ J).image Z)) = kids rows F ∪ J := by
  ext u
  constructor
  · intro hu
    obtain ⟨hr,hU⟩ := mem_filter.mp hu
    have hx (i : Finset Ω) (hi : i ∈ C \ J) :=
      rows_of_small_extra l F hc hgap hscale (hsize i (mem_sdiff.mp hi).1)
        hr (subset_maskInter.mp hU (Z i) (mem_image_of_mem Z hi))
    by_cases hf : u ∈ kids rows F
    · exact mem_union_left _ hf
    obtain ⟨i,hi⟩ := hne
    have hC := ((hx i hi).resolve_left hf).1
    apply mem_union_right
    by_contra hnot
    exact ((hx u (mem_sdiff.mpr ⟨hC,hnot⟩)).resolve_left hf).2 rfl
  · intro hu
    rcases mem_union.mp hu with hf | hj'
    · refine mem_filter.mpr ⟨(mem_filter.mp hf).1, subset_maskInter.mpr ?_⟩
      intro M hM x hx
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hM
      exact hinc i (mem_sdiff.mp hi).1 (mem_union_left _ ((mem_filter.mp hf).2 hx))
    have hrow := (mem_sdiff.mp (hc (hj hj'))).1
    refine mem_filter.mpr ⟨hrow, subset_maskInter.mpr ?_⟩
    intro M hM x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hM
    obtain ⟨hic,hij⟩ := mem_sdiff.mp hi
    apply hinc i hic
    by_cases hf : x ∈ F
    · exact mem_union_left _ hf
    have hui : u ≠ i := fun h => hij (h ▸ hj')
    have hxi : x ∉ i :=
      disjoint_left.mp (l.disj u hrow i (mem_sdiff.mp (hc hic)).1 hui) hx
    exact mem_union_right _ (mem_sdiff.mpr
      ⟨mem_sdiff.mpr ⟨subset_cover_of_mem (hj hj') hx, hf⟩,hxi⟩)

theorem intersection_card (l : Layer rows d B) (F : Finset Ω)
    (hc : C ⊆ rows \ kids rows F) (hcount : C.card = k) (hk : 0 < k)
    (Z : Finset Ω → Finset Ω)
    (hsize : ∀ i ∈ C, k*(Z i \ (F ∪ ((cover C \ F) \ i))).card ≤ B)
    (hj : J ⊆ C) (hne : (C \ J).Nonempty) :
    (maskInter ((C \ J).image Z) \ F).card ≤ (J.card + 1) * B := by
  let E (i : Finset Ω) := Z i \ (F ∪ ((cover C \ F) \ i))
  have he : (C.biUnion E).card ≤ B := by
    apply Nat.le_of_mul_le_mul_left _ hk
    calc
      _ ≤ k * ∑ i ∈ C, (E i).card := Nat.mul_le_mul_left _ card_biUnion_le
      _ ≤ ∑ _i ∈ C, B := by rw [mul_sum]; exact sum_le_sum hsize
      _ = _ := by rw [sum_const, smul_eq_mul, hcount]
  have hjc : (cover J).card ≤ J.card * B :=
    card_biUnion_le_card_mul J id B (fun j h =>
      (l.width j (mem_sdiff.mp (hc (hj h))).1).le)
  have hs : maskInter ((C \ J).image Z) \ F ⊆ cover J ∪ C.biUnion E := by
    intro x hx
    obtain ⟨hm,hf⟩ := mem_sdiff.mp hx
    by_cases hJ : x ∈ cover J
    · exact mem_union_left _ hJ
    apply mem_union_right
    have hw : ∃ i ∈ C \ J, x ∉ (cover C \ F) \ i := by
      by_cases hcf : x ∈ cover C \ F
      · obtain ⟨i,hi,hxi⟩ := mem_biUnion.mp (mem_sdiff.mp hcf).1
        have hn : i ∉ J := fun h => hJ (subset_cover_of_mem h hxi)
        exact ⟨i,mem_sdiff.mpr ⟨hi,hn⟩,fun h => (mem_sdiff.mp h).2 hxi⟩
      obtain ⟨i,hi⟩ := hne
      exact ⟨i,hi,fun h => hcf (mem_sdiff.mp h).1⟩
    obtain ⟨i,hi,hi'⟩ := hw
    have hxZ := mem_maskInter.mp hm (Z i) (mem_image_of_mem Z hi)
    exact mem_biUnion.mpr ⟨i,(mem_sdiff.mp hi).1,mem_sdiff.mpr
      ⟨hxZ,fun h => hi' ((mem_union.mp h).resolve_left hf)⟩⟩
  rw [Nat.add_mul, Nat.one_mul]
  exact (card_le_card hs).trans ((card_union_le _ _).trans (Nat.add_le_add hjc he))

theorem family (l : Layer rows d B) (F : Finset Ω)
    (hc : C ⊆ rows \ kids rows F) (hcount : C.card = k)
    (hgap : ∀ u ∈ rows, ¬u ⊆ F → B ≤ (100*a)*(u \ F).card)
    (hscale : 100*a < k) (f : Rank Ω)
    (hmask : ∀ i ∈ C, ∃ Z, F ∪ ((cover C \ F) \ i) ⊆ Z ∧
      Good f rows (1/(d:ℝ)^2) Z ∧ k*(Z \ (F ∪ ((cover C \ F) \ i))).card ≤ B) :
    ∃ masks, RootFamily f rows F C masks d k B := by
  choose! Z hinc hgood hsize using hmask
  refine ⟨C.image Z, ?_, ?_, ?_⟩
  · have hkd := (card_le_card (hc.trans sdiff_subset)).trans_eq l.count
    exact card_image_le.trans (hkd.trans (by nlinarith))
  · intro M hm
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hm
    exact hgood _ hi
  · intro J hj hjk
    have hne : (C \ J).Nonempty := by
      apply card_pos.mp
      rw [card_sdiff_of_subset hj, hcount]
      omega
    exact ⟨(C \ J).image Z, image_mono _ sdiff_subset, hne.image _,
      intersection_rows l F hc hgap hscale Z hinc hsize hj hne,
      intersection_card l F hc hcount (by omega) Z hsize hj hne⟩

end RootMasks
end Six

