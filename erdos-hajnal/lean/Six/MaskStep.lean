module

public import Six.MaskStepBound
import Mathlib.Tactic.Choose

/-! Simultaneous refinement of entropy masks, leaving a private set of
retractable children at every active mask-parent pair. -/

@[expose] public section
namespace Six
open Finset MaskStep

/-- Advance one level while preserving the containment pattern of the old level. -/
theorem updateMasks {Ω : Type} [DecidableEq Ω] [Fintype Ω] (f : Rank Ω)
    {P C masks : Pattern Ω} {n w W c : ℕ}
    (hn : 100 ≤ n) (hc : 8*c ≤ n^5) (lp : Layer P n W)
    (lc : Layer C (n^20) w) (sp : Splits P C (n^19))
    (hm : masks.card ≤ n^2) (hg : ∀ Z ∈ masks, Good f P (1/(n:ℝ)^2) Z) :
    Nonempty (MaskUpdate f P C masks n c) := by
  obtain ⟨Y, hy, hyc, hex⟩ := pickSlots f hn hc lp lc sp hm hg
  have hChoice : ∀ Z u : Node Ω, ∃ K : Pattern Ω, Z ∈ masks → u ∈ P → ¬ u ⊆ Z →
      K ⊆ kids C u ∩ Y ∧ K.card = c ∧
      ∀ v ∈ K, (w:ℝ)/(4*(n:ℝ)^4) ≤ f.cond v (Z ∪ (cover Y \ v)) := by
    intro Z u
    by_cases h : Z ∈ masks ∧ u ∈ P ∧ ¬ u ⊆ Z
    · obtain ⟨K,hK⟩ := hex Z h.1 u h.2.1 h.2.2
      exact ⟨K,fun _ _ _ => hK⟩
    · exact ⟨∅,fun hz hu hns => (h ⟨hz,hu,hns⟩).elim⟩
  choose ctrl hctrl using hChoice
  choose complete subs good cost using
    fill f lc (1 / ((n^20 : ℕ) : ℝ)^2) (by positivity)
  let star (Z : Node Ω) := complete (Z ∪ cover Y)
  let discard (Z v : Node Ω) := complete (Z ∪ (cover Y \ v))
  let fresh := masks.biUnion fun Z => insert (star Z) (Y.image (discard Z))
  have hs (Z : Node Ω) (hz : Z ∈ masks) : MaskLift f P C n Z (star Z) :=
    make_lift hn lp lc (hg Z hz) Y hy hyc (Subset.refl _) (subs _) (good _) (cost _)
  have hd (Z : Node Ω) (hz : Z ∈ masks) (v : Node Ω) : MaskLift f P C n Z (discard Z v) :=
    make_lift hn lp lc (hg Z hz) Y hy hyc (sdiff_subset (t := v)) (subs _) (good _) (cost _)
  refine ⟨{
    fresh := fresh
    slots := Y
    ctrl := ctrl
    star := star
    omitMask := discard
    count := next_card star discard hn hm ((card_le_card hy).trans_eq lc.count)
    slots_sub := hy
    slots_count := hyc
    ctrl_sub := fun Z hz u hu hns => (hctrl Z u hz hu hns).1
    ctrl_count := fun Z hz u hu hns => (hctrl Z u hz hu hns).2.1
    fresh_good := ?_
    star_mem := fun Z hz => mem_biUnion.mpr ⟨Z, hz, mem_insert_self _ _⟩
    star_lift := hs
    star_all := ?_
    omit_mem := fun Z hz v hv => mem_biUnion.mpr ⟨Z, hz, mem_insert_of_mem (mem_image_of_mem _ hv)⟩
    omit_lift := fun Z hz v _ => hd Z hz v
    omit_other := ?_
    omit_self := ?_
  }⟩
  · intro T ht
    obtain ⟨Z,hz,hT⟩ := mem_biUnion.mp ht
    rcases mem_insert.mp hT with rfl | hT
    · exact (hs Z hz).good
    · obtain ⟨v,_,rfl⟩ := mem_image.mp hT
      exact (hd Z hz v).good
  · intro Z _ v hv i hi
    exact subs _ (mem_union_right _ (mem_biUnion.mpr ⟨v,hv,hi⟩))
  · intro Z _ v hv v' hv' hne i hi
    have hnot := disjoint_left.mp (lc.disj v' (hy hv') v (hy hv) hne) hi
    exact subs _ (mem_union_right _ (mem_sdiff.mpr ⟨mem_biUnion.mpr ⟨v',hv',hi⟩,hnot⟩))
  · intro Z hz u hu hns v hv hsub
    have h₁ := (hctrl Z u hz hu hns).2.2 v hv
    have h₂ := f.cond_mono hsub (Z ∪ (cover Y \ v))
    exact (not_le_of_gt (omit_cost hn lc)) (h₁.trans (h₂.trans (cost _)))

end Six

