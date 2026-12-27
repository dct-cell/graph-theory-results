module

public import Six.NoHitsLabels
public import Six.RootMasksFamily
public import Six.MaskTowerDefs
public import Six.CleanHits
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! The initial and final mask volume bounds add to the affordable-pattern budget. -/

@[expose] public section
namespace Six.HitLabels
open Finset

variable {Ω : Type} [DecidableEq Ω] {L A F : Node Ω} {j h B : ℕ}

theorem affordable_size (h₁ : (A \ F).card ≤ (j+1)*B)
    (h₂ : (L \ A).card ≤ B) (hj : j < 2*h) :
    (L \ F).card ≤ (2*h+1)*B := by
  have hs : L \ F ⊆ (L \ A) ∪ (A \ F) := by
    intro x hx
    obtain ⟨hl,hf⟩ := mem_sdiff.mp hx
    by_cases ha : x ∈ A
    · exact mem_union_right _ (mem_sdiff.mpr ⟨ha,hf⟩)
    · exact mem_union_left _ (mem_sdiff.mpr ⟨hl,ha⟩)
  calc
    _ ≤ (L \ A).card + (A \ F).card := (card_le_card hs).trans (card_union_le _ _)
    _ ≤ B + (j+1)*B := Nat.add_le_add h₂ h₁
    _ = (j+2)*B := by ring
    _ ≤ _ := Nat.mul_le_mul_right B (by omega)

variable [Fintype Ω] {ε : ℝ} (p : Outer ε) (T : Tree Ω p.d p.R)
  {f : Rank Ω} {C first last : Pattern Ω} {dec : Decoder Ω} {t : ℕ}
  {target : Pattern Ω → Pattern Ω → Node Ω}

theorem realize
    (hc : C ⊆ T.layer 0 \ kids (T.layer 0) F)
    (hroot : RootFamily f (T.layer 0) F C first p.d p.k (wt p.d p.R 0))
    (htower : MaskTower T f p.h t dec first last)
    (ht₀ : 1 ≤ t) (ht : t ≤ p.R) (hj : j < 2*p.h)
    (he : (kids (T.layer 0) F).card + j = t * p.h)
    (htar : ∀ P L, (P,L) ∈ affordablePairs T p.h p.B dec F → target P L ∈ T.pos p.h P \ L) :
    ∀ P ∈ labels (kids (T.layer 0) F) C j, P.card = t * p.h ∧
      ∃ L, (P,L) ∈ affordablePairs T p.h p.B dec F ∧
      target P L ∈ insert univ (T.layer t) ∧
      ∃ Z ∈ last, cover L ⊆ Z ∧ ¬ target P L ⊆ Z := by
  intro P hP
  obtain ⟨J,hJ,hJc,rfl⟩ := mem_labels.mp hP
  have hfix : kids (T.layer 0) F ⊆ T.layer 0 := filter_subset _ _
  obtain ⟨hcard, hlegal, hheight, hne⟩ := legal p T hfix hc ht₀ ht he hJ hJc
  have hJk : J.card < p.k := by have := p.h_small; omega
  obtain ⟨S,hS,hSn,hreq,hcover⟩ := hroot.realize J hJ hJk
  obtain ⟨L, hvalid, hvol, hwit⟩ := htower.realize S _ hS hSn hreq hlegal hheight hne
  let P' := kids (T.layer 0) F ∪ J
  have hpair : (P',L) ∈ affordablePairs T p.h p.B dec F := by
    apply mem_affordablePairs.mpr
    refine ⟨hvalid, ?_⟩
    rw [p.B_eq]
    rw [hJc] at hcover
    exact affordable_size hcover hvol hj
  have hactive := htar P' L hpair
  refine ⟨hcard,L,hpair,?_,hwit _ hactive⟩
  have hpos := (mem_sdiff.mp hactive).1
  unfold Tree.pos at hpos
  change heightOf p.h P' = t at hheight
  rwa [hheight] at hpos

end Six.HitLabels

