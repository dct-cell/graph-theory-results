module

public import Six.RootMasks
public import Six.EntropyClean
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Root row blocks

This file converts a numerical bound on the number of fully fixed rows
into the family of disjoint free-leaf blocks used by the two-order lemma.
-/

@[expose] public section
open Finset

namespace Six

variable {Ω α : Type} [DecidableEq Ω] [Fintype Ω]
variable {d B k t a : ℕ} {rows : Pattern Ω} {F : Finset Ω}

/-- A completed row consists of fixed leaves, so there are at most three
times the sample exponent many completed rows. -/
theorem CleanWords.rows_card [Fintype α] [DecidableEq α]
    {W W₀ : Finset (Ω → α)} (hc : CleanWords W W₀ rows F a B)
    (l : Layer rows d B) : (kids rows F).card ≤ 3 * a := by
  have h := EntropyClean.bonus_le l F
  unfold EntropyClean.bonus at h
  apply Nat.le_of_mul_le_mul_right _ l.pos
  have ht := hc.fixed_card
  omega

namespace RootMasks

theorem cover_diff_disjoint (l : Layer rows d B)
    {C D : Pattern Ω} (hc : C ⊆ rows) (hd : D ⊆ rows) (h : Disjoint C D)
    (F : Finset Ω) : Disjoint (cover C \ F) (cover D \ F) := by
  refine disjoint_left.mpr fun i hi hi' => ?_
  obtain ⟨u,hu,hiu⟩ := mem_biUnion.mp (mem_sdiff.mp hi).1
  obtain ⟨v,hv,hiv⟩ := mem_biUnion.mp (mem_sdiff.mp hi').1
  have hne : u ≠ v := by rintro rfl; exact disjoint_left.mp h hu hv
  exact disjoint_left.mp (l.disj u (hc hu) v (hd hv) hne) hiu hiv

omit [Fintype Ω] in
theorem cover_diff_nonempty {C : Pattern Ω} (hc : C ⊆ rows \ kids rows F)
    (hne : C.Nonempty) : (cover C \ F).Nonempty := by
  obtain ⟨u,hu⟩ := hne
  obtain ⟨hr,hk⟩ := mem_sdiff.mp (hc hu)
  have hn : ¬u ⊆ F := fun h => hk (mem_filter.mpr ⟨hr,h⟩)
  obtain ⟨i,hi,hf⟩ := not_subset.mp hn
  exact ⟨i,mem_sdiff.mpr ⟨mem_biUnion.mpr ⟨u,hu,hi⟩,hf⟩⟩

theorem pack (l : Layer rows d B) (hk : 0 < k) (t : ℕ)
    (s : Pattern Ω) (hs : s ⊆ rows \ kids rows F) (hspace : t * k ≤ s.card) :
    ∃ blocks : Pattern Ω, blocks.card = t ∧
      (∀ A ∈ blocks, ∀ A' ∈ blocks, A ≠ A' → Disjoint A A') ∧
      (∀ A ∈ blocks, ∃ C ⊆ s, C.card = k ∧ A = cover C \ F) := by
  induction t generalizing s with
  | zero => exact ⟨∅, by simp⟩
  | succ t ih =>
    rw [Nat.succ_mul] at hspace
    obtain ⟨C,hC,hkC⟩ := exists_subset_card_eq (show k ≤ s.card by omega)
    have hs' : s \ C ⊆ s := sdiff_subset
    obtain ⟨blocks,hcnt,hdis,hrep⟩ := ih (s \ C) (hs'.trans hs) (by
      rw [card_sdiff_of_subset hC, hkC]
      omega)
    let A := cover C \ F
    have hA : A.Nonempty := cover_diff_nonempty (hC.trans hs) (card_pos.mp
      (by rw [hkC]; exact hk))
    have hrows : s ⊆ rows := hs.trans sdiff_subset
    have hall (U : Finset Ω) (hu : U ∈ blocks) : Disjoint A U := by
      obtain ⟨D,hD,_,rfl⟩ := hrep U hu
      apply cover_diff_disjoint l (hC.trans hrows) (hD.trans (hs'.trans hrows))
      exact disjoint_left.mpr fun _ hi hi' => (mem_sdiff.mp (hD hi')).2 hi
    have hfresh : A ∉ blocks := by
      intro he
      obtain ⟨x,hx⟩ := hA
      exact disjoint_left.mp (hall A he) hx hx
    refine ⟨insert A blocks, by rw [card_insert_of_notMem hfresh, hcnt], ?_, ?_⟩
    · intro U hu V hv hne
      rcases mem_insert.mp hu with rfl | hu
      · exact hall _ ((mem_insert.mp hv).resolve_left hne.symm)
      rcases mem_insert.mp hv with rfl | hv
      · exact (hall _ hu).symm
      exact hdis _ hu _ hv hne
    · intro U hu
      rcases mem_insert.mp hu with rfl | hu
      · exact ⟨C,hC,hkC,rfl⟩
      obtain ⟨D,hD,hkD,he⟩ := hrep U hu
      exact ⟨D,hD.trans hs',hkD,he⟩

end RootMasks

/-- Choose a row block and control both orders of reading the other blocks. -/
theorem selectRootRows (f : Rank Ω) (l : Layer rows d B) (F : Finset Ω)
    (hk : 0 < k) (ht : 0 < t) (hspace : t * k + (kids rows F).card ≤ d) :
    ∃ C ⊆ rows \ kids rows F, C.card = k ∧
      ∃ L R : Finset Ω, univ ⊆ (cover C \ F) ∪ L ∪ R ∧
        RootMasks.deficit f (cover C \ F) L R * t ≤
          2 * (Fintype.card Ω - f univ) := by
  have hs : kids rows F ⊆ rows := filter_subset _ _
  have h : t * k ≤ (rows \ kids rows F).card := by
    rw [card_sdiff_of_subset hs, l.count]
    omega
  obtain ⟨blocks,hcnt,hdis,hrep⟩ := RootMasks.pack l hk t (rows \ kids rows F) Subset.rfl h
  have hb : blocks.Nonempty := card_pos.mp (by rw [hcnt]; exact ht)
  obtain ⟨A,ha,L,R,hcov,hbnd⟩ := selectRootBlock f blocks hb hdis
  obtain ⟨C,hC,hkC,rfl⟩ := hrep A ha
  rw [hcnt] at hbnd
  exact ⟨C,hC,hkC,L,R,hcov,hbnd⟩

end Six

