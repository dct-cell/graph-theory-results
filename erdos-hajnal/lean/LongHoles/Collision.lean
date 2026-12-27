module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Tactic.Choose

/-!
# Representatives for code classes

For each index and each realised code, take any vertex of that code as its
representative. Every incorrect prediction by a representative is a neighbour
of that representative. A union bound therefore gives many vertices correctly
predicted at every index whenever the maximum degree is small.
-/

@[expose] public section

namespace LongHoles.Collision

open Finset

variable {V ι κ β : Type*} {C U : ι → Type*} [∀ i, DecidableEq (C i)]
  {G : SimpleGraph V} [DecidableRel G.Adj] {W₀ W : Finset V} {I : Finset ι}
  {K D M : ℕ}

/-- Only realised codes need representatives. -/
def Represents (W₀ : Finset V) (I : Finset ι) (code : ∀ i, V → C i)
    (rep : ∀ i, C i → V) : Prop :=
  ∀ i ∈ I, ∀ c ∈ W₀.image (code i), rep i c ∈ W₀ ∧ code i (rep i c) = c

/-- The simultaneous prediction bound. The index type, codes and outputs need
no global finiteness assumptions. In particular, different indices can have
different alphabets of codes and outputs. -/
theorem exists_correct (code : ∀ i, V → C i) (value : ∀ i, V → U i)
    (hw : W₀.Nonempty) (hsub : W₀ ⊆ W)
    (hc : ∀ i ∈ I, #(W₀.image (code i)) ≤ K)
    (hd : ∀ x ∈ W, #{y ∈ W | G.Adj x y} ≤ D)
    (he : ∀ i ∈ I, ∀ x ∈ W₀, ∀ y ∈ W₀,
      code i x = code i y → value i x ≠ value i y → G.Adj x y) :
    ∃ rep : ∀ i, C i → V, Represents W₀ I code rep ∧
      ∃ good ⊆ W₀, #W₀ ≤ #good + #I * K * D ∧
        ∀ x ∈ good, ∀ i ∈ I, value i x = value i (rep i (code i x)) := by
  classical
  obtain ⟨x₀, hx₀⟩ := hw
  have hsel : ∀ i, ∀ c : C i, ∃ x ∈ W₀, c ∈ W₀.image (code i) → code i x = c := by
    intro i c
    by_cases h : c ∈ W₀.image (code i)
    · obtain ⟨x, hx, hxc⟩ := mem_image.mp h
      exact ⟨x, hx, fun _ => hxc⟩
    · exact ⟨x₀, hx₀, fun hh => (h hh).elim⟩
  choose rep hr hcode using hsel
  refine ⟨rep, fun i _ c h => ⟨hr i c, hcode i c h⟩, ?_⟩
  let star (i : ι) (c : C i) := W.filter (G.Adj (rep i c))
  let misses (i : ι) := (W₀.image (code i)).biUnion (star i)
  have hmiss (i : ι) (hi : i ∈ I) : #(misses i) ≤ K * D := by
    exact (card_biUnion_le_card_mul _ (star i) D (fun c _ => hd _ (hsub (hr i c)))).trans
      (Nat.mul_le_mul_right D (hc i hi))
  let bad := I.biUnion misses
  have hb : #bad ≤ #I * K * D := by
    rw [Nat.mul_assoc]
    exact card_biUnion_le_card_mul I misses _ hmiss
  refine ⟨W₀ \ bad, sdiff_subset, ?_, ?_⟩
  · have h := card_le_card (show W₀ ⊆ (W₀ \ bad) ∪ bad from by
      intro x hx
      by_cases hxb : x ∈ bad
      · exact mem_union_right _ hxb
      · exact mem_union_left _ (mem_sdiff.mpr ⟨hx, hxb⟩))
    exact h.trans ((card_union_le _ _).trans (Nat.add_le_add_left hb _))
  · intro x hx i hi
    obtain ⟨hx₀', hx'⟩ := mem_sdiff.mp hx
    by_contra h
    have hm := mem_image_of_mem (code i) hx₀'
    have ha := he i hi _ (hr i (code i x)) _ hx₀' (hcode i _ hm) (Ne.symm h)
    exact hx' (mem_biUnion.mpr ⟨i, hi, mem_biUnion.mpr
      ⟨code i x, hm, mem_filter.mpr ⟨hsub hx₀', ha⟩⟩⟩)

/-- A pigeonhole bound with a witness set of candidates for the selected column.
Keeping that witness explicit lets one apply a uniform list estimate directly. -/
theorem column_hits {R : Finset κ} (hit : ι → κ → Prop)
    (hn : #R * M < #I) (hh : ∀ i ∈ I, ∃ j ∈ R, hit i j) :
    ∃ j ∈ R, ∃ t ⊆ I, M ≤ #t ∧ ∀ i ∈ t, hit i j := by
  classical
  let S (j : κ) := I.filter (fun i => hit i j)
  have hs : I ⊆ R.biUnion S := by
    intro i hi
    obtain ⟨j, hj, hij⟩ := hh i hi
    exact mem_biUnion.mpr ⟨j, hj, mem_filter.mpr ⟨hi, hij⟩⟩
  have h : ∃ j ∈ R, M < #(S j) := by
    by_contra h
    have hb : ∀ j ∈ R, #(S j) ≤ M :=
      fun j hj => le_of_not_gt fun hj' => h ⟨j, hj, hj'⟩
    exact hn.not_ge ((card_le_card hs).trans (card_biUnion_le_card_mul _ _ _ hb))
  obtain ⟨j, hj, hj'⟩ := h
  exact ⟨j, hj, S j, filter_subset _ _, hj'.le, fun _ h' => (mem_filter.mp h').2⟩

/-- Each word correctly predicted at every candidate has a column with
many hits in every block. The column may depend on both word and block. -/
theorem block_hits {R : Finset κ} {blocks : Finset β}
    (cand : β → Finset ι) (hit : V → ι → κ → Prop)
    (hsub : ∀ A ∈ blocks, cand A ⊆ I)
    (hn : ∀ A ∈ blocks, #R * M < #(cand A))
    (hh : ∀ x ∈ W₀, ∀ i ∈ I, ∃ j ∈ R, hit x i j) :
    ∀ x ∈ W₀, ∀ A ∈ blocks, ∃ j ∈ R, ∃ t ⊆ cand A,
      M ≤ #t ∧ ∀ i ∈ t, hit x i j := by
  intro x hx A hA
  exact column_hits (hit x) (hn A hA) fun i hi => hh x hx i (hsub A hA hi)

end LongHoles.Collision

