module

public import Six.PrismDefs

/-! The elementary recursion for two-colour Ramsey bounds. -/

@[expose] public section
namespace Six.Intervals
open SimpleGraph Finset

variable {V : Type} (G : SimpleGraph V)

def RamseyBound (a b n : ℕ) : Prop :=
  ∀ X : Finset V, n ≤ X.card →
    (∃ Y ⊆ X, a ≤ Y.card ∧ G.IsClique Y) ∨ (∃ Y ⊆ X, b ≤ Y.card ∧ G.IsIndepSet Y)

theorem leftOne (b : ℕ) : RamseyBound G 1 b 1 := by
  intro X hn
  obtain ⟨x,hx⟩ := card_pos.mp hn
  exact .inl ⟨{x},singleton_subset_iff.mpr hx,le_of_eq (card_singleton _).symm,
    by simp⟩

theorem rightOne (a : ℕ) : RamseyBound G a 1 1 := by
  intro X hn
  obtain ⟨x,hx⟩ := card_pos.mp hn
  exact .inr ⟨{x},singleton_subset_iff.mpr hx,le_of_eq (card_singleton _).symm,
    by simp [isIndepSet_iff]⟩

theorem step {a b m n : ℕ} (hm : 0 < m)
    (h : RamseyBound G a (b+1) m) (h' : RamseyBound G (a+1) b n) :
    RamseyBound G (a+1) (b+1) (m+n) := by
  classical
  intro X hX
  obtain ⟨x,hx⟩ := card_pos.mp (by omega : 0 < X.card)
  let A := (X.erase x).filter (G.Adj x)
  let B := (X.erase x).filter (fun y => ¬ G.Adj x y)
  have ha : A ⊆ X := (filter_subset _ _).trans (erase_subset _ _)
  have hb : B ⊆ X := (filter_subset _ _).trans (erase_subset _ _)
  have hsum : A.card + B.card = X.card - 1 := by
    unfold A B
    rw [card_filter_add_card_filter_not, card_erase_of_mem hx]
  by_cases hc : m ≤ A.card
  · rcases h A hc with ⟨Y,hY,hy,he⟩ | ⟨Y,hY,hy,he⟩
    · have hn : x ∉ Y := fun hxy => (mem_erase.mp (mem_filter.mp (hY hxy)).1).1 rfl
      refine .inl ⟨insert x Y,insert_subset hx (hY.trans ha),?_,?_⟩
      · rw [card_insert_of_notMem hn]
        omega
      · rw [coe_insert]
        exact he.insert (fun _ hu _ => (mem_filter.mp (hY hu)).2)
    · exact .inr ⟨Y,hY.trans ha,hy,he⟩
  · rcases h' B (by omega) with ⟨Y,hY,hy,he⟩ | ⟨Y,hY,hy,he⟩
    · exact .inl ⟨Y,hY.trans hb,hy,he⟩
    · have hn : x ∉ Y := fun hxy => (mem_erase.mp (mem_filter.mp (hY hxy)).1).1 rfl
      refine .inr ⟨insert x Y,insert_subset hx (hY.trans hb),?_,?_⟩
      · rw [card_insert_of_notMem hn]
        omega
      · rw [coe_insert,← isClique_compl]
        exact ((G.isClique_compl).mpr he).insert (fun _ hu hne => ⟨hne,(mem_filter.mp (hY hu)).2⟩)

end Six.Intervals
