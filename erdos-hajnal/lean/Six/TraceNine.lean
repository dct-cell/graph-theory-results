module

public import Six.GeometryTraceRamsey
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-! The parity improvement from ten to nine in the mixed Ramsey bound. -/

@[expose] public section
namespace Six.Intervals
open SimpleGraph Finset

variable {V : Type} (G : SimpleGraph V)

/-- A triangle-free graph on nine vertices has a stable set of size four. -/
theorem ramsey_nine (X : Finset V) (h : X.card = 9) :
    (∃ A ⊆ X, 3 ≤ A.card ∧ G.IsClique A) ∨
    (∃ A ⊆ X, 4 ≤ A.card ∧ G.IsIndepSet A) := by
  classical
  by_contra hn
  have h22 : RamseyBound G 2 2 2 := step G (by decide) (leftOne G 2) (rightOne G 2)
  have h23 : RamseyBound G 2 3 3 := step G (by decide) (leftOne G 3) h22
  have h32 : RamseyBound G 3 2 3 := step G (by decide) h22 (rightOne G 3)
  have h24 : RamseyBound G 2 4 4 := step G (by decide) (leftOne G 4) h23
  have h33 : RamseyBound G 3 3 6 := step G (by decide) h23 h32
  let H := G.induce (X : Set V)
  have hd (x : ↥X) : H.degree x = 3 := by
    let A := (X.erase x.val).filter (G.Adj x.val)
    let B := (X.erase x.val).filter (fun y => ¬ G.Adj x.val y)
    have ha : A ⊆ X := (filter_subset _ _).trans (erase_subset _ _)
    have hb : B ⊆ X := (filter_subset _ _).trans (erase_subset _ _)
    have hA : A.card < 4 := by
      by_contra! hm
      rcases h24 A hm with ⟨Y,hY,hy,he⟩ | ⟨Y,hY,hy,he⟩
      · have hx : x.val ∉ Y := fun e => (mem_filter.mp (hY e)).2.ne rfl
        refine hn (.inl ⟨insert x.val Y,insert_subset x.property (hY.trans ha),?_,?_⟩)
        · rw [card_insert_of_notMem hx]
          omega
        · rw [coe_insert]
          exact he.insert (fun _ hu _ => (mem_filter.mp (hY hu)).2)
      · exact hn (.inr ⟨Y,hY.trans ha,hy,he⟩)
    have hB : B.card < 6 := by
      by_contra! hm
      rcases h33 B hm with ⟨Y,hY,hy,he⟩ | ⟨Y,hY,hy,he⟩
      · exact hn (.inl ⟨Y,hY.trans hb,hy,he⟩)
      · have hx : x.val ∉ Y := fun e => (mem_erase.mp (mem_filter.mp (hY e)).1).1 rfl
        refine hn (.inr ⟨insert x.val Y,insert_subset x.property (hY.trans hb),?_,?_⟩)
        · rw [card_insert_of_notMem hx]
          omega
        · rw [coe_insert,← isClique_compl]
          exact (G.isClique_compl.mpr he).insert (fun _ hu ne => ⟨ne,(mem_filter.mp (hY hu)).2⟩)
    have ht : A.card + B.card = 8 := by
      unfold A B
      rw [card_filter_add_card_filter_not,card_erase_of_mem x.property,h]
    have eq : (H.neighborFinset x).map (.subtype (· ∈ X)) = A := by
      ext y
      rw [mem_map,mem_filter,mem_erase]
      constructor
      · rintro ⟨z,hz,rfl⟩
        have e : G.Adj x.val z.val := (H.mem_neighborFinset x z).mp hz
        exact ⟨⟨e.ne.symm,z.property⟩,e⟩
      · rintro ⟨⟨_,hy⟩,e⟩
        exact ⟨⟨y,hy⟩,(H.mem_neighborFinset x ⟨y,hy⟩).mpr e,rfl⟩
    rw [← eq,card_map,card_neighborFinset_eq_degree] at hA ht
    omega
  have odd := H.sum_degrees_eq_twice_card_edges
  have hX : Fintype.card (X : Set V) = 9 := (Fintype.card_coe X).trans h
  simp only [hd,sum_const,card_univ,hX,smul_eq_mul] at odd
  omega

end Six.Intervals
