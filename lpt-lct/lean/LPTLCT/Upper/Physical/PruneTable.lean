module

public import LPTLCT.Upper.Physical.Lines

@[expose] public section

noncomputable section

namespace LargeTransversals.Upper.Physical
open SimpleGraph Finset

/-!
## A two-sided pruning inequality

Maximize the value of the retained entries less a fixed charge per
row and column. Removing a single row or column then gives the two
minimum degrees. This also bounds the total loss without an order of
deletion or any rounding assumptions.
-/

namespace Table

variable {V : Type*} [DecidableEq V] [Fintype V] {m : ℕ}

theorem prune_scaled (E : Table V m) (a b c : ℕ) (_pos : 0 < c)
    (cheap : a*(rows E).card + b*(gates E).card < c*E.card) :
    ∃ H ⊆ E, H.Nonempty ∧
      c*E.card ≤ c*H.card + (a*(rows E).card + b*(gates E).card) ∧
      (∀ i ∈ rows H, a ≤ c*(terms H i).card) ∧
      (∀ y ∈ gates H, b ≤ c*(parents H y).card) := by
  let gain (S : Table V m) : ℤ :=
    ((c*S.card : ℕ) : ℤ) - ((a*(rows S).card + b*(gates S).card : ℕ) : ℤ)
  obtain ⟨H,hH,opt⟩ := exists_max_image E.powerset gain
    ⟨E,mem_powerset.mpr (subset_refl _)⟩
  have sub := mem_powerset.mp hH
  have best (S : Table V m) (hs : S ⊆ E) :
      c*S.card + (a*(rows H).card + b*(gates H).card) ≤
        c*H.card + (a*(rows S).card + b*(gates S).card) := by
    have cmp := opt S (mem_powerset.mpr hs)
    unfold gain at cmp
    omega
  have keep : c*E.card ≤ c*H.card + (a*(rows E).card + b*(gates E).card) :=
    (Nat.le_add_right _ _).trans (best E (subset_refl _))
  refine ⟨H,sub,?_,keep,?_,?_⟩
  · by_contra empty
    rw [not_nonempty_iff_eq_empty.mp empty,card_empty,mul_zero,zero_add] at keep
    exact cheap.not_ge keep
  · intro i hi
    let S := H.filter (fun z => z.1 ≠ i)
    have subS : S ⊆ H := filter_subset _ _
    have gone : (terms H i).card + S.card = H.card := by
      rw [terms_card]
      exact card_filter_add_card_filter_not _
    have less : rows S ⊆ (rows H).erase i := by
      intro j hj
      obtain ⟨y,hy⟩ := mem_rows.mp hj
      exact mem_erase.mpr ⟨(mem_filter.mp hy).2,rows_mono subS hj⟩
    have rowsaved : (rows S).card + 1 ≤ (rows H).card := by
      rw [← card_erase_add_one hi]
      exact Nat.add_le_add_right (card_le_card less) _
    have cost := Nat.mul_le_mul_left a rowsaved
    rw [mul_add,mul_one] at cost
    have other := Nat.mul_le_mul_left b (card_le_card (gates_mono subS))
    have compare := best S (subS.trans sub)
    rw [← gone,mul_add] at compare
    omega
  · intro y hy
    let S := H.filter (fun z => z.2 ≠ y)
    have subS : S ⊆ H := filter_subset _ _
    have gone : (parents H y).card + S.card = H.card := by
      rw [parents_card]
      exact card_filter_add_card_filter_not _
    have less : gates S ⊆ (gates H).erase y := by
      intro z hz
      obtain ⟨i,hi⟩ := mem_gates.mp hz
      exact mem_erase.mpr ⟨(mem_filter.mp hi).2,gates_mono subS hz⟩
    have colsaved : (gates S).card + 1 ≤ (gates H).card := by
      rw [← card_erase_add_one hy]
      exact Nat.add_le_add_right (card_le_card less) _
    have cost := Nat.mul_le_mul_left b colsaved
    rw [mul_add,mul_one] at cost
    have other := Nat.mul_le_mul_left a (card_le_card (rows_mono subS))
    have compare := best S (subS.trans sub)
    rw [← gone,mul_add] at compare
    omega

theorem prune (E : Table V m) (a b : ℕ)
    (cheap : a*(rows E).card + b*(gates E).card < E.card) :
    ∃ H ⊆ E, H.Nonempty ∧
      E.card ≤ H.card + (a*(rows E).card + b*(gates E).card) ∧
      (∀ i ∈ rows H, a ≤ (terms H i).card) ∧
      (∀ y ∈ gates H, b ≤ (parents H y).card) := by
  simpa only [one_mul] using
    prune_scaled E a b 1 (by decide) (by simpa only [one_mul] using cheap)

end Table

end LargeTransversals.Upper.Physical

end
