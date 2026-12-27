module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Group.Pi.Basic
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-! Two disjoint pivot arrays with all cross differences distinct up to sign. -/

@[expose] public section

open Finset

namespace Six.Direction

variable {E : ℕ}

def Separated (L R : Finset (Fin E → ℝ)) : Prop :=
  Disjoint L R ∧
  ∀ x ∈ L, ∀ y ∈ R, ∀ u ∈ L, ∀ v ∈ R,
    y - x = v - u ∨ y - x = u - v → x = u ∧ y = v

private noncomputable def half (a b : Fin E → ℝ) : Fin E → ℝ := fun i => (a i + b i) / 2

private theorem expand {X L R : Finset (Fin E → ℝ)}
    (hR : R ⊆ X) (hs : Separated L R)
    (hsize : #L + #R + #L * #L + #L * #L * #R + #L * #L * #R < #X) :
    ∃ R' ⊆ X, #R' = #R + 1 ∧ Separated L R' := by
  classical
  let M := (L ×ˢ L).image fun p => half p.1 p.2
  let A := ((L ×ˢ L) ×ˢ R).image fun p => (p.1.1 + p.2 - p.1.2)
  let B := ((L ×ˢ L) ×ˢ R).image fun p => (p.1.1 + p.1.2 - p.2)
  let Bad := L ∪ R ∪ M ∪ A ∪ B
  have hM : #M ≤ #L * #L := card_image_le.trans_eq (card_product ..)
  have hA : #A ≤ #L * #L * #R := card_image_le.trans_eq (by rw [card_product,card_product])
  have hB : #B ≤ #L * #L * #R := card_image_le.trans_eq (by rw [card_product,card_product])
  have hb : #Bad < #X := by
    exact lt_of_le_of_lt ((card_union_le _ _).trans (Nat.add_le_add
      ((card_union_le _ _).trans (Nat.add_le_add
        ((card_union_le _ _).trans (Nat.add_le_add (card_union_le _ _) hM)) hA)) hB)) hsize
  obtain ⟨z,hz,hbad⟩ := exists_mem_notMem_of_card_lt_card hb
  simp only [Bad, mem_union, not_or] at hbad
  obtain ⟨⟨⟨⟨hzL,hzR⟩,hzM⟩,hzA⟩,hzB⟩ := hbad
  have fresh : ∀ x ∈ L, ∀ u ∈ L, ∀ y ∈ R, ¬ (z - x = y - u ∨ z - x = u - y) := by
    intro x hx u hu y hy h
    have hp : ((x,u),y) ∈ ((L ×ˢ L) ×ˢ R) :=
      mem_product.mpr ⟨mem_product.mpr ⟨hx,hu⟩,hy⟩
    rcases h with h | h
    · apply hzA
      refine mem_image.mpr ⟨((x,u),y),hp,?_⟩
      change x + y - u = z
      funext i
      have hi := congrFun h i
      simp only [Pi.sub_apply,Pi.add_apply] at hi ⊢
      linarith
    · apply hzB
      refine mem_image.mpr ⟨((x,u),y),hp,?_⟩
      change x + u - y = z
      funext i
      have hi := congrFun h i
      simp only [Pi.sub_apply,Pi.add_apply] at hi ⊢
      linarith
  refine ⟨insert z R, insert_subset hz hR, card_insert_of_notMem hzR, ?_, ?_⟩
  · exact disjoint_insert_right.mpr ⟨hzL,hs.1⟩
  intro x hx y hy u hu v hv h
  rcases mem_insert.mp hy with rfl | hy0
  · rcases mem_insert.mp hv with rfl | hv0
    · rcases h with h | h
      · exact ⟨sub_right_inj.mp h,rfl⟩
      · exfalso
        apply hzM
        refine mem_image.mpr ⟨(x,u),mem_product.mpr ⟨hx,hu⟩,?_⟩
        funext i
        have hi := congrFun h i
        simp only [Pi.sub_apply,half] at hi ⊢
        linarith
    · exact (fresh x hx u hu v hv0 h).elim
  · rcases mem_insert.mp hv with rfl | hv0
    · exfalso
      apply fresh u hu x hx y hy0
      rcases h with h | h
      · exact Or.inl h.symm
      · right
        simpa only [neg_sub] using congrArg Neg.neg h.symm
    · exact hs.2 x hx y hy0 u hu v hv0 h

/-- The loss is cubic in the side length, with no dependence on the dimension. -/
theorem exists_separated (X : Finset (Fin E → ℝ)) (t : ℕ)
    (hsize : t + t + t * t + t * t * t + t * t * t < #X) :
    ∃ L ⊆ X, ∃ R ⊆ X, #L = t ∧ #R = t ∧ Separated L R := by
  classical
  obtain ⟨L,hL,hLt⟩ := exists_subset_card_eq (show t ≤ #X by omega)
  have aux : ∀ k ≤ t, ∃ R ⊆ X, #R = k ∧ Separated L R := by
    intro k hk
    induction k with
    | zero =>
      refine ⟨∅,empty_subset _,card_empty,?_⟩
      simp [Separated]
    | succ k ih =>
      obtain ⟨R,hR,hRk,hs⟩ := ih (by omega)
      have hmul := Nat.mul_le_mul_left (t*t) (show k ≤ t by omega)
      obtain ⟨R',hR',hR'k,hsep⟩ := expand hR hs (by rw [hLt,hRk]; omega)
      exact ⟨R',hR',by rw [hR'k,hRk],hsep⟩
  obtain ⟨R,hR,hRt,hs⟩ := aux t le_rfl
  exact ⟨L,hL,R,hR,hLt,hRt,hs⟩

end Six.Direction
