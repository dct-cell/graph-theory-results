module

public import Six.PrismTree
public import Six.PrismClique
public import Mathlib.Data.Fintype.EquivFin

namespace Six.Tree
open Finset SimpleGraph

variable {Ω V α C : Type} [DecidableEq Ω] [Fintype Ω] [DecidableEq α]
  {d R j : ℕ} (T : Tree Ω d R) {x y z : Ω → α}

/-- Convert the elementary no-mixing test to the comparison used by prismGeometry. -/
public theorem compare_of_noMix
    (hm : ∀ u ∈ T.layer j \ T.agreeAt j x y, ∀ v ∈ T.layer j \ T.agreeAt j x y,
       u ≠ v → (∀ a ∈ u, z a = x a) → (∀ a ∈ v, z a = y a) → False) :
    T.agreeAt j z x ⊆ T.agreeAt j z y ∨ T.agreeAt j z y ⊆ T.agreeAt j z x := by
  by_cases h₁ : T.agreeAt j z x ⊆ T.agreeAt j z y
  · exact .inl h₁
  right
  by_contra h₂
  obtain ⟨u,hu,hu'⟩ := Finset.not_subset.mp h₁
  obtain ⟨v,hv,hv'⟩ := Finset.not_subset.mp h₂
  have ha : u ∉ T.agreeAt j x y := by
    intro hxy
    apply hu'
    rw [T.agreeAt_symm j z x] at hu
    exact T.agreeAt_trans hu hxy
  have hb : v ∉ T.agreeAt j x y := by
    intro hxy
    apply hv'
    rw [T.agreeAt_symm j z y] at hv
    rw [T.agreeAt_symm j x y] at hxy
    exact T.agreeAt_trans hv hxy
  exact hm u (mem_sdiff.mpr ⟨(T.mem_agreeAt.mp hu).1,ha⟩)
    v (mem_sdiff.mpr ⟨(T.mem_agreeAt.mp hv).1,hb⟩)
    (fun he => hu' (he.symm ▸ hv)) (T.mem_agreeAt.mp hu).2 (T.mem_agreeAt.mp hv).2

public theorem Legal.strict_height {T : Tree Ω d R} {h : ℕ} {P Q : Pattern Ω}
    (hp : T.Legal h P) (hq : T.Legal h Q) (hs : P ⊂ Q) : heightOf h P < heightOf h Q := by
  have hlt := Finset.card_lt_card hs
  rw [hp.2.2.2,hq.2.2.2] at hlt
  exact lt_of_not_ge (fun hle => hlt.not_ge (Nat.mul_le_mul_right _ hle))

/-- The tree rank and a proper marker on each fixed outer label provide
the clique bound without any assumptions on unrelated colours. -/
public noncomputable def prismRank [Fintype C] [Nonempty C] (h : ℕ) (word : V → Ω → α)
    (G : SimpleGraph V)
    (hv : ∀ {x y}, G.Adj x y → T.Legal h ((T.tags h word).P x y))
    (color : Pattern Ω → V → C)
    (hc : ∀ {x y}, G.Adj x y →
      color ((T.tags h word).P x y) x ≠ color ((T.tags h word).P x y) y) :
    PrismRank G (T.tags h word) (Fintype.card C) R where
  rank := heightOf h
  pos := Fintype.card_pos
  valid e := ⟨(hv e).2.1,(hv e).2.2.1⟩
  strict e e' hs := (hv e).strict_height (hv e') hs
  color P v := Fintype.equivFin C (color P v)
  change e := (Fintype.equivFin C).injective.ne (hc e)

end Six.Tree
