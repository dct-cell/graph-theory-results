module

public import Six.TreeBasic

/-! Agreement on the actual stopping levels and inference from a shared node. -/

namespace Six.Tree
open Finset SimpleGraph

variable {Ω V α : Type} [DecidableEq Ω] [Fintype Ω] [DecidableEq α]
  {d R : ℕ} (T : Tree Ω d R) {h i j : ℕ} {x y z : Ω → α}

public theorem rows_symm (x y : Ω → α) : T.rows x y = T.rows y x :=
  T.agreeAt_symm 0 x y

public theorem micro_symm (h : ℕ) (x y : Ω → α) : T.micro h x y = T.micro h y x := by
  unfold micro
  rw [T.rows_symm x y, T.agreeAt_symm _ x y]

public theorem tags_symm (h : ℕ) (word : V → Ω → α) (a b : V) :
    (T.tags h word).tag a b = (T.tags h word).tag b a :=
  Prod.ext (T.rows_symm _ _) (congrArg cover (T.micro_symm h _ _))

/-- If the far two words agree on a coarse block on which the first two do
not, a third-word comparison on the edge determines its direction. -/
public theorem forceAgreement (hij : i ≤ j) (hj : j ≤ R)
    (hne : ¬T.agreeAt i y z ⊆ T.agreeAt i x y)
    (hc : T.agreeAt j z x ⊆ T.agreeAt j z y ∨
      T.agreeAt j z y ⊆ T.agreeAt j z x) : T.agreeAt j x z ⊆ T.agreeAt j x y := by
  rcases hc with hc | hc
  · intro v hv
    rw [T.agreeAt_symm j x z] at hv
    exact T.agreeAt_trans hv (hc hv)
  · exfalso
    apply hne
    apply T.agreeAt_mono hij hj
    intro v hv
    rw [T.agreeAt_symm j y z] at hv
    exact T.agreeAt_trans (hc hv) hv

private theorem exchangeMiss (h : ¬T.agreeAt i y z ⊆ T.agreeAt i x y) :
    ¬T.agreeAt i z y ⊆ T.agreeAt i x z := by
  intro he
  apply h
  intro v hv
  rw [T.agreeAt_symm i y z] at hv
  have hxz := he hv
  rw [T.agreeAt_symm i x z] at hxz
  exact T.agreeAt_trans hxz hv

/-- Compare only on a common coarse node at first. After showing equality of
row sets, both fine-level comparisons take place at the same depth. -/
public theorem sharedNode
    (hy : heightOf h (T.rows x y) ≤ R) (hz : heightOf h (T.rows x z) ≤ R)
    (hiy : i ≤ heightOf h (T.rows x y)) (hiz : i ≤ heightOf h (T.rows x z))
    (hne : ¬T.agreeAt i y z ⊆ T.agreeAt i x y)
    (cy : let j := heightOf h (T.rows x y)
          T.agreeAt j z x ⊆ T.agreeAt j z y ∨ T.agreeAt j z y ⊆ T.agreeAt j z x)
    (cz : let j := heightOf h (T.rows x z)
          T.agreeAt j y x ⊆ T.agreeAt j y z ∨ T.agreeAt j y z ⊆ T.agreeAt j y x) :
    T.rows x y = T.rows x z ∧ T.micro h x y = T.micro h x z := by
  have sub₁ := T.forceAgreement hiy hy hne cy
  have sub₂ := T.forceAgreement hiz hz (T.exchangeMiss hne) cz
  have hr : T.rows x y = T.rows x z := Finset.Subset.antisymm
    (T.agreeAt_mono (Nat.zero_le _) hz sub₂)
    (T.agreeAt_mono (Nat.zero_le _) hy sub₁)
  refine ⟨hr,?_⟩
  unfold micro
  rw [← hr] at sub₂ ⊢
  exact Finset.Subset.antisymm sub₂ sub₁

/-- A leaf covered by a low edge is also covered by the base of its triangle. -/
public theorem baseCover {w : Ω → α}
    (hle : T.rows w y ⊆ T.rows y z) (hgt : heightOf h (T.rows y z) ≤ R)
    (hsub : cover (T.micro h w y) ⊆ cover (T.micro h w z)) :
    cover (T.micro h w y) ⊆ cover (T.micro h y z) := by
  intro a ha
  obtain ⟨v,hv,hav⟩ := mem_biUnion.mp ha
  have hv' : v ∈ T.layer (heightOf h (T.rows w y)) := (T.mem_agreeAt.mp hv).1
  have hvc := subset_cover_of_mem hv
  apply (T.subset_cover_agree_iff (heightOf_mono hle) hgt hv' y z).mpr _ hav
  intro l hl
  have hwy := (T.mem_agreeAt.mp hv).2 l hl
  exact hwy.symm.trans (T.agreeOn_cover (hsub (hvc hl)))

public theorem commonMicroMiss {w : Ω → α}
    (hsub : cover (T.micro h w y) ⊆ cover (T.micro h w z))
    (hmiss : ¬cover (T.micro h w y) ⊆ cover (T.micro h x y))
    (hle : T.rows w y ⊆ T.rows x y)
    (hgt : heightOf h (T.rows x y) ≤ R) :
    ¬T.agreeAt (heightOf h (T.rows w y)) y z ⊆
      T.agreeAt (heightOf h (T.rows w y)) x y := by
  intro hass
  apply hmiss
  intro a ha
  obtain ⟨v,hv,hav⟩ := mem_biUnion.mp ha
  have hv' : v ∈ T.layer (heightOf h (T.rows w y)) := (T.mem_agreeAt.mp hv).1
  have hvc := subset_cover_of_mem hv
  have hmem : v ∈ T.agreeAt (heightOf h (T.rows w y)) y z := by
    refine T.mem_agreeAt.mpr ⟨hv',?_⟩
    intro l hl
    have hwy := (T.mem_agreeAt.mp hv).2 l hl
    exact hwy.symm.trans (T.agreeOn_cover (hsub (hvc hl)))
  exact (T.subset_cover_agree_iff (heightOf_mono hle) hgt hv' x y).mpr
    (T.mem_agreeAt.mp (hass hmem)).2 hav

end Six.Tree
