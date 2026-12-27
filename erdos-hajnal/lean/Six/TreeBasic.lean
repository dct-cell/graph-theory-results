module

public import Six.Tree

/-! Transport agreements through the successive partitions of the leaves. -/

@[expose] public section
namespace Six

open Finset

variable {Ω α : Type} [DecidableEq Ω] {d R : ℕ}

theorem cover_mono {A B : Pattern Ω} (h : A ⊆ B) : cover A ⊆ cover B := by
  intro a ha
  obtain ⟨u,hu,hau⟩ := mem_biUnion.mp ha
  exact mem_biUnion.mpr ⟨u,h hu,hau⟩

theorem subset_cover_of_mem {A : Pattern Ω} {u : Finset Ω} (hu : u ∈ A) : u ⊆ cover A :=
  fun _ ha => mem_biUnion.mpr ⟨u,hu,ha⟩

omit [DecidableEq Ω] in
theorem heightOf_mono {h : ℕ} {P Q : Pattern Ω} (hp : P ⊆ Q) :
    heightOf h P ≤ heightOf h Q :=
  Nat.div_le_div_right (card_le_card hp)

namespace Tree

variable [Fintype Ω] [DecidableEq α] (T : Tree Ω d R)
variable {i j : ℕ} {u : Finset Ω} {x y z : Ω → α}

theorem mem_agreeAt : u ∈ T.agreeAt j x y ↔ u ∈ T.layer j ∧ ∀ a ∈ u, x a = y a :=
  mem_filter

theorem agreeAt_symm (j : ℕ) (x y : Ω → α) : T.agreeAt j x y = T.agreeAt j y x := by
  ext u
  rw [T.mem_agreeAt, T.mem_agreeAt]
  exact and_congr_right fun _ => ⟨fun h a ha => (h a ha).symm, fun h a ha => (h a ha).symm⟩

theorem agreeAt_trans (h₁ : u ∈ T.agreeAt j x y) (h₂ : u ∈ T.agreeAt j x z) :
    u ∈ T.agreeAt j y z :=
  T.mem_agreeAt.mpr ⟨(T.mem_agreeAt.mp h₁).1,fun a ha =>
    ((T.mem_agreeAt.mp h₁).2 a ha).symm.trans ((T.mem_agreeAt.mp h₂).2 a ha)⟩

theorem agreeOn_cover {a : Ω} (ha : a ∈ cover (T.agreeAt j x y)) : x a = y a := by
  obtain ⟨v,hv,hav⟩ := mem_biUnion.mp ha
  exact (T.mem_agreeAt.mp hv).2 a hav

/-- A coarse block is covered by the agreeing fine nodes exactly when
every letter of the coarse block agrees. -/
theorem subset_cover_agree_iff (hij : i ≤ j) (hj : j ≤ R) (hu : u ∈ T.layer i)
    (x y : Ω → α) : u ⊆ cover (T.agreeAt j x y) ↔ ∀ l ∈ u, x l = y l := by
  refine ⟨fun h _ ha => T.agreeOn_cover (h ha),?_⟩
  intro he
  induction hij with
  | refl => exact subset_cover_of_mem (T.mem_agreeAt.mpr ⟨hu,he⟩)
  | @step j hij ih =>
    intro a ha
    obtain ⟨v,hv,hav⟩ := mem_biUnion.mp (ih (by omega) ha)
    obtain ⟨hvl,hve⟩ := T.mem_agreeAt.mp hv
    change a ∈ v at hav
    rw [← (T.splits j hj).part v hvl] at hav
    obtain ⟨w,hw,haw⟩ := mem_biUnion.mp hav
    obtain ⟨hwl,hsub⟩ := mem_filter.mp hw
    exact mem_biUnion.mpr ⟨w,T.mem_agreeAt.mpr ⟨hwl,fun l hl => hve l (hsub hl)⟩,haw⟩

/-- Inclusion of fine agreements descends to every coarser layer. -/
theorem agreeAt_mono (hij : i ≤ j) (hj : j ≤ R) {x' y' : Ω → α}
    (h : T.agreeAt j x y ⊆ T.agreeAt j x' y') :
    T.agreeAt i x y ⊆ T.agreeAt i x' y' := by
  intro v hv
  obtain ⟨hvl,hve⟩ := T.mem_agreeAt.mp hv
  refine T.mem_agreeAt.mpr ⟨hvl,(T.subset_cover_agree_iff hij hj hvl x' y').mp ?_⟩
  exact Finset.Subset.trans ((T.subset_cover_agree_iff hij hj hvl x y).mpr hve) (cover_mono h)

end Tree
end Six
