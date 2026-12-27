module

public import Six.HitDefs
import Mathlib.Data.Fintype.BigOperators

/-!
# A common hit position for every allowed pair

Record one successful coordinate per pair and retain the largest class.
The recording factor is bounded using the number of active positions.
-/

@[expose] public section

namespace Six

open Finset

variable {Ω α Q : Type} [DecidableEq Ω]
  {f : UniformTable Ω α Q} {pos : Pattern Ω → Pattern Ω}
  {k U : ℕ} {W : Finset (Ω → α)}

private theorem largestHitFibre {X Y : Type} [Fintype Y] (g : X → Y) (V : Finset X)
    (hV : V.Nonempty) :
    ∃ S ⊆ V, S.Nonempty ∧ V.card ≤ Fintype.card Y * S.card ∧
      ∃ y, ∀ x ∈ S, g x = y := by
  classical
  let F (y : Y) := V.filter (fun x => g x = y)
  obtain ⟨y, hy, hmax⟩ := exists_max_image (V.image g) (fun y => (F y).card) (hV.image g)
  obtain ⟨x, hx, he⟩ := mem_image.mp hy
  refine ⟨F y, filter_subset _ _, ⟨x, mem_filter.mpr ⟨hx, he⟩⟩, ?_,
    y, fun _ h => (mem_filter.mp h).2⟩
  calc
    V.card = ∑ z ∈ V.image g, (F z).card :=
      card_eq_sum_card_fiberwise (f := g) (fun _ h => mem_image_of_mem _ h)
    _ ≤ ∑ _z ∈ V.image g, (F y).card := sum_le_sum hmax
    _ = (V.image g).card * (F y).card := by rw [sum_const, smul_eq_mul]
    _ ≤ _ := Nat.mul_le_mul_right _ (card_le_univ _)

/-- Fix one common successful target at each allowed pair while keeping
at least a reciprocal `U ^ A.card` fraction of the original words. -/
theorem HitLists.common (A : Finset (Pattern Ω × Pattern Ω)) (hW : W.Nonempty)
    (hU : ∀ P T, (P,T) ∈ A → (pos P \ T).card ≤ U)
    (hl : ∀ P T, (P,T) ∈ A → Nonempty (HitLists f pos k W P T)) :
    ∃ W' ⊆ W, W'.Nonempty ∧ W.card ≤ U ^ A.card * W'.card ∧
      ∃ target : Pattern Ω → Pattern Ω → Node Ω,
        ∀ P T, (P,T) ∈ A → FixedHit f pos k W' P T (target P T) := by
  classical
  let active (a : ↥A) := pos a.val.1 \ a.val.2
  let L (a : ↥A) := Classical.choice (hl a.val.1 a.val.2 a.property)
  let w (x : Ω → α) : ↥W :=
    if h : x ∈ W then ⟨x, h⟩ else ⟨hW.choose, hW.choose_spec⟩
  let success (x : Ω → α) (a : ↥A) := (L a).hit (w x).val (w x).property
  let z (x : Ω → α) (a : ↥A) : ↥(active a) :=
    ⟨(success x a).choose, (success x a).choose_spec.1⟩
  let enc (a : ↥A) := (active a).equivFin.toEmbedding.trans
    (Fin.castLEEmb (hU _ _ a.property))
  have bound : Fintype.card (∀ a : ↥A, ↥(active a)) ≤ U ^ A.card := by
    let mapCode (c : ∀ a : ↥A, ↥(active a)) (a : ↥A) : Fin U := enc a (c a)
    have hinj : Function.Injective mapCode := by
      intro c c' eq
      funext a
      exact (enc a).injective (congrFun eq a)
    have h := Fintype.card_le_of_injective _ hinj
    simpa only [Fintype.card_fun, Fintype.card_fin, Fintype.card_coe] using h
  obtain ⟨W', hsub, hne, hc, c, hz⟩ := largestHitFibre z W hW
  let target (P T : Pattern Ω) :=
    if ha : (P,T) ∈ A then (c ⟨(P,T),ha⟩).val else ∅
  refine ⟨W', hsub, hne, hc.trans (Nat.mul_le_mul_right _ bound), target, ?_⟩
  intro P T ha
  let a : ↥A := ⟨(P,T),ha⟩
  unfold target
  rw [dite_eq_left ha]
  let j := (c a).val
  refine ⟨(c a).property, (L a).lists j,
    fun x hx => (L a).len j x (hsub hx),
    fun x hx y hy => (L a).read j x (hsub hx) y (hsub hy), ?_⟩
  intro x hx
  have he : (z x a).val = j := congrArg Subtype.val (congrFun (hz x hx) a)
  have hit : f P (z x a).val (w x).val ∈ (L a).lists (z x a).val (w x).val :=
    (success x a).choose_spec.2
  have hw : (w x).val = x := by
    unfold w
    rw [dite_eq_left (hsub hx)]
  rw [he, hw] at hit
  exact hit

end Six
