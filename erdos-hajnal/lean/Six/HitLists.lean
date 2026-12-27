module

public import Six.HitDefs
import LongHoles.Fibres

/-! Short lists obtained by peeling axis-parallel lines on each fixed fibre. -/

@[expose] public section

namespace Six

open Finset

variable {Ω α Q : Type} [DecidableEq Ω]
  {f : UniformTable Ω α Q} {pos : Pattern Ω → Pattern Ω}
  {k : ℕ} {W : Finset (Ω → α)} {P T : Pattern Ω}

theorem hitFibre_self {x : Ω → α} (hx : x ∈ W) :
    x ∈ hitFibre f pos W P T x :=
  mem_hitFibre.mpr ⟨hx, fun _ _ => rfl, fun _ _ _ _ => rfl⟩

theorem hitFibre_eq {x y : Ω → α}
    (hletter : ∀ i ∈ cover T, x i = y i)
    (hsub : ∀ R ⊂ P, ∀ i ∈ pos R, f R i x = f R i y) :
    hitFibre f pos W P T x = hitFibre f pos W P T y := by
  ext z
  rw [mem_hitFibre, mem_hitFibre]
  constructor
  · rintro ⟨hz, h₁, h₂⟩
    exact ⟨hz, fun i hi => (hletter i hi).symm.trans (h₁ i hi),
      fun R hR i hi => (hsub R hR i hi).symm.trans (h₂ R hR i hi)⟩
  · rintro ⟨hz, h₁, h₂⟩
    exact ⟨hz, fun i hi => (hletter i hi).trans (h₁ i hi),
      fun R hR i hi => (hsub R hR i hi).trans (h₂ R hR i hi)⟩

private theorem shortLines {ι : Type} [Fintype ι] (k : ℕ) (S : Finset (ι → Q)) :
    ∃ L : LongHoles.Fibres.Lists ι Q, (∀ i z, (L i z).card ≤ k) ∧
      (S.card < k ^ Fintype.card ι → ∀ x ∈ S,
        ∃ i, x i ∈ L i (LongHoles.Fibres.dropAt i x)) := by
  by_cases hs : S.card < k ^ Fintype.card ι
  · have hs' : (S.card : ℝ) < (k : ℝ) ^ Fintype.card ι := by exact_mod_cast hs
    obtain ⟨L, hL, hc⟩ := LongHoles.Fibres.cover S (Nat.cast_nonneg _) hs'
    exact ⟨L, fun i z => Nat.cast_le.mp (hL i z), fun _ => hc⟩
  · exact ⟨fun _ _ => ∅, fun _ _ => Nat.zero_le _, fun h => (hs h).elim⟩

/-- The list at a word depends on its equivalence class and the other
active entries. It never needs to read the target itself. -/
theorem FewOutputs.hitLists [DecidableEq Q] (h : FewOutputs f pos k W P T) :
    Nonempty (HitLists f pos k W P T) := by
  classical
  let S (x : Ω → α) := (hitFibre f pos W P T x).image (hitOutput f pos P T)
  let L (U : Finset (↥(pos P \ T) → Q)) := (shortLines k U).choose
  let pred (j : Node Ω) (x : Ω → α) :=
    if hj : j ∈ pos P \ T then
      L (S x) ⟨j, hj⟩ (LongHoles.Fibres.dropAt ⟨j, hj⟩ (hitOutput f pos P T x))
    else ∅
  refine ⟨⟨pred, ?_, ?_, ?_⟩⟩
  · intro j x _
    unfold pred
    split
    · exact (shortLines k (S x)).choose_spec.1 _ _
    · exact Nat.zero_le _
  · intro j x _ y _ hletter hobs
    unfold pred
    by_cases hj : j ∈ pos P \ T
    · rw [dite_eq_left hj, dite_eq_left hj]
      have hs : S x = S y := by
        unfold S
        rw [hitFibre_eq hletter hobs.1]
      have he :
          LongHoles.Fibres.dropAt (⟨j, hj⟩ : ↥(pos P \ T)) (hitOutput f pos P T x) =
          LongHoles.Fibres.dropAt (⟨j, hj⟩ : ↥(pos P \ T)) (hitOutput f pos P T y) := by
        funext i
        exact hobs.2 i.val.val (mem_sdiff.mp i.val.property).1
          (fun e => i.property (Subtype.ext e))
      rw [hs, he]
    · rw [dite_eq_right hj, dite_eq_right hj]
  · intro x hx
    have hs : (S x).card < k ^ Fintype.card ↥(pos P \ T) := by
      rw [Fintype.card_coe]
      exact h x hx
    obtain ⟨i, hi⟩ := (shortLines k (S x)).choose_spec.2 hs (hitOutput f pos P T x)
      (mem_image_of_mem _ (hitFibre_self hx))
    refine ⟨i.val, i.property, ?_⟩
    unfold pred
    rw [dite_eq_left i.property]
    exact hi

end Six
