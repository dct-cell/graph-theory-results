module

public import Six.UniformDefs
public import Mathlib.Data.Finset.Union
public import Mathlib.Data.Fintype.BigOperators

/-!
# Applying uniform lists after restricting to a fibre

It suffices that the predictors be short and respect the permitted
observations on the fibre under consideration. No bounds on the number
of possible values of the side information are needed.
-/

@[expose] public section

namespace Six

variable {Ω α Q : Type} {B M k sMax : ℕ}
  {pos : Finset (Finset Ω) → Finset (Finset Ω)} {f : UniformTable Ω α Q}

/-- The observation equivalence for a target node `j` at a label `P`. -/
def UniformObs (pos : Finset (Finset Ω) → Finset (Finset Ω))
    (f : UniformTable Ω α Q) (P : Finset (Finset Ω)) (j : Finset Ω)
    (x y : Ω → α) : Prop :=
  (∀ T ⊂ P, ∀ i ∈ pos T, f T i x = f T i y) ∧
    (∀ i ∈ pos P, i ≠ j → f P i x = f P i y)

namespace UniformObs

variable {P : Finset (Finset Ω)} {j : Finset Ω} {x y z : Ω → α}

theorem refl (x : Ω → α) : UniformObs pos f P j x x :=
  ⟨fun _ _ _ _ => rfl, fun _ _ _ => rfl⟩

theorem symm (h : UniformObs pos f P j x y) : UniformObs pos f P j y x :=
  ⟨fun T hT i hi => (h.1 T hT i hi).symm, fun i hi hn => (h.2 i hi hn).symm⟩

theorem trans (h : UniformObs pos f P j x y) (h' : UniformObs pos f P j y z) :
    UniformObs pos f P j x z :=
  ⟨fun T hT i hi => (h.1 T hT i hi).trans (h'.1 T hT i hi),
    fun i hi hn => (h.2 i hi hn).trans (h'.2 i hi hn)⟩

end UniformObs

/-- In a fixed family `A` of words (for example a fibre of the side data),
successful short predictors at sufficiently many labels bound the number
of actual different subwords. -/
theorem UniformLists.image_card_lt [DecidableEq α]
    (hu : UniformLists B M k sMax pos f)
    {s : ℕ} (hs : s ≤ sMax) (j : Finset Ω) (A : Finset (Ω → α))
    (t : Finset (Finset (Finset Ω))) (ht : M ≤ t.card)
    (hc : ∀ P ∈ t, P.card = s)
    (L : Finset (Finset Ω) → (Ω → α) → Finset Q)
    (hlen : ∀ P ∈ t, ∀ x ∈ A, (L P x).card ≤ k)
    (hobs : ∀ P ∈ t, ∀ x ∈ A, ∀ y ∈ A, UniformObs pos f P j x y → L P x = L P y)
    (hhit : ∀ P ∈ t, ∀ x ∈ A, f P j x ∈ L P x) :
    (A.image (fun x => fun u : ↥j => x u)).card < B := by
  classical
  let cells (P : Finset (Finset Ω)) (x : Ω → α) :=
    A.filter (fun y => P ∈ t ∧ UniformObs pos f P j x y)
  let L' (P : Finset (Finset Ω)) (x : Ω → α) := (cells P x).biUnion (L P)
  have hlen' : ∀ P x, (L' P x).card ≤ k := by
    intro P x
    by_cases h : (cells P x).Nonempty
    · obtain ⟨y, hy⟩ := h
      obtain ⟨hyA, hyP, hxy⟩ := Finset.mem_filter.mp hy
      refine (Finset.card_le_card ?_).trans (hlen P hyP y hyA)
      intro v hv
      obtain ⟨z, hz, hvz⟩ := Finset.mem_biUnion.mp hv
      obtain ⟨hzA, _, hxz⟩ := Finset.mem_filter.mp hz
      rw [hobs P hyP y hyA z hzA (hxy.symm.trans hxz)]
      exact hvz
    · simp [L', Finset.not_nonempty_iff_eq_empty.mp h]
  have hobs' : ∀ P : Finset (Finset Ω), P.card = s → ∀ x y : Ω → α,
      (∀ T ⊂ P, ∀ i ∈ pos T, f T i x = f T i y) →
      (∀ i ∈ pos P, i ≠ j → f P i x = f P i y) → L' P x = L' P y := by
    intro P _ x y h₁ h₂
    have h : UniformObs pos f P j x y := ⟨h₁, h₂⟩
    have e : cells P x = cells P y := by
      ext z
      simp only [cells, Finset.mem_filter]
      exact ⟨fun hz => ⟨hz.1, hz.2.1, h.symm.trans hz.2.2⟩,
        fun hz => ⟨hz.1, hz.2.1, h.trans hz.2.2⟩⟩
    unfold L'
    rw [e]
  obtain ⟨H, hH, hh⟩ := hu s hs j L' hlen' hobs'
  refine lt_of_le_of_lt (Finset.card_le_card ?_) hH
  intro v hv
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hv
  apply hh x t ht
  intro P hP
  exact ⟨hc P hP, Finset.mem_biUnion.mpr
    ⟨x, Finset.mem_filter.mpr ⟨hx, hP, UniformObs.refl _⟩, hhit P hP x hx⟩⟩

end Six
