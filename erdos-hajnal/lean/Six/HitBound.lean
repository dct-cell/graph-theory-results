module

public import Six.HitDefs
public import Six.Uniform

/-!
# Many common predictions give a bound on every fibre

The chosen masks and the lists can depend on the surviving set of words.
They are held fixed only while taking the image of one fibre.
-/

@[expose] public section

namespace Six

open Finset

variable {Ω α Q : Type} [DecidableEq Ω] [DecidableEq α]
  {f : UniformTable Ω α Q} {pos : Pattern Ω → Pattern Ω}
  {B M k sMax : ℕ} {W : Finset (Ω → α)}

/-- A common hit through a micro-pattern inside `Z` is a valid predictor
on a fibre of the projection to `Z`. -/
theorem FixedHit.on_fibre {P T : Pattern Ω} {j Z : Node Ω}
    (h : FixedHit f pos k W P T j) (hZ : cover T ⊆ Z) (x : Ω → α) :
    ∃ L : (Ω → α) → Finset Q,
      (∀ y ∈ wordFiber W Z x, (L y).card ≤ k) ∧
      (∀ y ∈ wordFiber W Z x, ∀ z ∈ wordFiber W Z x,
        UniformObs pos f P j y z → L y = L z) ∧
      ∀ y ∈ wordFiber W Z x, f P j y ∈ L y := by
  obtain ⟨_, L, hlen, hread, hhit⟩ := h
  refine ⟨L, fun y hy => hlen y (mem_wordFiber.mp hy).1, ?_,
    fun y hy => hhit y (mem_wordFiber.mp hy).1⟩
  intro y hy z hz ho
  obtain ⟨hyW, ey⟩ := mem_wordFiber.mp hy
  obtain ⟨hzW, ez⟩ := mem_wordFiber.mp hz
  exact hread y hyW z hzW (wordView_eq.mp (wordView_eq_mono hZ (ey.trans ez.symm))) ho

/-- Apply the uniform table lemma after fixing one micro-pattern for each
of at least `M` labels of the same cardinality. -/
theorem UniformLists.fixedHit_bound
    (hu : UniformLists B M k sMax pos f)
    {s : ℕ} (hs : s ≤ sMax) (Z j : Node Ω) (t : Finset (Pattern Ω)) (ht : M ≤ t.card)
    (h : ∀ P ∈ t, P.card = s ∧ ∃ T, cover T ⊆ Z ∧ FixedHit f pos k W P T j)
    (x : Ω → α) :
    ((wordFiber W Z x).image (wordView j)).card < B := by
  classical
  have hsuc : ∀ P ∈ t, ∃ L : (Ω → α) → Finset Q,
      (∀ y ∈ wordFiber W Z x, (L y).card ≤ k) ∧
      (∀ y ∈ wordFiber W Z x, ∀ z ∈ wordFiber W Z x,
        UniformObs pos f P j y z → L y = L z) ∧
      ∀ y ∈ wordFiber W Z x, f P j y ∈ L y := by
    intro P hP
    obtain ⟨T, hZ, hhit⟩ := (h P hP).2
    exact hhit.on_fibre hZ x
  let L (P : Pattern Ω) := if hp : P ∈ t then (hsuc P hp).choose else fun _ => ∅
  apply hu.image_card_lt hs j (wordFiber W Z x) t ht (fun P hP => (h P hP).1) L
  · intro P hP
    rw [show L P = (hsuc P hP).choose from dite_eq_left hP]
    exact (hsuc P hP).choose_spec.1
  · intro P hP
    rw [show L P = (hsuc P hP).choose from dite_eq_left hP]
    exact (hsuc P hP).choose_spec.2.1
  · intro P hP
    rw [show L P = (hsuc P hP).choose from dite_eq_left hP]
    exact (hsuc P hP).choose_spec.2.2

/-- The prediction bound holds for all later choices of the common mask. -/
theorem UniformLists.hitBound
    (hu : UniformLists B M k sMax pos f)
    {A : Finset (Pattern Ω × Pattern Ω)}
    {target : Pattern Ω → Pattern Ω → Node Ω}
    (h : ∀ P T, (P,T) ∈ A → FixedHit f pos k W P T (target P T)) :
    HitBound B M sMax W A target := by
  intro s hs Z j t ht hh x _
  apply hu.fixedHit_bound hs Z j t ht _ x
  intro P hP
  obtain ⟨hcard, T, hA, hZ, he⟩ := hh P hP
  exact ⟨hcard, T, hZ, he ▸ h P T hA⟩

end Six
