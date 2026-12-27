module

public import Six.Tree

/-! Intersections and the interface for simultaneous mask refinement. -/

@[expose] public section
namespace Six
open Finset

variable {Ω : Type} [DecidableEq Ω] [Fintype Ω]

/-- The intersection of all masks in a family. For an empty family this is
the full leaf set. -/
def maskInter (A : Pattern Ω) : Node Ω :=
  univ.filter fun i => ∀ Z ∈ A, i ∈ Z

theorem mem_maskInter {A : Pattern Ω} {i : Ω} :
    i ∈ maskInter A ↔ ∀ Z ∈ A, i ∈ Z := by
  simp only [maskInter, mem_filter, mem_univ, true_and]

theorem subset_maskInter {A : Pattern Ω} {v : Node Ω} :
    v ⊆ maskInter A ↔ ∀ Z ∈ A, v ⊆ Z := by
  constructor
  · exact fun h Z hZ _ hi => mem_maskInter.mp (h hi) Z hZ
  · exact fun h _ hi => mem_maskInter.mpr fun Z hZ => h Z hZ hi

theorem maskInter_subset {A : Pattern Ω} {Z : Node Ω} (hz : Z ∈ A) :
    maskInter A ⊆ Z := fun _ hi => mem_maskInter.mp hi Z hz

/-- The final family is common to every label and every initial subfamily.
For each target outside the chosen micro-pattern a member witnesses that
the whole target is not in that member. The full leaf target is included. -/
structure MaskTower {d R : ℕ} (T : Tree Ω d R) (f : Rank Ω) (h t : ℕ)
    (dec : Decoder Ω) (initial final : Pattern Ω) : Prop where
  count : final.card ≤ (num d t)^2
  good : ∀ Z ∈ final, Good f (T.layer t) (1 / (num d t : ℝ)^2) Z
  realize : ∀ (A P : Pattern Ω), A ⊆ initial → A.Nonempty →
    kids (T.layer 0) (maskInter A) = P → T.Legal h P → heightOf h P = t →
    P ≠ T.layer 0 →
    ∃ L, T.Valid h dec P L ∧ (cover L \ maskInter A).card ≤ wt d R 0 ∧
      ∀ v ∈ T.pos h P \ L, ∃ Z ∈ final, cover L ⊆ Z ∧ ¬ v ⊆ Z

end Six
