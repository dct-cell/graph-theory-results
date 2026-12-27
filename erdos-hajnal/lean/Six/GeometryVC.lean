module

public import Six.GeometryTrace
public import Mathlib.Combinatorics.SetFamily.Shatter

/-! Open neighbourhoods and witnesses of traces. -/

@[expose] public section

namespace Six.Intervals

open SimpleGraph Finset

variable {W : Type} {F : SimpleGraph W}
variable [Fintype W] [DecidableEq W]

/-- Open neighbourhoods, with vertices themselves excluded by looplessness. -/
noncomputable def neighbourhoods (F : SimpleGraph W) : Finset (Finset W) := by
  classical
  exact univ.image (fun y => univ.filter (fun x => F.Adj x y))

theorem get_trace {X A : Finset W} (h : (neighbourhoods F).Shatters X)
    (ha : A ⊆ X) : ∃ y, ∀ x ∈ X, F.Adj x y ↔ x ∈ A := by
  classical
  obtain ⟨Y,hY,hEq⟩ := h ha
  obtain ⟨y,_,rfl⟩ := mem_image.mp hY
  refine ⟨y,fun x hx => ?_⟩
  rw [← hEq]
  simp [hx]

end Six.Intervals
