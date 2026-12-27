module

public import Six.GraphLabels
public import Six.MarkerBridge
public import Six.Prism

/-! The common distance class, the marker and nested substitution give all
local rules except the two exclusions from the direction policy. -/

@[expose] public section

namespace Six.GraphData

open Finset Geo

variable {Ω α : Type} [DecidableEq Ω] [Fintype Ω] [DecidableEq α]
  {d R D E r k kM : ℕ} (G : GraphData Ω α d R D E r k kM)
  (V : Finset (Ω → α))

/-- The degree and sampling arguments can restrict the class further. -/
theorem prismGeometry
    (hd : FixedDistance (G.tree.labels G.h) (G.tree.pos G.h) G.f V) :
    PrismGeometry (G.induced V) (G.tags V) := by
  refine G.tree.prismGeometry G.h (fun x : ↥V => x.val) (G.induced V) G.dec ?_ ?_
  · intro x y hxy
    exact (G.induced_edge hxy).valid
  · intro x y hxy z
    apply G.tree.compare_of_noMix
    intro u hu v hv _ hzu hzv
    exact (G.induced_edge hxy).no_mixing hd x.property y.property z.property
      hu hv hzu hzv

/-- The whole-word output is stationary at each proper sublabel. -/
theorem prismMarks : PrismMarks (G.induced V) (G.tags V) := by
  refine G.tree.marker_marks G.h (fun x : ↥V => x.val)
    G.marker (fun P x => G.mark P x.val) ?_ ?_
  · intro x y hxy
    exact (G.induced_edge hxy).marked
  · intro x y hxy P hp
    exact (G.induced_edge hxy).lower P hp univ (mem_insert_self _ _)

theorem nested {x y z : ↥V} (hxy : (G.induced V).Adj x y) (hxz : (G.induced V).Adj x z)
    (h : tagLT ((G.tags V).tag x y) ((G.tags V).tag x z)) :
    (G.induced V).Adj y z :=
  ((G.induced_edge hxy).nested (G.induced_edge hxz) h.1 h.2).symm.adj

/-- A proper colouring of each single-label subgraph by its marker. -/
noncomputable def prismRank : PrismRank (G.induced V) (G.tags V) (r ^ E) R := by
  letI : Nonempty (Grid E r) := ⟨G.q0⟩
  rw [← grid_card]
  refine G.tree.prismRank G.h (fun x : ↥V => x.val) (G.induced V) ?_
    (fun P x => G.mark P x.val) ?_
  · intro x y hxy
    exact (G.induced_edge hxy).valid.legal
  · intro x y hxy
    exact G.marker.ne (G.induced_edge hxy).marked

theorem cliqueNum_le
    (hd : FixedDistance (G.tree.labels G.h) (G.tree.pos G.h) G.f V) :
    (G.induced V).cliqueNum ≤ (r ^ E) ^ R :=
  Six.prismCliqueNum_le (G.prismGeometry V hd) (G.prismRank V)

end Six.GraphData
