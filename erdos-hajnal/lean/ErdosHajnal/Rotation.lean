module

public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Logic.Relation
public import Mathlib.Tactic.FinCases

/-!
# Token sliding and rotations (Section 1)

Three distinct tokens are placed on three pairwise nonadjacent vertices of a graph `H`. A slide
moves one token to an adjacent unoccupied vertex so that the three occupied vertices remain
pairwise nonadjacent.
-/

@[expose] public section

open SimpleGraph

namespace ErdosHajnal

variable {V W : Type*}

/-- The three tokens occupy distinct, pairwise nonadjacent vertices. -/
def Placed (H : SimpleGraph V) (t : Fin 3 → V) : Prop :=
  ∀ i j, i ≠ j → t i ≠ t j ∧ ¬ H.Adj (t i) (t j)

/-- One token moves to an adjacent vertex and the other two stay. After the slide the three tokens
again occupy distinct, pairwise nonadjacent vertices. -/
def Slide (H : SimpleGraph V) (t t' : Fin 3 → V) : Prop :=
  Placed H t' ∧ ∃ i, H.Adj (t i) (t' i) ∧ ∀ j, j ≠ i → t' j = t j

/-- The graph `H` admits a rotation: a sequence of slides moves the tokens from `x₁, x₂, x₃` to
`x₂, x₃, x₁`. -/
def AdmitsRotation (H : SimpleGraph V) : Prop :=
  ∃ t : Fin 3 → V, Placed H t ∧ Relation.ReflTransGen (Slide H) t (fun i => t (i + 1))

/-- A rotation in an induced subgraph is a rotation in the whole graph. -/
theorem AdmitsRotation.map {H : SimpleGraph V} {G : SimpleGraph W} (h : AdmitsRotation H)
    (e : H ↪g G) : AdmitsRotation G := by
  have ap : ∀ {t : Fin 3 → V}, Placed H t → Placed G (e ∘ t) := fun ht i j hij =>
    ⟨fun he => (ht i j hij).1 (e.injective he), fun ha => (ht i j hij).2 (e.map_rel_iff.1 ha)⟩
  obtain ⟨t, ht, hr⟩ := h
  refine ⟨e ∘ t, ap ht, ?_⟩
  have key : ∀ u, Relation.ReflTransGen (Slide H) t u →
      Relation.ReflTransGen (Slide G) (e ∘ t) (e ∘ u) := by
    intro u hu
    induction hu with
    | refl => exact .refl
    | tail _ hm ih =>
      obtain ⟨hb, i, hi, hj⟩ := hm
      exact ih.tail ⟨ap hb, i, e.map_rel_iff.2 hi, fun j h => congrArg e (hj j h)⟩
  exact key _ hr

end ErdosHajnal
