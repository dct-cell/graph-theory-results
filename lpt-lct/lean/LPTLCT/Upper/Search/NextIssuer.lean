module

public import LPTLCT.Upper.Search.SceneStart

@[expose] public section

noncomputable section

/-!
# Issuing the retained rows in a positive generation

The source of a row has the exact cost of the selected level. Its
entire supporting path, including the private prefix, has the common
budget k / L^6 used for the physical return paths.
-/

namespace LargeTransversals.Upper.Search.Next.Setup

open SimpleGraph Finset

variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {P D R : Finset V} {F : Set (Finset V)} {σ : ℕ} {t : Track G P σ}
    {good old : Finset ℕ} {d w g J k c : ℕ} {ξ : ℝ}
    {sector : ℕ → ℕ} {n radix T B : ℕ} {i : ℕ}
    (q : Setup t F D R good old d w g J (levelCost k J c))
    (sel : q.Pick sector n radix T B) (Z : ℕ)

theorem spanCost (scale : ArmScale ξ k J c) (hi : i ∈ (q.data sel Z).labels) :
    h F (q.data sel Z).D (t.span i ((q.data sel Z).W i).hi) ≤ k / logK k ^ 6 :=
  (q.start_cost sel Z hi).trans (scale.room sel.level.2)

theorem issue_budget (tau : τ F = k) :
    logK k ^ 5 * (k / logK k ^ 6) ≤ τ F := by
  rw [tau]
  exact (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (ArmScale.log_pos k)
    (by decide : 5 ≤ 6))).trans (Nat.mul_div_le _ _)

/-- These three fields are precisely the final arguments of
`Grid.Data.Valid.pick` and `Reserve.Start.attach`. -/
theorem issuing (scale : ArmScale ξ k J c) (tau : τ F = k) :
    (∀ i ∈ (q.data sel Z).labels,
      h F (q.data sel Z).D ((q.data sel Z).cfg.I i) = levelCost k J c sel.j) ∧
    (∀ i ∈ (q.data sel Z).labels,
      h F (q.data sel Z).D (t.span i ((q.data sel Z).W i).hi) ≤ k / logK k ^ 6) ∧
    logK k ^ 5 * (k / logK k ^ 6) ≤ τ F :=
  ⟨fun _ hi => q.issue_cost sel Z hi,
   fun _ hi => q.spanCost sel Z scale hi,issue_budget tau⟩

/-- In a positive generation every label is in the protected pool. -/
theorem protected_prefix : ∀ i ∈ (q.data sel Z).labels,
    i ∈ (q.data sel Z).pool ∨ ((q.data sel Z).W i).lo = i+1 :=
  fun _ hi => Or.inl (sel.sub hi)

def issuer (scale : ArmScale ξ k J c) (tau : τ F = k)
    (hi : i ∈ (q.data sel Z).labels) :
    Issuer (q.data sel Z).cfg F (levelCost k J c sel.j) (logK k) i :=
  (q.valid sel Z).issuer (q.protected_prefix sel Z) hi (q.issue_cost sel Z hi)
    (q.spanCost sel Z scale hi) (issue_budget tau)

theorem issuer_span (scale : ArmScale ξ k J c) (tau : τ F = k)
    (hi : i ∈ (q.data sel Z).labels) :
    (q.issuer sel Z scale tau hi).path.support.toFinset = t.span i ((q.data sel Z).W i).hi :=
  (q.valid sel Z).issuer_J (q.protected_prefix sel Z) hi (q.issue_cost sel Z hi)
    (q.spanCost sel Z scale hi) (issue_budget tau)

end LargeTransversals.Upper.Search.Next.Setup

end
