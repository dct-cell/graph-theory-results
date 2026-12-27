module

public import Six.HitLists
public import Six.HitCommon
public import Six.HitBound
public import Six.HitEntropy

/-! From small output sets to the simultaneous prediction bound on a large subset. -/

@[expose] public section

namespace Six

variable {Ω α Q : Type} [DecidableEq Ω] [DecidableEq α] [DecidableEq Q]
  {f : UniformTable Ω α Q} {pos : Pattern Ω → Pattern Ω}
  {B M k sMax U : ℕ} {W : Finset (Ω → α)}

/-- For each affordable pair choose one target common to a large class
of words. Any later common choice of a mask and enough labels gives
fewer than `B` values on the subword at the target. -/
theorem extractHits (hu : UniformLists B M k sMax pos f)
    (A : Finset (Pattern Ω × Pattern Ω)) (hW : W.Nonempty)
    (hU : ∀ P T, (P,T) ∈ A → (pos P \ T).card ≤ U)
    (hfew : ∀ P T, (P,T) ∈ A → FewOutputs f pos k W P T) :
    ∃ W' ⊆ W, W'.Nonempty ∧ W.card ≤ U ^ A.card * W'.card ∧
      ∃ target : Pattern Ω → Pattern Ω → Node Ω,
        (∀ P T, (P,T) ∈ A → target P T ∈ pos P \ T) ∧
        HitBound B M sMax W' A target := by
  obtain ⟨W', hsub, hne, hc, target, ht⟩ :=
    HitLists.common A hW hU (fun P T ha => (hfew P T ha).hitLists)
  exact ⟨W', hsub, hne, hc, target, fun P T ha => (ht P T ha).1, hu.hitBound ht⟩

end Six
