module

public import Six.Main

/-! Comparing the six-cycle obstruction with the standard quantifier order. -/
public section
namespace Six
open SimpleGraph Filter

/-- Directly refute the full eventual statement by taking a copy of C₆. -/
theorem erdos_61.{u} :
    ¬ (∀ {α : Type u} [Fintype α] [DecidableEq α] (H : SimpleGraph α),
      ∃ c > (0 : ℝ), ∀ᶠ n : ℕ in atTop, ∀ G : SimpleGraph (Fin n),
        (¬ ∃ f : α ↪ Fin n, H = G.comap f) →
        (G.indepNum : ℝ) ≥ (n : ℝ)^c ∨ (G.cliqueNum : ℝ) ≥ (n : ℝ)^c) := by
  intro h
  let e : Fin 6 ≃ ULift.{u} (Fin 6) := Equiv.ulift.symm
  obtain ⟨c,hc,hbound⟩ := h ((cycleGraph 6).comap e.symm)
  apply not_eh_C6
  refine ⟨c, hc, hbound.mono ?_⟩
  intro n hn G hf
  apply hn G
  rintro ⟨f, he⟩
  apply hf
  exact ⟨e.toEmbedding.trans f, congrArg (SimpleGraph.comap e) he⟩

theorem erdos_61_all_orders.{u} :
    ¬ (∀ {α : Type u} [Fintype α] [DecidableEq α] (H : SimpleGraph α),
      ∃ c > (0 : ℝ), ∀ n : ℕ, ∀ G : SimpleGraph (Fin n),
        (¬ ∃ f : α ↪ Fin n, H = G.comap f) →
        (G.indepNum : ℝ) ≥ (n : ℝ)^c ∨ (G.cliqueNum : ℝ) ≥ (n : ℝ)^c) := by
  intro h
  refine erdos_61.{u} ?_
  intro α _ _ H
  obtain ⟨c,hc,hh⟩ := h H
  exact ⟨c,hc,Eventually.of_forall hh⟩

/-- This version uses a literal six-cycle and actual induced embeddings. -/
theorem C6_counterexamples :
    ∀ ε : ℝ, 0 < ε → ∀ N : ℕ, ∃ n ≥ N, ∃ G : SimpleGraph (Fin n),
      (¬ ∃ f : Fin 6 ↪ Fin n, cycleGraph 6 = G.comap f) ∧
      (G.indepNum : ℝ) < (n : ℝ)^ε ∧ (G.cliqueNum : ℝ) < (n : ℝ)^ε := by
  intro ε he N
  obtain ⟨n,hn,G,hf,hi,hk⟩ := ((eventually_ge_atTop N).and (six_cycle ε he)).exists
  refine ⟨n,hn,G,?_,hi,hk⟩
  rintro ⟨f,heq⟩
  apply hf.false
  rw [heq]
  exact SimpleGraph.Embedding.comap f G

end Six
