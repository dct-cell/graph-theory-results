module

public import ErdosHajnal
public import SixCycle.Main
import SixCycle.Sampling

/-!
# The six-cycle

The cycle `C₆` admits no rotation, so Theorem 1.2 does not apply to it. We show in a different way
that Conjecture 1.1 fails for `C₆`. The graphs have no induced cycle of length at least six, their
independent sets have bounded size, and their cliques have fewer than `n ^ ε` vertices.

The complement of the graph is constructed in the folder `SixCycle`. Its vertices are words whose
positions are divided into rows and smaller and smaller blocks. The label of an edge records the
rows and blocks on which the two words agree. These labels satisfy three rules, which exclude long
induced cycles in the complement (`SixCycle.Rules.no_long_cycle`).
-/

@[expose] public section

open SimpleGraph Filter ErdosHajnal

namespace SixCycle

/-- The cycle `C₆` admits no rotation: three tokens on pairwise nonadjacent vertices occupy every
second vertex, and no token can move. -/
theorem not_admitsRotation : ¬ AdmitsRotation (cycleGraph 6) := by
  have h (x y z w : Fin 6) : (x ≠ y ∧ ¬ (cycleGraph 6).Adj x y) →
      (x ≠ z ∧ ¬ (cycleGraph 6).Adj x z) → (y ≠ z ∧ ¬ (cycleGraph 6).Adj y z) →
      (cycleGraph 6).Adj x w → (w ≠ y ∧ ¬ (cycleGraph 6).Adj w y) →
      ¬ (w ≠ z ∧ ¬ (cycleGraph 6).Adj w z) := by
    simp only [cycleGraph_adj']
    revert x y z w
    decide
  rintro ⟨t, ht, hr⟩
  rcases hr.cases_head with he | ⟨u, ⟨hu, i, hi, hj⟩, -⟩
  · exact (ht 0 1 (by decide)).1 (congrFun he 0)
  · have h₁ : i ≠ i + 1 := by fin_cases i <;> decide
    have h₂ : i ≠ i + 2 := by fin_cases i <;> decide
    have h₃ : i + 1 ≠ i + 2 := by fin_cases i <;> decide
    refine h _ _ _ _ (ht _ _ h₁) (ht _ _ h₂) (ht _ _ h₃) hi ?_ ?_
    · exact hj _ h₁.symm ▸ hu _ _ h₁
    · exact hj _ h₂.symm ▸ hu _ _ h₂

/-- For every `ε > 0` there is a constant `K` such that, for every large `n`, some graph on `n`
vertices has no induced cycle of length at least six, no independent set of more than `K` vertices
and no clique of at least `n ^ ε` vertices. -/
theorem no_long_cycle {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℕ, ∀ᶠ n : ℕ in atTop, ∃ G : SimpleGraph (Fin n),
      (∀ l, 6 ≤ l → IsEmpty (cycleGraph l ↪g G)) ∧ G.indepNum ≤ K ∧
        (G.cliqueNum : ℝ) < (n : ℝ) ^ ε := by
  obtain ⟨p⟩ := exists_params hε
  obtain ⟨b, hb, h⟩ := p.exists_graph
  obtain ⟨M, hM⟩ := eventually_atTop.1 h
  refine ⟨2 ^ p.R, (eventually_exists_base p.a_pos hb (max M 6)).mono ?_⟩
  rintro n ⟨r, hr, hlo, hhi⟩
  obtain ⟨G, hG, hα, hω⟩ :=
    hM (r + 1) (((le_max_left _ _).trans hr).trans (Nat.le_succ r)) n hhi
  refine ⟨G, hG, hα, (Nat.cast_lt.2 hω).trans
    (clique_bound hε hb (Nat.succ_pos _) ?_ ((le_max_right _ _).trans hr) hlo)⟩
  have := p.exponent
  push_cast
  linarith

/-- Conjecture 1.1 fails for the cycle `C₆`. -/
theorem conjecture_fails : ¬ Conjecture_1_1 (cycleGraph 6) := by
  rintro ⟨c, hc, h⟩
  obtain ⟨K, hK⟩ := no_long_cycle hc
  have hlarge : ∀ᶠ n : ℕ in atTop, (K : ℝ) < (n : ℝ) ^ c :=
    ((tendsto_rpow_atTop hc).comp tendsto_natCast_atTop_atTop).eventually_gt_atTop _
  obtain ⟨n, hn, ⟨G, hG, hα, hω⟩, hKn⟩ := (h.and (hK.and hlarge)).exists
  refine (hn G ?_).elim (not_le.2 ((Nat.cast_le.2 hα).trans_lt hKn)) (not_le.2 hω)
  rintro ⟨f, hf⟩
  exact (hG 6 le_rfl).false (hf ▸ Embedding.comap f G)

end SixCycle
