import LongHoles.Main
import Six

/-!
# Counterexamples to the Erdős–Hajnal conjecture

The results of the paper, in the order in which they are stated there, followed by the six-cycle
and the tree `S_{2,2,2}`, which the paper does not treat. The theorems below only restate results
of `LongHoles` and `Six`. An embedding `H ↪g G` is an induced copy of `H` in `G`.

`LongHoles.TokensRotate H` says that `H` admits a rotation. `LongHoles.ErdosHajnal H` says that for
some `c > 0` and all sufficiently large `n`, every graph on `n` vertices without an induced copy of
`H` has a clique or an independent set with at least `n ^ c` vertices.
-/

open SimpleGraph Filter

namespace ErdosHajnal

universe u

open LongHoles (TokensRotate Apart Move)

/-- A rotation in an induced subgraph is a rotation in the whole graph. -/
theorem rotation_of_embedding {V W : Type*} {H : SimpleGraph V} {G : SimpleGraph W} (e : H ↪g G)
    (h : TokensRotate H) : TokensRotate G := by
  have ap : ∀ {t : Fin 3 → V}, Apart H t → Apart G (e ∘ t) := fun ht i j hij =>
    ⟨fun he => (ht i j hij).1 (e.injective he), fun ha => (ht i j hij).2 (e.map_rel_iff.1 ha)⟩
  obtain ⟨t, ht, hr⟩ := h
  refine ⟨e ∘ t, ap ht, ?_⟩
  have key : ∀ u, Relation.ReflTransGen (Move H) t u →
      Relation.ReflTransGen (Move G) (e ∘ t) (e ∘ u) := by
    intro u hu
    induction hu with
    | refl => exact .refl
    | tail _ hm ih =>
      obtain ⟨hb, i, hi, hj⟩ := hm
      exact ih.tail ⟨ap hb, i, e.map_rel_iff.2 hi, fun j h => congrArg e (hj j h)⟩
  exact key _ hr

/-- **Theorem 1.2.** For every sufficiently large `n` there is a graph `G` on `n` vertices with
`max {ω(G), α(G)} < exp ((log n) ^ (99 / 100))` that contains no induced copy of any graph `H`
which admits a rotation. -/
theorem theorem_1_2 : ∀ᶠ n : ℕ in atTop, ∃ G : SimpleGraph (Fin n),
    ((max G.cliqueNum G.indepNum : ℕ) : ℝ) < Real.exp (Real.log n ^ (99 / 100 : ℝ)) ∧
    ∀ (β : Type u) (H : SimpleGraph β), TokensRotate H → IsEmpty (H ↪g G) := by
  refine LongHoles.main_theorem.mono ?_
  rintro n ⟨G, h, hi, hk⟩
  have e : (1 - 1 / 100 : ℝ) = 99 / 100 := by norm_num
  rw [e] at hi hk
  refine ⟨G, ?_, fun β H hH => ⟨fun f => ?_⟩⟩
  · rw [Nat.cast_max]
    exact max_lt hk hi
  · exact (h n G (Or.inl (rotation_of_embedding f hH))).false (Embedding.refl)

/-- **Conjecture 1.1 is false.** The conjecture is written out in full, with the lower bound required
only for sufficiently large `n`. -/
theorem conjecture_1_1_false :
    ¬ ∀ {α : Type u} [Fintype α] [DecidableEq α] (H : SimpleGraph α),
      ∃ c > (0 : ℝ), ∀ᶠ n : ℕ in atTop, ∀ G : SimpleGraph (Fin n),
        (¬ ∃ f : α ↪ Fin n, H = G.comap f) →
        (G.indepNum : ℝ) ≥ (n : ℝ) ^ c ∨ (G.cliqueNum : ℝ) ≥ (n : ℝ) ^ c := Six.erdos_61

/-- Conjecture 1.1 fails for every graph that admits a rotation. -/
theorem rotation_fails {k : ℕ} (H : SimpleGraph (Fin k)) (h : TokensRotate H) :
    ¬ LongHoles.ErdosHajnal H := LongHoles.tokensRotate_fails H h

/-- Conjecture 1.1 also fails for the complement of every graph that admits a rotation. -/
theorem rotation_fails_compl {k : ℕ} (H : SimpleGraph (Fin k)) (h : TokensRotate H) :
    ¬ LongHoles.ErdosHajnal Hᶜ := by
  rintro ⟨c, hc, he⟩
  refine LongHoles.tokensRotate_fails H h ⟨c, hc, he.mono fun n hn G hG => ?_⟩
  have hf : ¬ ∃ f : Fin k ↪ Fin n, Hᶜ = Gᶜ.comap f := by
    rintro ⟨f, hf⟩
    refine hG ⟨f, compl_injective (hf.trans ?_)⟩
    ext x y
    simp only [compl_adj, comap_adj, f.injective.ne_iff]
  simpa only [indepNum_compl, cliqueNum_compl, or_comm] using hn Gᶜ hf

/-- **Corollary 1.3, cycles.** Conjecture 1.1 fails for every cycle of length at least seven. -/
theorem corollary_1_3_cycles {l : ℕ} (hl : 7 ≤ l) : ¬ LongHoles.ErdosHajnal (cycleGraph l) :=
  LongHoles.cycle_fails hl

/-- The tree on nine vertices obtained by subdividing each edge of `K_{1,4}` once. The centre is
`0`, its neighbours are `1, 2, 3, 4`, and the leaf next to `i` is `i + 4`. -/
def spider : SimpleGraph (Fin 9) :=
  fromRel fun x y => (x = 0 ∧ 1 ≤ y.val ∧ y.val ≤ 4) ∨ (1 ≤ x.val ∧ y.val = x.val + 4)

instance : DecidableRel spider.Adj := by unfold spider; infer_instance

theorem spider_rotates : TokensRotate spider := by
  have hc : spider.Connected := by
    apply (connected_iff_exists_forall_reachable _).mpr
    refine ⟨0, fun x => ?_⟩
    have h : ∀ i : Fin 9, i = 0 ∨ spider.Adj 0 i ∨ ∃ j : Fin 9, spider.Adj 0 j ∧ spider.Adj j i := by
      decide
    rcases h x with h | h | ⟨_, ha, hb⟩
    · subst x; exact Reachable.refl _
    · exact h.reachable
    · exact ha.reachable.trans hb.reachable
  refine LongHoles.leaves_tokensRotate hc (a := ![1, 2, 3, 4]) (by decide) ?_
  unfold LongHoles.IsInnerLeaf LongHoles.IsLeaf
  decide

/-- **Corollary 1.3, trees.** Conjecture 1.1 fails for every tree, and in fact for every graph,
with an induced copy of the nine-vertex tree. That almost all trees contain this tree is a theorem
from the literature, which is not formalized here. -/
theorem corollary_1_3_trees {k : ℕ} (T : SimpleGraph (Fin k)) (h : Nonempty (spider ↪g T)) :
    ¬ LongHoles.ErdosHajnal T :=
  rotation_fails T (h.elim fun e => rotation_of_embedding e spider_rotates)

/-- The consequence for colouring: if `T` admits a rotation, then the chromatic number of graphs
without an induced copy of `T` is not bounded by a polynomial in the clique number. -/
theorem no_polynomial_bound {k : ℕ} (T : SimpleGraph (Fin k)) (h : TokensRotate T) :
    ¬ ∃ p : Polynomial ℕ, ∀ (n : ℕ) (G : SimpleGraph (Fin n)), IsEmpty (T ↪g G) →
      G.Colorable (p.eval G.cliqueNum) :=
  LongHoles.no_polynomial_colouring T (Or.inl h)

/-! ### The six-cycle and `S_{2,2,2}` -/

/-- No rotation exists on the six-cycle, so Theorem 1.2 does not apply to it. -/
theorem six_cycle_no_rotation : ¬ TokensRotate (cycleGraph 6) := LongHoles.not_tokensRotate_six

/-- For every `ε > 0` there is a constant `K` such that for every sufficiently large `n` some graph
on `n` vertices has no induced cycle of length at least six and no induced `S_{2,2,2}`, while its
independence number is at most `K` and its clique number is less than `n ^ ε`. -/
theorem six_cycle_and_S222 (ε : ℝ) (he : 0 < ε) :
    ∃ K : ℕ, ∀ᶠ n : ℕ in atTop, ∃ G : SimpleGraph (Fin n),
      (∀ l : ℕ, 6 ≤ l → IsEmpty (cycleGraph l ↪g G)) ∧ IsEmpty (Six.S222 ↪g G) ∧
      G.indepNum ≤ K ∧ (G.cliqueNum : ℝ) < (n : ℝ) ^ ε := Six.main_theorem ε he

/-- The conjecture is false for the six-cycle. -/
theorem six_cycle_fails : ¬ LongHoles.ErdosHajnal (cycleGraph 6) := Six.not_eh_C6

/-- The conjecture is false for `S_{2,2,2}`. -/
theorem S222_fails : ¬ LongHoles.ErdosHajnal Six.S222 := by
  rintro ⟨c, hc, h⟩
  obtain ⟨K, hK⟩ := Six.allOrders c hc
  obtain ⟨n, hn, G, hf, -, hi, hk⟩ := (h.and hK).exists
  refine (hn G ?_).elim (not_le.mpr hi) (not_le.mpr hk)
  rintro ⟨f, hf'⟩
  apply (hf _ .subdiv).false
  rw [hf']
  exact SimpleGraph.Embedding.comap f G

end ErdosHajnal
