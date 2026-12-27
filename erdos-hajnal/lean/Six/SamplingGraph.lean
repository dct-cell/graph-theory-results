module

public import Six.Sampling
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Maps

/-! Relabel the sampled induced subgraph and pass to its complement. -/

public section
namespace Six

open Finset SimpleGraph

theorem sample_pullback_clique {V W : Type*} [Finite W]
    (e : V ↪ W) (G : SimpleGraph W) :
    (G.comap e).cliqueNum ≤ G.cliqueNum := by
  obtain ⟨s,hs⟩ := (G.comap e).exists_isNClique_cliqueNum
  have h := IsNClique.mono (map_comap_le e G) (hs.map (f := e))
  rw [← h.card_eq]
  exact h.isClique.card_le_cliqueNum

theorem sample_pullback_indep {V W : Type*} [Finite W]
    (e : V ↪ W) (G : SimpleGraph W) :
    (G.comap e).indepNum ≤ G.indepNum := by
  have eq : (G.comap e)ᶜ = Gᶜ.comap e := by
    ext x y
    simp only [compl_adj,comap_adj,e.injective.ne_iff]
  rw [← cliqueNum_compl,eq,← cliqueNum_compl]
  exact sample_pullback_clique e Gᶜ

/-- The direction of the induced embedding keeps all hereditary conclusions
available, including ones beyond exclusion of the six-cycle. -/
theorem sample_restrict {V : Type*} {n b : ℕ} (G : SimpleGraph V) (W X : Finset V)
    (hXW : X ⊆ W) (hn : n ≤ X.card)
    (hi : ∀ K ⊆ X, G.IsIndepSet (K : Set V) → K.card < b) :
    ∃ H : SimpleGraph (Fin n), Nonempty (H ↪g (G.induce (W : Set V))ᶜ) ∧
      H.indepNum ≤ (G.induce (W : Set V)).cliqueNum ∧ H.cliqueNum < b := by
  classical
  let i := (Fin.castLEEmb hn).trans
    (Finset.equivFinOfCardEq (show X.card = X.card from rfl)).symm.toEmbedding
  let f : Fin n ↪ V := i.trans (Function.Embedding.subtype _)
  let g : Fin n ↪ ↥(W : Set V) :=
    ⟨fun j => ⟨f j,hXW (i j).property⟩,fun _ _ e => f.injective (congrArg (fun z : ↥(W : Set V) => z.val) e)⟩
  let H₀ := (G.induce (W : Set V))ᶜ
  refine ⟨H₀.comap g, ⟨SimpleGraph.Embedding.comap g H₀⟩, ?_, ?_⟩
  · exact (sample_pullback_indep g H₀).trans_eq indepNum_compl
  · have eq : H₀.comap g = Gᶜ.comap f := by
      ext x y
      simp only [H₀, compl_adj, comap_adj, f.injective.ne_iff, g.injective.ne_iff]
      rfl
    rw [eq]
    obtain ⟨s,hs⟩ := (Gᶜ.comap f).exists_isNClique_cliqueNum
    have h := IsNClique.mono (map_comap_le f Gᶜ) (hs.map (f := f))
    rw [← h.card_eq]
    refine hi (s.map f) ?_ ?_
    · intro x hx
      obtain ⟨j,_,rfl⟩ := mem_map.mp hx
      exact (i j).property
    · rw [← isClique_compl]
      exact h.isClique

theorem sample_graph_at {V : Type*} [DecidableEq V] {K : ℕ}
    {Forbid : ∀ {U : Type}, SimpleGraph U → Prop}
    (a h d m : ℕ) (G : SimpleGraph V) [DecidableRel G.Adj] (W : Finset V)
    (ha : 3*h+5 < a) (hd : 4*a < d) (hm : d^2 ≤ m)
    (hlo : m^(d-1) ≤ W.card) (hhi : W.card ≤ m^d)
    (hmax : ∀ T ⊆ W, m^(d-2*a) ≤ T.card →
      ∃ v ∈ T, T.card ≤ m^(3*h) * (T.filter (G.Adj v)).card)
    (hfree : ∀ {U : Type} (F : SimpleGraph U), Forbid F → IsEmpty (F ↪g (G.induce (W : Set V))ᶜ))
    (hc : (G.induce (W : Set V)).cliqueNum ≤ K) :
    ∃ H : SimpleGraph (Fin (m^a)),
      (∀ {U : Type} (F : SimpleGraph U), Forbid F → IsEmpty (F ↪g H)) ∧
      H.indepNum ≤ K ∧ H.cliqueNum < m^(3*h+2) := by
  obtain ⟨X,hXW,hX,hK⟩ := sample_at a h d m G W ha hd hm hlo hhi hmax
  obtain ⟨H,⟨f⟩,hi,hcl⟩ := sample_restrict G W X hXW hX.ge hK
  exact ⟨H,fun F hF => ⟨fun e => (hfree F hF).false (f.comp e)⟩,hi.trans hc,hcl⟩

end Six
