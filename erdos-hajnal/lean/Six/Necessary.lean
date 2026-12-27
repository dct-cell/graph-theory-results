module

public import Six.Main
public import Six.GeometryIntervals
public import Six.TraceEight

/-!
# Necessary conditions for a fixed graph to have the Erdős–Hajnal property

The necessary condition comes from the same examples as the main theorem.
It is stated separately so that no label definitions occur in the six-cycle result.
-/

@[expose] public section
namespace Six
open SimpleGraph Filter Finset

variable {V W : Type} {F : SimpleGraph V} {H : SimpleGraph W}

/-- The standard eventual, single-forbidden-induced-subgraph property. -/
def ErdosHajnal (F : SimpleGraph V) : Prop :=
  ∃ c > (0 : ℝ), ∀ᶠ n : ℕ in atTop, ∀ G : SimpleGraph (Fin n),
    (¬ ∃ f : V ↪ Fin n, F = G.comap f) →
    (G.indepNum : ℝ) ≥ (n : ℝ)^c ∨ (G.cliqueNum : ℝ) ≥ (n : ℝ)^c

theorem ErdosHajnal.compl (h : ErdosHajnal F) : ErdosHajnal Fᶜ := by
  obtain ⟨c,hc,hG⟩ := h
  refine ⟨c,hc,hG.mono ?_⟩
  intro n hn G hfree
  have hfree' : ¬ ∃ f : V ↪ Fin n, F = Gᶜ.comap f := by
    rintro ⟨f,hf⟩
    apply hfree
    refine ⟨f,?_⟩
    have he : Gᶜ.comap f = (G.comap f)ᶜ := by
      ext x y
      simp only [compl_adj, comap_adj, f.injective.ne_iff]
    rw [hf, he, compl_compl]
  simpa only [cliqueNum_compl, indepNum_compl] using (hn Gᶜ hfree').symm

theorem ErdosHajnal.pullback (h : ErdosHajnal H) (e : F ↪g H) : ErdosHajnal F := by
  obtain ⟨c,hc,hG⟩ := h
  refine ⟨c,hc,hG.mono ?_⟩
  intro n hn G hf
  apply hn G
  rintro ⟨g,hg⟩
  exact hf ⟨e.toEmbedding.trans g,e.comap_eq.symm.trans (congrArg (SimpleGraph.comap e) hg)⟩

theorem not_eh_of_forbidden (h : Forbidden F) : ¬ ErdosHajnal F := by
  rintro ⟨c,hc,hG⟩
  obtain ⟨_,he⟩ := allOrders c hc
  obtain ⟨n,hn,G,hf,_,hi,hk⟩ := (hG.and he).exists
  have no : ¬ ∃ f : V ↪ Fin n, F = G.comap f := by
    rintro ⟨f,hf'⟩
    apply (hf _ h).false
    rw [hf']
    exact SimpleGraph.Embedding.comap f G
  exact (hn G no).elim (not_le.mpr hi) (not_le.mpr hk)

theorem not_eh_cycle (ℓ : ℕ) (hl : 6 ≤ ℓ) : ¬ ErdosHajnal (cycleGraph ℓ) :=
  not_eh_of_forbidden (.hole ℓ hl)

theorem not_eh_S222 : ¬ ErdosHajnal S222 :=
  not_eh_of_forbidden .subdiv

theorem not_eh_of_contains (h : Forbidden F) (e : F ↪g H) : ¬ ErdosHajnal H :=
  fun he => not_eh_of_forbidden h (he.pullback e)

theorem not_eh_of_compl_contains (h : Forbidden F) (e : F ↪g Hᶜ) : ¬ ErdosHajnal H :=
  fun he => not_eh_of_contains h e he.compl

theorem ErdosHajnal.labels_compl (h : ErdosHajnal F) : HasCornerLabels Fᶜ := by
  by_contra hn
  exact not_eh_of_forbidden (.unlabelled F hn) h

theorem ErdosHajnal.labels (h : ErdosHajnal F) : HasCornerLabels F := by
  simpa only [compl_compl] using h.compl.labels_compl

/-- All induced bipartite subgraphs of F have interval orders on both sides. -/
theorem ErdosHajnal.biconvex (h : ErdosHajnal F) {X Y : Finset V}
    (hx : F.IsIndepSet X) (hy : F.IsIndepSet Y) (hd : Disjoint X Y) :
    Intervals.Consecutive F X Y ∧ Intervals.Consecutive F Y X := by
  obtain ⟨Ω,D,r⟩ := h.labels_compl
  simpa only [compl_compl] using Intervals.biconvex r
    (F.isClique_compl.mpr hx) (F.isClique_compl.mpr hy) hd

/-- VC dimension of the family of open neighbourhoods. -/
theorem ErdosHajnal.vcDim_le [Fintype V] [DecidableEq V] (h : ErdosHajnal F) :
    (Intervals.neighbourhoods F).vcDim ≤ 8 := by
  obtain ⟨_,_,r⟩ := h.labels
  obtain ⟨_,_,s⟩ := h.labels_compl
  exact Intervals.vcDim_le_eight r s

end Six
