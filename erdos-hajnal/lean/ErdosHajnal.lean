module

public import ErdosHajnal.Colouring
public import ErdosHajnal.Examples
public import ErdosHajnal.MainTheorem
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-!
# Counterexamples to the Erdős–Hajnal conjecture (Section 1)

The consequences of Theorem 1.2 for Conjecture 1.1. Theorem 1.2 is `theorem_1_2` in
`ErdosHajnal.MainTheorem`, and its consequence for graph colouring is `no_polynomial_bound` in
`ErdosHajnal.Colouring`.

An induced copy of `H` in a graph `G` on `Fin n` is an injective map `f` with `H = G.comap f`, and
`G` is `H`-free if there is no such map.
-/

@[expose] public section

open SimpleGraph Filter

namespace ErdosHajnal

universe u

/-- **Conjecture 1.1** holds for `H`: for some `c > 0`, every `H`-free graph on `n` vertices has a
clique or an independent set of size at least `n ^ c`. The bound is only required for large `n`,
which makes the negation stronger. -/
def Conjecture_1_1 {α : Type u} (H : SimpleGraph α) : Prop :=
  ∃ c > (0 : ℝ), ∀ᶠ n : ℕ in atTop, ∀ G : SimpleGraph (Fin n),
    (¬ ∃ f : α ↪ Fin n, H = G.comap f) →
    (G.indepNum : ℝ) ≥ (n : ℝ) ^ c ∨ (G.cliqueNum : ℝ) ≥ (n : ℝ) ^ c

/-- The bound (1.1) in Theorem 1.2 is `n ^ o(1)`: for large `n` it is smaller than `n ^ c`, for
every fixed `c > 0`. -/
theorem bound_lt_rpow {c : ℝ} (hc : 0 < c) :
    ∀ᶠ n : ℕ in atTop, Real.exp (Real.log n ^ (99 / 100 : ℝ)) < (n : ℝ) ^ c := by
  have hlog : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hpow : Tendsto (fun n : ℕ => Real.log n ^ (1 / 100 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num)).comp hlog
  filter_upwards [eventually_gt_atTop 0, hlog.eventually_gt_atTop 0,
    hpow.eventually_gt_atTop c⁻¹] with n hn h0 h1
  rw [Real.rpow_def_of_pos (Nat.cast_pos.2 hn), Real.exp_lt_exp]
  calc
    Real.log n ^ (99 / 100 : ℝ) = Real.log n ^ (99 / 100 : ℝ) * c⁻¹ * c := by field_simp
    _ < Real.log n ^ (99 / 100 : ℝ) * Real.log n ^ (1 / 100 : ℝ) * c := by gcongr
    _ = Real.log n * c := by rw [← Real.rpow_add h0]; norm_num

/-- Conjecture 1.1 fails for every graph `H` that admits a rotation, by Theorem 1.2. -/
theorem rotation_fails {α : Type u} (H : SimpleGraph α) (h : AdmitsRotation H) :
    ¬ Conjecture_1_1 H := by
  rintro ⟨c, hc, he⟩
  obtain ⟨n, hn, ⟨G, hG, hfree⟩, hb⟩ := (he.and (theorem_1_2.and (bound_lt_rpow hc))).exists
  have hlt := hG.trans hb
  rw [Nat.cast_max, max_lt_iff] at hlt
  refine (hn G ?_).elim hlt.2.not_ge hlt.1.not_ge
  rintro ⟨f, rfl⟩
  exact (hfree _ _ h).false (Embedding.comap f G)

/-- By taking complements, Conjecture 1.1 also fails for the complement of every graph `H` that
admits a rotation. -/
theorem rotation_fails_compl {α : Type u} (H : SimpleGraph α) (h : AdmitsRotation H) :
    ¬ Conjecture_1_1 Hᶜ := by
  rintro ⟨c, hc, he⟩
  refine rotation_fails H h ⟨c, hc, he.mono fun n hn G hG => ?_⟩
  have hG' : ¬ ∃ f : α ↪ Fin n, Hᶜ = Gᶜ.comap f := by
    rintro ⟨f, hf⟩
    refine hG ⟨f, compl_injective (hf.trans ?_)⟩
    ext x y
    simp only [compl_adj, comap_adj, f.injective.ne_iff]
  simpa only [indepNum_compl, cliqueNum_compl, or_comm] using hn Gᶜ hG'

/-- **Corollary 1.3, cycles.** Conjecture 1.1 fails for every cycle of length at least seven. -/
theorem corollary_1_3_cycles {l : ℕ} (hl : 7 ≤ l) : ¬ Conjecture_1_1 (cycleGraph l) :=
  rotation_fails _ (cycle_admitsRotation hl)

/-- If a graph `T` without cycles contains a connected graph `S`, then it contains `S` as an induced
subgraph. Indeed, if an edge of `T` joins two vertices of a copy of `S`, then it is the only path
between them in `T`, so it is the path between them in the copy. -/
private theorem isIndContained_of_isAcyclic {V W : Type*} {S : SimpleGraph V} {T : SimpleGraph W}
    (hS : S.Connected) (hT : T.IsAcyclic) (h : S.IsContained T) : S.IsIndContained T := by
  obtain ⟨f⟩ := h
  refine ⟨f.toEmbedding, fun {u v} => ⟨fun huv => ?_, f.toHom.map_adj⟩⟩
  obtain ⟨p, hp⟩ := hS.exists_isPath u v
  have he := (hT.subsingleton_path _ _).elim ⟨p.map f.toHom, hp.map f.injective⟩ (.singleton huv)
  have hl := congrArg (fun q => q.1.length) he
  exact Walk.adj_of_length_eq_one ((Walk.length_map _ _).symm.trans hl)

private theorem subdividedStar_connected : subdividedStar.Connected := by
  have h : ∀ i, i = 0 ∨ subdividedStar.Adj 0 i ∨
      ∃ j, subdividedStar.Adj 0 j ∧ subdividedStar.Adj j i := by decide
  refine (connected_iff_exists_forall_reachable _).2 ⟨0, fun i => ?_⟩
  obtain rfl | h | ⟨j, h1, h2⟩ := h i
  · exact .rfl
  · exact h.reachable
  · exact h1.reachable.trans h2.reachable

/-- **Corollary 1.3, trees.** Conjecture 1.1 fails for every tree `T`, and more generally for every
graph `T` without cycles, that contains the nine-vertex tree obtained from `K_{1,4}` by subdividing
each edge once. We do not assume that this subtree is induced; this follows since `T` has no cycle.
That almost all trees contain this nine-vertex tree is a theorem from the literature and is not
formalized. -/
theorem corollary_1_3_trees {α : Type u} (T : SimpleGraph α) (hT : T.IsAcyclic)
    (h : subdividedStar.IsContained T) : ¬ Conjecture_1_1 T := by
  obtain ⟨e⟩ := isIndContained_of_isAcyclic subdividedStar_connected hT h
  exact rotation_fails T (subdividedStar_admitsRotation.map e)

/-- **Conjecture 1.1 is false.** The conjecture is written out in full, and the bound is only
required for large `n`. -/
theorem conjecture_1_1_false :
    ¬ ∀ {α : Type u} [Fintype α] [DecidableEq α] (H : SimpleGraph α),
      ∃ c > (0 : ℝ), ∀ᶠ n : ℕ in atTop, ∀ G : SimpleGraph (Fin n),
        (¬ ∃ f : α ↪ Fin n, H = G.comap f) →
        (G.indepNum : ℝ) ≥ (n : ℝ) ^ c ∨ (G.cliqueNum : ℝ) ≥ (n : ℝ) ^ c := by
  intro h
  -- a copy of the cycle of length seven in the universe `u`
  let e : ULift.{u} (Fin 7) ≃ Fin 7 := Equiv.ulift
  exact rotation_fails ((cycleGraph 7).comap e)
    ((cycle_admitsRotation le_rfl).map (Iso.comap e _).symm.toEmbedding) (h _)

end ErdosHajnal
