module

public import LongHoles.General
public import LongHoles.Growth
public import LongHoles.Sampling
public import LongHoles.ThreeVertices
public import LongHoles.TokenLeaves
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Algebra.Polynomial.Eval.Degree
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex

/-!
# Counterexamples to the Erdős–Hajnal conjecture

Let `H` be a finite graph on which three tokens can be rotated, see `TokensRotate`, a finite
graph with three suitable vertices at pairwise distance at least six, see `ThreeVertices`, or more
generally a finite graph that satisfies the condition `General`. Then the Erdős–Hajnal conjecture
is false for `H`. More precisely, for every large `n` there is one graph on
`n` vertices which contains none of these graphs `H` as an induced subgraph, and in which all
cliques and independent sets have fewer than `exp ((log n) ^ (1 - 1 / 100))` vertices.
-/

open SimpleGraph Finset Filter

namespace LongHoles

public section

/-! ### The statements -/

/-- For the graph `H` the conjectured lower bound holds with some positive exponent for all graphs
of sufficiently large order. -/
@[expose] def ErdosHajnal {α : Type*} (H : SimpleGraph α) : Prop :=
  ∃ c > (0 : ℝ), ∀ᶠ n : ℕ in atTop, ∀ G : SimpleGraph (Fin n),
    (¬ ∃ f : α ↪ Fin n, H = G.comap f) →
    (G.indepNum : ℝ) ≥ (n : ℝ) ^ c ∨ (G.cliqueNum : ℝ) ≥ (n : ℝ) ^ c

/-- `H` has three vertices, pairwise at distance at least six, such that after deleting the closed
neighbourhood of any of them the other two lie in one component. -/
@[expose] def ThreeVertices {β : Type*} (H : SimpleGraph β) : Prop :=
  ∃ B : Finset β, 3 ≤ B.card ∧ Asteroidal H B ∧
    ∀ b ∈ B, ∀ c ∈ B, b ≠ c → ∀ p : H.Walk b c, 6 ≤ p.length

/-- The excluded graphs: three tokens can be rotated, or there are three suitable vertices, or the
general condition holds. -/
@[expose] def Excluded {β : Type*} (H : SimpleGraph β) : Prop :=
  TokensRotate H ∨ ThreeVertices H ∨ General H

/-! ### The graph at one value of the parameters -/

/-- Restrict a word model along a map. -/
@[expose] noncomputable def WordData.pull {V β ι α Q κ : Type*} [Fintype κ] (D : WordData V ι α Q κ)
    (f : β → V) : WordData β ι α Q κ where
  word x := D.word (f x)
  valid := D.valid
  outside := D.outside
  coeff := D.coeff
  coeff_ne := D.coeff_ne
  coeff_inj := D.coeff_inj
  vec := D.vec
  f := D.f
  fixed hS j hj l hl x y := D.fixed hS j hj l hl (f x) (f y)

/-- The complement of an excluded graph is not an induced subgraph of the graph of a word model. -/
theorem excluded_compl {V β α Q κ : Type*} {ι : Type} [Fintype κ] (D : WordData V ι α Q κ)
    {H : SimpleGraph β} (h : Excluded H) : IsEmpty (Hᶜ ↪g D.graph) := by
  refine ⟨fun e => ?_⟩
  have hH : ∀ x y, (D.pull e).graph.Adj x y ↔ x ≠ y ∧ ¬ H.Adj x y := by
    intro x y
    rw [← SimpleGraph.compl_adj, ← e.map_rel_iff]
    rfl
  rcases h with h | ⟨B, hB, hA, hd⟩ | h
  · exact no_rotation (D := D.pull e) hH h
  · exact no_three (D := D.pull e) hH hB hA hd
  · exact no_general (D := D.pull e) hH h

/-- There is a graph on `n` vertices that contains none of the excluded graphs, has independence
number at most `m` and clique number less than `m ^ 24`. -/
@[expose] def Avoids (n m : ℕ) : Prop :=
  ∃ G : SimpleGraph (Fin n),
    (∀ (k : ℕ) (H : SimpleGraph (Fin k)), Excluded H → IsEmpty (H ↪g G)) ∧
    G.indepNum ≤ m ∧ G.cliqueNum < m ^ 24

private theorem of_sample {V : Type*} [Finite V] {n m : ℕ}
    (G : SimpleGraph V) (X : Finset V) (hX : X.card = n)
    (h4 : ∀ (k : ℕ) (H : SimpleGraph (Fin k)), Excluded H → IsEmpty (Hᶜ ↪g G))
    (hcl : G.cliqueNum ≤ m)
    (hi : ∀ K ⊆ X, G.IsIndepSet (K : Set V) → K.card < m ^ 24) :
    Avoids n m := by
  classical
  let e := (Fintype.equivFinOfCardEq (show Fintype.card ↥X = n by simpa using hX)).symm
  let f : Fin n ↪ V := e.toEmbedding.trans (Function.Embedding.subtype _)
  have back : ∀ {k : ℕ} (H : SimpleGraph (Fin k)), IsEmpty (Hᶜ ↪g G) →
      IsEmpty (H ↪g (G.comap f)ᶜ) := by
    intro k H hE
    refine ⟨fun h => ?_⟩
    have h' : Hᶜ ↪g G.comap f := by
      simpa only [compl_compl] using SimpleGraph.Embedding.complEquiv h
    exact hE.false ((SimpleGraph.Embedding.comap f G).comp h')
  refine ⟨(G.comap f)ᶜ, fun k H hH => back _ (h4 k H hH), ?_, ?_⟩
  · rw [indepNum_compl]
    obtain ⟨s, hs⟩ := (G.comap f).exists_isNClique_cliqueNum
    have h := IsNClique.mono (map_comap_le f G) (hs.map (f := f))
    rw [← h.card_eq]
    exact h.isClique.card_le_cliqueNum.trans hcl
  · have heq : (G.comap f)ᶜ = Gᶜ.comap f := by
      ext x y
      simp only [compl_adj, comap_adj, f.injective.ne_iff]
    rw [heq]
    obtain ⟨s, hs⟩ := (Gᶜ.comap f).exists_isNClique_cliqueNum
    have h := IsNClique.mono (map_comap_le f Gᶜ) (hs.map (f := f))
    rw [← h.card_eq]
    refine hi (s.map f) ?_ ?_
    · intro x hx
      obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hx
      exact (e i).property
    · rw [← isClique_compl]
      exact h.isClique

/-- The construction: `m a ^ a` vertices and no homogeneous set with `m a ^ 24` vertices. -/
theorem avoids_at {a : ℕ} (ha : 10 ^ 27 ≤ a) : Avoids (Nine.Num.m a ^ a) (Nine.Num.m a) := by
  classical
  have hb := Nine.Num.budget ha
  have hr : 0 < Nine.Num.r a := by have := Nine.Num.r_ge ha; omega
  let o : Fin (Nine.Num.p a) → Fin (Nine.Num.r a) := fun _ => ⟨0, hr⟩
  obtain ⟨g, hg⟩ := Nine.Num.exists_maps ha
  obtain ⟨W, hW, hc⟩ := Nine.exists_constant g
  let D := Nine.model g o W hc hb.hsd
  have hlo := Nine.Num.words_large ha hW
  have hhi : W.card ≤ Nine.Num.m a ^ Nine.Num.d a := by
    simpa only [Fintype.card_fun, Fintype.card_fin] using Finset.card_le_univ W
  obtain ⟨X, _, hX, hsmall⟩ := exists_erdos_sample D.graph Finset.univ (Nine.Num.m a) a
    (Nine.Num.d a) (le_trans (by norm_num) ha) hb.hd (Nine.Num.d_lt_m ha) (by simpa using hlo)
    (by simpa using hhi) (fun T _ hT => Nine.large_degree hb hg o hc T hT)
  exact of_sample D.graph X hX (fun _ _ h => excluded_compl D h)
    ((Nine.cliqueNum_le hr hb.hρ).trans (Nine.Num.clique_le ha)) hsmall

/-- Pass to an induced subgraph. -/
theorem Avoids.mono {n n' m : ℕ} (h : Avoids n m) (hn : n' ≤ n) : Avoids n' m := by
  obtain ⟨G, h1, h2, h3⟩ := h
  let f : Fin n' ↪ Fin n := Fin.castLEEmb hn
  have hcl : ∀ F : SimpleGraph (Fin n), (F.comap f).cliqueNum ≤ F.cliqueNum := by
    intro F
    obtain ⟨s, hs⟩ := (F.comap f).exists_isNClique_cliqueNum
    have h := IsNClique.mono (map_comap_le f F) (hs.map (f := f))
    exact h.card_eq ▸ h.isClique.card_le_cliqueNum
  refine ⟨G.comap f, fun k H hH => ⟨fun e => ?_⟩, ?_, (hcl G).trans_lt h3⟩
  · exact (h1 k H hH).false ((SimpleGraph.Embedding.comap f G).comp e)
  · have heq : (G.comap f)ᶜ = Gᶜ.comap f := by
      ext x y
      simp only [compl_adj, comap_adj, f.injective.ne_iff]
    rw [← cliqueNum_compl, heq]
    exact (hcl Gᶜ).trans (by rw [cliqueNum_compl]; exact h2)

/-! ### The main theorem -/

/-- **Main theorem.** For every sufficiently large `n` there is a graph `G` on `n` vertices such that
every clique and every independent set of `G` has fewer than `exp ((log n) ^ (1 - 1 / 100))` vertices,
and such that `G` has no induced subgraph on which three tokens can be rotated and no induced
subgraph with three suitable vertices. -/
theorem main_theorem : ∀ᶠ n : ℕ in atTop, ∃ G : SimpleGraph (Fin n),
    (∀ (k : ℕ) (H : SimpleGraph (Fin k)), Excluded H → IsEmpty (H ↪g G)) ∧
    (G.indepNum : ℝ) < Real.exp (Real.log n ^ (1 - 1 / 100 : ℝ)) ∧
    (G.cliqueNum : ℝ) < Real.exp (Real.log n ^ (1 - 1 / 100 : ℝ)) := by
  obtain ⟨C, hC⟩ := Nine.Num.exists_exponent
  let b := max (10 ^ 27) ((24 * C) ^ 100 + 1)
  have hb : 10 ^ 27 ≤ b := le_max_left _ _
  refine eventually_atTop.mpr ⟨Nine.Num.m b ^ b, fun n hn => ?_⟩
  obtain ⟨a, hab, h1, h2⟩ := Nine.Num.exists_between hb hn
  have ha : 10 ^ 27 ≤ a := hb.trans hab
  have hlarge : (24 * C) ^ 100 < a := lt_of_lt_of_le (Nat.lt_succ_self _) ((le_max_right _ _).trans hab)
  obtain ⟨G, h3, h4, h5⟩ := (avoids_at (show 10 ^ 27 ≤ a + 1 by omega)).mono h2
  have hbound := Nine.Num.bound hC ha hlarge h1
  have h4' : G.indepNum ≤ Nine.Num.m (a + 1) ^ 24 := h4.trans (Nat.le_self_pow (by norm_num) _)
  refine ⟨G, h3, lt_of_le_of_lt ?_ hbound, lt_trans ?_ hbound⟩
  · exact_mod_cast h4'
  · exact_mod_cast h5

/-- The bound of the main theorem is smaller than every power of `n`. -/
theorem bound_lt_rpow {c : ℝ} (hc : 0 < c) :
    ∀ᶠ n : ℕ in atTop, Real.exp (Real.log n ^ (1 - 1 / 100 : ℝ)) < (n : ℝ) ^ c := by
  have h1 : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have h2 : Tendsto (fun x : ℝ => c * x ^ (1 / 100 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num)).const_mul_atTop hc
  filter_upwards [h1.eventually_gt_atTop 0, (h2.comp h1).eventually_gt_atTop 1,
    eventually_gt_atTop 0] with n hn0 hn1 hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [Real.rpow_def_of_pos hn', Real.exp_lt_exp]
  have hs : Real.log n = Real.log n ^ (1 - 1 / 100 : ℝ) * Real.log n ^ (1 / 100 : ℝ) := by
    rw [← Real.rpow_add hn0]
    norm_num
  have hp : 0 < Real.log n ^ (1 - 1 / 100 : ℝ) := Real.rpow_pos_of_pos hn0 _
  simp only [Function.comp_apply] at hn1
  calc
    Real.log n ^ (1 - 1 / 100 : ℝ) = Real.log n ^ (1 - 1 / 100 : ℝ) * 1 := (mul_one _).symm
    _ < Real.log n ^ (1 - 1 / 100 : ℝ) * (c * Real.log n ^ (1 / 100 : ℝ)) :=
      mul_lt_mul_of_pos_left hn1 hp
    _ = Real.log n ^ (1 - 1 / 100 : ℝ) * Real.log n ^ (1 / 100 : ℝ) * c := by ring
    _ = Real.log n * c := by rw [← hs]

/-- The Erdős–Hajnal conjecture is false for every excluded graph. -/
theorem excluded_fails {k : ℕ} (H : SimpleGraph (Fin k)) (h : Excluded H) : ¬ ErdosHajnal H := by
  rintro ⟨c, hc, he⟩
  obtain ⟨n, hn, ⟨G, h4, hi, hk⟩, hb⟩ := (he.and (main_theorem.and (bound_lt_rpow hc))).exists
  have hf : ¬ ∃ f : Fin k ↪ Fin n, H = G.comap f := by
    rintro ⟨f, hf⟩
    apply (h4 k H h).false
    rw [hf]
    exact SimpleGraph.Embedding.comap f G
  exact (hn G hf).elim (not_le.mpr (hi.trans hb)) (not_le.mpr (hk.trans hb))

/-! ### Consequences -/

/-- The Erdős–Hajnal conjecture is false for every graph on which three tokens can be rotated. -/
theorem tokensRotate_fails {k : ℕ} (H : SimpleGraph (Fin k)) (h : TokensRotate H) :
    ¬ ErdosHajnal H := excluded_fails H (Or.inl h)

/-- The conjecture is false for every graph with three suitable vertices. -/
theorem threeVertices_fails {k : ℕ} (H : SimpleGraph (Fin k)) (h : ThreeVertices H) :
    ¬ ErdosHajnal H := excluded_fails H (Or.inr (Or.inl h))

/-- The conjecture is false for every graph that satisfies the general condition. -/
theorem general_fails {k : ℕ} (H : SimpleGraph (Fin k)) (h : General H) :
    ¬ ErdosHajnal H := excluded_fails H (Or.inr (Or.inr h))

/-- The conjecture is false for every cycle of length at least seven. -/
theorem cycle_fails {ℓ : ℕ} (hℓ : 7 ≤ ℓ) : ¬ ErdosHajnal (cycleGraph ℓ) :=
  tokensRotate_fails _ (cycle_tokensRotate hℓ)

/-- The conjecture is false for a connected graph, in particular for a tree, if four leaves remain
after all its leaves are deleted. -/
theorem leaves_fails {k : ℕ} {H : SimpleGraph (Fin k)} (hc : H.Connected) {a : Fin 4 → Fin k}
    (ha : Function.Injective a) (hl : ∀ i, IsInnerLeaf H (a i)) : ¬ ErdosHajnal H :=
  tokensRotate_fails _ (leaves_tokensRotate hc ha hl)

/-- The number of vertices is at most the independence number times the number of colours. -/
theorem card_le_of_colorable {n c : ℕ} {G : SimpleGraph (Fin n)} (h : G.Colorable c) :
    n ≤ G.indepNum * c := by
  classical
  obtain ⟨C⟩ := h
  have h1 : (Finset.univ : Finset (Fin n)).card ≤ G.indepNum * (Finset.univ : Finset (Fin c)).card :=
    Finset.card_le_mul_card_image_of_maps_to (f := C) (fun _ _ => Finset.mem_univ _) _
      fun b _ => by
        refine IsIndepSet.card_le_indepNum ?_
        intro x hx y hy hxy hadj
        have hx' := (Finset.mem_filter.1 hx).2
        have hy' := (Finset.mem_filter.1 hy).2
        exact C.valid hadj (hx'.trans hy'.symm)
  simpa using h1

theorem eval_le_pow (p : Polynomial ℕ) {x : ℕ} (hx : 1 ≤ x) :
    p.eval x ≤ p.eval 1 * x ^ p.natDegree := by
  rw [Polynomial.eval_eq_sum_range, Polynomial.eval_eq_sum_range, Finset.sum_mul]
  refine Finset.sum_le_sum fun i hi => ?_
  rw [one_pow, mul_one]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hx (by
    have := Finset.mem_range.1 hi
    omega))

/-- For an excluded graph `H` there is no polynomial `p` such that every finite graph `G` without
an induced subgraph `H` can be coloured with `p(ω(G))` colours. For trees this disproves the
polynomial form of the Gyárfás–Sumner conjecture. -/
theorem no_polynomial_colouring {k : ℕ} (H : SimpleGraph (Fin k)) (h : Excluded H) :
    ¬ ∃ p : Polynomial ℕ, ∀ (n : ℕ) (G : SimpleGraph (Fin n)), IsEmpty (H ↪g G) →
      G.Colorable (p.eval G.cliqueNum) := by
  rintro ⟨p, hp⟩
  let A := p.eval 1
  let a := max (10 ^ 27) (max (24 * p.natDegree + 2) (A + 1))
  have ha : 10 ^ 27 ≤ a := le_max_left _ _
  have ha1 : 24 * p.natDegree + 2 ≤ a := (le_max_left _ _).trans (le_max_right _ _)
  have ha2 : A + 1 ≤ a := (le_max_right _ _).trans (le_max_right _ _)
  obtain ⟨G, h4, hi, hk⟩ := avoids_at ha
  have hm2 : 1 < Nine.Num.m a := Nine.Num.m_gt ha
  have hdm := Nine.Num.d_lt_m ha
  have hd := Nine.Num.d_ge (a := a)
  generalize Nine.Num.m a = m at *
  have hmA : A + 1 ≤ m := by omega
  have h1 := card_le_of_colorable (hp _ G (h4 k H h))
  have hmono : p.eval G.cliqueNum ≤ p.eval (m ^ 24) := by
    rw [Polynomial.eval_eq_sum_range, Polynomial.eval_eq_sum_range]
    exact Finset.sum_le_sum fun i _ => Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hk.le _)
  have h2 : p.eval (m ^ 24) ≤ A * (m ^ 24) ^ p.natDegree :=
    eval_le_pow p (Nat.one_le_pow _ _ (by omega))
  have h3 : m ^ a ≤ m * (A * (m ^ 24) ^ p.natDegree) :=
    h1.trans (Nat.mul_le_mul hi (hmono.trans h2))
  have h4' : m * (A * (m ^ 24) ^ p.natDegree) < m * (m * (m ^ 24) ^ p.natDegree) :=
    Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_pos_right (by omega) (by positivity)) (by omega)
  have h5 : m * (m * (m ^ 24) ^ p.natDegree) = m ^ (24 * p.natDegree + 2) := by
    rw [← pow_mul]; ring
  have h6 : m ^ (24 * p.natDegree + 2) ≤ m ^ a := Nat.pow_le_pow_right (by omega) ha1
  exact absurd (h3.trans_lt h4') (not_lt.mpr (h5 ▸ h6))

end

end LongHoles
