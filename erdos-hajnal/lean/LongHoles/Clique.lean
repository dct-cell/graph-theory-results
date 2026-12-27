module

public import Mathlib.Algebra.Ring.Commute
public import Mathlib.Data.Nat.Dist
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Combinatorics.Pigeonhole
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Data.Set.Card
public import LongHoles.Geometry

/-!
# Cliques in the graph on words

A minimal agreement set in a clique is common to all its vertices.
A single output coordinate then partitions the entire clique into at
most `q` smaller cliques with strictly larger agreement sets.
-/

@[expose] public section

namespace LongHoles

open Finset

section

variable {V ι W Q : Type*} [Finite ι]
  {G : SimpleGraph V} {S : V → V → Set ι} {w : V → V → W}

/-- The least agreement set of a nontrivial clique is attained on an edge. -/
theorem LocalRules.leastAgreement (L : LocalRules G S w)
    {K : Finset V} (hK : G.IsClique K) (h : 1 < K.card) :
    ∃ x ∈ K, ∃ y ∈ K, x ≠ y ∧ ∀ u ∈ K, ∀ v ∈ K, S x y ⊆ S u v := by
  classical
  obtain ⟨x, hx, z, hz, hxz⟩ := one_lt_card.mp h
  obtain ⟨y, hy, hmin⟩ := (K.erase x).exists_min_image (fun y => (S x y).ncard)
    ⟨z, mem_erase.mpr ⟨hxz.symm, hz⟩⟩
  obtain ⟨hyx, hyK⟩ := mem_erase.mp hy
  refine ⟨x, hx, y, hyK, hyx.symm, ?_⟩
  have hroot : ∀ u ∈ K, S x y ⊆ S x u := by
    intro u hu
    by_cases hux : u = x
    · subst u
      intro i hi
      have hm : i ∈ S y x ∩ S y x := by rw [L.symm y x]; exact ⟨hi, hi⟩
      rw [L.inter y x x] at hm
      exact hm.2
    by_cases hyu : y = u
    · exact hyu ▸ Set.Subset.rfl
    rcases L.comparable (hK hx hyK hyx.symm) (hK hx hu (Ne.symm hux))
        (hK hyK hu hyu) with hsub | hsub
    · exact hsub
    · exact (Set.eq_of_subset_of_ncard_le hsub
        (hmin u (mem_erase.mpr ⟨hux, hu⟩))).symm.subset
  intro u hu v hv i hi
  have hm : i ∈ S x u ∩ S x v := ⟨hroot u hu hi, hroot v hv hi⟩
  rw [L.inter x u v] at hm
  exact hm.2

/-- If edge agreement sizes are below `b`, and all pairs in a clique agree
in at least `b - n` places, the clique has at most `|Q| ^ n` vertices.
The only colouring requirement concerns one exact agreement set at a time. -/
theorem LocalRules.cliqueBound [Fintype Q] [Nonempty Q] (L : LocalRules G S w)
    (color : ∀ x y, G.Adj x y →
      ∃ c : V → Q, ∀ u v, G.Adj u v → S u v = S x y → c u ≠ c v)
    {b : ℕ} (cap : ∀ x y, G.Adj x y → (S x y).ncard < b)
    (n : ℕ) {K : Finset V} (hK : G.IsClique K)
    (depth : ∀ x ∈ K, ∀ y ∈ K, x ≠ y → b ≤ (S x y).ncard + n) :
    K.card ≤ Fintype.card Q ^ n := by
  classical
  induction n generalizing K with
  | zero =>
    rw [pow_zero]
    apply le_of_not_gt
    intro h
    obtain ⟨x, hx, y, hy, hxy⟩ := one_lt_card.mp h
    exact (cap x y (hK hx hy hxy)).not_ge (depth x hx y hy hxy)
  | succ n ih =>
    by_cases h : K.card ≤ 1
    · exact h.trans (Nat.one_le_pow _ _ Fintype.card_pos)
    obtain ⟨x, hx, y, hy, hxy, hmin⟩ := L.leastAgreement hK (lt_of_not_ge h)
    obtain ⟨c, hc⟩ := color x y (hK hx hy hxy)
    rw [pow_succ']
    apply le_of_not_gt
    intro hbig
    obtain ⟨a, -, ha⟩ := exists_lt_card_fiber_of_mul_lt_card_of_maps_to
      (s := K) (t := univ) (f := c) (fun _ _ => mem_univ _) hbig
    refine ha.not_ge (ih (K := K.filter fun u => c u = a)
      (hK.subset (coe_subset.mpr (filter_subset _ K))) ?_)
    intro u hu v hv huv
    obtain ⟨huK, hu'⟩ := mem_filter.mp hu
    obtain ⟨hvK, hv'⟩ := mem_filter.mp hv
    have hne : S x y ≠ S u v := fun he =>
      hc u v (hK huK hvK huv) he.symm (hu'.trans hv'.symm)
    have hlt := Set.ncard_lt_ncard
      (Set.ssubset_iff_subset_ne.mpr ⟨hmin u huK v hvK, hne⟩)
    have hdep := depth x hx y hy hxy
    omega

end

end LongHoles
