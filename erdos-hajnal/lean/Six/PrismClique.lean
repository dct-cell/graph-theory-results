module

public import Six.PrismTriangle

namespace Six
open SimpleGraph Finset

variable {Ω V : Type} {G : SimpleGraph V} {D : PrismLabels Ω V} {q R : ℕ}

public theorem smallestOuter (g : PrismGeometry G D) {K : Finset V}
    (hK : G.IsClique K) (hcard : 1 < K.card) :
    ∃ x ∈ K, ∃ y ∈ K, x ≠ y ∧ ∀ u ∈ K, ∀ v ∈ K, D.P x y ⊆ D.P u v := by
  classical
  obtain ⟨x,hx,z,hz,hxz⟩ := one_lt_card.mp hcard
  obtain ⟨y,hy,hmin⟩ := (K.erase x).exists_min_image (fun v => (D.P x v).card)
    ⟨z, mem_erase.mpr ⟨hxz.symm,hz⟩⟩
  obtain ⟨hyx,hyK⟩ := mem_erase.mp hy
  refine ⟨x,hx,y,hyK,hyx.symm,?_⟩
  have hr : ∀ u ∈ K, D.P x y ⊆ D.P x u := by
    intro u hu
    by_cases hux : u = x
    · subst u
      rw [g.P_symm x y]
      exact g.through (Finset.Subset.refl _)
    by_cases hyu : y = u
    · subst u
      exact Finset.Subset.refl _
    rcases g.compare (x := x) (hK hyK hu hyu) with h|h
    · exact h
    · exact le_of_eq
        (Finset.eq_of_subset_of_card_le h (hmin u (mem_erase.mpr ⟨hux,hu⟩))).symm
  intro u hu v hv i hi
  exact g.trans (hr u hu hi) (hr v hv hi)

private theorem cliqueDepth (g : PrismGeometry G D) (r : PrismRank G D q R) (n : ℕ)
    {K : Finset V} (hK : G.IsClique K)
    (depth : ∀ u ∈ K, ∀ v ∈ K, u ≠ v → R + 1 ≤ r.rank (D.P u v) + n) :
    K.card ≤ q ^ n := by
  induction n generalizing K with
  | zero =>
    rw [pow_zero]
    apply le_of_not_gt
    intro h
    obtain ⟨x,hx,y,hy,hxy⟩ := one_lt_card.mp h
    have hp := (r.valid (hK hx hy hxy)).2
    have hh := depth x hx y hy hxy
    omega
  | succ n ih =>
    by_cases h : K.card ≤ 1
    · exact h.trans (Nat.one_le_pow _ _ r.pos)
    obtain ⟨x,hx,y,hy,hxy,hmin⟩ := smallestOuter g hK (lt_of_not_ge h)
    let c := r.color (D.P x y)
    rw [pow_succ']
    apply le_of_not_gt
    intro hbig
    have hg : (univ : Finset (Fin q)).card * q ^ n < K.card := by
      simpa only [card_univ, Fintype.card_fin] using hbig
    obtain ⟨a,-,ha⟩ := exists_lt_card_fiber_of_mul_lt_card_of_maps_to
      (s := K) (t := univ) (f := c) (fun _ _ => mem_univ _) hg
    refine ha.not_ge (ih (K := K.filter (fun u => c u = a))
      (hK.subset (coe_subset.mpr (filter_subset _ K))) ?_)
    intro u hu v hv huv
    obtain ⟨huK,hua⟩ := mem_filter.mp hu
    obtain ⟨hvK,hva⟩ := mem_filter.mp hv
    have hne : D.P x y ≠ D.P u v := by
      intro he
      have hc : r.color (D.P x y) u = r.color (D.P x y) v := hua.trans hva.symm
      rw [he] at hc
      exact r.change (hK huK hvK huv) hc
    have hlt := r.strict (hK hx hy hxy) (hK huK hvK huv)
      (Finset.ssubset_iff_subset_ne.mpr ⟨hmin u huK v hvK,hne⟩)
    have hh := depth x hx y hy hxy
    omega

/-- Split at a minimum-rank outer label of the clique. -/
public theorem prismCliqueNum_le [Finite V] (geom : PrismGeometry G D)
    (r : PrismRank G D q R) : G.cliqueNum ≤ q ^ R := by
  obtain ⟨K,hK⟩ := G.exists_isNClique_cliqueNum
  rw [← hK.card_eq]
  refine cliqueDepth geom r R hK.isClique ?_
  intro x hx y hy hxy
  have hh := (r.valid (hK.isClique hx hy hxy)).1
  omega

end Six
