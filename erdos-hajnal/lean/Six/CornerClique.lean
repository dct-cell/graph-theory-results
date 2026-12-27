module

public import Six.PrismClique
public import Six.CornerMoves

/-! A clique splits into at most two parts of strictly greater rank. -/

namespace Six
open SimpleGraph Finset

variable {Ω V : Type} {G : SimpleGraph V} {D : PrismLabels Ω V} {q R : ℕ}

private theorem binarySide (r : CornerRules G D) {u v x : V} (ha : D.apex u v x) :
    D.P x u = D.P u v ∧ D.P x v ≠ D.P u v := by
  refine ⟨?_,?_⟩
  · exact PrismLabels.P_eq ((r.symm x u).trans ha.1.symm)
  · have hp : D.P u v ⊂ D.P v x := ha.2.1
    intro he
    exact (Finset.ssubset_iff_subset_ne.mp hp).2
      (he.symm.trans (PrismLabels.P_eq (r.symm x v)))

/-- For every edge of minimum outer label the two endpoints are on
different sides. The root itself is on the side opposite its minimum neighbours. -/
public theorem CornerRules.binarySplit (r : CornerRules G D) (g : PrismGeometry G D)
    {K : Finset V} (hK : G.IsClique K) {x y : V} (hx : x ∈ K)
    (hm : ∀ u ∈ K, ∀ v ∈ K, D.P x y ⊆ D.P u v) :
    ∃ c : V → Bool, ∀ u ∈ K, ∀ v ∈ K, u ≠ v → D.P u v = D.P x y → c u ≠ c v := by
  classical
  let c := fun u => decide (u ≠ x ∧ D.P x u = D.P x y)
  refine ⟨c,?_⟩
  intro u hu v hv huv he
  by_cases hux : u = x
  · subst u
    simp [c,huv.symm,he]
  by_cases hvx : v = x
  · subst v
    rw [g.P_symm u x] at he
    simp [c,hux,he]
  rcases r.triangle (hK hx hu (Ne.symm hux)) (hK hx hv (Ne.symm hvx)) (hK hu hv huv) with h|h|h
  · have hp : D.P x u ⊂ D.P u v := h.2.1
    rw [he] at hp
    exact (hp.2 (hm x hx u hu)).elim
  · obtain ⟨h₁,h₂⟩ := binarySide r h
    rw [he] at h₁ h₂
    simp [c,hux,h₁,h₂]
  · have h' : D.apex v u x := r.apex_swap h
    obtain ⟨h₁,h₂⟩ := binarySide r h'
    rw [g.P_symm v u,he] at h₁ h₂
    simp [c,hvx,h₁,h₂]

private theorem binaryDepth (geom : PrismGeometry G D) (hr : CornerRules G D)
    (rank : Finset (Finset Ω) → ℕ)
    (valid : ∀ {x y}, G.Adj x y → 1 ≤ rank (D.P x y) ∧ rank (D.P x y) ≤ R)
    (strict : ∀ {x y u v}, G.Adj x y → G.Adj u v → D.P x y ⊂ D.P u v →
      rank (D.P x y) < rank (D.P u v)) (n : ℕ)
    {K : Finset V} (hK : G.IsClique K)
    (depth : ∀ u ∈ K, ∀ v ∈ K, u ≠ v → R + 1 ≤ rank (D.P u v) + n) :
    K.card ≤ 2 ^ n := by
  induction n generalizing K with
  | zero =>
    rw [pow_zero]
    apply le_of_not_gt
    intro h
    obtain ⟨x,hx,y,hy,hxy⟩ := one_lt_card.mp h
    have hp := (valid (hK hx hy hxy)).2
    have hh := depth x hx y hy hxy
    omega
  | succ n ih =>
    by_cases h : K.card ≤ 1
    · exact h.trans (Nat.one_le_pow _ _ (by decide))
    obtain ⟨x,hx,y,hy,hxy,hmin⟩ := smallestOuter geom hK (lt_of_not_ge h)
    obtain ⟨c,hc⟩ := hr.binarySplit geom hK hx hmin
    rw [pow_succ']
    apply le_of_not_gt
    intro hbig
    have hg : (univ : Finset Bool).card * 2 ^ n < K.card := by
      simpa only [card_univ,Fintype.card_bool] using hbig
    obtain ⟨a,-,ha⟩ := exists_lt_card_fiber_of_mul_lt_card_of_maps_to
      (s := K) (t := univ) (f := c) (fun _ _ => mem_univ _) hg
    refine ha.not_ge (ih (K := K.filter (fun u => c u = a))
      (hK.subset (coe_subset.mpr (filter_subset _ K))) ?_)
    intro u hu v hv huv
    obtain ⟨huK,hua⟩ := mem_filter.mp hu
    obtain ⟨hvK,hva⟩ := mem_filter.mp hv
    have hne : D.P x y ≠ D.P u v :=
      fun he => hc u huK v hvK huv he.symm (hua.trans hva.symm)
    have hlt := strict (hK hx hy hxy) (hK huK hvK huv)
      (Finset.ssubset_iff_subset_ne.mpr ⟨hmin u huK v hvK,hne⟩)
    have hh := depth x hx y hy hxy
    omega

/-- Binary clique estimate. No vertex colour or bound on the marker size is used. -/
public theorem binaryCliqueNum_le [Finite V] (geom : PrismGeometry G D) (hr : CornerRules G D)
    (rank : Finset (Finset Ω) → ℕ)
    (valid : ∀ {x y}, G.Adj x y → 1 ≤ rank (D.P x y) ∧ rank (D.P x y) ≤ R)
    (strict : ∀ {x y u v}, G.Adj x y → G.Adj u v → D.P x y ⊂ D.P u v →
      rank (D.P x y) < rank (D.P u v)) :
    G.cliqueNum ≤ 2 ^ R := by
  obtain ⟨K,hK⟩ := G.exists_isNClique_cliqueNum
  rw [← hK.card_eq]
  refine binaryDepth geom hr rank valid strict R hK.isClique ?_
  intro x hx y hy hxy
  have hh := (valid (hK.isClique hx hy hxy)).1
  omega

public theorem prismCliqueNum_binary_le [Finite V] (geom : PrismGeometry G D)
    (hr : CornerRules G D) (r : PrismRank G D q R) : G.cliqueNum ≤ 2 ^ R :=
  binaryCliqueNum_le geom hr r.rank r.valid r.strict

end Six
