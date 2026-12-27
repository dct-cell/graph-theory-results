module

public import Six.CleanHitsGroups
public import Six.CleanHitsDelete

/-! One simultaneous deletion step for all affordable labels. -/

@[expose] public section

namespace Six.GraphData

open Finset

variable {Ω α : Type} [DecidableEq Ω] [Fintype Ω] [Fintype α]
    {d R D E r k kM : ℕ} (G : GraphData Ω α d R D E r k kM)
    {W W₀ : Finset (Ω → α)} {F : Node Ω}

/-- The sizes of the current and all strictly lower tables together
are bounded by the full alphabet size. -/
theorem onePatternLoad {P L : Pattern Ω} {s B h : ℕ}
    (hN : Fintype.card α = (r ^ E) ^ (D ^ 4)) (hr : 0 < r)
    (hwidth : (D + 1) * 2 ^ s ≤ D ^ 4)
    (hfixed : ∀ x ∈ W₀, ∀ z ∈ W₀, ∀ i ∈ F, x i = z i)
    (hv : G.tree.Valid G.h G.dec P L) (hs : P.card ≤ s)
    (hcost : (cover L \ F).card ≤ (2 * h + 1) * B) :
    ∃ S ⊆ W₀, S.card ≤ (Fintype.card α ^ B) ^ (2 * h + 1) * Fintype.card α ∧
      ∀ x ∈ W₀, ∃ z ∈ S, ∀ y, G.Edge P L x y → G.Edge P L z y := by
  obtain ⟨S, hS, hc, hrepl⟩ := G.onePatternRepresentatives hfixed hv
  refine ⟨S, hS, hc.trans (Nat.mul_le_mul ?_ ?_), hrepl⟩
  · have hp : 0 < Fintype.card α := hN.symm ▸ Nat.pow_pos (Nat.pow_pos hr)
    rw [← Nat.pow_mul, Nat.mul_comm B]
    exact Nat.pow_le_pow_right hp hcost
  · rw [hN]
    exact Nat.pow_le_pow_right (Nat.pow_pos hr)
      ((G.groupSlots_card hv).trans
        ((Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hs)).trans hwidth))

/-- After removing the neighbours of representatives from every pattern,
no edge with one of the specified labels remains. -/
theorem cleanNoEdges [DecidableRel G.graph.Adj] {s B h : ℕ}
    (hN : Fintype.card α = (r ^ E) ^ (D ^ 4)) (hr : 0 < r)
    (hbig : 2 * 2 ^ (2 * 2 ^ D) ≤ Fintype.card α)
    (hwidth : (D + 1) * 2 ^ s ≤ D ^ 4) (hB : 0 < B) (hhh : 4 ≤ h)
    (hne : W₀.Nonempty) (hsub : W₀ ⊆ W)
    (hfixed : ∀ x ∈ W₀, ∀ z ∈ W₀, ∀ i ∈ F, x i = z i)
    (hretain : W.card ≤ W₀.card * Fintype.card α ^ B)
    (hdeg : ∀ x ∈ W, (Fintype.card α ^ B) ^ (3 * h) *
      (W.filter (G.graph.Adj x)).card < W.card)
    (A : Finset (Pattern Ω × Pattern Ω))
    (hA : ∀ P L, (P,L) ∈ A → G.tree.Valid G.h G.dec P L ∧ P.card ≤ s ∧
      (cover L \ F).card ≤ (2 * h + 1) * B) :
    ∃ W₁ ⊆ W₀, W₁.Nonempty ∧ W₀.card ≤ 2 * W₁.card ∧
      ∀ P L, (P,L) ∈ A → ∀ x ∈ W₁, ∀ y ∈ W₁, ¬ G.Edge P L x y := by
  classical
  let m := Fintype.card α ^ B
  let cap := m ^ (2 * h + 1) * Fintype.card α
  have reps (a : ↥A) : ∃ S ⊆ W₀, S.card ≤ cap ∧
      ∀ x ∈ W₀, ∃ z ∈ S, ∀ y, G.Edge a.val.1 a.val.2 x y → G.Edge a.val.1 a.val.2 z y := by
    obtain ⟨hv, hs, hc⟩ := hA a.val.1 a.val.2 a.property
    exact G.onePatternLoad hN hr hwidth hfixed hv hs hc
  let S := A.attach.biUnion (fun a => (reps a).choose)
  have hs : S ⊆ W₀ := by
    intro x hx
    obtain ⟨a, _, ha⟩ := mem_biUnion.mp hx
    exact (reps a).choose_spec.1 ha
  have hc : S.card ≤ 2 ^ (2 * 2 ^ D) * cap := by
    apply le_trans (card_biUnion_le_card_mul A.attach (fun a => (reps a).choose) cap
      (fun a _ => (reps a).choose_spec.2.1))
    rw [card_attach]
    exact Nat.mul_le_mul_right _ (patternPairs_card_le G.leaves A)
  have hp : 0 < Fintype.card α := hN.symm ▸ Nat.pow_pos (Nat.pow_pos hr)
  have hload : 2 * S.card * m ≤ m ^ (3 * h) :=
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hc)).trans
      (cleanHits_load hhh hp hB hbig)
  obtain ⟨W₁, hsub', hne', hsize, hav⟩ :=
    delete_rep_neighbours G.graph.Adj hne hsub hs hretain hload hdeg
  refine ⟨W₁, hsub', hne', hsize, ?_⟩
  intro P L hPL x hx y hy e
  let a : ↥A := ⟨(P,L),hPL⟩
  obtain ⟨z, hz, hz'⟩ := (reps a).choose_spec.2.2 x (hsub' hx)
  have hzs : z ∈ S := mem_biUnion.mpr ⟨a, mem_attach _ _, hz⟩
  exact hav z hzs y hy (hz' y e).adj

end Six.GraphData
