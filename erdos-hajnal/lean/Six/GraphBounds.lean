module

public import Six.GraphDefs
public import Six.GeometryDistance

/-! A single choice of coefficients, table widths, and the size of the common
distance class for the concrete graph. -/

@[expose] public section

namespace Six

open Finset

variable {Ω α : Type} [DecidableEq Ω] [Fintype Ω] {d R D E r k kM : ℕ}

namespace Geo

/-- Different nodes in a single layer are disjoint, so choosing any leaf in
each node gives a simultaneous numbering for every layer. -/
noncomputable def canonicalIndex (hD : Fintype.card Ω ≤ D) (hd : 0 < D)
    (_ : Pattern Ω) (u : Node Ω) : Fin D := by
  classical
  exact if h : u.Nonempty then Fin.castLE hD (Fintype.equivFin Ω h.choose)
    else ⟨0, hd⟩

theorem canonicalIndex_inj (hD : Fintype.card Ω ≤ D) (hd : 0 < D)
    (T : Tree Ω d R) (h : ℕ) (P : Pattern Ω) (hl : T.Legal h P) :
    Set.InjOn (canonicalIndex hD hd P) (↑(T.layer (heightOf h P)) : Set (Node Ω)) := by
  classical
  intro u hu v hv he
  have H := T.layers (heightOf h P) hl.2.2.1
  have hu' : u.Nonempty := card_pos.mp ((H.width u hu).symm ▸ H.pos)
  have hv' : v.Nonempty := card_pos.mp ((H.width v hv).symm ▸ H.pos)
  simp only [canonicalIndex, dite_eq_left hu', dite_eq_left hv'] at he
  have hh : hu'.choose = hv'.choose := (Fintype.equivFin Ω).injective
    (Fin.ext (congrArg (fun z : Fin D => z.val) he))
  by_contra hne
  exact disjoint_left.mp (H.disj u hu v hv hne) hu'.choose_spec (hh.symm ▸ hv'.choose_spec)

end Geo

namespace Tree

/-- Keep the terminal partition for every depth beyond the formal tree.
The list lemma may ask for arrays at inadmissible labels as well. -/
def capped (T : Tree Ω d R) : Tree Ω d R where
  layer j := T.layer (min j R)
  layers j hj := by
    rw [min_eq_left hj]
    exact T.layers j hj
  splits j hj := by
    rw [min_eq_left hj.le, min_eq_left hj]
    exact T.splits j hj

theorem capped_pos_card (T : Tree Ω d R) (hd : 0 < d) (h : ℕ) (P : Pattern Ω) :
    (T.capped.pos h P).card ≤ num d R + 1 := by
  let j := min (heightOf h P) R
  have hj : j ≤ R := min_le_right _ _
  have H := T.layers j hj
  unfold pos
  apply le_trans (card_insert_le _ _)
  apply Nat.add_le_add_right
  change (T.layer j).card ≤ num d R
  rw [H.count]
  exact Nat.pow_le_pow_right hd (Nat.pow_le_pow_right (by decide : 0 < 20) hj)

theorem labels_card_le (T : Tree Ω d R) (h : ℕ) :
    (T.labels h).card ≤ 2 ^ d := by
  classical
  unfold labels
  apply le_trans (card_filter_le _ _)
  rw [card_powerset, (T.layers 0 (Nat.zero_le _)).count]
  simp [num]

end Tree

namespace GraphData

variable (G : GraphData Ω α d R D E r k kM)

theorem pos_card_le (P : Pattern Ω) (hp : P ∈ G.tree.labels G.h) :
    (G.tree.pos G.h P).card ≤ D + 1 := by
  classical
  have hl : G.tree.Legal G.h P := (mem_filter.mp hp).2
  have hi : Function.Injective (fun i : ↥(G.tree.layer (heightOf G.h P)) =>
      G.index P i.val) := by
    intro a b he
    exact Subtype.ext (G.index_inj P hl a.property b.property he)
  have hc := Fintype.card_le_of_injective _ hi
  rw [Fintype.card_coe, Fintype.card_fin] at hc
  exact (card_insert_le _ _).trans (Nat.add_le_add_right hc _)

/-- This form exposes the sole numerical cost of restricting to a common
distance class. -/
theorem exists_distance_class [Fintype α] {m : ℕ}
    (hd : 1 ≤ d) (hm : 0 < m) (hsize : Fintype.card α ^ Fintype.card Ω = m ^ d)
    (hbudget : (E * r ^ 2 + 1) ^ (2 ^ d * (D + 1) ^ 2) ≤ m) :
    ∃ V : Finset (Ω → α), Geo.FixedDistance (G.tree.labels G.h) (G.tree.pos G.h) G.f V ∧
      m ^ (d - 1) ≤ V.card := by
  obtain ⟨V, hV, hs⟩ := Geo.exists_fixedDistance (G.tree.labels G.h)
    (G.tree.pos G.h) G.f G.pos_card_le
  refine ⟨V, hV, Nat.le_of_mul_le_mul_left ?_ hm⟩
  rw [← pow_succ', Nat.sub_add_cancel hd, ← hsize]
  refine hs.trans (Nat.mul_le_mul_right _ (le_trans ?_ hbudget))
  exact Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.mul_le_mul_right _
    (G.tree.labels_card_le G.h))

end GraphData
end Six
