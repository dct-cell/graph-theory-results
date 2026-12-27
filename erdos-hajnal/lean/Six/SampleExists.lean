module
public import Six.Assemble
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! # Existence at the sampled orders -/
@[expose] public section
namespace Six
open Filter Finset SimpleGraph
namespace Outer

variable {ε : ℝ} {p : Outer ε} {T : p.AlphabetTree} {e E r : ℕ}

theorem chooseSample (A : Alphabet p T e E r) (dec : Decoder p.Points)
    (hw : p.decoderWorks T dec)
    (m : Marker (Pattern p.Points) (Geo.Grid E r) (p.markerSize e r ^ 19))
    (dir : p.Policy E e r) :
    ∃ G : SimpleGraph (Fin ((r^(E * p.μ * p.B))^p.a)),
      Avoids G ∧ G.indepNum ≤ 2^p.R ∧ G.cliqueNum < (r^(E * p.μ * p.B))^(3*p.h+2) := by
  classical
  let X := makeData A dec m dir
  obtain ⟨V,hV,hsize⟩ := X.exists_distance_class p.d_pos (Nat.zero_lt_of_lt A.hm1) A.hsize A.hbudget
  have hmax : ∀ W ⊆ V, (p.rowSize E r) ^ (p.d-2*p.a) ≤ W.card →
      ∃ x ∈ W, W.card ≤ (p.rowSize E r) ^ (3*p.h) * (W.filter (X.graph.Adj x)).card := by
    intro W _ hW
    exact X.degree_from_hits p rfl A.hN A.hlarge A.hr A.he A.hE A.hu A.ht le_rfl
      A.lists hw A.hN1 A.hl A.hlog W hW
  have hhi : V.card ≤ (p.rowSize E r)^p.d := by
    rw [← A.hsize, ← Fintype.card_fun]
    exact card_le_univ _
  have hfree : Avoids (X.induced V)ᶜ := by
    intro U F hf
    cases hf with
    | hole ℓ hℓ => exact X.no_long_hole V hV ℓ hℓ
    | subdiv => exact X.no_claw_subdivision V hV
    | unlabelled F bad =>
      refine ⟨fun emb => bad ?_⟩
      have ef : Fᶜ ↪g X.induced V := by
        simpa only [compl_compl] using SimpleGraph.Embedding.complEquiv emb
      exact ⟨p.Points, _, Intervals.pullback (X.cornerRules V hV) ef⟩
  rw [← A.hm_eq]
  exact sample_graph_at (Forbid := @Forbidden) p.a p.h p.d (p.rowSize E r) X.graph V
    p.enough_for_sampling.1 p.enough_for_sampling.2 A.hm hsize hhi hmax hfree
    (X.cornerCliqueNum_le V hV)

theorem sequence (p : Outer ε) :
    ∃ b : ℕ, 0 < b ∧ ∀ᶠ r : ℕ in atTop,
      ∃ G : SimpleGraph (Fin ((r^b)^p.a)),
        Avoids G ∧ G.indepNum ≤ 2^p.R ∧ G.cliqueNum < (r^b)^(3*p.h+2) := by
  classical
  obtain ⟨T,hpos,dec,hw⟩ := treeChoice p
  let m₁ := Fintype.card (Pattern p.Points × Node p.Points) + 1
  let m₂ := 3 * 2 ^ p.d * (p.D+1)^2
  let e := m₁ + m₂
  let E := 1000*p.D*e
  have he : 0 < e := by unfold e m₁; omega
  have hi : Fintype.card (Pattern p.Points × Node p.Points) + 1 ≤ p.D*e :=
    (Nat.le_add_right m₁ m₂).trans (Nat.le_mul_of_pos_left _ p.D_pos)
  have hc : 3*2^p.d*(p.D+1)^2 ≤ E :=
    (Nat.le_add_left m₂ m₁).trans
      (Nat.le_mul_of_pos_left _ (Nat.mul_pos (by decide) p.D_pos))
  have hE : E = 1000*p.D*e := rfl
  refine ⟨E*p.μ*p.B,Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos
    (by decide) p.D_pos) he) (Nat.pow_pos p.D_pos)) p.B_pos, ?_⟩
  filter_upwards [alphabet_eventually p T he hE hc hpos,
    direction_exists_marker (Pattern p.Points) (Pattern p.Points)
      (Pattern p.Points × Node p.Points) (Node p.Points) hE hi,
    eventually_ge_atTop (20 + 12*Fintype.card (Pattern p.Points))] with r hac hdir hr
  obtain ⟨A⟩ := hac
  obtain ⟨dir⟩ := hdir
  obtain ⟨m⟩ := markerChoice A hr
  exact chooseSample A dec hw m dir

end Outer
end Six
