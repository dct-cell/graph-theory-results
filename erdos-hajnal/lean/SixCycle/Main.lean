module

public import Mathlib.Order.Filter.AtTopBot.Defs
public import SixCycle.Decoder
public import SixCycle.Parameters
import Mathlib.Algebra.Order.Algebra
import Mathlib.Tactic.Positivity
import SixCycle.AllowedPairs
import SixCycle.Alphabet
import SixCycle.ColouredGraph
import SixCycle.Degree
import SixCycle.Sampling
import SixCycle.Verification

/-!
# Graphs without induced cycles of length at least six

Here all choices are put together. The parameters, the blocks and the maps `π_u` are fixed first.
For every large `r` we then choose the alphabet, the maps `f_{P,u}`, the graph `J` and the allowed
pairs, and we restrict the graph on all words to a large set `V` of words on which the distances are
constant. A suitable subset of `V` with the required number of vertices is found by Lemma 3.4 of the
paper. The complement of the graph on this subset is the graph we want.
-/

@[expose] public section

open SimpleGraph Finset Filter

namespace SixCycle

namespace Params

variable {ε : ℝ} (p : Params ε)

/-- The positions of the letters. -/
abbrev Points := Fin p.D

/-- The rows, the blocks and the maps `π_u` for the given parameters. They are chosen before the
alphabet. -/
theorem exists_decoder : ∃ T : Partitions p.Points p.d p.R, (∀ P, #(T.indices p.h P) ≤ p.D + 1) ∧
    ∃ dec : Decoder p.Points, ∀ j < p.R,
      OmitData.Works (T.blocks j) (T.blocks (j + 1)) (T.rowSets p.h) (2 * p.c) (dec j) := by
  classical
  have hD : Fintype.card p.Points ≤ p.D := (Fintype.card_fin p.D).le
  obtain ⟨T⟩ : Nonempty (Partitions p.Points p.d p.R) := by
    unfold Points
    rw [p.D_eq]
    exact exists_partitions p.d p.R p.d_pos
  have hl : (T.capped.rowSets p.h).Nonempty := by
    have hc : p.h ≤ #(T.capped.blocks 0) := by
      rw [(T.capped.equal 0 (by omega)).count]
      simpa [numBlocks] using p.h_le_s.trans p.s_small.le
    obtain ⟨J, hJ, hj⟩ := exists_subset_card_eq hc
    have ht : levelOf p.h J = 1 := by rw [levelOf, hj, Nat.div_self p.h_pos]
    refine ⟨J, mem_filter.2 ⟨mem_powerset.2 hJ, hJ, ht.ge, ht.trans_le p.R_pos, ?_⟩⟩
    rw [ht, hj, one_mul]
  have hd := (OmitData.cost_le p.c_le _).trans_lt
    (p.decoder_of_le (T.capped.card_rowSets_le p.h))
  refine ⟨T.capped, fun P => ?_, T.capped.exists_decoder _ hD hl hd⟩
  exact (T.card_capped_indices_le p.d_pos p.h P).trans_eq (congrArg (· + 1) p.D_eq.symm)

/-- For some `b` and for every large `r` we have the following, where `m = r ^ b`. For every
`n ≤ m ^ a` there is a graph on `n` vertices without induced cycles of length at least six, whose
independence number is at most `2 ^ R` and whose clique number is less than `3 * m ^ (3 * h + 1)`.
-/
theorem exists_graph : ∃ b, 0 < b ∧ ∀ᶠ r : ℕ in atTop, ∀ n ≤ (r ^ b) ^ p.a,
    ∃ G : SimpleGraph (Fin n), (∀ l, 6 ≤ l → IsEmpty (cycleGraph l ↪g G)) ∧
      G.indepNum ≤ 2 ^ p.R ∧ G.cliqueNum < 3 * (r ^ b) ^ (3 * p.h + 1) := by
  classical
  obtain ⟨T, hpos, dec, hdec⟩ := p.exists_decoder
  -- the length `E = 1000 * D * e` of the vectors `f_{P,u}(x)`
  obtain ⟨e, he, hi, hc⟩ : ∃ e, 0 < e ∧
      Fintype.card (Family p.Points × Finset p.Points) + 1 ≤ p.D * e ∧
      3 * 2 ^ p.d * (p.D + 1) ^ 2 ≤ 1000 * p.D * e := by
    refine ⟨Fintype.card (Family p.Points × Finset p.Points) + 1 + 3 * 2 ^ p.d * (p.D + 1) ^ 2,
      by omega, ?_, ?_⟩
    · exact (Nat.le_add_right _ _).trans (Nat.le_mul_of_pos_left _ p.D_pos)
    · exact (Nat.le_add_left _ _).trans
        (Nat.le_mul_of_pos_left _ (Nat.mul_pos (by norm_num) p.D_pos))
  obtain ⟨E, hE⟩ : ∃ E, E = 1000 * p.D * e := ⟨_, rfl⟩
  rw [← hE] at hc
  have hb : 0 < E * p.μ * p.B := Nat.mul_pos (Nat.mul_pos
    (hE ▸ Nat.mul_pos (Nat.mul_pos (by norm_num) p.D_pos) he) (Nat.pow_pos p.D_pos)) p.B_pos
  refine ⟨E * p.μ * p.B, hb, ?_⟩
  -- the maps `f_{P,u}`, the allowed pairs and the graph `J`
  filter_upwards [exists_alphabet p T he hE hc hpos,
    exists_allowedPairs (Family p.Points) (Family p.Points × Finset p.Points) (Finset p.Points)
      hE hi,
    eventually_ge_atTop (20 + 12 * Fintype.card (Family p.Points)),
    (tendsto_pow_atTop hb.ne').eventually (eventually_pow_le (2 * p.a))]
    with r ⟨A⟩ ⟨allowed⟩ hr hexp n hn
  obtain ⟨J⟩ : Nonempty
      (ColouredGraph (Family p.Points) (Geo.Grid E r) (p.qRoot e r ^ 19)) := by
    obtain ⟨J⟩ := exists_colouredGraph (Family p.Points) (p.qRoot e r) (hr.trans
      (Nat.le_self_pow (Nat.mul_pos (Nat.mul_pos (by norm_num) p.D_pos) he).ne' _))
    exact ⟨J.comap (Fintype.equivFinOfCardEq (A.card_values.trans A.qRoot_pow.symm)).toEmbedding⟩
  -- the graph on all words, and a large set `V` of words with constant distances
  let X : GraphData p.Points (Fin (p.N (r ^ E))) p.d p.R p.D E r (p.qRoot e r)
      (p.qRoot e r ^ 19) :=
    { parts := T
      h := p.h
      dec := dec
      f := A.f
      isLocal := A.isLocal
      card_le := (Fintype.card_fin p.D).le
      q0 := fun _ => ⟨0, Nat.zero_lt_of_lt A.one_lt_base⟩
      index := Geo.index (Fintype.card_fin p.D).le p.D_pos
      index_inj := Geo.index_inj (Fintype.card_fin p.D).le p.D_pos T p.h
      J := J
      allowed := allowed }
  obtain ⟨V, hV, hlo⟩ := X.exists_distance_class p.d_pos (Nat.zero_lt_of_lt A.one_lt_rowSize)
    A.card_words A.distance_vectors_le
  rw [← A.rowSize_eq] at hexp hn ⊢
  have hhi : #V ≤ p.rowSize E r ^ p.d := by
    rw [← A.card_words, ← Fintype.card_fun]
    exact card_le_univ _
  -- a subset of `V` with `n` elements
  obtain ⟨Y, hY, hK⟩ := exists_subset_indepSet_lt (X.induced V) (a := p.a) (d := p.d)
    (e := 3 * p.h) A.one_lt_rowSize (by have := p.enough_for_sampling; omega)
    (by have := p.a_small; omega) hexp (by rwa [Fintype.card_coe]) (by rwa [Fintype.card_coe]) hn
    fun W hW => by
      obtain ⟨x, hx, h⟩ := X.exists_large_degree p rfl A.card_letters A.hitLoss_le A.one_lt_base
        he hE A.pow_le_base A.qRoot_pow le_rfl A.lists hdec A.one_lt_card_letters A.listBound_pos
        A.logb_listBound (W.map (Function.Embedding.subtype _)) (by rwa [card_map])
      obtain ⟨v, hv, rfl⟩ := mem_map.1 hx
      refine ⟨v, hv, ?_⟩
      rw [card_map, filter_map, card_map] at h
      exact h
  obtain ⟨H, ⟨f⟩, hα, hω⟩ := exists_numbering (X.induced V)ᶜ hY fun K hK' hcl =>
    hK K hK' ((isClique_compl _).1 hcl)
  refine ⟨H, fun l hl => ⟨fun g => (X.no_long_cycle V hV l hl).false (f.comp g)⟩, ?_, hω⟩
  exact hα.trans (indepNum_compl.trans_le (X.cliqueNum_le V hV))

end Params

end SixCycle
