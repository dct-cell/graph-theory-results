module

public import Six.CleanHitsAll
public import Six.ParamsFacts
public import Six.EntropyClean
public import Six.Hit

/-! From the cleaned word set and a putative low degree to fixed hit patterns. -/

@[expose] public section

namespace Six

open Finset

/-- The loss after retaining half of the words and fixing a common hit
coordinate at each of the finitely many affordable patterns. -/
def hitLoss (D : ℕ) : ℕ := 2 * (D + 1) ^ (2 ^ (2 * 2 ^ D))

open scoped Classical in
/-- The complete family of pairs that can be paid for after fixing `F`. -/
noncomputable def affordablePairs {Ω : Type} [DecidableEq Ω] [Fintype Ω]
    {d R : ℕ} (T : Tree Ω d R) (h B : ℕ) (dec : Decoder Ω) (F : Node Ω) :
    Finset (Pattern Ω × Pattern Ω) :=
  univ.filter fun a => T.Valid h dec a.1 a.2 ∧
    (cover a.2 \ F).card ≤ (2 * h + 1) * B

theorem mem_affordablePairs {Ω : Type} [DecidableEq Ω] [Fintype Ω]
    {d R h B : ℕ} {T : Tree Ω d R} {dec : Decoder Ω} {F : Node Ω} {P L : Pattern Ω} :
    (P,L) ∈ affordablePairs T h B dec F ↔ T.Valid h dec P L ∧
      (cover L \ F).card ≤ (2 * h + 1) * B := by
  classical
  exact mem_filter.trans (and_iff_right (mem_univ _))

theorem hitLoss_covers_patterns {D : ℕ} (hd : 0 < D) :
    2 * 2 ^ (2 * 2 ^ D) ≤ hitLoss D := by
  unfold hitLoss
  apply Nat.mul_le_mul_left
  exact Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left (Nat.succ_le_succ hd) _)

namespace GraphData

variable {Ω α : Type} [DecidableEq Ω] [Fintype Ω] [DecidableEq α] [Fintype α]
    {ε : ℝ} {E r k t e : ℕ} (p : Outer ε)
    (G : GraphData Ω α p.d p.R p.D E r k (t ^ 19)) [DecidableRel G.graph.Adj]
    {W W₀ : Finset (Ω → α)} {F : Finset Ω}

omit [DecidableEq α] [Fintype α] [DecidableRel G.graph.Adj] in
private theorem legal_card_le (hh : G.h = p.h) {P L : Pattern Ω}
    (hv : G.tree.Valid G.h G.dec P L) : P.card ≤ p.s := by
  calc
    P.card = heightOf G.h P * G.h := hv.legal.2.2.2
    _ ≤ p.R * G.h := Nat.mul_le_mul_right _ hv.legal.2.2.1
    _ = p.s := by rw [hh, p.s_eq]

/-- A single deletion, before imposing a common coordinate choice.
It removes at most half of the cleaned family and gives a small active
output set in every fibre of every specified pattern. -/
theorem cleanHits (hh : G.h = p.h) (hN : Fintype.card α = p.N (r ^ E))
    (hbig : 2 * 2 ^ (2 * 2 ^ p.D) ≤ Fintype.card α)
    (hr : 1 < r) (he : 0 < e) (hE : E = 1000 * p.D * e)
    (hu : (3 * p.D) ^ (E * p.D) ≤ r) (ht : t ^ 20 = r ^ E) (hk : k ≤ t)
    (hclean : CleanWords W W₀ (G.tree.layer 0) F p.a p.B)
    (hdeg : ∀ x ∈ W, (Fintype.card α ^ p.B) ^ (3 * p.h) *
      (W.filter (G.graph.Adj x)).card < W.card)
    (A : Finset (Pattern Ω × Pattern Ω))
    (hA : ∀ P L, (P,L) ∈ A → G.tree.Valid G.h G.dec P L ∧
      (cover L \ F).card ≤ (2 * p.h + 1) * p.B) :
    ∃ W₁ ⊆ W₀, W₁.Nonempty ∧ W₀.card ≤ 2 * W₁.card ∧
      ∀ P L, (P,L) ∈ A → FewOutputs G.f (G.tree.pos G.h) (r ^ E / r ^ e) W₁ P L := by
  have hh4 : 4 ≤ p.h := by
    rw [p.h_eq]
    exact (show 4 ≤ 100 by decide).trans (Nat.le_self_pow (Nat.succ_ne_zero _) _)
  have hwidth : (p.D + 1) * 2 ^ p.s ≤ p.D ^ 4 :=
    ((Nat.le_succ _).trans p.uniform_width).trans
      ((Nat.div_le_self _ _).trans (Nat.pow_le_pow_right p.D_pos (by decide)))
  have hd : 2 ≤ p.d := (by decide : 2 ≤ 100).trans p.d_ge
  obtain ⟨W₁, hs, hn, hc, hnone⟩ := G.cleanNoEdges hN (Nat.zero_lt_of_lt hr)
    hbig hwidth p.B_pos hh4 hclean.nonempty hclean.subset hclean.fixed hclean.retained
    hdeg A (fun P L hPL =>
      ⟨(hA P L hPL).1, G.legal_card_le p hh (hA P L hPL).1, (hA P L hPL).2⟩)
  refine ⟨W₁, hs, hn, hc, ?_⟩
  intro P L hPL
  have hv := (hA P L hPL).1
  have hp : P ≠ G.tree.layer 0 := by
    intro h
    have hlt := (G.legal_card_le p hh hv).trans_lt p.s_small
    rw [h, (G.tree.layers 0 (Nat.zero_le _)).count] at hlt
    simp [num] at hlt
  exact G.fewOutputs hv hp hd hr he hE hu ht hk (hnone P L hPL)

/-- The full prediction interface, with an alphabet-independent bound
on the loss from the cleaned word set. -/
theorem cleanExtractHits {l : ℕ}
    (hh : G.h = p.h) (hN : Fintype.card α = p.N (r ^ E))
    (hbig : 2 * 2 ^ (2 * 2 ^ p.D) ≤ Fintype.card α)
    (hr : 1 < r) (he : 0 < e) (hE : E = 1000 * p.D * e)
    (hu : (3 * p.D) ^ (E * p.D) ≤ r) (ht : t ^ 20 = r ^ E) (hk : k ≤ t)
    (hlists : UniformLists l p.M (r ^ E / r ^ e) p.s (G.tree.pos G.h) G.f)
    (hclean : CleanWords W W₀ (G.tree.layer 0) F p.a p.B)
    (hdeg : ∀ x ∈ W, (Fintype.card α ^ p.B) ^ (3 * p.h) *
      (W.filter (G.graph.Adj x)).card < W.card)
    (A : Finset (Pattern Ω × Pattern Ω))
    (hA : ∀ P L, (P,L) ∈ A → G.tree.Valid G.h G.dec P L ∧
      (cover L \ F).card ≤ (2 * p.h + 1) * p.B) :
    ∃ X ⊆ W₀, X.Nonempty ∧ W₀.card ≤ hitLoss p.D * X.card ∧
      ∃ target : Pattern Ω → Pattern Ω → Node Ω,
        (∀ P L, (P,L) ∈ A → target P L ∈ G.tree.pos G.h P \ L) ∧
        HitBound l p.M p.s X A target := by
  obtain ⟨W₁, hs, hn, hc, hfew⟩ := G.cleanHits p hh hN hbig hr he hE hu ht hk hclean hdeg A hA
  have hU : ∀ P L, (P,L) ∈ A → (G.tree.pos G.h P \ L).card ≤ p.D + 1 := by
    intro P L hPL
    exact (card_le_card sdiff_subset).trans (G.sublabelPos_card (hA P L hPL).1 (Subset.refl _))
  obtain ⟨X, hs', hn', hc', ht'⟩ := extractHits hlists A hn hU hfew
  refine ⟨X, hs'.trans hs, hn', ?_, ht'⟩
  calc
    W₀.card ≤ 2 * ((p.D + 1) ^ A.card * X.card) := hc.trans (Nat.mul_le_mul_left _ hc')
    _ ≤ hitLoss p.D * X.card := by
      rw [← Nat.mul_assoc, hitLoss]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
        (Nat.pow_le_pow_right (Nat.succ_pos _) (patternPairs_card_le G.leaves A)))

/-- A loss of at most one letter of the alphabet. This suits the
normalization in the entropy estimates for the root masks. -/
theorem cleanExtractAll {l : ℕ}
    (hh : G.h = p.h) (hN : Fintype.card α = p.N (r ^ E))
    (hbig : hitLoss p.D ≤ Fintype.card α)
    (hr : 1 < r) (he : 0 < e) (hE : E = 1000 * p.D * e)
    (hu : (3 * p.D) ^ (E * p.D) ≤ r) (ht : t ^ 20 = r ^ E) (hk : k ≤ t)
    (hlists : UniformLists l p.M (r ^ E / r ^ e) p.s (G.tree.pos G.h) G.f)
    (hclean : CleanWords W W₀ (G.tree.layer 0) F p.a p.B)
    (hdeg : ∀ x ∈ W, (Fintype.card α ^ p.B) ^ (3 * p.h) *
      (W.filter (G.graph.Adj x)).card < W.card) :
    ∃ X ⊆ W₀, X.Nonempty ∧ W₀.card ≤ Fintype.card α * X.card ∧
      ∃ target : Pattern Ω → Pattern Ω → Node Ω,
        (∀ P L, (P,L) ∈ affordablePairs G.tree G.h p.B G.dec F →
          target P L ∈ G.tree.pos G.h P \ L) ∧
        HitBound l p.M p.s X (affordablePairs G.tree G.h p.B G.dec F) target := by
  have hbig' := (hitLoss_covers_patterns p.D_pos).trans hbig
  have ha : ∀ P L, (P,L) ∈ affordablePairs G.tree G.h p.B G.dec F →
      G.tree.Valid G.h G.dec P L ∧ (cover L \ F).card ≤ (2 * p.h + 1) * p.B := by
    intro P L hPL
    obtain ⟨hv, hc⟩ := mem_affordablePairs.mp hPL
    rw [hh] at hc
    exact ⟨hv, hc⟩
  obtain ⟨X, hs, hn, hc, htar⟩ := G.cleanExtractHits p hh hN hbig' hr he hE hu ht hk
    hlists hclean hdeg _ ha
  exact ⟨X, hs, hn, hc.trans (Nat.mul_le_mul_right _ hbig), htar⟩

end GraphData
end Six
