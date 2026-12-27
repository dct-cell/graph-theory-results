module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Order.Filter.AtTopBot.Basic
import ErdosHajnal.Cliques

/-!
# The random subset and all large `n`

The subset `X` is chosen as in Section 3.2 of the paper, by Lemma 3.4. Only the exponent in the
degree condition is different.
-/

@[expose] public section

open SimpleGraph Finset Filter

namespace SixCycle

variable {V : Type*}

/-- Suppose that every set `W` of at least `m ^ (d - 2 * a)` vertices contains a vertex with at
least `|W| / m ^ e` neighbours in `W`. Then some set of `n ≤ m ^ a` vertices contains no
independent set of size `3 * m ^ (e + 1)`. -/
theorem exists_subset_indepSet_lt [DecidableEq V] [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {m a d e n : ℕ} (hm : 2 ≤ m) (ha : 3 ≤ a) (had : 2 * a ≤ d)
    (hexp : m ^ (2 * a) ≤ 2 ^ m) (hlo : m ^ (d - 1) ≤ Fintype.card V)
    (hhi : Fintype.card V ≤ m ^ d) (hn : n ≤ m ^ a)
    (hdeg : ∀ W : Finset V, m ^ (d - 2 * a) ≤ #W →
      ∃ v ∈ W, #W ≤ m ^ e * #(W.filter (G.Adj v))) :
    ∃ X : Finset V, #X = n ∧ ∀ K ⊆ X, G.IsIndepSet (K : Set V) → #K < 3 * m ^ (e + 1) := by
  have hm0 : 0 < m := by omega
  have hmR : (0 : ℝ) < m := Nat.cast_pos.2 hm0
  have hnV : n ≤ Fintype.card V := hn.trans ((Nat.pow_le_pow_right hm0 (by omega)).trans hlo)
  suffices h : #(Gᶜ.cliqueFinset (3 * m ^ (e + 1))) * n ^ (3 * m ^ (e + 1)) <
      Fintype.card V ^ (3 * m ^ (e + 1)) by
    obtain ⟨X, hX, hK⟩ := ErdosHajnal.exists_subset_no_clique hnV h
    exact ⟨X, hX, fun K hKX hi => hK K hKX ((isClique_compl G).2 hi)⟩
  have hε : ((m : ℝ) ^ e)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (Nat.one_le_cast.2 hm0))
  have key := ErdosHajnal.lemma_3_4 (F := Gᶜ) (u := m ^ (d - 2 * a)) hε (fun W hW _ => ?_)
    (m ^ (e + 1)) (3 * m ^ (e + 1)) (by omega) ?_
  · rw [show 3 * m ^ (e + 1) - m ^ (e + 1) = 2 * m ^ (e + 1) by omega] at key
    obtain ⟨h, hh⟩ : ∃ h, h = m ^ (e + 1) := ⟨_, rfl⟩
    have hh0 : 0 < h := hh ▸ Nat.pow_pos hm0
    rw [← hh] at key ⊢
    calc
      _ ≤ Fintype.card V ^ h * (m ^ (d - 2 * a)) ^ (2 * h) * (m ^ a) ^ (3 * h) :=
        Nat.mul_le_mul (key.trans (Nat.mul_le_mul (Nat.choose_le_pow _ _) (Nat.choose_le_pow _ _)))
          (Nat.pow_le_pow_left hn _)
      _ = Fintype.card V ^ h * (m ^ (2 * (d - 2 * a) + 3 * a)) ^ h := by
        rw [mul_assoc, ← Nat.pow_mul, ← Nat.pow_mul, ← Nat.pow_mul, ← Nat.pow_add]
        congr 2
        ring
      _ < Fintype.card V ^ h * (Fintype.card V ^ 2) ^ h := by
        refine Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left ?_ hh0.ne')
          (Nat.pow_pos (lt_of_lt_of_le (Nat.pow_pos hm0) hlo))
        refine lt_of_lt_of_le ?_ (Nat.pow_le_pow_left hlo 2)
        rw [← Nat.pow_mul]
        exact Nat.pow_lt_pow_right hm (by omega)
      _ = _ := by rw [← Nat.pow_mul, ← Nat.pow_add]; congr 1; ring
  · obtain ⟨v, hv, h⟩ := hdeg W hW
    refine ⟨v, hv, ?_⟩
    have h1 : #(W.filter (Gᶜ.Adj v)) + #(W.filter (G.Adj v)) ≤ #W := by
      rw [← card_filter_add_card_filter_not (s := W) (Gᶜ.Adj v)]
      refine Nat.add_le_add_left (card_le_card fun w hw => ?_) _
      obtain ⟨hw, h⟩ := mem_filter.1 hw
      exact mem_filter.2 ⟨hw, fun h' => ((compl_adj ..).1 h').2 h⟩
    have h1' : (#(W.filter (Gᶜ.Adj v)) : ℝ) + #(W.filter (G.Adj v)) ≤ #W := by exact_mod_cast h1
    have h2 : ((m : ℝ) ^ e)⁻¹ * #W ≤ #(W.filter (G.Adj v)) := by
      rw [inv_mul_le_iff₀ (pow_pos hmR e)]
      exact_mod_cast h
    linarith
  · -- `(1 - ε) ^ h |V| ≤ e ^ (-m) m ^ d ≤ m ^ (d - 2 a)`
    have h1 : (1 - ((m : ℝ) ^ e)⁻¹) ^ m ^ (e + 1) ≤ Real.exp (-m) := by
      calc
        _ ≤ Real.exp (-((m : ℝ) ^ e)⁻¹) ^ m ^ (e + 1) := pow_le_pow_left₀ (sub_nonneg.2 hε) (by
          have := Real.add_one_le_exp (-((m : ℝ) ^ e)⁻¹); linarith) _
        _ = Real.exp (-m) := by
          rw [← Real.exp_nat_mul]
          congr 1
          push_cast
          rw [pow_succ]
          field_simp
    have h2 : (m : ℝ) ^ (2 * a) ≤ Real.exp m := by
      calc
        (m : ℝ) ^ (2 * a) ≤ 2 ^ m := by exact_mod_cast hexp
        _ ≤ Real.exp 1 ^ m := pow_le_pow_left₀ (by norm_num) (by
          have := Real.exp_one_gt_d9; linarith) _
        _ = Real.exp m := by rw [← Real.exp_nat_mul, mul_one]
    calc
      _ ≤ Real.exp (-m) * (m : ℝ) ^ d :=
        mul_le_mul h1 (by exact_mod_cast hhi) (Nat.cast_nonneg _) (Real.exp_pos _).le
      _ = Real.exp (-m) * (m : ℝ) ^ (2 * a) * (m : ℝ) ^ (d - 2 * a) := by
        rw [mul_assoc, ← pow_add, show 2 * a + (d - 2 * a) = d by omega]
      _ ≤ Real.exp (-m) * Real.exp m * (m : ℝ) ^ (d - 2 * a) := by gcongr
      _ = _ := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]; push_cast; rfl

/-- The graph `G[X]`, with its vertices numbered. -/
theorem exists_numbering [Finite V] (G : SimpleGraph V) {n s : ℕ} {X : Finset V} (hX : #X = n)
    (hs : ∀ K ⊆ X, G.IsClique (K : Set V) → #K < s) :
    ∃ H : SimpleGraph (Fin n), Nonempty (H ↪g G) ∧ H.indepNum ≤ G.indepNum ∧ H.cliqueNum < s := by
  classical
  let φ : Fin n ↪ V :=
    ((Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hX])).symm.toEmbedding : Fin n ↪ ↥X).trans
      (Function.Embedding.subtype _)
  refine ⟨G.comap φ, ⟨Embedding.comap φ G⟩, ?_, ?_⟩
  · obtain ⟨K, hK⟩ := (G.comap φ).exists_isNIndepSet_indepNum
    rw [← hK.card_eq, ← card_map φ]
    refine IsIndepSet.card_le_indepNum fun x hx y hy hxy => ?_
    obtain ⟨i, hi, rfl⟩ := mem_map.1 (mem_coe.1 hx)
    obtain ⟨j, hj, rfl⟩ := mem_map.1 (mem_coe.1 hy)
    exact hK.isIndepSet hi hj fun h => hxy (congrArg φ h)
  · obtain ⟨K, hK⟩ := (G.comap φ).exists_isNClique_cliqueNum
    rw [← hK.card_eq, ← card_map φ]
    refine hs _ (fun x hx => ?_) fun x hx y hy hxy => ?_
    · obtain ⟨i, -, rfl⟩ := mem_map.1 hx
      exact Subtype.prop _
    · obtain ⟨i, hi, rfl⟩ := mem_map.1 (mem_coe.1 hx)
      obtain ⟨j, hj, rfl⟩ := mem_map.1 (mem_coe.1 hy)
      exact hK.isClique hi hj fun h => hxy (congrArg φ h)

/-- Powers are smaller than exponentials. -/
theorem eventually_pow_le (k : ℕ) : ∀ᶠ m : ℕ in atTop, m ^ k ≤ 2 ^ m := by
  filter_upwards [(tendsto_pow_const_div_const_pow_of_one_lt k one_lt_two).eventually
    (gt_mem_nhds zero_lt_one)] with m hm
  rw [div_lt_one (by positivity)] at hm
  exact_mod_cast hm.le

/-- Every large `n` lies between `(r ^ b) ^ a` and `((r + 1) ^ b) ^ a` for some large `r`. -/
theorem eventually_exists_base {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (M : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∃ r ≥ M, (r ^ b) ^ a ≤ n ∧ n ≤ ((r + 1) ^ b) ^ a := by
  filter_upwards [eventually_ge_atTop ((M ^ b) ^ a)] with n hn
  have hex : ∃ r, M ≤ r ∧ n ≤ ((r + 1) ^ b) ^ a := by
    refine ⟨max M n, le_max_left _ _, ?_⟩
    exact ((le_max_right M n).trans (Nat.le_succ _)).trans
      ((Nat.le_self_pow hb.ne' _).trans (Nat.le_self_pow ha.ne' _))
  obtain ⟨hM, hr⟩ := Nat.find_spec hex
  refine ⟨Nat.find hex, hM, ?_, hr⟩
  rcases hM.eq_or_lt with h | h
  · rwa [← h]
  · obtain ⟨s, hs⟩ : ∃ s, Nat.find hex = s + 1 := ⟨Nat.find hex - 1, by omega⟩
    have := Nat.find_min hex (m := s) (by omega)
    rw [hs]
    exact (not_le.1 fun h' => this ⟨by omega, h'⟩).le

/-- The bound for the clique number is smaller than `n ^ ε`. -/
theorem clique_bound {a b c r n : ℕ} {ε : ℝ} (hε : 0 < ε) (hb : 0 < b) (hc : 0 < c)
    (h : (c : ℝ) < ε * a / 2) (hr : 6 ≤ r) (hn : (r ^ b) ^ a ≤ n) :
    ((3 * ((r + 1) ^ b) ^ c : ℕ) : ℝ) < (n : ℝ) ^ ε := by
  have h1 : 3 * ((r + 1) ^ b) ^ c ≤ (r ^ b) ^ (2 * c) := by
    calc
      _ ≤ 3 ^ (b * c) * ((r + 1) ^ b) ^ c :=
        Nat.mul_le_mul_right _ (Nat.le_self_pow (Nat.mul_pos hb hc).ne' _)
      _ = (3 * (r + 1)) ^ (b * c) := by rw [← pow_mul, mul_pow]
      _ ≤ (r ^ 2) ^ (b * c) := Nat.pow_le_pow_left (by nlinarith) _
      _ = _ := by rw [← pow_mul, ← pow_mul]; congr 1; ring
  have h2 : (1 : ℝ) < (r ^ b : ℕ) := Nat.one_lt_cast.2 (Nat.one_lt_pow hb.ne' (by omega))
  calc
    _ ≤ (((r ^ b) ^ (2 * c) : ℕ) : ℝ) := Nat.cast_le.2 h1
    _ = ((r ^ b : ℕ) : ℝ) ^ ((2 * c : ℕ) : ℝ) := by rw [Nat.cast_pow (r ^ b), Real.rpow_natCast]
    _ < ((r ^ b : ℕ) : ℝ) ^ (a * ε) := by
      refine Real.rpow_lt_rpow_of_exponent_lt h2 ?_
      push_cast
      linarith
    _ = (((r ^ b) ^ a : ℕ) : ℝ) ^ ε := by
      rw [Nat.cast_pow (r ^ b), Real.rpow_natCast_mul (Nat.cast_nonneg _)]
    _ ≤ (n : ℝ) ^ ε := Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.2 hn) hε.le

end SixCycle
