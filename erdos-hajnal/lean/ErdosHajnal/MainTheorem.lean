module

public import ErdosHajnal.Cliques
public import ErdosHajnal.Degree
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# The proof of Theorem 1.2
-/

@[expose] public section

open SimpleGraph Finset Filter

namespace ErdosHajnal

/-- The graph `G = G₁[X]` for one value of `a` and `n ≤ m^a = 2^(40 a^93)`. -/
theorem exists_graph {a n : ℕ} (ha : Large a) (hn : n ≤ 2 ^ (40 * a ^ 93)) :
    ∃ G : SimpleGraph (Fin n), ¬ AdmitsRotation G ∧ G.cliqueNum < 3 * len a ^ 12 ∧
      G.indepNum < len a := by
  classical
  obtain ⟨e, Q, f, hQ, hQm, hf⟩ := proposition_3_3 ha
  -- a largest set `V` in Step 2 of Construction 3.1
  obtain ⟨V, hV⟩ : ∃ V, IsLargest a f V := by
    obtain ⟨V, hV, hmax⟩ := exists_max_image (univ.filter (OnSpheres a f)) card
      ⟨∅, mem_filter.2 ⟨mem_univ _, fun S _ _ j l _ x hx => absurd hx (notMem_empty x)⟩⟩
    exact ⟨V, (mem_filter.1 hV).2, fun V' hV' => hmax V' (mem_filter.2 ⟨mem_univ _, hV'⟩)⟩
  obtain ⟨hlo, hdeg⟩ := hf V hV
  obtain ⟨hrot, hα⟩ := lemma_3_2 hQ hV
  have ha0 := ha.pos
  have hd := le_dim a
  obtain ⟨X, hX, hcl⟩ := exists_subset_clique_lt (F := G₁ a f V) (m := len a) (a := a) (d := dim a)
    (n := n) (two_le_len ha0) ha.le (by omega) (by
      unfold len
      rw [← pow_mul]
      refine Nat.pow_le_pow_right (by norm_num) ?_
      calc
        40 * a ^ 92 * (2 * a) = 80 * a ^ 93 := by ring
        _ ≤ a * a ^ 93 := Nat.mul_le_mul_right _ ha.le
        _ = a ^ 94 := by ring
        _ ≤ (2 ^ a) ^ 94 := Nat.pow_le_pow_left Nat.lt_two_pow_self.le _
        _ ≤ 2 ^ (40 * a ^ 92) := by
          rw [← pow_mul]
          refine Nat.pow_le_pow_right (by norm_num) ?_
          calc
            a * 94 ≤ a * a ^ 91 :=
              Nat.mul_le_mul_left _ (ha.le.trans (Nat.le_self_pow (by norm_num) a))
            _ = a ^ 92 := by ring
            _ ≤ _ := by omega) (by rwa [Fintype.card_coe]) (by
      rw [Fintype.card_coe]
      refine (card_le_univ V).trans_eq ?_
      rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]) (hn.trans_eq (by
        unfold len; rw [← pow_mul]; congr 1; ring)) hdeg
  -- number the vertices of `X`
  let φ : Fin n ↪ ↥V :=
    ((Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hX])).symm.toEmbedding : Fin n ↪ ↥X).trans
      (Function.Embedding.subtype _)
  have hφ : ∀ i, φ i ∈ X := fun i => Subtype.prop _
  refine ⟨(G₁ a f V).comap φ, fun h => hrot (h.map (Embedding.comap φ _)), ?_, ?_⟩
  · obtain ⟨K, hK⟩ := ((G₁ a f V).comap φ).exists_isNClique_cliqueNum
    rw [← hK.card_eq, ← card_map φ]
    refine hcl _ (fun x hx => ?_) ?_
    · obtain ⟨i, -, rfl⟩ := mem_map.1 hx
      exact hφ i
    · intro x hx y hy hxy
      obtain ⟨i, hi, rfl⟩ := mem_map.1 (mem_coe.1 hx)
      obtain ⟨j, hj, rfl⟩ := mem_map.1 (mem_coe.1 hy)
      exact hK.isClique hi hj fun h => hxy (congrArg φ h)
  · obtain ⟨K, hK⟩ := ((G₁ a f V).comap φ).exists_isNIndepSet_indepNum
    rw [← hK.card_eq, ← card_map φ]
    refine lt_of_le_of_lt (IsIndepSet.card_le_indepNum (G := G₁ a f V) ?_)
      (lt_of_le_of_lt hα hQm)
    intro x hx y hy hxy
    obtain ⟨i, hi, rfl⟩ := mem_map.1 (mem_coe.1 hx)
    obtain ⟨j, hj, rfl⟩ := mem_map.1 (mem_coe.1 hy)
    exact hK.isIndepSet hi hj fun h => hxy (congrArg φ h)

/-- `log (3 m^12) = O(a^92)` is smaller than `(log n)^(99/100)`. Here `a = b + 1`. -/
theorem clique_bound {b n : ℕ} (hb0 : 0 < b) (hb : 2 ^ (102 * 100) < b ^ 7)
    (hn : 2 ^ (40 * b ^ 93) < n) :
    ((3 * len (b + 1) ^ 12 : ℕ) : ℝ) < Real.exp (Real.log n ^ (99 / 100 : ℝ)) := by
  have hbR : (0 : ℝ) < b := Nat.cast_pos.2 hb0
  have hlog2 : (1 / 2 : ℝ) < Real.log 2 := by have := Real.log_two_gt_d9; linarith
  -- `log n ≥ b^93`
  have h1 : (b : ℝ) ^ 93 ≤ Real.log n := by
    have h2 : Real.log ((2 : ℝ) ^ (40 * b ^ 93)) ≤ Real.log n :=
      Real.log_le_log (by positivity) (by exact_mod_cast hn.le)
    rw [Real.log_pow] at h2
    refine le_trans ?_ h2
    push_cast
    have h3 : (0 : ℝ) < (b : ℝ) ^ 93 := by positivity
    nlinarith
  -- `3 m^12 ≤ exp (2^102 b^92)`
  have h2 : ((3 * len (b + 1) ^ 12 : ℕ) : ℝ) ≤ Real.exp (2 ^ 102 * (b : ℝ) ^ 92) := by
    obtain ⟨E, hE⟩ : ∃ E, E = 2 ^ 102 * b ^ 92 := ⟨_, rfl⟩
    have hER : (2 : ℝ) ^ 102 * (b : ℝ) ^ 92 = (E : ℝ) * 1 := by rw [hE]; push_cast; ring
    have h4 : 2 + 480 * (b + 1) ^ 92 ≤ E := by
      have h5 : (b + 1) ^ 92 ≤ 2 ^ 92 * b ^ 92 := by
        rw [← mul_pow]; exact Nat.pow_le_pow_left (by omega) 92
      have h6 : 0 < b ^ 92 := Nat.pow_pos hb0
      rw [hE]
      generalize (b + 1) ^ 92 = X at *
      generalize b ^ 92 = Y at *
      omega
    have h7 : 4 * len (b + 1) ^ 12 = 2 ^ (2 + 480 * (b + 1) ^ 92) := by
      unfold len
      generalize (b + 1) ^ 92 = X
      rw [pow_add, ← pow_mul]
      congr 2
      omega
    have h3 : 3 * len (b + 1) ^ 12 ≤ 2 ^ E := by
      have h8 : 2 ^ (2 + 480 * (b + 1) ^ 92) ≤ 2 ^ E := Nat.pow_le_pow_right Nat.two_pos h4
      rw [← h7] at h8
      omega
    rw [hER, Real.exp_nat_mul]
    calc
      ((3 * len (b + 1) ^ 12 : ℕ) : ℝ) ≤ (2 : ℝ) ^ E := by exact_mod_cast h3
      _ ≤ Real.exp 1 ^ E := pow_le_pow_left₀ (by norm_num) (by
        have := Real.exp_one_gt_d9; linarith) _
  refine lt_of_le_of_lt h2 (Real.exp_lt_exp.2 (lt_of_lt_of_le ?_
    (Real.rpow_le_rpow (by positivity) h1 (by norm_num))))
  -- compare the hundredth powers
  refine lt_of_pow_lt_pow_left₀ 100 (Real.rpow_nonneg (by positivity) _) ?_
  have e : (((b : ℝ) ^ 93) ^ (99 / 100 : ℝ)) ^ 100 = (b : ℝ) ^ 7 * (b : ℝ) ^ 9200 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), ← pow_add]
    norm_num
    rw [← pow_mul]
  rw [e, mul_pow, ← pow_mul, ← pow_mul]
  refine mul_lt_mul_of_pos_right ?_ (by positivity)
  have h3 : ((2 ^ (102 * 100) : ℕ) : ℝ) < ((b ^ 7 : ℕ) : ℝ) := Nat.cast_lt.2 hb
  rwa [Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat] at h3

universe u

/-- **Theorem 1.2.** For every sufficiently large `n` there is a graph `G` on `n` vertices with
`max {ω(G), α(G)} < exp ((log n)^(99/100))` that is `H`-free for every graph `H` which admits a
rotation. -/
theorem theorem_1_2 : ∀ᶠ n : ℕ in atTop, ∃ G : SimpleGraph (Fin n),
    ((max G.cliqueNum G.indepNum : ℕ) : ℝ) < Real.exp (Real.log n ^ (99 / 100 : ℝ)) ∧
    ∀ (β : Type u) (H : SimpleGraph β), AdmitsRotation H → IsEmpty (H ↪g G) := by
  obtain ⟨s, hs1, hs2⟩ : ∃ s, 2 ^ (102 * 100) < s ^ 7 ∧ 2 ^ 250 ≤ s := by
    obtain ⟨N, hN⟩ : ∃ N, N = 1500 := ⟨_, rfl⟩
    refine ⟨2 ^ N, ?_, Nat.pow_le_pow_right Nat.two_pos (by omega)⟩
    rw [← pow_mul]
    exact pow_lt_pow_right₀ one_lt_two (by omega)
  refine (eventually_gt_atTop (2 ^ (40 * s ^ 93))).mono fun n hn => ?_
  -- the least `a` with `2^(40 a^93) ≥ n`
  have hex : ∃ a, n ≤ 2 ^ (40 * a ^ 93) := by
    refine ⟨n, Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_right (by norm_num) ?_)⟩
    exact (Nat.le_self_pow (by norm_num) n).trans (Nat.le_mul_of_pos_left _ (by norm_num))
  obtain ⟨a, ha⟩ : ∃ a, a = Nat.find hex := ⟨_, rfl⟩
  have h1 : n ≤ 2 ^ (40 * a ^ 93) := ha ▸ Nat.find_spec hex
  have h2 : s < a := by
    by_contra! h
    refine absurd h1 (not_le.2 (lt_of_le_of_lt (Nat.pow_le_pow_right (by norm_num) ?_) hn))
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h 93)
  obtain ⟨b, rfl⟩ : ∃ b, a = b + 1 := ⟨a - 1, by omega⟩
  have h3 : 2 ^ (40 * b ^ 93) < n := not_le.1 (Nat.find_min hex (by omega))
  have hb : s ≤ b := Nat.le_of_lt_succ h2
  have hb0 : 0 < b := lt_of_lt_of_le (Nat.two_pow_pos _) (hs2.trans hb)
  have hlarge : Large (b + 1) := (hs2.trans hb).trans (Nat.le_succ b)
  obtain ⟨G, hrot, hω, hα⟩ := exists_graph hlarge h1
  refine ⟨G, lt_of_le_of_lt (Nat.cast_le.2 (max_le hω.le (hα.le.trans ?_)))
    (clique_bound hb0 (hs1.trans_le (Nat.pow_le_pow_left hb 7)) h3),
    fun β H hH => ⟨fun e => hrot (hH.map e)⟩⟩
  exact (Nat.le_self_pow (by norm_num) _).trans (Nat.le_mul_of_pos_left _ (by norm_num))

end ErdosHajnal
