module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Data.Nat.Choose.Bounds

/-!
# The number of cliques and the random subset (Lemma 3.4 and Section 3.2)
-/

@[expose] public section

open SimpleGraph Finset

namespace ErdosHajnal

variable {V : Type*} [DecidableEq V] (F : SimpleGraph V) [DecidableRel F.Adj]

/-- The cliques of size `k` in `W`. -/
def cliquesIn (W : Finset V) (k : ℕ) : Finset (Finset V) :=
  (W.powersetCard k).filter fun K => F.IsClique (K : Set V)

variable {F}

theorem mem_cliquesIn {W K : Finset V} {k : ℕ} :
    K ∈ cliquesIn F W k ↔ (K ⊆ W ∧ #K = k) ∧ F.IsClique (K : Set V) := by
  simp [cliquesIn, mem_powersetCard]

/-- Lemma 3.4 for the cliques in a set `W` of vertices, by induction on `|W|`. -/
theorem card_cliquesIn_le {u : ℕ} {ε : ℝ} (h0 : 0 ≤ 1 - ε)
    (hdeg : ∀ W : Finset V, u ≤ #W → W.Nonempty →
      ∃ v ∈ W, (#(W.filter (F.Adj v)) : ℝ) ≤ (1 - ε) * #W)
    (W : Finset V) (h k : ℕ) (hk : h ≤ k) (hs : (1 - ε) ^ h * #W ≤ u) :
    #(cliquesIn F W k) ≤ (#W).choose h * u.choose (k - h) := by
  induction W using Finset.strongInductionOn generalizing h k with
  | _ W ih =>
  obtain _ | h := h
  · rw [pow_zero, one_mul, Nat.cast_le] at hs
    rw [Nat.choose_zero_right, one_mul, Nat.sub_zero]
    exact (card_filter_le _ _).trans ((card_powersetCard _ _).le.trans (Nat.choose_le_choose _ hs))
  obtain ⟨k, rfl⟩ : ∃ l, k = l + 1 := ⟨k - 1, by omega⟩
  rcases W.eq_empty_or_nonempty with rfl | hW
  · simp [cliquesIn]
  -- a vertex `v`, which has small degree if `W` is large
  obtain ⟨v, hv, hN⟩ : ∃ v ∈ W, (1 - ε) ^ h * (#(W.filter (F.Adj v)) : ℝ) ≤ u := by
    by_cases hu : u ≤ #W
    · obtain ⟨v, hv, h'⟩ := hdeg W hu hW
      refine ⟨v, hv, (mul_le_mul_of_nonneg_left h' (pow_nonneg h0 h)).trans ?_⟩
      rwa [← mul_assoc, ← pow_succ]
    · obtain ⟨v, hv⟩ := hW
      refine ⟨v, hv, ?_⟩
      by_cases h1 : 1 - ε ≤ 1
      · calc
          _ ≤ 1 * (#W : ℝ) := mul_le_mul (pow_le_one₀ h0 h1)
            (Nat.cast_le.2 (card_filter_le _ _)) (Nat.cast_nonneg _) zero_le_one
          _ ≤ u := by rw [one_mul]; exact Nat.cast_le.2 (not_le.1 hu).le
      · refine le_trans ?_ hs
        exact mul_le_mul (pow_le_pow_right₀ (not_le.1 h1).le (Nat.le_succ h))
          (Nat.cast_le.2 (card_filter_le _ _)) (Nat.cast_nonneg _) (pow_nonneg h0 _)
  have hNW : W.filter (F.Adj v) ⊆ W.erase v := fun w hw =>
    mem_erase.2 ⟨(F.ne_of_adj (mem_filter.1 hw).2).symm, (mem_filter.1 hw).1⟩
  -- the cliques without `v`
  have h1 := ih (W.erase v) (erase_ssubset hv) (h + 1) (k + 1) hk (by
    refine le_trans (mul_le_mul_of_nonneg_left ?_ (pow_nonneg h0 _)) hs
    exact Nat.cast_le.2 (card_erase_le))
  -- the cliques containing `v`
  have h2 := ih (W.filter (F.Adj v)) (hNW.trans_ssubset (erase_ssubset hv)) h k (by omega) hN
  have hsplit : #(cliquesIn F W (k + 1)) ≤
      #(cliquesIn F (W.erase v) (k + 1)) + #(cliquesIn F (W.filter (F.Adj v)) k) := by
    rw [← card_filter_add_card_filter_not (s := cliquesIn F W (k + 1)) (fun K => v ∉ K)]
    refine Nat.add_le_add (card_le_card fun K hK => ?_)
      (card_le_card_of_injOn (fun K => K.erase v) (fun K hK => ?_) ?_)
    · obtain ⟨hK, hvK⟩ := mem_filter.1 hK
      obtain ⟨⟨hKW, hc⟩, hcl⟩ := mem_cliquesIn.1 hK
      exact mem_cliquesIn.2 ⟨⟨fun w hw => mem_erase.2 ⟨fun e => hvK (e ▸ hw), hKW hw⟩, hc⟩, hcl⟩
    · obtain ⟨hK, hvK⟩ := mem_filter.1 hK
      obtain ⟨⟨hKW, hc⟩, hcl⟩ := mem_cliquesIn.1 hK
      rw [not_not] at hvK
      refine mem_cliquesIn.2 ⟨⟨fun w hw => ?_, by rw [card_erase_of_mem hvK, hc]; rfl⟩,
        hcl.subset (coe_subset.2 (erase_subset v K))⟩
      obtain ⟨hwv, hw⟩ := mem_erase.1 hw
      exact mem_filter.2 ⟨hKW hw, hcl hvK hw (Ne.symm hwv)⟩
    · intro K hK L hL he
      have hvK := not_not.1 (mem_filter.1 hK).2
      have hvL := not_not.1 (mem_filter.1 hL).2
      rw [← insert_erase hvK, ← insert_erase hvL]
      exact congrArg (insert v) he
  have e1 : k + 1 - (h + 1) = k - h := by omega
  have e2 : #W = #(W.erase v) + 1 := (card_erase_add_one hv).symm
  rw [e1] at h1 ⊢
  rw [e2, Nat.choose_succ_succ, Nat.add_mul, Nat.add_comm (_ * _)]
  refine hsplit.trans (Nat.add_le_add h1 (h2.trans (Nat.mul_le_mul_right _ ?_)))
  exact Nat.choose_le_choose _ (card_le_card hNW)

/-- **Lemma 3.4.** The assumption says that the minimum degree of `F[W]` is at most `(1 - ε)|W|`
for every nonempty set `W` of at least `u` vertices. -/
theorem lemma_3_4 [Fintype V] {u : ℕ} {ε : ℝ} (hε : ε ≤ 1)
    (hdeg : ∀ W : Finset V, u ≤ #W → W.Nonempty →
      ∃ v ∈ W, (#(W.filter (F.Adj v)) : ℝ) ≤ (1 - ε) * #W)
    (h k : ℕ) (hk : h ≤ k) (hs : (1 - ε) ^ h * Fintype.card V ≤ u) :
    #(F.cliqueFinset k) ≤ (Fintype.card V).choose h * u.choose (k - h) := by
  refine le_trans (card_le_card fun K hK => ?_)
    (card_cliquesIn_le (sub_nonneg.2 hε) hdeg univ h k hk hs)
  rw [mem_cliqueFinset_iff, isNClique_iff] at hK
  exact mem_cliquesIn.2 ⟨⟨subset_univ _, hK.2⟩, hK.1⟩

/-- A set of size `s` lies in a random `n`-element subset with probability at most `(n / N) ^ s`. -/
theorem choose_mul_pow_le {N n s : ℕ} (hs : s ≤ n) (hn : n ≤ N) :
    (N - s).choose (n - s) * N ^ s ≤ N.choose n * n ^ s := by
  induction s with
  | zero => simp
  | succ s ih =>
    have h := ih (by omega)
    obtain ⟨M, hM⟩ : ∃ M, N - s = M + 1 := ⟨N - s - 1, by omega⟩
    obtain ⟨l, hl⟩ : ∃ l, n - s = l + 1 := ⟨n - s - 1, by omega⟩
    rw [show N - (s + 1) = M by omega, show n - (s + 1) = l by omega]
    rw [hM, hl] at h
    have e := Nat.add_one_mul_choose_eq M l
    have h3 : (l + 1) * N ≤ n * (M + 1) := by
      rw [show l + 1 = n - s from hl.symm, show M + 1 = N - s from hM.symm, Nat.sub_mul,
        Nat.mul_sub]
      have := Nat.mul_le_mul_left s hn
      rw [Nat.mul_comm n s]
      omega
    refine Nat.le_of_mul_le_mul_right (c := M + 1) ?_ (Nat.succ_pos M)
    calc
      M.choose l * N ^ (s + 1) * (M + 1) = (M + 1) * M.choose l * N * N ^ s := by ring
      _ = (M + 1).choose (l + 1) * N ^ s * ((l + 1) * N) := by
        rw [show (M + 1) * M.choose l = (M + 1).choose (l + 1) * (l + 1) from e]; ring
      _ ≤ N.choose n * n ^ s * (n * (M + 1)) := Nat.mul_le_mul h h3
      _ = _ := by ring

/-- Some `n`-element subset contains no clique of size `s` if the number of these cliques is less
than `(N / n) ^ s`, where `N = |V|`. Then a random `n`-element subset contains less than one of
them on average. -/
theorem exists_subset_no_clique [Fintype V] {n s : ℕ} (hn : n ≤ Fintype.card V)
    (h : #(F.cliqueFinset s) * n ^ s < Fintype.card V ^ s) :
    ∃ X : Finset V, #X = n ∧ ∀ K ⊆ X, F.IsClique (K : Set V) → #K < s := by
  obtain ⟨N, hN⟩ : ∃ N, N = Fintype.card V := ⟨_, rfl⟩
  rw [← hN] at hn h
  suffices hX : ∃ X ∈ (univ : Finset V).powersetCard n, ∀ K ∈ F.cliqueFinset s, ¬ K ⊆ X by
    obtain ⟨X, hX, hK⟩ := hX
    refine ⟨X, (mem_powersetCard.1 hX).2, fun K hKX hcl => ?_⟩
    by_contra! hs
    obtain ⟨L, hL, hc⟩ := exists_subset_card_eq hs
    exact hK L ((mem_cliqueFinset_iff).2 ⟨hcl.subset (coe_subset.2 hL), hc⟩) (hL.trans hKX)
  by_cases hsn : n < s
  · obtain ⟨X, hX, hc⟩ := exists_subset_card_eq (s := (univ : Finset V)) (n := n)
      (by rw [card_univ, ← hN]; exact hn)
    refine ⟨X, mem_powersetCard.2 ⟨hX, hc⟩, fun K hK hKX => ?_⟩
    have := card_le_card hKX
    rw [((mem_cliqueFinset_iff).1 hK).card_eq] at this
    omega
  by_contra! hall
  have hle : N.choose n ≤ #(F.cliqueFinset s) * (N - s).choose (n - s) := by
    have hsub : (univ : Finset V).powersetCard n ⊆ (F.cliqueFinset s).biUnion
        fun K => ((univ : Finset V).powersetCard n).filter (K ⊆ ·) := fun X hX => by
      obtain ⟨K, hK, hKX⟩ := hall X hX
      exact mem_biUnion.2 ⟨K, hK, mem_filter.2 ⟨hX, hKX⟩⟩
    have := card_le_card hsub
    rw [card_powersetCard, card_univ, ← hN] at this
    refine this.trans (card_biUnion_le_card_mul _ _ _ fun K hK => ?_)
    have hKs := ((mem_cliqueFinset_iff).1 hK).card_eq
    rw [card_filter_powersetCard_subset K univ n (subset_univ _) (by omega), hKs, card_univ, ← hN]
  have hpos : 0 < N.choose n := Nat.choose_pos hn
  have := calc
    N.choose n * N ^ s ≤ #(F.cliqueFinset s) * (N - s).choose (n - s) * N ^ s :=
      Nat.mul_le_mul_right _ hle
    _ ≤ #(F.cliqueFinset s) * (N.choose n * n ^ s) := by
      rw [mul_assoc]; exact Nat.mul_le_mul_left _ (choose_mul_pow_le (not_lt.1 hsn) hn)
    _ = N.choose n * (#(F.cliqueFinset s) * n ^ s) := by ring
    _ < N.choose n * N ^ s := Nat.mul_lt_mul_of_pos_left h hpos
  exact lt_irrefl _ this

/-- The choice of `X` in the proof of Theorem 1.2: here `h = m ^ 12`, `k = 3 * h`,
`ε = m ^ (-11)` and `u = m ^ (d - 2 * a)`. -/
theorem exists_subset_clique_lt [Fintype V] {m a d n : ℕ} (hm : 2 ≤ m) (ha : 3 ≤ a)
    (had : 2 * a ≤ d) (hexp : m ^ (2 * a) ≤ 2 ^ m) (hlo : m ^ (d - 1) ≤ Fintype.card V)
    (hhi : Fintype.card V ≤ m ^ d) (hn : n ≤ m ^ a)
    (hdeg : ∀ W : Finset V, m ^ (d - 2 * a) ≤ #W →
      ∃ v ∈ W, #W ≤ m ^ 11 * #(W.filter fun w => w ≠ v ∧ ¬ F.Adj v w)) :
    ∃ X : Finset V, #X = n ∧ ∀ K ⊆ X, F.IsClique (K : Set V) → #K < 3 * m ^ 12 := by
  have hm0 : 0 < m := by omega
  have hmR : (0 : ℝ) < m := Nat.cast_pos.2 hm0
  have hnV : n ≤ Fintype.card V := hn.trans ((Nat.pow_le_pow_right hm0 (by omega)).trans hlo)
  refine exists_subset_no_clique hnV ?_
  have key := lemma_3_4 (F := F) (u := m ^ (d - 2 * a)) (ε := ((m : ℝ) ^ 11)⁻¹)
    (inv_le_one_of_one_le₀ (one_le_pow₀ (Nat.one_le_cast.2 hm0))) (fun W hW _ => ?_)
    (m ^ 12) (3 * m ^ 12) (by omega) ?_
  · rw [show 3 * m ^ 12 - m ^ 12 = 2 * m ^ 12 by omega] at key
    calc
      _ ≤ Fintype.card V ^ m ^ 12 * (m ^ (d - 2 * a)) ^ (2 * m ^ 12) * (m ^ a) ^ (3 * m ^ 12) :=
        Nat.mul_le_mul (key.trans (Nat.mul_le_mul (Nat.choose_le_pow _ _) (Nat.choose_le_pow _ _)))
          (Nat.pow_le_pow_left hn _)
      _ = Fintype.card V ^ m ^ 12 * (m ^ (2 * (d - 2 * a) + 3 * a)) ^ m ^ 12 := by
        rw [mul_assoc, ← Nat.pow_mul, ← Nat.pow_mul, ← Nat.pow_mul, ← Nat.pow_add]
        congr 2
        ring
      _ < Fintype.card V ^ m ^ 12 * (Fintype.card V ^ 2) ^ m ^ 12 := by
        refine Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left ?_ (Nat.pow_pos hm0).ne')
          (Nat.pow_pos (lt_of_lt_of_le (Nat.pow_pos hm0) hlo))
        refine lt_of_lt_of_le ?_ (Nat.pow_le_pow_left hlo 2)
        rw [← Nat.pow_mul]
        exact Nat.pow_lt_pow_right hm (by omega)
      _ = _ := by rw [← Nat.pow_mul, ← Nat.pow_add]; congr 1; ring
  · -- the degree condition
    obtain ⟨v, hv, h⟩ := hdeg W hW
    refine ⟨v, hv, ?_⟩
    have h1 : #(W.filter (F.Adj v)) + #(W.filter fun w => w ≠ v ∧ ¬ F.Adj v w) ≤ #W := by
      rw [← card_filter_add_card_filter_not (s := W) (F.Adj v)]
      exact Nat.add_le_add_left (card_le_card fun w hw =>
        mem_filter.2 ⟨(mem_filter.1 hw).1, (mem_filter.1 hw).2.2⟩) _
    have h1R : (#(W.filter (F.Adj v)) : ℝ) + #(W.filter fun w => w ≠ v ∧ ¬ F.Adj v w) ≤ #W := by
      exact_mod_cast h1
    have h2 : (#W : ℝ) ≤ (m : ℝ) ^ 11 * #(W.filter fun w => w ≠ v ∧ ¬ F.Adj v w) := by
      exact_mod_cast h
    have h3 : ((m : ℝ) ^ 11)⁻¹ * #W ≤ #(W.filter fun w => w ≠ v ∧ ¬ F.Adj v w) := by
      rw [inv_mul_le_iff₀ (pow_pos hmR 11)]; exact h2
    linarith
  · -- `(1 - ε) ^ h |V| ≤ e ^ (-m) m ^ d ≤ m ^ (d - 2 a)`
    have h1 : (1 - ((m : ℝ) ^ 11)⁻¹) ^ m ^ 12 ≤ Real.exp (-m) := by
      have h0 : 0 ≤ 1 - ((m : ℝ) ^ 11)⁻¹ :=
        sub_nonneg.2 (inv_le_one_of_one_le₀ (one_le_pow₀ (Nat.one_le_cast.2 hm0)))
      calc
        _ ≤ Real.exp (-((m : ℝ) ^ 11)⁻¹) ^ m ^ 12 := pow_le_pow_left₀ h0 (by
          have := Real.add_one_le_exp (-((m : ℝ) ^ 11)⁻¹); linarith) _
        _ = Real.exp (-m) := by
          rw [← Real.exp_nat_mul]
          congr 1
          push_cast
          field_simp
    have h2 : (m : ℝ) ^ (2 * a) ≤ Real.exp m := by
      calc
        (m : ℝ) ^ (2 * a) ≤ 2 ^ m := by exact_mod_cast hexp
        _ ≤ Real.exp 1 ^ m := pow_le_pow_left₀ (by norm_num) (by
          have := Real.exp_one_gt_d9; linarith) _
        _ = Real.exp m := by rw [← Real.exp_nat_mul, mul_one]
    calc
      _ ≤ Real.exp (-m) * (m : ℝ) ^ d := by
        refine mul_le_mul h1 (by exact_mod_cast hhi) (Nat.cast_nonneg _) (Real.exp_pos _).le
      _ = Real.exp (-m) * (m : ℝ) ^ (2 * a) * (m : ℝ) ^ (d - 2 * a) := by
        rw [mul_assoc, ← pow_add, show 2 * a + (d - 2 * a) = d by omega]
      _ ≤ Real.exp (-m) * Real.exp m * (m : ℝ) ^ (d - 2 * a) := by gcongr
      _ = _ := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]; push_cast; rfl

end ErdosHajnal
