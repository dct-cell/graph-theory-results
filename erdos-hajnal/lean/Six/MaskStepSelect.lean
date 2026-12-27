module

public import Six.MaskStepRandom

@[expose] public section
open Finset
open scoped BigOperators
noncomputable section

namespace Six.MaskStep

variable {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]

def penalty (s : Finset α) (a : β) (x : α → β) : ℝ :=
  let t := (s.card : ℝ) / Fintype.card β
  (((sample s a x).card : ℝ) - t)^2 / t

omit [Fintype α] [DecidableEq α] in
lemma penalty_nonneg (s : Finset α) (a : β) (x : α → β) : 0 ≤ penalty s a x := by
  unfold penalty
  dsimp
  positivity

lemma penalty_mean (s : Finset α) (a : β) : (𝔼 x, penalty s a x) ≤ 1 := by
  unfold penalty
  dsimp only
  rw [← expect_div]
  apply le_trans (div_le_div_of_nonneg_right (sample_variance s a) (by positivity))
  exact div_self_le_one _

omit [Fintype α] [DecidableEq α] in
lemma penalty_small {n : ℕ} (hn : 100 ≤ n) (hq : Fintype.card β = n^12)
    (s : Finset α) (a : β) (x : α → β)
    (hs : (n:ℝ)^17 / 2 ≤ s.card) (hcost : penalty s a x < 2 * (n:ℝ)^4) :
    (n:ℝ)^5 / 4 ≤ (sample s a x).card := by
  have hnR : (100:ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0:ℝ) < n := by linarith
  let t := (s.card : ℝ) / Fintype.card β
  have ht : (n:ℝ)^5 / 2 ≤ t := by
    dsimp [t]
    rw [hq, Nat.cast_pow]
    apply (le_div_iff₀ (by positivity)).2
    linarith
  have ht0 : 0 < t := lt_of_lt_of_le (by positivity) ht
  let q := ((sample s a x).card : ℝ)
  change (q - t)^2 / t < 2 * (n:ℝ)^4 at hcost
  rw [div_lt_iff₀ ht0] at hcost
  change (n:ℝ)^5 / 4 ≤ q
  by_contra! h
  have h1 : t / 2 ≤ t - q := by linarith
  have h2 := pow_le_pow_left₀ (by positivity) h1 2
  have h3 : 8 * (n:ℝ)^4 ≤ t := by
    linarith [mul_le_mul_of_nonneg_right hnR (by positivity : (0:ℝ) ≤ (n:ℝ)^4)]
  linarith [mul_le_mul_of_nonneg_right h3 ht0.le]

lemma small_budget {n : ℕ} (hn : 100 ≤ n) :
    (n:ℝ)^8 + (n:ℝ)^4 * ((n:ℝ)^2 * (8 + n)) < 2 * (n:ℝ)^8 := by
  have h : (100:ℝ) ≤ n := by exact_mod_cast hn
  have h' : 8 + (n:ℝ) < (n:ℝ)^2 := by nlinarith
  have hp : (0:ℝ) < n := by linarith
  linarith [mul_lt_mul_of_pos_right h' (by positivity : (0:ℝ) < (n:ℝ)^6)]


/-- One uniform sample works for all of the designated tests. -/
theorem choose_sample (s P M : Finset α) (A : α → α → Finset α)
    (B : α → Finset α → Finset α) {n : ℕ} (hn : 100 ≤ n)
    (hs : s.card = n^20) (hp : P.card = n) (hm : M.card ≤ n^2)
    (ha : ∀ z ∈ M, ∀ u ∈ P, A z u ⊆ s)
    (hb : ∀ z ∈ M, ∀ T ⊆ s, B z T ⊆ s)
    (hfree : ∀ z ∈ M, ∀ i ∈ s, ∀ T ⊆ s, ∀ U ⊆ s, T.erase i = U.erase i →
      (i ∈ B z T ↔ i ∈ B z U))
    (hsmall : ∀ z ∈ M, ∀ T ⊆ s, ((B z T \ T).card : ℝ) ≤ 4 * (n : ℝ)^4 * T.card) :
    ∃ Y ⊆ s, Y.card ≤ 2*n^8 ∧
      ∀ z ∈ M, ∀ u ∈ P, (n:ℝ)^17 / 2 ≤ (A z u).card →
        (n:ℝ)^5 / 8 ≤ ((A z u ∩ Y) \ B z Y).card := by
  have hnR : (100:ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0:ℝ) < n := by linarith
  have hnat : 0 < n := by omega
  let a : Fin (n^12) := ⟨0, pow_pos hnat 12⟩
  let _ : Nonempty (Fin (n^12)) := ⟨a⟩
  let X := α → Fin (n^12)
  let S (x : X) := sample s a x
  let fail (z : α) (x : X) : ℝ := (B z (S x) ∩ S x).card
  let terms (z : α) (x : X) : ℝ := fail z x + ∑ u ∈ P, penalty (A z u) a x
  let cost (x : X) : ℝ := (S x).card + (n:ℝ)^4 * ∑ z ∈ M, terms z x
  have hF (z : α) (hz : z ∈ M) : (𝔼 x, fail z x) ≤ 8 :=
    sample_bad_bound s a (B z) (hb z hz) (hfree z hz) hn hs (Fintype.card_fin _) (hsmall z hz)
  have hT (z : α) (hz : z ∈ M) : (𝔼 x, terms z x) ≤ 8 + n := by
    dsimp only [terms]
    rw [expect_add_distrib, expect_sum_comm]
    refine add_le_add (hF z hz) ?_
    calc
      _ ≤ ∑ _u ∈ P, (1:ℝ) := sum_le_sum fun u _ => penalty_mean (A z u) a
      _ = _ := by simp [hp]
  have hS : (𝔼 x, ((S x).card : ℝ)) = (n:ℝ)^8 := by
    dsimp only [S]
    rw [sample_mean, hs, Fintype.card_fin]
    push_cast
    field_simp
  have hC : (𝔼 x, cost x) < 2*(n:ℝ)^8 := by
    dsimp only [cost]
    rw [expect_add_distrib, hS, ← mul_expect, expect_sum_comm]
    refine lt_of_le_of_lt ?_ (small_budget hn)
    refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ (by positivity))
    calc
      _ ≤ ∑ _z ∈ M, (8 + (n:ℝ)) := sum_le_sum hT
      _ = (M.card : ℝ) * (8 + n) := by simp only [sum_const, nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hm) (by positivity)
  obtain ⟨x, _, hx⟩ := exists_lt_of_expect_lt univ_nonempty hC
  have hpen (z : α) : 0 ≤ ∑ u ∈ P, penalty (A z u) a x :=
    sum_nonneg fun _ _ => penalty_nonneg ..
  have hfail (z : α) : 0 ≤ fail z x := by unfold fail; positivity
  have ht (z : α) : 0 ≤ terms z x := add_nonneg (hfail z) (hpen z)
  have htot : 0 ≤ ∑ z ∈ M, terms z x := sum_nonneg fun z _ => ht z
  change ((S x).card : ℝ) + (n:ℝ)^4 * ∑ z ∈ M, terms z x < 2*(n:ℝ)^8 at hx
  have hsum : (∑ z ∈ M, terms z x) < 2 * (n:ℝ)^4 := by
    apply lt_of_mul_lt_mul_left _ (show 0 ≤ (n:ℝ)^4 by positivity)
    linarith [show 0 ≤ ((S x).card : ℝ) by positivity]
  have hsize : ((S x).card : ℝ) ≤ 2*(n:ℝ)^8 := by
    linarith [mul_nonneg (show 0 ≤ (n:ℝ)^4 by positivity) htot]
  refine ⟨S x, filter_subset _ _, by exact_mod_cast hsize, ?_⟩
  intro z hz u hu hlarge
  have ht' : terms z x < 2 * (n:ℝ)^4 :=
    lt_of_le_of_lt (single_le_sum (fun z _ => ht z) hz) hsum
  have h1 : penalty (A z u) a x < 2 * (n:ℝ)^4 := by
    refine lt_of_le_of_lt ?_ ht'
    exact le_trans (single_le_sum (fun v _ => penalty_nonneg (A z v) a x) hu)
      (le_add_of_nonneg_left (hfail z))
  have h2 : fail z x < 2 * (n:ℝ)^4 := lt_of_le_of_lt (le_add_of_nonneg_right (hpen z)) ht'
  have h3 := penalty_small hn (Fintype.card_fin _) _ a x hlarge h1
  have he : sample (A z u) a x = A z u ∩ S x := by
    ext i
    simp only [sample, S, mem_filter, mem_inter]
    exact ⟨fun h => ⟨h.1, ha z hz u hu h.1, h.2⟩, fun h => ⟨h.1, h.2.2⟩⟩
  rw [he] at h3
  have hm' : A z u ∩ S x ∩ B z (S x) ⊆ B z (S x) ∩ S x := by
    intro i hi
    exact mem_inter.mpr ⟨(mem_inter.mp hi).2, (mem_inter.mp (mem_inter.mp hi).1).2⟩
  have ht₁ : ((A z u ∩ S x ∩ B z (S x)).card : ℝ) ≤ fail z x := by
    dsimp only [fail]
    exact_mod_cast card_le_card hm'
  have ht₂ := congrArg (fun j : ℕ => (j:ℝ)) (card_inter_add_card_sdiff (A z u ∩ S x) (B z (S x)))
  push_cast at ht₂
  linarith [mul_le_mul_of_nonneg_right hnR (show (0:ℝ) ≤ (n:ℝ)^4 by positivity)]

end Six.MaskStep

