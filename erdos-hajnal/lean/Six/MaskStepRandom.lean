module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Expect
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity

@[expose] public section
open Finset
open scoped BigOperators
noncomputable section

namespace Six.MaskStep

variable {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
/-! The sample space is the set of all maps into a finite palette. A slot is
sampled when its value is the designated color. -/

def bit (a : β) (i : α) (x : α → β) : ℝ :=
  if x i = a then 1 else 0

def sample (s : Finset α) (a : β) (x : α → β) : Finset α :=
  s.filter fun i => x i = a

omit [Fintype α] [DecidableEq α] [Fintype β] in
lemma sum_bit (s : Finset α) (a : β) (x : α → β) :
    (∑ i ∈ s, bit a i x) = ((sample s a x).card : ℝ) := by
  simp [sample, bit]

omit [Fintype α] [DecidableEq α] in
lemma bit_sum (i : α) (x : α → β) :
    (∑ b : β, bit b i x) = 1 := by simp [bit]

lemma toss_factor (i : α) (a : β) (F : (α → β) → ℝ)
    (h : ∀ x y, (∀ j, j ≠ i → x j = y j) → F x = F y) :
    (𝔼 x, bit a i x * F x) = (𝔼 x, F x) / (Fintype.card β : ℝ) := by
  let _ : Nonempty β := ⟨a⟩
  have ha : 0 < (Fintype.card β : ℝ) := by positivity
  apply (eq_div_iff ha.ne').2
  rw [mul_comm]
  calc
    _ = ∑ _b : β, 𝔼 x, bit a i x * F x := by simp
    _ = ∑ b : β, 𝔼 x, bit b i x * F x := by
      refine sum_congr rfl fun b _ => ?_
      let e : (α → β) ≃ (α → β) :=
        Equiv.piCongrRight fun j => if j = i then Equiv.swap a b else Equiv.refl β
      refine Fintype.expect_equiv e _ _ fun x => ?_
      have he (j : α) : e x j = (if j = i then Equiv.swap a b else Equiv.refl β) (x j) := rfl
      have hF : F x = F (e x) := h x _ fun j hj => by simp [he, hj]
      have hi : e x i = b ↔ x i = a := by
        rw [he, ite_eq_left rfl]
        exact (Equiv.swap a b).eq_symm_apply.symm.trans (by simp)
      rw [hF]
      simp only [bit, hi]
    _ = 𝔼 x, F x := by
      rw [← expect_sum_comm]
      refine expect_congr rfl fun x _ => ?_
      rw [← sum_mul, bit_sum, one_mul]

lemma bit_mean (i : α) (a : β) :
    (𝔼 x, bit a i x) = 1 / (Fintype.card β : ℝ) := by
  let _ : Nonempty β := ⟨a⟩
  simpa only [mul_one, Fintype.expect_const] using
    toss_factor i a (fun _ => 1) (by intros; rfl)

lemma sample_mean (s : Finset α) (a : β) :
    (𝔼 x, ((sample s a x).card : ℝ)) = (s.card : ℝ) / Fintype.card β := by
  simp_rw [← sum_bit, expect_sum_comm, bit_mean]
  simp [div_eq_mul_inv]

def centered (a : β) (i : α) (x : α → β) : ℝ :=
  bit a i x - 1 / (Fintype.card β : ℝ)

lemma centered_diag (i : α) (a : β) :
    (𝔼 x, centered a i x * centered a i x) ≤ 1 / (Fintype.card β : ℝ) := by
  let _ : Nonempty β := ⟨a⟩
  let p := 1 / (Fintype.card β : ℝ)
  have h (x : α → β) :
      centered a i x * centered a i x = (1 - 2 * p) * bit a i x + p^2 := by
    unfold centered p bit
    split <;> ring
  simp_rw [h, expect_add_distrib, ← mul_expect, bit_mean, Fintype.expect_const]
  change (1 - 2 * p) * p + p^2 ≤ p
  nlinarith [sq_nonneg p]

lemma centered_off {i j : α} (hij : j ≠ i) (a : β) :
    (𝔼 x, centered a i x * centered a j x) = 0 := by
  have h : ∀ x y, (∀ k, k ≠ i → x k = y k) → centered a j x = centered a j y := by
    intro x y h
    simp [centered, bit, h j hij]
  simp_rw [show ∀ x, centered a i x = bit a i x - 1 / (Fintype.card β : ℝ) from fun _ => rfl,
    sub_mul, expect_sub_distrib, toss_factor i a _ h, ← mul_expect]
  ring

lemma sample_variance (s : Finset α) (a : β) :
    (𝔼 x, (((sample s a x).card : ℝ) - (s.card : ℝ) / Fintype.card β)^2) ≤
      (s.card : ℝ) / Fintype.card β := by
  have hsum (x : α → β) : ((sample s a x).card : ℝ) - (s.card : ℝ) / Fintype.card β =
      ∑ i ∈ s, centered a i x := by
    simp only [centered, sum_sub_distrib, sum_bit, sum_const, nsmul_eq_mul]
    ring
  simp_rw [hsum, sq, sum_mul_sum, expect_sum_comm]
  calc
    _ ≤ ∑ _i ∈ s, (1 / (Fintype.card β : ℝ)) := by
      refine sum_le_sum fun i hi => ?_
      rw [sum_eq_single_of_mem i hi (fun j _ hj => centered_off hj a)]
      exact centered_diag i a
    _ = _ := by simp [div_eq_mul_inv]

/-- The test at i may depend on every toss except the one at i. -/
lemma sample_inter_mean (s : Finset α) (a : β)
    (B : Finset α → Finset α) (hB : ∀ T ⊆ s, B T ⊆ s)
    (hfree : ∀ i ∈ s, ∀ T ⊆ s, ∀ U ⊆ s, T.erase i = U.erase i →
      (i ∈ B T ↔ i ∈ B U)) :
    (𝔼 x, (((B (sample s a x)) ∩ sample s a x).card : ℝ)) =
      (𝔼 x, ((B (sample s a x)).card : ℝ)) / (Fintype.card β : ℝ) := by
  have hs (x : α → β) : sample s a x ⊆ s := filter_subset _ _
  let F (i : α) (x : α → β) : ℝ := if i ∈ B (sample s a x) then 1 else 0
  have hF (i : α) (hi : i ∈ s) (x y : α → β) (hxy : ∀ j, j ≠ i → x j = y j) :
      F i x = F i y := by
    have he : (sample s a x).erase i = (sample s a y).erase i := by
      ext j
      by_cases hji : j = i
      · simp [hji]
      · simp [sample, hxy j hji]
    simp only [F, hfree i hi _ (hs _) _ (hs _) he]
  have hcard (x : α → β) : ((B (sample s a x)).card : ℝ) = ∑ i ∈ s, F i x := by
    have he : s.filter (· ∈ B (sample s a x)) = B (sample s a x) := by
      ext i
      exact mem_filter.trans (and_iff_right_of_imp (fun hi => hB _ (hs _) hi))
    simp only [F, ← sum_filter, he, sum_const, nsmul_eq_mul, mul_one]
  have hcount (x : α → β) : (((B (sample s a x)) ∩ sample s a x).card : ℝ) =
      ∑ i ∈ s, bit a i x * F i x := by
    let D := B (sample s a x)
    have he : s.filter (· ∈ D) = D := by
      ext i
      exact mem_filter.trans (and_iff_right_of_imp (fun hi => hB _ (hs _) hi))
    have hi : D ∩ sample s a x = sample D a x := by
      ext i
      simp only [mem_inter, sample, mem_filter]
      exact ⟨fun h => ⟨h.1,h.2.2⟩, fun h => ⟨h.1,hB _ (hs _) h.1,h.2⟩⟩
    change ((D ∩ sample s a x).card : ℝ) = ∑ i ∈ s, bit a i x * if i ∈ D then 1 else 0
    rw [hi, ← sum_bit]
    simp only [mul_ite, mul_one, mul_zero, ← sum_filter, he]
  simp_rw [hcount, hcard, expect_sum_comm]
  rw [div_eq_mul_inv, sum_mul]
  exact sum_congr rfl fun i hi => (toss_factor i a _ (hF i hi)).trans (div_eq_mul_inv ..)

lemma sample_bad_bound (s : Finset α) (a : β)
    (B : Finset α → Finset α) (hB : ∀ T ⊆ s, B T ⊆ s)
    (hfree : ∀ i ∈ s, ∀ T ⊆ s, ∀ U ⊆ s, T.erase i = U.erase i →
      (i ∈ B T ↔ i ∈ B U))
    {n : ℕ} (hn : 100 ≤ n) (hs : s.card = n^20)
    (hq : Fintype.card β = n^12)
    (hsmall : ∀ T ⊆ s, ((B T \ T).card : ℝ) ≤ 4 * (n : ℝ)^4 * T.card) :
    (𝔼 x, (((B (sample s a x)) ∩ sample s a x).card : ℝ)) ≤ 8 := by
  let X (x : α → β) := sample s a x
  let U (x : α → β) : ℝ := ((B (X x) ∩ X x).card : ℝ)
  let V (x : α → β) : ℝ := ((B (X x) \ X x).card : ℝ)
  have hnR : (100 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0:ℝ) < n := by linarith
  have hm : (𝔼 x, ((X x).card : ℝ)) = (n : ℝ)^8 := by
    dsimp only [X]
    rw [sample_mean, hs, hq]
    push_cast
    field_simp
  have hV : (𝔼 x, V x) ≤ 4 * (n : ℝ)^12 := by
    calc
      _ ≤ 𝔼 x, 4 * (n:ℝ)^4 * ((X x).card : ℝ) :=
        expect_le_expect fun x _ => hsmall (X x) (filter_subset _ _)
      _ = _ := by rw [← mul_expect, hm]; ring
  have he (x : α → β) : ((B (X x)).card : ℝ) = U x + V x := by
    dsimp [U, V]
    exact_mod_cast (card_inter_add_card_sdiff (B (X x)) (X x)).symm
  have hU : (𝔼 x, U x) = (𝔼 x, ((B (X x)).card : ℝ)) / (Fintype.card β : ℝ) :=
    sample_inter_mean s a B hB hfree
  simp_rw [he, expect_add_distrib, hq, Nat.cast_pow] at hU
  have hp : 2 ≤ (n : ℝ)^12 := by
    have h := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 100) hnR 12
    linarith
  rw [eq_div_iff (by positivity)] at hU
  change (𝔼 x, U x) ≤ 8
  apply le_of_mul_le_mul_right _ (show 0 < (n:ℝ)^12 - 1 by linarith)
  linarith

end Six.MaskStep

