module

public import Mathlib.Algebra.BigOperators.Expect
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Powerset
public import SixCycle.Blocks
import Mathlib.Tactic.Choose
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import SixCycle.Entropy

/-!
# Spare blocks and closed sets for the next level

Let `P` and `C` be two consecutive levels with `n` and `n ^ 20` blocks. From at most `n ^ 2` closed
sets `Z` for the level `P` we construct closed sets for the finer level `C` (`exists_nextFamily`).

First we select a small number of blocks of `C` such that every block `u ∈ P` that is not contained
in `Z` contains many *spare blocks*. These are selected blocks that still have large entropy if the
letters on `Z` and on all other selected blocks are given (`exists_spare`). Then we enlarge `Z` to a
closed set `Z_*` that contains all selected blocks, and for every selected block `v` to a closed set
`Z_v` that contains all other selected blocks. If `v` is a spare block, then `Z_v` does not contain
`v`.

The blocks are selected at random, each with probability `n ^ (-12)`. Only few blocks with many
positions outside `Z` have small entropy if the letters on `Z` and on all other selected blocks are
given. Since this entropy does not depend on whether the block itself is selected, the average
number of selected blocks of this kind is bounded.
-/

@[expose] public section

open Finset
open scoped BigOperators

namespace SixCycle

/-- The set `Z'` is closed for the finer level `C`, it contains `Z` and at most `3 / n ^ 10 * |Ω|`
further positions, and it contains the same blocks of `P` as `Z`. Here `n` is the number of blocks
of `P`, and `C` has `n ^ 20` blocks. -/
structure Extends {Ω : Type} [DecidableEq Ω] [Fintype Ω] (f : Rank Ω) (P C : Family Ω) (n : ℕ)
    (Z Z' : Finset Ω) : Prop where
  subset : Z ⊆ Z'
  closed : Closed f C (1 / ((n ^ 20 : ℕ) : ℝ) ^ 2) Z'
  card_sdiff_le : ((Z' \ Z).card : ℝ) ≤ 3 / (n : ℝ) ^ 10 * Fintype.card Ω
  subset_iff : ∀ u ∈ P, u ⊆ Z' ↔ u ⊆ Z

/-- Closed sets for the finer level `C` that are obtained from the closed sets `Z ∈ family` for the
level `P`. Some blocks are selected. The set `Z_* = star Z` contains all of them, and for a selected
block `v` the set `Z_v = without Z v` contains all the others. Every block `u ∈ P` that is not
contained in `Z` contains `c` *spare blocks*: selected blocks `v ∈ C` not contained in `Z_v`. -/
structure NextFamily {Ω : Type} [DecidableEq Ω] [Fintype Ω] (f : Rank Ω) (P C family : Family Ω)
    (n c : ℕ) where
  /-- The new closed sets. -/
  sets : Family Ω
  /-- The selected blocks. -/
  selected : Family Ω
  /-- The spare blocks in `u`, for a set `Z` in the family. -/
  spare : Finset Ω → Finset Ω → Family Ω
  /-- The set `Z_*`. -/
  star : Finset Ω → Finset Ω
  /-- The set `Z_v`. -/
  without : Finset Ω → Finset Ω → Finset Ω
  count : sets.card ≤ (n ^ 20) ^ 2
  closed : ∀ Z' ∈ sets, Closed f C (1 / ((n ^ 20 : ℕ) : ℝ) ^ 2) Z'
  spare_subset : ∀ Z ∈ family, ∀ u ∈ P, ¬ u ⊆ Z → spare Z u ⊆ inside C u ∩ selected
  card_spare : ∀ Z ∈ family, ∀ u ∈ P, ¬ u ⊆ Z → (spare Z u).card = c
  star_mem : ∀ Z ∈ family, star Z ∈ sets
  star_extends : ∀ Z ∈ family, Extends f P C n Z (star Z)
  subset_star : ∀ Z ∈ family, ∀ v ∈ selected, v ⊆ star Z
  without_mem : ∀ Z ∈ family, ∀ v ∈ selected, without Z v ∈ sets
  without_extends : ∀ Z ∈ family, ∀ v ∈ selected, Extends f P C n Z (without Z v)
  subset_without : ∀ Z ∈ family, ∀ v ∈ selected, ∀ w ∈ selected, w ≠ v → w ⊆ without Z v
  not_subset_without : ∀ Z ∈ family, ∀ u ∈ P, ¬ u ⊆ Z → ∀ v ∈ spare Z u, ¬ v ⊆ without Z v

namespace Selection

/-! ### Selecting elements at random

We take averages over all maps `x : α → β`. An element `i` of `α` is *selected* if `x i` is equal to
a fixed element `a` of `β`. So every element is selected with probability `1 / |β|`. -/

section Random

variable {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]

/-- The indicator of the event that `i` is selected. -/
def indicator (a : β) (i : α) (x : α → β) : ℝ := if x i = a then 1 else 0

/-- The selected elements of `s`. -/
def sample (s : Finset α) (a : β) (x : α → β) : Finset α := s.filter fun i => x i = a

omit [Fintype α] [DecidableEq α] [Fintype β] in
theorem sum_indicator (s : Finset α) (a : β) (x : α → β) :
    ∑ i ∈ s, indicator a i x = ((sample s a x).card : ℝ) := by
  simp [sample, indicator]

/-- If `F x` does not depend on `x i`, then it is independent of the event that `i` is selected. -/
theorem expect_indicator_mul (i : α) (a : β) (F : (α → β) → ℝ)
    (h : ∀ x y, (∀ j, j ≠ i → x j = y j) → F x = F y) :
    𝔼 x, indicator a i x * F x = (𝔼 x, F x) / (Fintype.card β : ℝ) := by
  have : Nonempty β := ⟨a⟩
  rw [eq_div_iff (by positivity), mul_comm]
  calc
    _ = ∑ _b : β, 𝔼 x, indicator a i x * F x := by simp
    _ = ∑ b : β, 𝔼 x, indicator b i x * F x := by
      refine sum_congr rfl fun b _ => ?_
      let e : (α → β) ≃ (α → β) :=
        Equiv.piCongrRight fun j => if j = i then Equiv.swap a b else Equiv.refl β
      refine Fintype.expect_equiv e _ _ fun x => ?_
      have he (j : α) : e x j = (if j = i then Equiv.swap a b else Equiv.refl β) (x j) := rfl
      have hF : F x = F (e x) := h x _ fun j hj => by simp [he, hj]
      have hi : e x i = b ↔ x i = a := by
        rw [he, ite_eq_left rfl]
        exact (Equiv.swap a b).eq_symm_apply.symm.trans (by simp)
      simp only [hF, indicator, hi]
    _ = 𝔼 x, F x := by
      rw [← expect_sum_comm]
      refine expect_congr rfl fun x _ => ?_
      rw [← sum_mul]
      simp [indicator]

theorem expect_indicator (i : α) (a : β) :
    𝔼 x, indicator a i x = 1 / (Fintype.card β : ℝ) := by
  have : Nonempty β := ⟨a⟩
  simpa only [mul_one, Fintype.expect_const] using
    expect_indicator_mul i a (fun _ => 1) fun _ _ _ => rfl

theorem expect_card_sample (s : Finset α) (a : β) :
    𝔼 x, ((sample s a x).card : ℝ) = (s.card : ℝ) / Fintype.card β := by
  simp_rw [← sum_indicator, expect_sum_comm, expect_indicator]
  simp [div_eq_mul_inv]

/-- The indicator of the event that `i` is selected, minus its average. -/
noncomputable def centered (a : β) (i : α) (x : α → β) : ℝ :=
  indicator a i x - 1 / (Fintype.card β : ℝ)

theorem expect_centered_mul_self_le (i : α) (a : β) :
    𝔼 x, centered a i x * centered a i x ≤ 1 / (Fintype.card β : ℝ) := by
  have : Nonempty β := ⟨a⟩
  let p := 1 / (Fintype.card β : ℝ)
  have h (x : α → β) :
      centered a i x * centered a i x = (1 - 2 * p) * indicator a i x + p ^ 2 := by
    unfold centered p indicator
    split <;> ring
  simp_rw [h, expect_add_distrib, ← mul_expect, expect_indicator, Fintype.expect_const]
  change (1 - 2 * p) * p + p ^ 2 ≤ p
  nlinarith [sq_nonneg p]

theorem expect_centered_mul_eq_zero {i j : α} (hij : j ≠ i) (a : β) :
    𝔼 x, centered a i x * centered a j x = 0 := by
  have h (x y : α → β) (hxy : ∀ k, k ≠ i → x k = y k) : centered a j x = centered a j y := by
    simp [centered, indicator, hxy j hij]
  simp_rw [show ∀ x, centered a i x = indicator a i x - 1 / (Fintype.card β : ℝ) from fun _ => rfl,
    sub_mul, expect_sub_distrib, expect_indicator_mul i a _ h, ← mul_expect]
  ring

/-- The variance of the number of selected elements of `s` is at most the average number. -/
theorem variance_card_sample_le (s : Finset α) (a : β) :
    𝔼 x, (((sample s a x).card : ℝ) - (s.card : ℝ) / Fintype.card β) ^ 2 ≤
      (s.card : ℝ) / Fintype.card β := by
  have hsum (x : α → β) : ((sample s a x).card : ℝ) - (s.card : ℝ) / Fintype.card β =
      ∑ i ∈ s, centered a i x := by
    simp only [centered, sum_sub_distrib, sum_indicator, sum_const, nsmul_eq_mul]
    ring
  simp_rw [hsum, sq, sum_mul_sum, expect_sum_comm]
  calc
    _ ≤ ∑ _i ∈ s, (1 / (Fintype.card β : ℝ)) := by
      refine sum_le_sum fun i hi => ?_
      rw [sum_eq_single_of_mem i hi fun j _ hj => expect_centered_mul_eq_zero hj a]
      exact expect_centered_mul_self_le i a
    _ = _ := by simp [div_eq_mul_inv]

/-- For `T ⊆ s` let `B T ⊆ s` be a set such that `i ∈ B T` does not depend on whether `i ∈ T`. For
the set `T` of selected elements of `s`, the average size of `B T ∩ T` is the average size of `B T`
divided by `|β|`. -/
theorem expect_card_inter_sample (s : Finset α) (a : β) (B : Finset α → Finset α)
    (hB : ∀ T ⊆ s, B T ⊆ s)
    (hindep : ∀ i ∈ s, ∀ T ⊆ s, ∀ U ⊆ s, T.erase i = U.erase i → (i ∈ B T ↔ i ∈ B U)) :
    𝔼 x, ((B (sample s a x) ∩ sample s a x).card : ℝ) =
      (𝔼 x, ((B (sample s a x)).card : ℝ)) / (Fintype.card β : ℝ) := by
  have hs (x : α → β) : sample s a x ⊆ s := filter_subset _ _
  let F (i : α) (x : α → β) : ℝ := if i ∈ B (sample s a x) then 1 else 0
  have hF (i : α) (hi : i ∈ s) (x y : α → β) (hxy : ∀ j, j ≠ i → x j = y j) : F i x = F i y := by
    have he : (sample s a x).erase i = (sample s a y).erase i := by
      ext j
      by_cases hji : j = i
      · simp [hji]
      · simp [sample, hxy j hji]
    simp only [F, hindep i hi _ (hs _) _ (hs _) he]
  have hfilter (x : α → β) : s.filter (· ∈ B (sample s a x)) = B (sample s a x) := by
    ext i
    exact mem_filter.trans (and_iff_right_of_imp fun hi => hB _ (hs _) hi)
  have hcard (x : α → β) : ((B (sample s a x)).card : ℝ) = ∑ i ∈ s, F i x := by
    simp only [F, ← sum_filter, hfilter, sum_const, nsmul_eq_mul, mul_one]
  have hcount (x : α → β) : ((B (sample s a x) ∩ sample s a x).card : ℝ) =
      ∑ i ∈ s, indicator a i x * F i x := by
    have h : B (sample s a x) ∩ sample s a x = sample (B (sample s a x)) a x := by
      ext i
      simp only [mem_inter, sample, mem_filter]
      exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, hB _ (hs _) h.1, h.2⟩⟩
    rw [h, ← sum_indicator]
    simp only [F, mul_ite, mul_one, mul_zero, ← sum_filter, hfilter]
  simp_rw [hcount, hcard, expect_sum_comm]
  rw [div_eq_mul_inv, sum_mul]
  exact sum_congr rfl fun i hi =>
    (expect_indicator_mul i a _ (hF i hi)).trans (div_eq_mul_inv ..)

/-- In the situation of `expect_card_inter_sample` let `s` have `n ^ 20` elements, let every element
be selected with probability `n ^ (-12)`, and let `B T` have at most `4 * n ^ 4 * |T|` elements
outside `T` for all `T ⊆ s`. Then the average size of `B T ∩ T` is at most `8`. -/
theorem expect_card_inter_sample_le (s : Finset α) (a : β) (B : Finset α → Finset α)
    (hB : ∀ T ⊆ s, B T ⊆ s)
    (hindep : ∀ i ∈ s, ∀ T ⊆ s, ∀ U ⊆ s, T.erase i = U.erase i → (i ∈ B T ↔ i ∈ B U))
    {n : ℕ} (hn : 100 ≤ n) (hs : s.card = n ^ 20) (hβ : Fintype.card β = n ^ 12)
    (hsmall : ∀ T ⊆ s, ((B T \ T).card : ℝ) ≤ 4 * (n : ℝ) ^ 4 * T.card) :
    𝔼 x, ((B (sample s a x) ∩ sample s a x).card : ℝ) ≤ 8 := by
  let U (x : α → β) : ℝ := ((B (sample s a x) ∩ sample s a x).card : ℝ)
  let V (x : α → β) : ℝ := ((B (sample s a x) \ sample s a x).card : ℝ)
  have hnR : (100 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hm : 𝔼 x, ((sample s a x).card : ℝ) = (n : ℝ) ^ 8 := by
    rw [expect_card_sample, hs, hβ]
    push_cast
    field_simp
  have hV : 𝔼 x, V x ≤ 4 * (n : ℝ) ^ 12 := by
    calc
      _ ≤ 𝔼 x, 4 * (n : ℝ) ^ 4 * ((sample s a x).card : ℝ) :=
        expect_le_expect fun x _ => hsmall _ (filter_subset _ _)
      _ = _ := by rw [← mul_expect, hm]; ring
  have he (x : α → β) : ((B (sample s a x)).card : ℝ) = U x + V x := by
    dsimp only [U, V]
    exact_mod_cast (card_inter_add_card_sdiff (B (sample s a x)) (sample s a x)).symm
  have hU : 𝔼 x, U x = (𝔼 x, ((B (sample s a x)).card : ℝ)) / (Fintype.card β : ℝ) :=
    expect_card_inter_sample s a B hB hindep
  simp_rw [he, expect_add_distrib, hβ, Nat.cast_pow] at hU
  have hp : 2 ≤ (n : ℝ) ^ 12 := by
    have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 100) hnR 12
    linarith
  rw [eq_div_iff (by positivity)] at hU
  change 𝔼 x, U x ≤ 8
  apply le_of_mul_le_mul_right _ (show 0 < (n : ℝ) ^ 12 - 1 by linarith)
  linarith

/-- The squared deviation of the number of selected elements of `s` from the average number, divided
by the average number. -/
noncomputable def deviation (s : Finset α) (a : β) (x : α → β) : ℝ :=
  (((sample s a x).card : ℝ) - (s.card : ℝ) / Fintype.card β) ^ 2 / ((s.card : ℝ) / Fintype.card β)

omit [Fintype α] [DecidableEq α] in
theorem deviation_nonneg (s : Finset α) (a : β) (x : α → β) : 0 ≤ deviation s a x := by
  unfold deviation
  positivity

theorem expect_deviation_le (s : Finset α) (a : β) : 𝔼 x, deviation s a x ≤ 1 := by
  unfold deviation
  rw [← expect_div]
  exact (div_le_div_of_nonneg_right (variance_card_sample_le s a) (by positivity)).trans
    (div_self_le_one _)

omit [Fintype α] [DecidableEq α] in
/-- If elements are selected with probability `n ^ (-12)`, the set `s` has at least `n ^ 17 / 2`
elements and the deviation is less than `2 * n ^ 4`, then at least `n ^ 5 / 4` elements of `s` are
selected. -/
theorem le_card_sample {n : ℕ} (hn : 100 ≤ n) (hβ : Fintype.card β = n ^ 12) (s : Finset α) (a : β)
    (x : α → β) (hs : (n : ℝ) ^ 17 / 2 ≤ s.card) (hx : deviation s a x < 2 * (n : ℝ) ^ 4) :
    (n : ℝ) ^ 5 / 4 ≤ (sample s a x).card := by
  have hnR : (100 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  let t := (s.card : ℝ) / Fintype.card β
  have ht : (n : ℝ) ^ 5 / 2 ≤ t := by
    dsimp only [t]
    rw [hβ, Nat.cast_pow]
    apply (le_div_iff₀ (by positivity)).2
    linarith
  have ht0 : 0 < t := lt_of_lt_of_le (by positivity) ht
  let q := ((sample s a x).card : ℝ)
  change (q - t) ^ 2 / t < 2 * (n : ℝ) ^ 4 at hx
  rw [div_lt_iff₀ ht0] at hx
  change (n : ℝ) ^ 5 / 4 ≤ q
  by_contra! h
  have h₁ : t / 2 ≤ t - q := by linarith
  have h₂ := pow_le_pow_left₀ (by positivity) h₁ 2
  have h₃ : 8 * (n : ℝ) ^ 4 ≤ t := by
    linarith [mul_le_mul_of_nonneg_right hnR (by positivity : (0 : ℝ) ≤ (n : ℝ) ^ 4)]
  linarith [mul_le_mul_of_nonneg_right h₃ ht0.le]

end Random

theorem total_lt {n : ℕ} (hn : 100 ≤ n) :
    (n : ℝ) ^ 8 + (n : ℝ) ^ 4 * ((n : ℝ) ^ 2 * (8 + n)) < 2 * (n : ℝ) ^ 8 := by
  have hnR : (100 : ℝ) ≤ n := by exact_mod_cast hn
  have h : 8 + (n : ℝ) < (n : ℝ) ^ 2 := by nlinarith
  have hn0 : (0 : ℝ) < n := by linarith
  linarith [mul_lt_mul_of_pos_right h (by positivity : (0 : ℝ) < (n : ℝ) ^ 6)]

/-- Let `s` have `n ^ 20` elements. For at most `n ^ 2` indices `z` and `n` indices `u` let subsets
`A z u` of `s` be given. For all `z` and `T ⊆ s` let `B z T ⊆ s` be a set of *bad* elements such
that at most `4 * n ^ 4 * |T|` of them are not in `T`, and whether `i` is bad does not depend on
whether `i ∈ T`. Then there is a set `Y ⊆ s` with at most `2 * n ^ 8` elements such that every set
`A z u` with at least `n ^ 17 / 2` elements contains at least `n ^ 5 / 8` elements of `Y` outside
`B z Y`. -/
theorem exists_sample {α ι κ : Type} [Fintype α] [DecidableEq α] (s : Finset α) (M : Finset ι)
    (P : Finset κ) (A : ι → κ → Finset α) (B : ι → Finset α → Finset α) {n : ℕ} (hn : 100 ≤ n)
    (hs : s.card = n ^ 20) (hP : P.card = n) (hM : M.card ≤ n ^ 2)
    (hA : ∀ z ∈ M, ∀ u ∈ P, A z u ⊆ s) (hB : ∀ z ∈ M, ∀ T ⊆ s, B z T ⊆ s)
    (hindep : ∀ z ∈ M, ∀ i ∈ s, ∀ T ⊆ s, ∀ U ⊆ s, T.erase i = U.erase i →
      (i ∈ B z T ↔ i ∈ B z U))
    (hsmall : ∀ z ∈ M, ∀ T ⊆ s, ((B z T \ T).card : ℝ) ≤ 4 * (n : ℝ) ^ 4 * T.card) :
    ∃ Y ⊆ s, Y.card ≤ 2 * n ^ 8 ∧ ∀ z ∈ M, ∀ u ∈ P, (n : ℝ) ^ 17 / 2 ≤ (A z u).card →
      (n : ℝ) ^ 5 / 8 ≤ ((A z u ∩ Y) \ B z Y).card := by
  have hnR : (100 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  let a : Fin (n ^ 12) := ⟨0, pow_pos (by omega) 12⟩
  have : Nonempty (Fin (n ^ 12)) := ⟨a⟩
  let S (x : α → Fin (n ^ 12)) := sample s a x
  let bad (z : ι) (x : α → Fin (n ^ 12)) : ℝ := (B z (S x) ∩ S x).card
  let term (z : ι) (x : α → Fin (n ^ 12)) : ℝ := bad z x + ∑ u ∈ P, deviation (A z u) a x
  -- the average of `|S x| + n ^ 4 * ∑ z ∈ M, term z x` is less than `2 * n ^ 8`
  have hbad (z : ι) (hz : z ∈ M) : 𝔼 x, bad z x ≤ 8 :=
    expect_card_inter_sample_le s a (B z) (hB z hz) (hindep z hz) hn hs (Fintype.card_fin _)
      (hsmall z hz)
  have hterm (z : ι) (hz : z ∈ M) : 𝔼 x, term z x ≤ 8 + n := by
    dsimp only [term]
    rw [expect_add_distrib, expect_sum_comm]
    refine add_le_add (hbad z hz) ?_
    calc
      _ ≤ ∑ _u ∈ P, (1 : ℝ) := sum_le_sum fun u _ => expect_deviation_le (A z u) a
      _ = _ := by simp [hP]
  have hS : 𝔼 x, ((S x).card : ℝ) = (n : ℝ) ^ 8 := by
    dsimp only [S]
    rw [expect_card_sample, hs, Fintype.card_fin]
    push_cast
    field_simp
  have htotal : 𝔼 x, (((S x).card : ℝ) + (n : ℝ) ^ 4 * ∑ z ∈ M, term z x) < 2 * (n : ℝ) ^ 8 := by
    rw [expect_add_distrib, hS, ← mul_expect, expect_sum_comm]
    refine lt_of_le_of_lt ?_ (total_lt hn)
    refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ (by positivity))
    calc
      _ ≤ ∑ _z ∈ M, (8 + (n : ℝ)) := sum_le_sum hterm
      _ = (M.card : ℝ) * (8 + n) := by simp only [sum_const, nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hM) (by positivity)
  obtain ⟨x, _, hx⟩ := exists_lt_of_expect_lt univ_nonempty htotal
  have hdev (z : ι) : 0 ≤ ∑ u ∈ P, deviation (A z u) a x :=
    sum_nonneg fun _ _ => deviation_nonneg ..
  have hbad0 (z : ι) : 0 ≤ bad z x := Nat.cast_nonneg _
  have hterm0 (z : ι) : 0 ≤ term z x := add_nonneg (hbad0 z) (hdev z)
  have hsum0 : 0 ≤ ∑ z ∈ M, term z x := sum_nonneg fun z _ => hterm0 z
  have hsum : ∑ z ∈ M, term z x < 2 * (n : ℝ) ^ 4 := by
    apply lt_of_mul_lt_mul_left _ (show 0 ≤ (n : ℝ) ^ 4 by positivity)
    linarith [show 0 ≤ ((S x).card : ℝ) by positivity]
  have hsize : ((S x).card : ℝ) ≤ 2 * (n : ℝ) ^ 8 := by
    linarith [mul_nonneg (show 0 ≤ (n : ℝ) ^ 4 by positivity) hsum0]
  refine ⟨S x, filter_subset _ _, by exact_mod_cast hsize, fun z hz u hu hlarge => ?_⟩
  have hz' : term z x < 2 * (n : ℝ) ^ 4 :=
    (single_le_sum (fun z _ => hterm0 z) hz).trans_lt hsum
  have h₁ : deviation (A z u) a x < 2 * (n : ℝ) ^ 4 :=
    ((single_le_sum (fun v _ => deviation_nonneg (A z v) a x) hu).trans
      (le_add_of_nonneg_left (hbad0 z))).trans_lt hz'
  have h₂ : bad z x < 2 * (n : ℝ) ^ 4 := (le_add_of_nonneg_right (hdev z)).trans_lt hz'
  have h₃ := le_card_sample hn (Fintype.card_fin _) _ a x hlarge h₁
  have he : sample (A z u) a x = A z u ∩ S x := by
    ext i
    simp only [sample, S, mem_filter, mem_inter]
    exact ⟨fun h => ⟨h.1, hA z hz u hu h.1, h.2⟩, fun h => ⟨h.1, h.2.2⟩⟩
  rw [he] at h₃
  have h₄ : ((A z u ∩ S x ∩ B z (S x)).card : ℝ) ≤ bad z x := by
    refine Nat.cast_le.mpr (card_le_card fun i hi => ?_)
    obtain ⟨hi, hi'⟩ := mem_inter.mp hi
    exact mem_inter.mpr ⟨hi', (mem_inter.mp hi).2⟩
  have h₅ : ((A z u ∩ S x ∩ B z (S x)).card : ℝ) + ((A z u ∩ S x) \ B z (S x)).card =
      (A z u ∩ S x).card := by
    exact_mod_cast card_inter_add_card_sdiff (A z u ∩ S x) (B z (S x))
  linarith [mul_le_mul_of_nonneg_right hnR (show (0 : ℝ) ≤ (n : ℝ) ^ 4 by positivity)]

/-! ### Selecting the blocks

Let `w` be the number of positions in a block of `C`. -/

variable {Ω : Type} [DecidableEq Ω]

/-- The blocks of `C` with at least `w / (2 * n ^ 2)` positions outside `Z`. -/
noncomputable def freeBlocks (C : Family Ω) (n w : ℕ) (Z : Finset Ω) : Family Ω :=
  C.filter fun v => (w : ℝ) / (2 * (n : ℝ) ^ 2) ≤ ((v \ Z).card : ℝ)

/-- The *bad* blocks: the blocks in `freeBlocks C n w Z` whose entropy is less than
`w / (4 * n ^ 4)` if the letters on `Z` and on all other blocks in `Y` are given. Whether `v` is bad
does not depend on whether `v ∈ Y`. -/
noncomputable def badBlocks (f : Rank Ω) (C : Family Ω) (n w : ℕ) (Z : Finset Ω) (Y : Family Ω) :
    Family Ω :=
  (freeBlocks C n w Z).filter fun v =>
    f.cond v (Z ∪ cover (Y.erase v)) < (w : ℝ) / (4 * (n : ℝ) ^ 4)

theorem cond_cover_le (f : Rank Ω) (Y : Family Ω) (Z : Finset Ω) :
    f.cond (cover Y) Z ≤ ∑ u ∈ Y, f.cond u Z := by
  induction Y using Finset.induction_on with
  | empty => simp [Rank.cond, cover]
  | @insert a Y ha ih =>
    rw [cover, biUnion_insert, sum_insert ha]
    exact (f.cond_subadd a _ _).trans (add_le_add le_rfl ih)

variable [Fintype Ω] {f : Rank Ω} {P C Y : Family Ω} {Z : Finset Ω} {n N w W : ℕ}

theorem card_cover (hC : EqualParts C N w) (hY : Y ⊆ C) : (cover Y).card = Y.card * w := by
  rw [cover, card_biUnion (t := id) fun u hu v hv h => hC.disj u (hY hu) v (hY hv) h]
  exact sum_const_nat fun u hu => hC.width u (hY hu)

theorem card_cover_sdiff (hC : EqualParts C N w) (hY : Y ⊆ C) (Z : Finset Ω) :
    ((cover Y \ Z).card : ℝ) = ∑ u ∈ Y, ((u \ Z).card : ℝ) := by
  have he : cover Y \ Z = Y.biUnion fun u => u \ Z := by
    ext x
    simp only [cover, mem_sdiff, mem_biUnion, id_eq]
    exact ⟨fun ⟨⟨v, hv, hx⟩, hz⟩ => ⟨v, hv, hx, hz⟩, fun ⟨v, hv, hx, hz⟩ => ⟨⟨v, hv, hx⟩, hz⟩⟩
  rw [he, card_biUnion fun u hu v hv h => (hC.disj u (hY hu) v (hY hv) h).mono sdiff_subset
    sdiff_subset, Nat.cast_sum]

/-- If `Z` is closed for the level `P` and `u ∈ P` is not contained in `Z`, then at least
`n ^ 17 / 2` of the blocks of `C` in `u` have at least `w / (2 * n ^ 2)` positions outside `Z`. -/
theorem le_card_freeBlocks {u : Finset Ω} (hn : 100 ≤ n) (hC : EqualParts C (n ^ 20) w)
    (hPC : Refines P C (n ^ 19)) (hZ : Closed f P (1 / (n : ℝ) ^ 2) Z) (hu : u ∈ P)
    (huZ : ¬ u ⊆ Z) : (n : ℝ) ^ 17 / 2 ≤ (inside C u ∩ freeBlocks C n w Z).card := by
  let A := inside C u
  let U := freeBlocks C n w Z
  have hA : A ⊆ C := filter_subset _ _
  have hcover : cover A = u := hPC.part u hu
  have hcard : A.card = n ^ 19 := hPC.count u hu
  have hw : (0 : ℝ) < w := by exact_mod_cast hC.pos
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hwidth : u.card = n ^ 19 * w := by rw [← hcover, card_cover hC hA, hcard]
  have hsum : ∑ v ∈ A, ((v \ Z).card : ℝ) ≤
      (A.card : ℝ) * ((w : ℝ) / (2 * (n : ℝ) ^ 2)) + (A ∩ U).card * (w : ℝ) := by
    calc
      _ ≤ ∑ v ∈ A, ((w : ℝ) / (2 * (n : ℝ) ^ 2) + if v ∈ U then (w : ℝ) else 0) := by
        refine sum_le_sum fun v hv => ?_
        by_cases h : v ∈ U
        · rw [ite_eq_left h]
          have hle : (v \ Z).card ≤ w :=
            (card_le_card sdiff_subset).trans_eq (hC.width v (hA hv))
          exact le_trans (by exact_mod_cast hle) (le_add_of_nonneg_left (by positivity))
        · rw [ite_eq_right h, add_zero]
          exact le_of_not_ge fun ht => h (mem_filter.mpr ⟨hA hv, ht⟩)
      _ = _ := by
        have he : A.filter (· ∈ U) = A ∩ U := by ext; simp
        rw [sum_add_distrib, sum_const, ← sum_filter, he, sum_const]
        simp only [nsmul_eq_mul]
  have hgap := hZ.gap u hu huZ
  rw [hwidth, Nat.cast_mul, Nat.cast_pow] at hgap
  rw [← card_cover_sdiff hC hA, hcover, hcard, Nat.cast_pow] at hsum
  have h := hgap.trans hsum
  change (n : ℝ) ^ 17 / 2 ≤ ((A ∩ U).card : ℝ)
  field_simp at h
  linarith

/-- If `Z` is closed for the level `P`, then at most `4 * n ^ 4 * |Y|` blocks outside `Y` are bad.
Indeed, their union has large entropy if the letters on `Z` are given, and small entropy if also the
letters on `Y` are given, and `Y` has only `|Y| * w` positions. -/
theorem card_badBlocks_sdiff_le (hn : 100 ≤ n) (hC : EqualParts C (n ^ 20) w)
    (hZ : Closed f P (1 / (n : ℝ) ^ 2) Z) (hY : Y ⊆ C) :
    ((badBlocks f C n w Z Y \ Y).card : ℝ) ≤ 4 * (n : ℝ) ^ 4 * Y.card := by
  let T := badBlocks f C n w Z Y \ Y
  have hfree (v : Finset Ω) (hv : v ∈ T) : v ∈ freeBlocks C n w Z :=
    (mem_filter.mp (mem_sdiff.mp hv).1).1
  have hT : T ⊆ C := fun v hv => (mem_filter.mp (hfree v hv)).1
  have hw : (0 : ℝ) < w := by exact_mod_cast hC.pos
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hlower : (T.card : ℝ) * ((w : ℝ) / (2 * (n : ℝ) ^ 4)) ≤ f.cond (cover T) Z := by
    have h : (T.card : ℝ) * ((w : ℝ) / (2 * (n : ℝ) ^ 2)) ≤ ((cover T \ Z).card : ℝ) := by
      rw [card_cover_sdiff hC hT, ← nsmul_eq_mul]
      exact card_nsmul_le_sum _ _ _ fun v hv => (mem_filter.mp (hfree v hv)).2
    calc
      _ = 1 / (n : ℝ) ^ 2 * ((T.card : ℝ) * ((w : ℝ) / (2 * (n : ℝ) ^ 2))) := by field_simp
      _ ≤ _ := (mul_le_mul_of_nonneg_left h (by positivity)).trans (hZ.lower _)
  have hupper : f.cond (cover T) (Z ∪ cover Y) ≤
      (T.card : ℝ) * ((w : ℝ) / (4 * (n : ℝ) ^ 4)) := by
    rw [← nsmul_eq_mul]
    refine (cond_cover_le f T _).trans (sum_le_card_nsmul _ _ _ fun v hv => ?_)
    obtain ⟨hb, hvY⟩ := mem_sdiff.mp hv
    have hb' := (mem_filter.mp hb).2
    rw [erase_eq_of_notMem hvY] at hb'
    exact hb'.le
  have hcard : f.cond (cover Y) Z ≤ (Y.card : ℝ) * w := by
    rw [← Nat.cast_mul, ← card_cover hC hY]
    exact f.cond_le_card _ _
  have hchain : f.cond (cover T) Z ≤ f.cond (cover Y) Z + f.cond (cover T) (Z ∪ cover Y) := by
    rw [← f.chain]
    exact f.cond_mono subset_union_right _
  have h := hlower.trans (hchain.trans (add_le_add hcard hupper))
  change (T.card : ℝ) ≤ 4 * (n : ℝ) ^ 4 * Y.card
  field_simp at h
  linarith

end Selection

open Selection

variable {Ω : Type} [DecidableEq Ω] [Fintype Ω] {f : Rank Ω} {P C family : Family Ω}
  {n w W c : ℕ}

/-- One can select a set `Y` of at most `2 * n ^ 8` blocks of `C` such that for every `Z` in the
family every block `u ∈ P` that is not contained in `Z` contains `c` spare blocks: selected blocks
that have entropy at least `w / (4 * n ^ 4)` if the letters on `Z` and on all other selected blocks
are given. -/
theorem exists_spare (f : Rank Ω) (hn : 100 ≤ n) (hc : 8 * c ≤ n ^ 5) (hP : EqualParts P n W)
    (hC : EqualParts C (n ^ 20) w) (hPC : Refines P C (n ^ 19)) (hcard : family.card ≤ n ^ 2)
    (hclosed : ∀ Z ∈ family, Closed f P (1 / (n : ℝ) ^ 2) Z) :
    ∃ Y ⊆ C, Y.card ≤ 2 * n ^ 8 ∧ ∀ Z ∈ family, ∀ u ∈ P, ¬ u ⊆ Z →
      ∃ K ⊆ inside C u ∩ Y, K.card = c ∧
        ∀ v ∈ K, (w : ℝ) / (4 * (n : ℝ) ^ 4) ≤ f.cond v (Z ∪ (cover Y \ v)) := by
  obtain ⟨Y, hY, hYcard, hmany⟩ := exists_sample C family P
    (fun Z u => inside C u ∩ freeBlocks C n w Z) (badBlocks f C n w) hn hC.count hP.count hcard
    (fun _ _ _ _ => inter_subset_left.trans (filter_subset _ _))
    (fun _ _ _ _ => (filter_subset _ _).trans (filter_subset _ _))
    (fun _ _ _ _ _ _ _ _ he => by simp only [badBlocks, mem_filter, he])
    (fun Z hZ _ hT => card_badBlocks_sdiff_le hn hC (hclosed Z hZ) hT)
  refine ⟨Y, hY, hYcard, fun Z hZ u hu huZ => ?_⟩
  have hge := hmany Z hZ u hu (le_card_freeBlocks hn hC hPC (hclosed Z hZ) hu huZ)
  have hc' : c ≤ ((inside C u ∩ freeBlocks C n w Z ∩ Y) \ badBlocks f C n w Z Y).card := by
    have h : 8 * (c : ℝ) ≤ (n : ℝ) ^ 5 := by exact_mod_cast hc
    exact Nat.cast_le.mp (show (c : ℝ) ≤ _ by linarith)
  obtain ⟨K, hK, hKcard⟩ := exists_subset_card_eq hc'
  refine ⟨K, fun v hv => ?_, hKcard, fun v hv => ?_⟩
  · obtain ⟨hv', hvY⟩ := mem_inter.mp (mem_sdiff.mp (hK hv)).1
    exact mem_inter.mpr ⟨(mem_inter.mp hv').1, hvY⟩
  · obtain ⟨hv', hgood⟩ := mem_sdiff.mp (hK hv)
    have hfree := (mem_inter.mp (mem_inter.mp hv').1).2
    have h : (w : ℝ) / (4 * (n : ℝ) ^ 4) ≤ f.cond v (Z ∪ cover (Y.erase v)) :=
      le_of_not_gt fun hlt => hgood (mem_filter.mpr ⟨hfree, hlt⟩)
    refine h.trans (f.cond_anti (union_subset_union (Subset.refl Z) fun i hi => ?_) _)
    obtain ⟨hi, hiv⟩ := mem_sdiff.mp hi
    obtain ⟨v', hv', hiv'⟩ := mem_biUnion.mp hi
    have hne : v' ≠ v := fun he => hiv (he ▸ hiv')
    exact mem_biUnion.mpr ⟨v', mem_erase.mpr ⟨hne, hv'⟩, hiv'⟩

/-! ### The closed sets for the next level -/

namespace NextFamily

theorem card_cover_add_le (hn : 100 ≤ n) (hC : EqualParts C (n ^ 20) w) {Y : Family Ω}
    (hY : Y ⊆ C) (hYcard : Y.card ≤ 2 * n ^ 8) :
    ((cover Y).card : ℝ) + 2 * (1 / ((n ^ 20 : ℕ) : ℝ) ^ 2) * Fintype.card Ω ≤
      3 / (n : ℝ) ^ 12 * Fintype.card Ω := by
  have hnR : (100 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hw : (0 : ℝ) < w := by exact_mod_cast hC.pos
  have hYR : (Y.card : ℝ) ≤ 2 * (n : ℝ) ^ 8 := by exact_mod_cast hYcard
  have hpow : 2 ≤ (n : ℝ) ^ 28 := by
    have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 100) hnR 28
    linarith
  rw [card_cover hC hY, hC.size]
  push_cast
  calc
    _ ≤ 2 * (n : ℝ) ^ 8 * w + 2 * (1 / ((n : ℝ) ^ 20) ^ 2) * ((n : ℝ) ^ 20 * w) :=
      add_le_add (mul_le_mul_of_nonneg_right hYR hw.le) le_rfl
    _ ≤ _ := by field_simp; linarith

theorem two_mul_lt (hn : 100 ≤ n) (hC : EqualParts C (n ^ 20) w) :
    2 * (1 / ((n ^ 20 : ℕ) : ℝ) ^ 2) * Fintype.card Ω < (w : ℝ) / (4 * (n : ℝ) ^ 4) := by
  have hnR : (100 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hw : (0 : ℝ) < w := by exact_mod_cast hC.pos
  have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 100) hnR 16
  rw [hC.size]
  push_cast
  field_simp
  linarith

/-- Let `Z` be closed for the level `P`, let `S` be a set of positions in at most `2 * n ^ 8` blocks
of `C`, and let `Z'` be a set that contains `Z ∪ S` and is closed for the level `C`. If `Z'` has
small entropy given the letters on `Z ∪ S`, then `Z'` has few positions outside `Z` and contains the
same blocks of `P` as `Z`. -/
theorem extends_of_closed (hn : 100 ≤ n) (hP : EqualParts P n W) (hC : EqualParts C (n ^ 20) w)
    {Z Z' S : Finset Ω} (hZ : Closed f P (1 / (n : ℝ) ^ 2) Z) {Y : Family Ω} (hY : Y ⊆ C)
    (hYcard : Y.card ≤ 2 * n ^ 8) (hS : S ⊆ cover Y) (hsub : Z ∪ S ⊆ Z')
    (hZ' : Closed f C (1 / ((n ^ 20 : ℕ) : ℝ) ^ 2) Z')
    (hcond : f.cond Z' (Z ∪ S) ≤ 2 * (1 / ((n ^ 20 : ℕ) : ℝ) ^ 2) * Fintype.card Ω) :
    Extends f P C n Z Z' := by
  have hnR : (100 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hW : (0 : ℝ) < W := by exact_mod_cast hP.pos
  have hentropy : f.cond Z' Z ≤ 3 / (n : ℝ) ^ 12 * Fintype.card Ω := by
    calc
      _ ≤ f.cond (S ∪ Z') Z := f.cond_mono subset_union_right _
      _ = f.cond S Z + f.cond Z' (Z ∪ S) := f.chain S Z' Z
      _ ≤ ((cover Y).card : ℝ) + 2 * (1 / ((n ^ 20 : ℕ) : ℝ) ^ 2) * Fintype.card Ω :=
        add_le_add ((f.cond_mono hS Z).trans (f.cond_le_card _ _)) hcond
      _ ≤ _ := card_cover_add_le hn hC hY hYcard
  have hcard : ((Z' \ Z).card : ℝ) ≤ 3 / (n : ℝ) ^ 10 * Fintype.card Ω := by
    have h := (hZ.lower Z').trans hentropy
    field_simp at h ⊢
    exact h
  have hZZ' : Z ⊆ Z' := subset_union_left.trans hsub
  refine ⟨hZZ', hZ', hcard, fun u hu => ⟨fun huZ' => ?_, fun h => h.trans hZZ'⟩⟩
  by_contra h
  have hgap := hZ.gap u hu h
  rw [hP.width u hu] at hgap
  have hle : ((u \ Z).card : ℝ) ≤ ((Z' \ Z).card : ℝ) := by
    exact_mod_cast card_le_card (sdiff_subset_sdiff huZ' (Subset.refl Z))
  have hlt : 3 / (n : ℝ) ^ 10 * Fintype.card Ω < 1 / (n : ℝ) ^ 2 * W := by
    have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 100) hnR 7
    rw [hP.size]
    push_cast
    field_simp
    linarith
  exact (not_le_of_gt hlt) (hgap.trans (hle.trans hcard))

omit [Fintype Ω] in
theorem card_sets_le (star : Finset Ω → Finset Ω) (without : Finset Ω → Finset Ω → Finset Ω)
    (hn : 100 ≤ n) (hcard : family.card ≤ n ^ 2) {Y : Family Ω} (hY : Y.card ≤ n ^ 20) :
    (family.biUnion fun Z => insert (star Z) (Y.image (without Z))).card ≤ (n ^ 20) ^ 2 := by
  have h₁ : 0 < n ^ 20 := Nat.pow_pos (Nat.zero_lt_of_lt hn)
  have h₂ : 2 ≤ n ^ 18 := le_trans (by decide : 2 ≤ 100 ^ 18) (Nat.pow_le_pow_left hn 18)
  calc
    _ ≤ family.card * (n ^ 20 + 1) := card_biUnion_le_card_mul _ _ _ fun Z _ =>
      (card_insert_le _ _).trans (Nat.add_le_add_right (card_image_le.trans hY) _)
    _ ≤ n ^ 2 * (2 * n ^ 20) := Nat.mul_le_mul hcard (by omega)
    _ ≤ n ^ 2 * (n ^ 18 * n ^ 20) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ h₂)
    _ = _ := by ring

end NextFamily

open NextFamily in
/-- Let `P` have `n ≥ 100` blocks, let every block of `P` be the union of `n ^ 19` blocks of `C`,
and let `8 * c ≤ n ^ 5`. Then for every family of at most `n ^ 2` closed sets for the level `P`
there are closed sets for the level `C` with the properties in `NextFamily`. -/
theorem exists_nextFamily (f : Rank Ω) (hn : 100 ≤ n) (hc : 8 * c ≤ n ^ 5) (hP : EqualParts P n W)
    (hC : EqualParts C (n ^ 20) w) (hPC : Refines P C (n ^ 19)) (hcard : family.card ≤ n ^ 2)
    (hclosed : ∀ Z ∈ family, Closed f P (1 / (n : ℝ) ^ 2) Z) :
    Nonempty (NextFamily f P C family n c) := by
  obtain ⟨Y, hY, hYcard, hspare⟩ := exists_spare f hn hc hP hC hPC hcard hclosed
  have hchoice (Z u : Finset Ω) : ∃ K : Family Ω, Z ∈ family → u ∈ P → ¬ u ⊆ Z →
      K ⊆ inside C u ∩ Y ∧ K.card = c ∧
        ∀ v ∈ K, (w : ℝ) / (4 * (n : ℝ) ^ 4) ≤ f.cond v (Z ∪ (cover Y \ v)) := by
    by_cases h : Z ∈ family ∧ u ∈ P ∧ ¬ u ⊆ Z
    · obtain ⟨K, hK⟩ := hspare Z h.1 u h.2.1 h.2.2
      exact ⟨K, fun _ _ _ => hK⟩
    · exact ⟨∅, fun hZ hu huZ => (h ⟨hZ, hu, huZ⟩).elim⟩
  choose spare hspare using hchoice
  choose closure hsub hclosure hcond using
    exists_closed f hC (1 / ((n ^ 20 : ℕ) : ℝ) ^ 2) (by positivity)
  let star (Z : Finset Ω) := closure (Z ∪ cover Y)
  let without (Z v : Finset Ω) := closure (Z ∪ (cover Y \ v))
  have hstar (Z : Finset Ω) (hZ : Z ∈ family) : Extends f P C n Z (star Z) :=
    extends_of_closed hn hP hC (hclosed Z hZ) hY hYcard (Subset.refl _) (hsub _) (hclosure _)
      (hcond _)
  have hwithout (Z : Finset Ω) (hZ : Z ∈ family) (v : Finset Ω) : Extends f P C n Z (without Z v) :=
    extends_of_closed hn hP hC (hclosed Z hZ) hY hYcard sdiff_subset (hsub _) (hclosure _)
      (hcond _)
  refine ⟨{
    sets := family.biUnion fun Z => insert (star Z) (Y.image (without Z))
    selected := Y
    spare := spare
    star := star
    without := without
    count := card_sets_le star without hn hcard ((card_le_card hY).trans_eq hC.count)
    closed := ?_
    spare_subset := fun Z hZ u hu huZ => (hspare Z u hZ hu huZ).1
    card_spare := fun Z hZ u hu huZ => (hspare Z u hZ hu huZ).2.1
    star_mem := fun Z hZ => mem_biUnion.mpr ⟨Z, hZ, mem_insert_self _ _⟩
    star_extends := hstar
    subset_star := ?_
    without_mem := fun Z hZ v hv =>
      mem_biUnion.mpr ⟨Z, hZ, mem_insert_of_mem (mem_image_of_mem _ hv)⟩
    without_extends := fun Z hZ v _ => hwithout Z hZ v
    subset_without := ?_
    not_subset_without := ?_ }⟩
  · intro Z' hZ'
    obtain ⟨Z, hZ, hZ'⟩ := mem_biUnion.mp hZ'
    rcases mem_insert.mp hZ' with rfl | hZ'
    · exact (hstar Z hZ).closed
    · obtain ⟨v, _, rfl⟩ := mem_image.mp hZ'
      exact (hwithout Z hZ v).closed
  · intro Z _ v hv i hi
    exact hsub _ (mem_union_right _ (mem_biUnion.mpr ⟨v, hv, hi⟩))
  · intro Z _ v hv v' hv' hne i hi
    have hiv := disjoint_left.mp (hC.disj v' (hY hv') v (hY hv) hne) hi
    exact hsub _ (mem_union_right _ (mem_sdiff.mpr ⟨mem_biUnion.mpr ⟨v', hv', hi⟩, hiv⟩))
  · intro Z hZ u hu huZ v hv hvZ
    have h₁ := (hspare Z u hZ hu huZ).2.2 v hv
    have h₂ := f.cond_mono hvZ (Z ∪ (cover Y \ v))
    exact (not_le_of_gt (two_mul_lt hn hC)) (h₁.trans (h₂.trans (hcond _)))

end SixCycle
