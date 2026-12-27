module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Finset.Max

/-!
# Fixing frequent coordinates

Take a maximal set of coordinates on which a sufficiently large subfamily
of words agrees. Every remaining coordinate then has small point masses.
The bounds use only natural-number powers.
-/

open Finset

namespace LongHoles

variable {ι α : Type*} [Fintype ι] [Fintype α]

private lemma fixed_columns_card (I : Finset ι) (U : Finset (ι → α))
    (hf : ∀ x ∈ U, ∀ y ∈ U, ∀ i ∈ I, x i = y i) :
    #U ≤ Fintype.card α ^ (Fintype.card ι - #I) := by
  classical
  let f : U → (Iᶜ : Finset ι) → α := fun x i => x.val i
  have hinj : Function.Injective f := by
    intro x y he
    apply Subtype.ext
    funext i
    by_cases hi : i ∈ I
    · exact hf x x.property y y.property i hi
    · exact congrFun he ⟨i, mem_compl.mpr hi⟩
  simpa only [Fintype.card_coe, Fintype.card_fun, card_compl] using
    Fintype.card_le_of_injective f hinj

private lemma small_loss {m d i a B : ℕ} (ha : 0 < a) (hm : 1 < m)
    (hB : B ^ (10*a) ≤ m) (hi : i ≤ d)
    (hw : m ^ (d - 2*a) ≤ m ^ (d - i) * B^i) :
    i < 3*a ∧ B^i ≤ m := by
  have hb : i < 3*a := by
    have h : m ^ ((d - 2*a) * (10*a)) ≤ m ^ ((d - i) * (10*a) + i) := by
      calc
        _ = (m ^ (d - 2*a)) ^ (10*a) := Nat.pow_mul _ _ _
        _ ≤ (m ^ (d - i) * B^i) ^ (10*a) := Nat.pow_le_pow_left hw _
        _ = m ^ ((d - i) * (10*a)) * (B ^ (10*a))^i := by
          rw [Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul, ← Nat.pow_mul, Nat.mul_comm i]
        _ ≤ m ^ ((d - i) * (10*a)) * m^i := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hB _)
        _ = _ := (Nat.pow_add _ _ _).symm
    have he := (Nat.pow_le_pow_iff_right hm).mp h
    by_contra hlarge
    rw [show d - 2*a = d - i + (i - 2*a) by omega, Nat.add_mul] at he
    have h10 := Nat.mul_le_mul_left (i-2*a) (show 10 ≤ 10*a by omega)
    omega
  refine ⟨hb, ?_⟩
  by_cases h : 0 < B
  · exact (Nat.pow_le_pow_right h (show i ≤ 10*a by omega)).trans hB
  rw [show B = 0 by omega]
  cases i with
  | zero => simpa using hm.le
  | succ j => simp

public section

variable [DecidableEq α]

/-- Fix a set of coordinates while losing a factor at most B per coordinate. -/
theorem fixFrequent (W : Finset (ι → α)) (B : ℕ) :
    ∃ I : Finset ι, ∃ W₀ ⊆ W, #W ≤ #W₀ * B^#I ∧
      (∀ x ∈ W₀, ∀ y ∈ W₀, ∀ i ∈ I, x i = y i) ∧
      (∀ j ∉ I, ∀ v, B * #(W₀.filter fun x => x j = v) ≤ #W₀) ∧
      #W₀ ≤ Fintype.card α ^ (Fintype.card ι - #I) := by
  classical
  let good (I : Finset ι) := ∃ U ⊆ W, #W ≤ #U * B^#I ∧
    (∀ x ∈ U, ∀ y ∈ U, ∀ i ∈ I, x i = y i)
  let D := univ.filter good
  have hD : D.Nonempty := by
    refine ⟨∅, mem_filter.mpr ⟨mem_univ _, W, Subset.rfl, ?_, ?_⟩⟩
    · simp
    · simp
  obtain ⟨I, hI, hmax⟩ := D.exists_max_image card hD
  obtain ⟨U,hU,hsize,hf⟩ := (mem_filter.mp hI).2
  refine ⟨I, U, hU, hsize, hf, ?_, fixed_columns_card I U hf⟩
  intro j hj v
  by_contra! hv
  have h' : insert j I ∈ D := by
    refine mem_filter.mpr ⟨mem_univ _, U.filter (fun x => x j = v),
      (filter_subset _ _).trans hU, hsize.trans ?_, ?_⟩
    · rw [card_insert_of_notMem hj, Nat.pow_succ, Nat.mul_comm (B^#I), ← Nat.mul_assoc,
        Nat.mul_comm _ B]
      exact Nat.mul_le_mul_right _ hv.le
    · intro x hx y hy i hi
      obtain ⟨hx,hxv⟩ := mem_filter.mp hx
      obtain ⟨hy,hyv⟩ := mem_filter.mp hy
      rcases mem_insert.mp hi with rfl|hi
      · exact hxv.trans hyv.symm
      · exact hf x hx y hy i hi
  have hh := hmax _ h'
  rw [card_insert_of_notMem hj] at hh
  omega

/-- Quantitative form of the first step of the coordinate selection lemma. -/
theorem fixFrequent_large (W : Finset (ι → α)) (B a : ℕ)
    (ha : 0 < a) (hm : 1 < Fintype.card α) (hB : B ^ (10*a) ≤ Fintype.card α)
    (hW : Fintype.card α ^ (Fintype.card ι - 2*a) ≤ #W) :
    ∃ I : Finset ι, ∃ W₀ ⊆ W, #W ≤ #W₀ * B^#I ∧
      (∀ x ∈ W₀, ∀ y ∈ W₀, ∀ i ∈ I, x i = y i) ∧
      (∀ j ∉ I, ∀ v, B * #(W₀.filter fun x => x j = v) ≤ #W₀) ∧
      #W₀ ≤ Fintype.card α ^ (Fintype.card ι - #I) ∧
      #I < 3*a ∧ #W ≤ Fintype.card α * #W₀ := by
  obtain ⟨I,U,hU,hs,hf,hmarg,hu⟩ := fixFrequent W B
  have hh := small_loss ha hm hB (card_le_univ I)
    ((hW.trans hs).trans (Nat.mul_le_mul_right _ hu))
  refine ⟨I, U, hU, hs, hf, hmarg, hu, hh.1, hs.trans ?_⟩
  rw [Nat.mul_comm (Fintype.card α)]
  exact Nat.mul_le_mul_left _ hh.2

end

end LongHoles
