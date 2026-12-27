module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Fibre counts of uniform words

Summing the reciprocal of a refined fibre size over a coarse fibre
counts the number of attained refinements.
-/

@[expose] public section

open Finset

namespace Six

variable {Ω α : Type}

/-- The restriction of a word to a set of coordinates. -/
def wordView (S : Finset Ω) (x : Ω → α) : S → α := fun i => x i

/-- The fibre of the projection containing the given word. -/
def wordFiber [DecidableEq α] (W : Finset (Ω → α)) (S : Finset Ω) (x : Ω → α) :=
  W.filter fun y => wordView S y = wordView S x

variable {W : Finset (Ω → α)} {S T : Finset Ω} {x y : Ω → α}

theorem wordView_eq : wordView S x = wordView S y ↔ ∀ i ∈ S, x i = y i :=
  ⟨fun h i hi => congrFun h ⟨i, hi⟩, fun h => funext fun i => h i i.property⟩

theorem wordView_eq_mono (hst : S ⊆ T) (he : wordView T x = wordView T y) :
    wordView S x = wordView S y :=
  wordView_eq.mpr fun i hi => wordView_eq.mp he i (hst hi)

variable [DecidableEq α]

theorem mem_wordFiber : y ∈ wordFiber W S x ↔ y ∈ W ∧ wordView S y = wordView S x :=
  mem_filter

theorem wordFiber_self (hx : x ∈ W) (S : Finset Ω) : x ∈ wordFiber W S x :=
  mem_wordFiber.mpr ⟨hx, rfl⟩

theorem wordFiber_subset (hst : S ⊆ T) (W : Finset (Ω → α)) (x : Ω → α) :
    wordFiber W T x ⊆ wordFiber W S x := by
  intro y hy
  obtain ⟨hy, he⟩ := mem_wordFiber.mp hy
  exact mem_wordFiber.mpr ⟨hy, wordView_eq_mono hst he⟩

theorem wordFiber_eq (h : wordView S x = wordView S y) (W : Finset (Ω → α)) :
    wordFiber W S x = wordFiber W S y := by
  simp only [wordFiber, h]

theorem wordFiber_empty (W : Finset (Ω → α)) (x : Ω → α) : wordFiber W ∅ x = W := by
  ext y
  simp [mem_wordFiber, wordView_eq]

theorem wordFiber_univ [Fintype Ω] [DecidableEq Ω] (hx : x ∈ W) :
    wordFiber W univ x = {x} := by
  ext y
  simp only [mem_wordFiber, wordView_eq, mem_singleton]
  exact ⟨fun h => funext fun i => h.2 i (mem_univ i), by
    rintro rfl
    exact ⟨hx, fun _ _ => rfl⟩⟩

theorem wordFiber_pos (hx : x ∈ W) (S : Finset Ω) : (0 : ℝ) < #(wordFiber W S x) := by
  exact_mod_cast card_pos.mpr ⟨x, wordFiber_self hx S⟩

namespace Entropy

theorem sum_le_card_of_fiber (W : Finset (Ω → α)) (S : Finset Ω) (f : (Ω → α) → ℝ)
    (hf : ∀ x ∈ W, ∑ y ∈ wordFiber W S x, f y ≤ (#(wordFiber W S x) : ℝ)) :
    ∑ x ∈ W, f x ≤ (#W : ℝ) := by
  have hm : ∀ x ∈ W, wordView S x ∈ W.image (wordView S) :=
    fun _ => mem_image_of_mem _
  calc
    _ = ∑ z ∈ W.image (wordView S), ∑ x ∈ W with wordView S x = z, f x :=
      (sum_fiberwise_of_maps_to hm f).symm
    _ ≤ ∑ z ∈ W.image (wordView S), ∑ x ∈ W with wordView S x = z, (1 : ℝ) := by
      refine sum_le_sum fun z hz => ?_
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hz
      simpa [wordFiber] using hf x hx
    _ = _ := by rw [sum_fiberwise_of_maps_to hm]; simp

variable [DecidableEq Ω]

theorem refine_fiber (hy : y ∈ wordFiber W S x) (T : Finset Ω) :
    (wordFiber W S x).filter (fun z => wordView T z = wordView T y) =
      wordFiber W (S ∪ T) y := by
  have he := (mem_wordFiber.mp hy).2
  ext z
  simp only [mem_filter, mem_wordFiber, ← he, wordView_eq, mem_union]
  grind

theorem sum_div_fiber (W : Finset (Ω → α)) (S T : Finset Ω) (x : Ω → α)
    (g : (T → α) → ℝ) :
    ∑ y ∈ wordFiber W S x, g (wordView T y) / (#(wordFiber W (S ∪ T) y) : ℝ) =
      ∑ z ∈ (wordFiber W S x).image (wordView T), g z := by
  have hm : ∀ y ∈ wordFiber W S x,
      wordView T y ∈ (wordFiber W S x).image (wordView T) := fun _ => mem_image_of_mem _
  rw [← sum_fiberwise_of_maps_to hm]
  refine sum_congr rfl fun z hz => ?_
  obtain ⟨y, hy, rfl⟩ := mem_image.mp hz
  rw [refine_fiber hy]
  have hpos := wordFiber_pos (mem_wordFiber.mp hy).1 (S ∪ T)
  calc
    _ = ∑ _i ∈ wordFiber W (S ∪ T) y,
        g (wordView T y) / (#(wordFiber W (S ∪ T) y) : ℝ) := by
      refine sum_congr rfl fun i hi => ?_
      have hiy := (mem_wordFiber.mp hi).2
      rw [wordFiber_eq hiy, wordView_eq_mono (show T ⊆ S ∪ T from subset_union_right) hiy]
    _ = _ := by rw [sum_const, nsmul_eq_mul]; field_simp

theorem normalized_conditional_bound {l : ℕ} (hl : 0 < l)
    (hc : ∀ x ∈ W, #((wordFiber W S x).image (wordView T)) ≤ l) :
    ∑ y ∈ W, ((#(wordFiber W S y) : ℝ) / l) *
      (1 / (#(wordFiber W (S ∪ T) y) : ℝ)) ≤ (#W : ℝ) := by
  apply sum_le_card_of_fiber W S
  intro x hx
  calc
    _ = ∑ y ∈ wordFiber W S x, ((#(wordFiber W S x) : ℝ) / l) *
        (1 / (#(wordFiber W (S ∪ T) y) : ℝ)) := by
      refine sum_congr rfl fun y hy => ?_
      rw [wordFiber_eq (mem_wordFiber.mp hy).2]
    _ = ((#(wordFiber W S x) : ℝ) / l) *
        (#((wordFiber W S x).image (wordView T)) : ℝ) := by
      rw [← mul_sum, sum_div_fiber W S T x (fun _ => 1)]
      simp
    _ ≤ _ := by
      have hb : (#((wordFiber W S x).image (wordView T)) : ℝ) ≤ l := by
        exact_mod_cast hc x hx
      have hlr : (0 : ℝ) < l := by exact_mod_cast hl
      exact (mul_le_mul_of_nonneg_left hb (by positivity :
        0 ≤ (#(wordFiber W S x) : ℝ) / l)).trans_eq (div_mul_cancel₀ _ hlr.ne')

theorem sum_projected_card_le (W : Finset (Ω → α)) (S T : Finset Ω) (x : Ω → α) :
    ∑ y ∈ wordFiber W S x, ((#(wordFiber W T y) : ℝ) / #(wordFiber W (S ∪ T) y)) ≤
      (#(wordFiber W (S ∩ T) x) : ℝ) := by
  let g (z : T → α) : ℝ := #(W.filter fun v => wordView T v = z)
  have hst : wordFiber W S x ⊆ wordFiber W (S ∩ T) x := wordFiber_subset inter_subset_left _ _
  have hm : ∀ v ∈ wordFiber W (S ∩ T) x,
      wordView T v ∈ (wordFiber W (S ∩ T) x).image (wordView T) :=
    fun _ => mem_image_of_mem _
  calc
    _ = ∑ z ∈ (wordFiber W S x).image (wordView T), g z := sum_div_fiber W S T x g
    _ ≤ ∑ z ∈ (wordFiber W (S ∩ T) x).image (wordView T), g z := by
      apply sum_le_sum_of_subset_of_nonneg (image_mono _ hst)
      intro i _ _
      dsimp [g]
      positivity
    _ = ∑ z ∈ (wordFiber W (S ∩ T) x).image (wordView T),
        ∑ y ∈ wordFiber W (S ∩ T) x with wordView T y = z, (1 : ℝ) := by
      refine sum_congr rfl fun z hz => ?_
      obtain ⟨y, hy, rfl⟩ := mem_image.mp hz
      rw [refine_fiber hy, union_eq_right.mpr inter_subset_right, sum_const, nsmul_eq_mul, mul_one]
      rfl
    _ = _ := by rw [sum_fiberwise_of_maps_to hm]; simp

theorem normalized_submod_bound (W : Finset (Ω → α)) (S T : Finset Ω) :
    ∑ y ∈ W, ((#(wordFiber W S y) : ℝ) / #(wordFiber W (S ∩ T) y)) *
      ((#(wordFiber W T y) : ℝ) / #(wordFiber W (S ∪ T) y)) ≤ (#W : ℝ) := by
  apply sum_le_card_of_fiber W S
  intro x hx
  have hpos := wordFiber_pos hx (S ∩ T)
  calc
    _ = ∑ y ∈ wordFiber W S x,
          ((#(wordFiber W S x) : ℝ) / #(wordFiber W (S ∩ T) x)) *
          ((#(wordFiber W T y) : ℝ) / #(wordFiber W (S ∪ T) y)) := by
      refine sum_congr rfl fun y hy => ?_
      have h := (mem_wordFiber.mp hy).2
      rw [wordFiber_eq h, wordFiber_eq (wordView_eq_mono (show S ∩ T ⊆ S from inter_subset_left) h)]
    _ ≤ _ := by
      rw [← mul_sum]
      exact (mul_le_mul_of_nonneg_left (sum_projected_card_le W S T x)
        (by positivity : 0 ≤ (#(wordFiber W S x) : ℝ) / #(wordFiber W (S ∩ T) x))).trans_eq
        (div_mul_cancel₀ _ hpos.ne')

end Entropy
end Six

