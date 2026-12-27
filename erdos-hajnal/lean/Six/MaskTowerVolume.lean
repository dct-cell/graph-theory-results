module

public import Six.MaskTowerDefs
public import Six.MaskStepDefs
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
A telescoping bound on the volume added by mask intersections. At a step with
n parents there are at most n² old masks. The union of the additions to their
star descendants thus has size at most 3D/n⁸, smaller than D/n − D/n²⁰.
-/

@[expose] public section
open Finset
namespace Six.MaskTower

variable {Ω : Type} [DecidableEq Ω] [Fintype Ω] {n c : ℕ}

theorem charge (hn : 100 ≤ n) (D : ℝ) (hD : 0 ≤ D) :
    (n:ℝ)^2 * (3 / (n:ℝ)^10 * D) + D / ((n^20 : ℕ) : ℝ) ≤ D / n := by
  have hnR : (100:ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0:ℝ) < n := by linarith
  have hn1 : (1:ℝ) ≤ n := by linarith
  have hpow : (4:ℝ) ≤ (n:ℝ)^7 := by
    exact le_trans (by norm_num : (4:ℝ) ≤ 100^7)
      (pow_le_pow_left₀ (by norm_num) hnR _)
  rw [Nat.cast_pow]
  calc
    _ ≤ (n:ℝ)^2 * (3 / (n:ℝ)^10 * D) + D / (n:ℝ)^8 :=
      add_le_add le_rfl (div_le_div_of_nonneg_left hD (by positivity)
        (pow_le_pow_right₀ hn1 (by decide)))
    _ = 4 * D / (n:ℝ)^8 := by field_simp; ring
    _ ≤ _ := by
      rw [show (n:ℝ)^8 = (n:ℝ)^7 * n by ring, div_mul_eq_div_div]
      apply div_le_div_of_nonneg_right _ hn0.le
      rw [div_le_iff₀ (by positivity)]
      exact (mul_le_mul_of_nonneg_right hpow hD).trans_eq (mul_comm _ _)

theorem growth {f : Rank Ω} {P C masks A B : Pattern Ω} (W : Node Ω)
    (m : MaskUpdate f P C masks n c) (hn : 100 ≤ n)
    (hc : masks.card ≤ n^2) (ha : A ⊆ masks) (hb : A.image m.star ⊆ B) :
    ((maskInter B \ W).card : ℝ) + Fintype.card Ω / ((n^20 : ℕ) : ℝ) ≤
      ((maskInter A \ W).card : ℝ) + Fintype.card Ω / (n:ℝ) := by
  let extras (Z : Node Ω) := m.star Z \ Z
  have hs : maskInter B \ W ⊆ (maskInter A \ W) ∪ A.biUnion extras := by
    intro i hi
    obtain ⟨hB,hW⟩ := mem_sdiff.mp hi
    by_cases hA : i ∈ maskInter A
    · exact mem_union_left _ (mem_sdiff.mpr ⟨hA,hW⟩)
    rw [mem_maskInter] at hA
    push Not at hA
    obtain ⟨Z,hZ,hnot⟩ := hA
    have hsZ := mem_maskInter.mp hB _ (hb (mem_image_of_mem _ hZ))
    exact mem_union_right _ (mem_biUnion.mpr ⟨Z,hZ,mem_sdiff.mpr ⟨hsZ,hnot⟩⟩)
  have he : (maskInter B \ W).card ≤ (maskInter A \ W).card + ∑ Z ∈ A, (extras Z).card :=
    (card_le_card hs).trans ((card_union_le _ _).trans
      (Nat.add_le_add_left card_biUnion_le _))
  have he' : ((maskInter B \ W).card : ℝ) ≤ ((maskInter A \ W).card : ℝ) +
      ∑ Z ∈ A, ((extras Z).card : ℝ) := by
    rw [← Nat.cast_sum]
    exact_mod_cast he
  have ha' : (A.card : ℝ) ≤ (n:ℝ)^2 := by
    exact_mod_cast (card_le_card ha).trans hc
  have hsum : (∑ Z ∈ A, ((extras Z).card : ℝ)) ≤
      (n:ℝ)^2 * (3 / (n:ℝ)^10 * Fintype.card Ω) := by
    calc
      _ ≤ ∑ _Z ∈ A, 3 / (n:ℝ)^10 * Fintype.card Ω :=
        sum_le_sum fun Z hZ => (m.star_lift Z (ha hZ)).added
      _ = (A.card : ℝ) * (3 / (n:ℝ)^10 * Fintype.card Ω) := by
        rw [sum_const, nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right ha' (by positivity)
  have hm := charge hn (Fintype.card Ω) (by positivity)
  exact (add_le_add (he'.trans (add_le_add le_rfl hsum)) le_rfl).trans
    ((add_assoc ..).le.trans (add_le_add le_rfl hm))

end Six.MaskTower
