module

public import Six.EntropyAtoms
public import Six.Tree
public import Six.Fill
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Fixing heavy joint fibres and completing nearly fixed rows

Maximize an integer potential rewarding each fixed coordinate and additionally
each completed row. This is the simultaneous version of the two cleaning steps.
-/

@[expose] public section

open Finset
namespace Six

variable {Ω α : Type} [DecidableEq Ω] [Fintype Ω] [DecidableEq α] [Fintype α]

structure CleanWords (W W₀ : Finset (Ω → α)) (rows : Pattern Ω) (F : Finset Ω)
    (a B : ℕ) : Prop where
  nonempty : W₀.Nonempty
  subset : W₀ ⊆ W
  fixed : ∀ x ∈ W₀, ∀ y ∈ W₀, ∀ i ∈ F, x i = y i
  retained : W.card ≤ W₀.card * Fintype.card α ^ B
  fixed_card : F.card ≤ 3 * a * B
  gap : ∀ u ∈ rows, ¬u ⊆ F → B ≤ (100 * a) * (u \ F).card
  marginal : ∀ U : Finset Ω, Disjoint U F → ∀ x ∈ W₀,
    (wordFiber W₀ U x).card ^ (100 * a) * Fintype.card α ^ U.card ≤
      W₀.card ^ (100 * a)

namespace EntropyClean

variable {W : Finset (Ω → α)} {rows : Pattern Ω} {d B : ℕ}

omit [Fintype Ω] in
theorem heavy_fiber (hw : W.Nonempty) (U : Finset Ω) :
    ∃ y ∈ W, W.card ≤ Fintype.card α ^ U.card * (wordFiber W U y).card := by
  obtain ⟨y,hy,hmax⟩ := exists_max_image W (fun x => (wordFiber W U x).card) hw
  refine ⟨y,hy,?_⟩
  let Z := W.image (wordView U)
  have hmap : Set.MapsTo (wordView (α := α) U) ↑W ↑Z := by
    intro v hv
    exact mem_image_of_mem (wordView U) (show v ∈ W from hv)
  have hz : Z.card ≤ Fintype.card α ^ U.card := by
    rw [← Fintype.card_coe U, ← Fintype.card_fun]
    exact card_le_univ _
  calc
    _ = ∑ z ∈ Z, #(W.filter (fun v => wordView U v = z)) := card_eq_sum_card_fiberwise hmap
    _ ≤ ∑ _z ∈ Z, (wordFiber W U y).card := by
      apply sum_le_sum
      intro z hz'
      obtain ⟨v,hv,rfl⟩ := mem_image.mp hz'
      exact hmax v hv
    _ ≤ _ := by
      rw [sum_const, smul_eq_mul]
      exact Nat.mul_le_mul_right _ hz

theorem fiber_cap (F : Finset Ω) (x : Ω → α) :
    (wordFiber W F x).card ≤ Fintype.card α ^ (Fintype.card Ω - F.card) := by
  let f : (wordFiber W F x) → ((Fᶜ : Finset Ω) → α) := fun v i => v.val i
  have hinj : Function.Injective f := by
    intro u v huv
    apply Subtype.ext
    funext i
    by_cases hi : i ∈ F
    · have h1 := wordView_eq.mp (mem_wordFiber.mp u.property).2 i hi
      have h2 := wordView_eq.mp (mem_wordFiber.mp v.property).2 i hi
      exact h1.trans h2.symm
    · exact congrFun huv ⟨i, mem_compl.mpr hi⟩
  simpa only [Fintype.card_coe, Fintype.card_fun, card_compl] using
    Fintype.card_le_of_injective f hinj

/-- The bonus for a completed row is its entire width. -/
def bonus (rows : Pattern Ω) (B : ℕ) (F : Finset Ω) : ℕ :=
  F.card + (kids rows F).card * B

theorem bonus_le (l : Layer rows d B) (F : Finset Ω) : bonus rows B F ≤ 2 * F.card := by
  have hdis : (kids rows F : Set (Finset Ω)).PairwiseDisjoint id := by
    intro u hu v hv hne
    exact l.disj u (mem_filter.mp hu).1 v (mem_filter.mp hv).1 hne
  have hsub : (kids rows F).biUnion id ⊆ F := by
    intro i hi
    obtain ⟨u,hu,hui⟩ := mem_biUnion.mp hi
    exact (mem_filter.mp hu).2 hui
  have hcard : (kids rows F).card * B ≤ F.card := by
    calc
      _ = ∑ _u ∈ kids rows F, B := by rw [sum_const, smul_eq_mul]
      _ = #((kids rows F).biUnion id) := by
        rw [card_biUnion hdis]
        exact sum_congr rfl fun u hu => (l.width u (mem_filter.mp hu).1).symm
      _ ≤ _ := card_le_card hsub
  unfold bonus
  omega

omit [Fintype Ω] in
theorem bonus_mono (rows : Pattern Ω) (B : ℕ) {U F : Finset Ω} (h : Disjoint U F) :
    bonus rows B F + U.card ≤ bonus rows B (F ∪ U) := by
  have hsub : kids rows F ⊆ kids rows (F ∪ U) := by
    intro i hi
    obtain ⟨hi, hs⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨hi, hs.trans subset_union_left⟩
  have hle := Nat.mul_le_mul_right B (card_le_card hsub)
  unfold bonus
  rw [card_union_of_disjoint h.symm]
  omega

omit [Fintype Ω] in
theorem bonus_row (rows : Pattern Ω) (B : ℕ) (F : Finset Ω) {u : Finset Ω}
    (hu : u ∈ rows) (hne : ¬u ⊆ F) :
    bonus rows B F + B ≤ bonus rows B (F ∪ (u \ F)) := by
  have hs : u ⊆ F ∪ (u \ F) := by
    intro i hi
    by_cases hf : i ∈ F
    · exact mem_union_left _ hf
    · exact mem_union_right _ (mem_sdiff.mpr ⟨hi,hf⟩)
  have hsub : kids rows F ⊂ kids rows (F ∪ (u \ F)) := by
    constructor
    · intro i hi
      obtain ⟨hi,hif⟩ := mem_filter.mp hi
      exact mem_filter.mpr ⟨hi,hif.trans subset_union_left⟩
    · intro h
      exact hne (mem_filter.mp (h (mem_filter.mpr ⟨hu,hs⟩))).2
  have hle := Nat.mul_le_mul_right B (Nat.succ_le_of_lt (card_lt_card hsub))
  rw [Nat.succ_mul] at hle
  have hcard := card_le_card (show F ⊆ F ∪ (u \ F) from subset_union_left)
  unfold bonus
  omega

theorem size_arithmetic {N w₀ w D i a B : ℕ}
    (ha : 0 < a) (hN : 1 < N) (hi : i ≤ D)
    (hw : N ^ (D - 2 * a * B) ≤ w)
    (hcap : w₀ ≤ N ^ (D - i))
    (hloss : w ^ (100 * a) ≤ w₀ ^ (100 * a) * N ^ (2 * i)) :
    i ≤ 3 * a * B ∧ w ≤ w₀ * N ^ B := by
  have h : N ^ ((D - 2 * a * B) * (100 * a)) ≤
      N ^ ((D - i) * (100 * a) + 2 * i) := by
    rw [Nat.pow_add, Nat.pow_mul N (D - 2 * a * B) (100 * a), Nat.pow_mul N (D - i) (100 * a)]
    exact ((Nat.pow_le_pow_left hw _).trans hloss).trans
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hcap _))
  have hsize : i ≤ 3 * a * B := by
    have he := (Nat.pow_le_pow_iff_right hN).mp h
    by_contra! hh
    have h₂ : 2 * a * B = 2 * (a * B) := Nat.mul_assoc _ _ _
    have h₃ : 3 * a * B = 3 * (a * B) := Nat.mul_assoc _ _ _
    have heq : D - 2 * a * B = (D - i) + (i - 2 * a * B) := by omega
    rw [heq, Nat.add_mul] at he
    have hm := Nat.mul_le_mul_left (i - 2 * a * B) (show 100 ≤ 100 * a by omega)
    omega
  refine ⟨hsize, (Nat.pow_le_pow_iff_left (show 100 * a ≠ 0 by omega)).mp ?_⟩
  rw [Nat.mul_pow, ← Nat.pow_mul]
  apply hloss.trans
  apply Nat.mul_le_mul_left
  apply Nat.pow_le_pow_right (by omega)
  rw [Nat.mul_comm B, Nat.mul_assoc]
  rw [Nat.mul_assoc] at hsize
  omega

set_option maxHeartbeats 800000 in
theorem select (l : Layer rows d B) {a : ℕ} (ha : 0 < a)
    (hN : 1 < Fintype.card α)
    (hsize : Fintype.card α ^ (Fintype.card Ω - 2 * a * B) ≤ W.card) :
    ∃ W₀ F, CleanWords W W₀ rows F a B := by
  let N := Fintype.card α
  let p := 100 * a
  have hp : 0 < p := by dsimp [p]; omega
  have hn : 0 < N := Nat.zero_lt_of_lt hN
  have hw : W.Nonempty := card_pos.mp (lt_of_lt_of_le (Nat.pow_pos hn) hsize)
  let pool := (univ : Finset Ω).powerset ×ˢ W
  let score (z : Finset Ω × (Ω → α)) :=
    (wordFiber W z.1 z.2).card ^ p * N ^ bonus rows B z.1
  obtain ⟨x,hx⟩ := hw
  have hem : (∅,x) ∈ pool := mem_product.mpr
    ⟨mem_powerset.mpr (empty_subset _), hx⟩
  obtain ⟨⟨F,x₀⟩,hf,hmax⟩ := exists_max_image pool score ⟨_, hem⟩
  have hx₀ : x₀ ∈ W := (mem_product.mp hf).2
  let W₀ := wordFiber W F x₀
  have hw₀ : W₀.Nonempty := ⟨x₀, wordFiber_self hx₀ F⟩
  have hsub : W₀ ⊆ W := filter_subset _ _
  have hstart : W.card ^ p ≤ W₀.card ^ p * N ^ (2 * F.card) := by
    calc
      _ ≤ score (∅, x) := by
        simp only [score, wordFiber_empty]
        exact Nat.le_mul_of_pos_right _ (Nat.pow_pos hn)
      _ ≤ score (F, x₀) := hmax _ hem
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hn (bonus_le l F))
  obtain ⟨hcount,hloss⟩ := size_arithmetic ha hN (card_le_univ F) hsize
    (fiber_cap (W := W) F x₀) hstart
  have bound (U : Finset Ω) (y : Ω → α) (hy : y ∈ W₀) (j : ℕ)
      (hbonus : bonus rows B F + j ≤ bonus rows B (F ∪ U)) :
      (wordFiber W₀ U y).card ^ p * N ^ j ≤ W₀.card ^ p := by
    have hmem : (F ∪ U, y) ∈ pool := mem_product.mpr
      ⟨mem_powerset.mpr (subset_univ _), hsub hy⟩
    have heq : wordFiber W₀ U y = wordFiber W (F ∪ U) y :=
      Entropy.refine_fiber hy U
    apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos hn (n := bonus rows B F))
    rw [heq, Nat.mul_assoc, ← Nat.pow_add, Nat.add_comm j]
    calc
      _ ≤ score (F ∪ U, y) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hn hbonus)
      _ ≤ _ := hmax (F ∪ U, y) hmem
  refine ⟨W₀, F, hw₀, hsub, ?_, hloss, hcount, ?_, ?_⟩
  · intro u hu v hv i hi
    have h1 := wordView_eq.mp (mem_wordFiber.mp hu).2 i hi
    have h2 := wordView_eq.mp (mem_wordFiber.mp hv).2 i hi
    exact h1.trans h2.symm
  · intro u hu hne
    obtain ⟨y,hy,hheavy⟩ := heavy_fiber hw₀ (u \ F)
    have hb := bound (u \ F) y hy B (bonus_row rows B F hu hne)
    have hineq : N ^ B ≤ N ^ ((u \ F).card * p) := by
      have hv : 0 < (wordFiber W₀ (u \ F) y).card :=
        card_pos.mpr ⟨y, wordFiber_self hy _⟩
      apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos hv (n := p))
      apply hb.trans
      rw [Nat.pow_mul N (u \ F).card p, Nat.mul_comm]
      simpa only [Nat.mul_pow] using Nat.pow_le_pow_left hheavy p
    have hc := (Nat.pow_le_pow_iff_right hN).mp hineq
    rw [Nat.mul_comm] at hc
    exact hc
  · intro U hdis y hy
    exact bound U y hy U.card (bonus_mono rows B hdis)

end EntropyClean

theorem cleanWords {d R a : ℕ} (T : Tree Ω d R) (W : Finset (Ω → α))
    (ha : 0 < a) (hN : 1 < Fintype.card α)
    (hsize : (Fintype.card α ^ wt d R 0) ^ (d - 2 * a) ≤ W.card) :
    ∃ W₀ F, CleanWords W W₀ (T.layer 0) F a (wt d R 0) := by
  have l := T.layers 0 (Nat.zero_le _)
  apply EntropyClean.select l ha hN
  rw [l.size, show num d 0 = d by simp [num]]
  rw [← Nat.pow_mul, Nat.mul_comm (wt d R 0), Nat.sub_mul] at hsize
  exact hsize

end Six

