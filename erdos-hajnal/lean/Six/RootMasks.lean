module

public import Six.Rank
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Reading a family of disjoint blocks in both orders

One block has small entropy deficit when conditioned on either side.
The unused leaves are read first in both orders.
-/

@[expose] public section

open Finset
namespace Six
variable {Ω : Type} [DecidableEq Ω] [Fintype Ω]

namespace RootMasks
variable (f : Rank Ω)

/-- A two-sided chain rule. The abstract local charge may see both complements. -/
theorem two_orders (charge : Finset Ω → ℝ) (blocks : Finset (Finset Ω))
    (hd : ∀ A ∈ blocks, ∀ B ∈ blocks, A ≠ B → Disjoint A B)
    (hc : ∀ A ∈ blocks, ∀ L R : Finset Ω, univ ⊆ A ∪ L ∪ R →
      charge A ≤ (A.card - f.cond A L) + (A.card - f.cond A R))
    (L R : Finset Ω) (hcover : univ ⊆ blocks.biUnion id ∪ L ∪ R) :
    ∑ A ∈ blocks, charge A ≤
      (↑(blocks.biUnion id).card - f.cond (blocks.biUnion id) L) +
      (↑(blocks.biUnion id).card - f.cond (blocks.biUnion id) R) := by
  induction blocks using Finset.induction_on generalizing L R with
  | empty => simp [Rank.cond]
  | @insert A s ha ih =>
    have hdis : Disjoint A (s.biUnion id) := by
      apply disjoint_left.mpr
      intro i hi hi'
      obtain ⟨U, hu, hiu⟩ := mem_biUnion.mp hi'
      exact disjoint_left.mp (hd A (mem_insert_self _ _) U (mem_insert_of_mem hu)
        (by rintro rfl; exact ha hu)) hi hiu
    rw [biUnion_insert, id_eq] at hcover
    have hcv1 : univ ⊆ A ∪ L ∪ (R ∪ s.biUnion id) := by
      intro i hi
      have h := hcover hi
      simp only [mem_union] at h ⊢
      tauto
    have hcv2 : univ ⊆ s.biUnion id ∪ (L ∪ A) ∪ R := by
      intro i hi
      have h := hcover hi
      simp only [mem_union] at h ⊢
      tauto
    have hA := hc A (mem_insert_self _ _) L _ hcv1
    have hs := ih (fun U hu V hv => hd U (mem_insert_of_mem hu) V (mem_insert_of_mem hv))
      (fun U hu => hc U (mem_insert_of_mem hu)) (L ∪ A) R hcv2
    have hchain : f.cond (A ∪ s.biUnion id) R =
        f.cond (s.biUnion id) R + f.cond A (R ∪ s.biUnion id) := by
      rw [union_comm A, f.chain]
    rw [sum_insert ha, biUnion_insert, id_eq, card_union_of_disjoint hdis, Nat.cast_add,
      hchain, f.chain]
    linarith

theorem charge_sum (charge : Finset Ω → ℝ) (blocks : Finset (Finset Ω))
    (hd : ∀ A ∈ blocks, ∀ B ∈ blocks, A ≠ B → Disjoint A B)
    (hc : ∀ A ∈ blocks, ∀ L R : Finset Ω, univ ⊆ A ∪ L ∪ R →
      charge A ≤ (A.card - f.cond A L) + (A.card - f.cond A R)) :
    ∑ A ∈ blocks, charge A ≤ 2 * (Fintype.card Ω - f univ) := by
  let U := blocks.biUnion id
  let Z := univ \ U
  have h0 : Z ∪ U = univ := sdiff_union_of_subset (subset_univ _)
  have hcv : univ ⊆ U ∪ Z ∪ Z := by rw [union_comm U, h0]; exact subset_union_left
  have h := two_orders f charge blocks hd hc Z Z hcv
  have hcard : (Z.card : ℝ) + U.card = Fintype.card Ω := by
    have he := card_sdiff_add_card_eq_card (subset_univ U)
    rw [card_univ] at he
    exact_mod_cast he
  change ∑ A ∈ blocks, charge A ≤
    (↑U.card - f.cond U Z) + (↑U.card - f.cond U Z) at h
  rw [Rank.cond, h0] at h
  linarith [f.le_card Z]

def deficit (A L R : Finset Ω) : ℝ :=
  (A.card - f.cond A L) + (A.card - f.cond A R)

omit [Fintype Ω] in
theorem deficit_nonneg (A L R : Finset Ω) : 0 ≤ deficit f A L R :=
  add_nonneg (sub_nonneg.mpr (f.cond_le_card A L)) (sub_nonneg.mpr (f.cond_le_card A R))

end RootMasks

open RootMasks

/-- Select a block and two conditioning sets covering all the other leaves. -/
theorem selectRootBlock (f : Rank Ω) (blocks : Finset (Finset Ω))
    (hb : blocks.Nonempty)
    (hd : ∀ A ∈ blocks, ∀ B ∈ blocks, A ≠ B → Disjoint A B) :
    ∃ A ∈ blocks, ∃ L R : Finset Ω, univ ⊆ A ∪ L ∪ R ∧
      deficit f A L R * blocks.card ≤ 2 * (Fintype.card Ω - f univ) := by
  have sel (A : Finset Ω) : ∃ L R : Finset Ω, univ ⊆ A ∪ L ∪ R ∧
      ∀ X Y : Finset Ω, univ ⊆ A ∪ X ∪ Y → deficit f A L R ≤ deficit f A X Y := by
    let s := (univ : Finset (Finset Ω × Finset Ω)).filter fun t => univ ⊆ A ∪ t.1 ∪ t.2
    have hm : (∅, univ) ∈ s := mem_filter.mpr ⟨mem_univ _,subset_union_right⟩
    obtain ⟨⟨L,R⟩,h,hmin⟩ := exists_min_image s
      (fun t => deficit f A t.1 t.2) ⟨_,hm⟩
    exact ⟨L,R,(mem_filter.mp h).2,fun X Y hXY =>
      hmin (X,Y) (mem_filter.mpr ⟨mem_univ _,hXY⟩)⟩
  choose L R hcov hmin using sel
  let charge A := deficit f A (L A) (R A)
  have hs := charge_sum f charge blocks hd (fun A _ => hmin A)
  obtain ⟨A,ha,hsmall⟩ := exists_min_image blocks charge hb
  have hsum : ∑ _ ∈ blocks, charge A ≤ 2 * (Fintype.card Ω - f univ) :=
    (sum_le_sum hsmall).trans hs
  rw [sum_const, nsmul_eq_mul, mul_comm (blocks.card : ℝ)] at hsum
  exact ⟨A,ha,L A,R A,hcov A,hsum⟩

end Six
