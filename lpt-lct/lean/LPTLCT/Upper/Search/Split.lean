module

public import Mathlib.Data.Finset.Union
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Max
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.Choose

@[expose] public section

section

/-!
# Ordered subproblems for the first-arrival count

The first coordinate of an arrival is its base, the second is the least
coordinate of its receiver. Its contact position can be given separately.
A uniform estimate for separated subproblems will be used twice, first
for bases and then for parent coordinates. This works without charging
a receiver once for each sending sector.
-/

namespace LargeTransversals.Upper.Search.Split

open Finset

/-- Every position of the first set strictly precedes every position of the second. -/
def Before (X Y : Finset ℕ) : Prop :=
  ∀ x ∈ X, ∀ y ∈ Y, x < y

/-- The two sets are separated by a cut of the linear order. -/
def Apart (X Y : Finset ℕ) : Prop := Before X Y ∨ Before Y X

/-- Input from the ordered word argument in the initial search. -/
def InitialEstimate (X Y : Finset ℕ) (E : Finset (ℕ × ℕ)) (K : ℕ) : Prop :=
  ∀ (A B : Finset ℕ) (F : Finset (ℕ × ℕ)), A ⊆ X → B ⊆ Y →
    F ⊆ E → F ⊆ A ×ˢ B → Apart A B →
      F.card ≤ (A.card + B.card) * K

/-- Input from the ordered word argument in a left search.
The chosen parents may depend on the subproblem. Within it the same
choices are possible in every receiver for that base. -/
def LeftEstimate (X Y : Finset ℕ) (E : Finset (ℕ × ℕ))
    (parents : ℕ → Finset ℕ) (C K : ℕ) : Prop :=
  ∀ (A B : Finset ℕ) (F : Finset (ℕ × ℕ)) (P : ℕ → Finset ℕ),
    A ⊆ X → B ⊆ Y → F ⊆ E → F ⊆ A ×ˢ B →
    (∀ x ∈ A, P x ⊆ parents x) → (∀ x ∈ A, C ≤ (P x).card) →
    Apart A B → Apart (A.biUnion P) B →
      F.card ≤ (A.card + B.card) * K

/-- Outcome of selecting a common level and orientation for the next search. -/
structure SectorChoice (gates : Finset ℕ) (parents : ℕ → Finset ℕ)
    (L d : ℕ) (sign : Bool) (keep : Finset ℕ) (pool : ℕ → Finset ℕ) : Prop where
  depth : d < L
  sub : keep ⊆ gates
  many : gates.card ≤ 2 * L * keep.card
  restrict : ∀ y ∈ keep, pool y ⊆ parents y
  retain : ∀ y ∈ keep, (parents y).card ≤ L * (pool y).card
  side : ∀ y ∈ keep, y / 2^d % 2 = sign.toNat
  sector : ∀ y ∈ keep, ∀ p ∈ pool y, p / 2^(d+1) = y / 2^(d+1)
  opposite : ∀ y ∈ keep, ∀ p ∈ pool y, p / 2^d % 2 = (!sign).toNat

end LargeTransversals.Upper.Search.Split

end

section

/-!
# A common sector pair for the next generation

The cells at level d are intervals of size 2^d.  Each base chooses a
level at which many eligible parents lie across its middle cut. A single
level and side work simultaneously for a large set of bases.
-/

namespace LargeTransversals.Upper.Search.Split

open Finset

/-- Number of a whole pair at level d. -/
def sector (d x : ℕ) : ℕ := x / 2^(d+1)

/-- False on the first half and true on the second half. -/
def bit (d x : ℕ) : Bool := decide (x / 2^d % 2 = 1)

theorem bit_toNat (d x : ℕ) : x / 2^d % 2 = (bit d x).toNat := by
  unfold bit
  by_cases h : x / 2^d % 2 = 1
  · simp [h]
  · have h0 : x / 2^d % 2 = 0 := by omega
    simp [h0]

theorem sector_eq (d x : ℕ) : sector d x = x / 2^d / 2 := by
  unfold sector
  rw [pow_succ, Nat.div_div_eq_div_mul]

theorem sector_mono (d : ℕ) : Monotone (sector d) :=
  fun _ _ h => Nat.div_le_div_right h

theorem before_of_bits {d x y : ℕ} (heq : sector d x = sector d y)
    (hx : bit d x = false) (hy : bit d y = true) : x < y := by
  rw [sector_eq, sector_eq] at heq
  have h0 := bit_toNat d x
  have h1 := bit_toNat d y
  simp only [hx, hy, Bool.toNat_false, Bool.toNat_true] at h0 h1
  by_contra! h
  have : y / 2^d ≤ x / 2^d := Nat.div_le_div_right h
  omega

/-- Sector slice with its original coordinates retained. -/
def part (d j : ℕ) (b : Bool) (S : Finset ℕ) : Finset ℕ :=
  S.filter fun x => sector d x = j ∧ bit d x = b

@[simp] theorem mem_part {d j x : ℕ} {b : Bool} {S : Finset ℕ} :
    x ∈ part d j b S ↔ x ∈ S ∧ sector d x = j ∧ bit d x = b :=
  mem_filter

theorem part_sub (d j : ℕ) (b : Bool) (S : Finset ℕ) : part d j b S ⊆ S :=
  filter_subset _ _

theorem parts_apart (d j : ℕ) (b : Bool) (S T : Finset ℕ) :
    Apart (part d j b S) (part d j (!b) T) := by
  cases b
  · left
    intro x hx y hy
    obtain ⟨_, h₁, h₂⟩ := mem_part.mp hx
    obtain ⟨_, h₃, h₄⟩ := mem_part.mp hy
    exact before_of_bits (h₁.trans h₃.symm) h₂ h₄
  · right
    intro x hx y hy
    obtain ⟨_, h₁, h₂⟩ := mem_part.mp hx
    obtain ⟨_, h₃, h₄⟩ := mem_part.mp hy
    exact before_of_bits (h₁.trans h₃.symm) h₂ h₄

private theorem first_diff {x y L : ℕ} (hne : x ≠ y) (heq : x / 2^L = y / 2^L) :
    ∃ d < L, sector d x = sector d y ∧ x / 2^d ≠ y / 2^d := by
  induction L with
  | zero => simp [hne] at heq
  | succ L ih =>
    by_cases h : x / 2^L = y / 2^L
    · obtain ⟨d, hd, h₁, h₂⟩ := ih h
      exact ⟨d, Nat.lt_succ_of_lt hd, h₁, h₂⟩
    · exact ⟨L, Nat.lt_succ_self _, heq, h⟩

theorem split_exists {x y L : ℕ} (hx : x < 2^L) (hy : y < 2^L) (hne : x ≠ y) :
    ∃ d < L, sector d x = sector d y ∧ bit d x = !(bit d y) := by
  obtain ⟨d, hd, h₁, h₂⟩ := first_diff hne
    ((Nat.div_eq_of_lt hx).trans (Nat.div_eq_of_lt hy).symm)
  refine ⟨d, hd, h₁, ?_⟩
  rw [sector_eq, sector_eq] at h₁
  have hx' := bit_toNat d x
  have hy' := bit_toNat d y
  cases h₃ : bit d x <;> cases h₄ : bit d y <;> first
    | rfl
    | simp only [h₃, h₄, Bool.toNat_true, Bool.toNat_false] at hx' hy'; omega

/-- Take a largest part of a finite cover. The parts need not be disjoint. -/
theorem large_part {α ι : Type*} [DecidableEq α] {S : Finset α}
    {J : Finset ι} (T : ι → Finset α) (hj : J.Nonempty)
    (hc : ∀ x ∈ S, ∃ j ∈ J, x ∈ T j) :
    ∃ j ∈ J, S.card ≤ J.card * (T j).card := by
  obtain ⟨j, h, hm⟩ := exists_max_image J (fun i => (T i).card) hj
  have hsub : S ⊆ J.biUnion T := fun x hx => mem_biUnion.mpr (hc x hx)
  exact ⟨j, h, (card_le_card hsub).trans (card_biUnion_le_card_mul J T _ hm)⟩

theorem many_opposite {L y : ℕ} {S : Finset ℕ}
    (hL : 0 < L) (hy : y < 2^L) (hp : ∀ p ∈ S, p < 2^L) :
    ∃ d < L, (S.erase y).card ≤ L * (part d (sector d y) (!(bit d y)) S).card := by
  let T : ℕ → Finset ℕ := fun d => part d (sector d y) (!(bit d y)) S
  have hc : ∀ p ∈ S.erase y, ∃ d ∈ range L, p ∈ T d := by
    intro p h
    obtain ⟨hne, hmem⟩ := mem_erase.mp h
    obtain ⟨d, hd, hs, hb⟩ := split_exists (hp p hmem) hy hne
    exact ⟨d, mem_range.mpr hd, mem_part.mpr ⟨hmem, hs, hb⟩⟩
  obtain ⟨d, hd, hm⟩ := large_part T (nonempty_range_iff.mpr hL.ne') hc
  rw [card_range] at hm
  exact ⟨d, mem_range.mp hd, hm⟩

/-- Simultaneous gate and parent thinning before constructing the parent trees. -/
theorem sectorChoice {L : ℕ} {gates : Finset ℕ} {parents : ℕ → Finset ℕ}
    (hL : 0 < L)
    (hG : ∀ y ∈ gates, y < 2^L)
    (hP : ∀ y ∈ gates, ∀ p ∈ parents y, p < 2^L)
    (hne : ∀ y ∈ gates, y ∉ parents y) :
    ∃ d sign keep pool, SectorChoice gates parents L d sign keep pool := by
  let T (z : ℕ × Bool) (y : ℕ) :=
    part z.1 (sector z.1 y) (!z.2) (parents y)
  let U (z : ℕ × Bool) := gates.filter fun y =>
    bit z.1 y = z.2 ∧ (parents y).card ≤ L * (T z y).card
  let J := range L ×ˢ (univ : Finset Bool)
  have hJ : J.Nonempty := ⟨(0, false), mem_product.mpr ⟨mem_range.mpr hL, mem_univ _⟩⟩
  have hc : ∀ y ∈ gates, ∃ z ∈ J, y ∈ U z := by
    intro y hy
    obtain ⟨d, hd, hm⟩ := many_opposite hL (hG y hy) (hP y hy)
    rw [erase_eq_of_notMem (hne y hy)] at hm
    exact ⟨(d, bit d y), mem_product.mpr ⟨mem_range.mpr hd, mem_univ _⟩,
      mem_filter.mpr ⟨hy, rfl, hm⟩⟩
  obtain ⟨z, hz, hm⟩ := large_part U hJ hc
  have hj : J.card = 2 * L := by simp [J, Nat.mul_comm]
  rw [hj] at hm
  refine ⟨z.1, z.2, U z, T z, mem_range.mp (mem_product.mp hz).1,
    filter_subset _ _, hm, fun y _ => part_sub _ _ _ _, ?_, ?_, ?_, ?_⟩
  · exact fun _ hy => (mem_filter.mp hy).2.2
  · intro y hy
    rw [bit_toNat, (mem_filter.mp hy).2.1]
  · exact fun _ _ _ hp => (mem_part.mp hp).2.1
  · intro y hy p hp
    rw [bit_toNat, (mem_part.mp hp).2.2]

end LargeTransversals.Upper.Search.Split

end

section

/-!
# Accounting for all ordered receiver subproblems

Each label is tested against the receiving positions by means of a
finite set of candidate coordinates. For a fixed depth and orientation,
each receiving symbol participates once and each label participates at
most as often as it has candidates. Ordinary label separation is the
singleton case.
-/

namespace LargeTransversals.Upper.Search.Split

open Finset

theorem Before.mono {X Y A B : Finset ℕ}
    (h : Before X Y) (hA : A ⊆ X) (hB : B ⊆ Y) : Before A B :=
  fun x hx y hy => h x (hA hx) y (hB hy)

theorem Apart.mono {X Y A B : Finset ℕ}
    (h : Apart X Y) (hA : A ⊆ X) (hB : B ⊆ Y) : Apart A B :=
  h.imp (fun h => h.mono hA hB) (fun h => h.mono hB hA)

private theorem sum_filter_card {X J : Finset ℕ} (R : ℕ → ℕ → Prop)
    [∀ j, DecidablePred (R j)] {m : ℕ}
    (h : ∀ x ∈ X, (J.filter fun j => R j x).card ≤ m) :
    ∑ j ∈ J, (X.filter (R j)).card ≤ X.card * m := by
  simp only [card_filter]
  rw [sum_comm]
  calc
    _ ≤ ∑ _x ∈ X, m := by
      refine sum_le_sum ?_
      intro x hx
      rw [← card_filter]
      exact h x hx
    _ = _ := by simp

private theorem sender_total {X J : Finset ℕ} {P : ℕ → Finset ℕ}
    {C m : ℕ} (hC : 0 < C) (hm : ∀ x ∈ X, (P x).card ≤ m)
    (d : ℕ) (b : Bool) :
    ∑ j ∈ J, (X.filter fun x => C ≤ (part d j b (P x)).card).card ≤ X.card * m := by
  apply sum_filter_card
  intro x hx
  have hsub : (J.filter fun j => C ≤ (part d j b (P x)).card) ⊆
      (P x).image (sector d) := by
    intro j hj
    have hp : 0 < (part d j b (P x)).card := hC.trans_le (mem_filter.mp hj).2
    obtain ⟨p, hp⟩ := card_pos.mp hp
    obtain ⟨h₁, h₂, _⟩ := mem_part.mp hp
    exact mem_image.mpr ⟨p, h₁, h₂⟩
  exact (card_le_card hsub).trans (card_image_le.trans (hm x hx))

private theorem receiver_total (Y J : Finset ℕ) (d : ℕ) (b : Bool) :
    ∑ j ∈ J, (part d j b Y).card ≤ Y.card := by
  rw [← Nat.mul_one Y.card]
  unfold part
  apply sum_filter_card
  intro y _
  have hs : (J.filter fun j => sector d y = j ∧ bit d y = b) ⊆ {sector d y} := by
    intro j hj
    exact mem_singleton.mpr (mem_filter.mp hj).2.1.symm
  exact (card_le_card hs).trans (le_of_eq (card_singleton _))

/-- The one-sided local estimate.  All candidate positions in a
subproblem are on the same side of the receiver coordinates. -/
def SliceEstimate (X Y : Finset ℕ) (E : Finset (ℕ × ℕ)) (P : ℕ → Finset ℕ)
    (C K : ℕ) : Prop :=
  ∀ (A B : Finset ℕ) (F : Finset (ℕ × ℕ)) (Q : ℕ → Finset ℕ),
    A ⊆ X → B ⊆ Y → F ⊆ E → F ⊆ A ×ˢ B →
    (∀ x ∈ A, Q x ⊆ P x) → (∀ x ∈ A, C ≤ (Q x).card) →
    Apart (A.biUnion Q) B → F.card ≤ (A.card + B.card) * K

variable {X Y : Finset ℕ} {E : Finset (ℕ × ℕ)}
  {P : ℕ → Finset ℕ} {C m K L : ℕ}

private def piece (X Y : Finset ℕ) (E : Finset (ℕ × ℕ)) (P : ℕ → Finset ℕ)
    (C d : ℕ) (b : Bool) (j : ℕ) : Finset (ℕ × ℕ) :=
  E ∩ ((X.filter fun x => C ≤ (part d j b (P x)).card) ×ˢ part d j (!b) Y)

private theorem level_bound (hC : 0 < C) (hm : ∀ x ∈ X, (P x).card ≤ m)
    (hlocal : SliceEstimate X Y E P C K) (J : Finset ℕ) (d : ℕ) (b : Bool) :
    (J.biUnion (piece X Y E P C d b)).card ≤ (X.card * m + Y.card) * K := by
  let A (j : ℕ) := X.filter fun x => C ≤ (part d j b (P x)).card
  let B (j : ℕ) := part d j (!b) Y
  let Q (j x : ℕ) := part d j b (P x)
  have he : ∀ j ∈ J, (piece X Y E P C d b j).card ≤ ((A j).card + (B j).card) * K := by
    intro j _
    refine hlocal (A j) (B j) _ (Q j) (filter_subset _ _) (part_sub _ _ _ _)
      inter_subset_left inter_subset_right (fun _ _ => part_sub _ _ _ _)
      (fun _ hx => (mem_filter.mp hx).2) ?_
    apply (parts_apart d j b (X.biUnion P) Y).mono _ (Subset.refl _)
    intro p hp
    obtain ⟨x, hx, hp⟩ := mem_biUnion.mp hp
    obtain ⟨h₁, h₂, h₃⟩ := mem_part.mp hp
    exact mem_part.mpr ⟨mem_biUnion.mpr ⟨x, (mem_filter.mp hx).1, h₁⟩, h₂, h₃⟩
  refine card_biUnion_le.trans ((sum_le_sum he).trans ?_)
  rw [← sum_mul, sum_add_distrib]
  exact Nat.mul_le_mul_right _ (Nat.add_le_add (sender_total hC hm d b)
    (receiver_total Y J d (!b)))

/-- A split at the first differing bit is counted only by depth and
orientation. Candidate multiplicity affects the label term only. -/
theorem pack (hE : E ⊆ X ×ˢ Y) (hC : 0 < C) (hm : ∀ x ∈ X, (P x).card ≤ m)
    (hc : ∀ e ∈ E, ∃ d < L, C ≤ (part d (sector d e.2) (!(bit d e.2)) (P e.1)).card)
    (hlocal : SliceEstimate X Y E P C K) :
    E.card ≤ 2 * L * ((X.card * m + Y.card) * K) := by
  let I := range L ×ˢ (univ : Finset Bool)
  let H (z : ℕ × Bool) :=
    (Y.image (sector z.1)).biUnion (piece X Y E P C z.1 z.2)
  have hs : E ⊆ I.biUnion H := by
    intro e he
    obtain ⟨hx, hy⟩ := mem_product.mp (hE he)
    obtain ⟨d, hd, ha⟩ := hc e he
    refine mem_biUnion.mpr ⟨(d, !(bit d e.2)),
      mem_product.mpr ⟨mem_range.mpr hd, mem_univ _⟩, ?_⟩
    exact mem_biUnion.mpr ⟨sector d e.2, mem_image_of_mem _ hy,
      mem_inter.mpr ⟨he, mem_product.mpr ⟨mem_filter.mpr ⟨hx, ha⟩,
        mem_part.mpr ⟨hy, rfl, (Bool.not_not _).symm⟩⟩⟩⟩
  have hi : I.card = 2 * L := by simp [I, Nat.mul_comm]
  rw [← hi]
  exact (card_le_card hs).trans
    (card_biUnion_le_card_mul I H _ fun z _ => level_bound hC hm hlocal _ z.1 z.2)

end LargeTransversals.Upper.Search.Split

end

section

/-!
# Global first-arrival bounds from the separated order tests

The initial argument separates bases from receivers. For a left search
the resulting problems are split again, now separating eligible parents
from receivers. The first separation persists on taking subsets.

A local comparison sees either all bases and chosen parents on one side
of the receivers, or all bases and all chosen parents on opposite sides.
In the latter case monotonicity of the sector index forces one sector
pair. No bound on the number of pairs is used.
-/

namespace LargeTransversals.Upper.Search.Split

open Finset

variable {X Y : Finset ℕ} {E : Finset (ℕ × ℕ)} {parents : ℕ → Finset ℕ}
  {C L K : ℕ}

theorem Apart.ne {A B : Finset ℕ} (h : Apart A B)
    {x y : ℕ} (hx : x ∈ A) (hy : y ∈ B) : x ≠ y := by
  rcases h with h | h
  · exact (h x hx y hy).ne
  · exact (h y hy x hx).ne'

/-- At most one diagonal entry per base is charged directly. -/
theorem initial (hE : E ⊆ X ×ˢ Y)
    (hX : ∀ x ∈ X, x < 2^L)
    (hY : ∀ y ∈ Y, y < 2^L)
    (hlocal : InitialEstimate X Y E K) :
    E.card ≤ (X.card + Y.card) * (1 + 2 * L * K) := by
  let F := E.filter fun e => e.1 ≠ e.2
  let S : ℕ → Finset ℕ := fun x => {x}
  have hf : F ⊆ E := filter_subset _ _
  have hc : ∀ e ∈ F, ∃ d < L,
      1 ≤ (part d (sector d e.2) (!(bit d e.2)) (S e.1)).card := by
    intro e he
    obtain ⟨hx, hy⟩ := mem_product.mp (hE (hf he))
    obtain ⟨d, hd, hs, hb⟩ :=
      split_exists (hX e.1 hx) (hY e.2 hy) (mem_filter.mp he).2
    exact ⟨d, hd, card_pos.mpr ⟨e.1, mem_part.mpr ⟨mem_singleton_self _, hs, hb⟩⟩⟩
  have hl : SliceEstimate X Y F S 1 K := by
    intro A B T Q hA hB hT hbox hsub hpos hap
    refine hlocal A B T hA hB (hT.trans hf) hbox (hap.mono ?_ (Subset.refl _))
    intro x hx
    obtain ⟨u, hu⟩ := card_pos.mp (hpos x hx)
    have heq : u = x := mem_singleton.mp (hsub x hx hu)
    exact mem_biUnion.mpr ⟨x, hx, heq ▸ hu⟩
  have hp := pack (hf.trans hE) (Nat.zero_lt_succ 0)
    (m := 1) (fun x _ => le_of_eq (card_singleton x)) hc hl
  have hsub : E ⊆ (X.image fun x => (x,x)) ∪ F := by
    intro e he
    obtain ⟨hx, _⟩ := mem_product.mp (hE he)
    by_cases h : e.1 = e.2
    · exact mem_union_left _ (mem_image.mpr ⟨e.1, hx, Prod.ext rfl h⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨he, h⟩)
  calc
    E.card ≤ (X.image fun x => (x,x)).card + F.card :=
      (card_le_card hsub).trans (card_union_le _ _)
    _ ≤ (X.card + Y.card) + 2 * L * ((X.card * 1 + Y.card) * K) :=
      Nat.add_le_add (card_image_le.trans (Nat.le_add_right _ _)) hp
    _ = _ := by ring

/-- A uniform parent budget suffices. The extra one accounts for the
possibility that the receiver coordinate itself is an eligible parent. -/
theorem left (hE : E ⊆ X ×ˢ Y)
    (hX : ∀ x ∈ X, x < 2^L)
    (hY : ∀ y ∈ Y, y < 2^L)
    (hP : ∀ x ∈ X, ∀ p ∈ parents x, p < 2^L)
    (hC : 0 < C)
    (hsize : ∀ x ∈ X, C * L + 1 ≤ (parents x).card)
    (hlocal : LeftEstimate X Y E parents C K) :
    E.card ≤ (X.card + Y.card) * (1 + 4 * L^2 * (C * L + 1) * K) := by
  choose! S hsub hcard using fun x hx => exists_subset_card_eq (hsize x hx)
  suffices hi : InitialEstimate X Y E (2 * L * (C * L + 1) * K) by
    exact (initial hE hX hY hi).trans_eq (by ring)
  intro A B F hA hB hF hbox hap
  have hc : ∀ e ∈ F, ∃ d < L,
      C ≤ (part d (sector d e.2) (!(bit d e.2)) (S e.1)).card := by
    intro e he
    obtain ⟨hx, hy⟩ := mem_product.mp (hbox he)
    have hx' := hA hx
    have hy' := hY _ (hB hy)
    obtain ⟨l, hl, _⟩ := split_exists (hX _ hx') hy' (hap.ne hx hy)
    have hL : 0 < L := Nat.zero_lt_of_lt hl
    obtain ⟨d, hd, hm⟩ := many_opposite hL hy'
      (fun p h => hP _ hx' p (hsub _ hx' h))
    have hge : L * C ≤ ((S e.1).erase e.2).card := by
      rw [Nat.mul_comm, card_erase_eq_ite, hcard _ hx']
      split <;> omega
    exact ⟨d, hd, Nat.le_of_mul_le_mul_left (hge.trans hm) hL⟩
  have hl : SliceEstimate A B F S C K := by
    intro U V T Q hU hV hT hbox' hq hq' hsep
    exact hlocal U V T Q (hU.trans hA) (hV.trans hB) (hT.trans hF) hbox'
      (fun x hx => (hq x hx).trans (hsub x (hA (hU hx)))) hq' (hap.mono hU hV) hsep
  calc
    F.card ≤ 2 * L * ((A.card * (C * L + 1) + B.card) * K) :=
      pack hbox hC (fun x hx => (hcard x (hA hx)).le) hc hl
    _ ≤ 2 * L * (((A.card + B.card) * (C * L + 1)) * K) := by
      rw [Nat.add_mul A.card B.card]
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _
        (Nat.add_le_add_left (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)) _))
    _ = _ := by ring

end LargeTransversals.Upper.Search.Split

end
