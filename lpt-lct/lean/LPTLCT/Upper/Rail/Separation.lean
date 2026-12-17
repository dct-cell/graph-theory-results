module

public import LPTLCT.Lower.Foundation
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fin.Tuple.Sort

@[expose] public section

section

/-!
# Ordered families of detours

A row of the array `z` is the list of contacts of a detour. Coordinates in
a row need not be in increasing order. A group is a subset of rows. Distinct
groups must lie in disjoint intervals of the rail.
-/

namespace LargeTransversals.Upper.LocalLemma

open Finset

variable {I : Type*} {r : ℕ}

/-- Nonempty groups of rows with separated intervals of contacts. -/
def Ordered (z : I → Fin r → ℕ) (groups : Finset (Finset I)) : Prop :=
  (∀ A ∈ groups, A.Nonempty) ∧
    ∀ A ∈ groups, ∀ B ∈ groups, A ≠ B →
      Disjoint A B ∧
        ((∀ i ∈ A, ∀ j ∈ B, ∀ a b, z i a < z j b) ∨
          (∀ i ∈ A, ∀ j ∈ B, ∀ a b, z j b < z i a))

variable [Fintype I]

/-- Put each triple in increasing order. Within each group there is a
single cut separating the singleton contacts from the other two. -/
def ThreeGroups (z : I → Fin 3 → ℕ) (L : ℕ) (groups : Finset (Finset I)) : Prop :=
  Ordered z groups ∧ Fintype.card I ≤ 2 * L * ∑ A ∈ groups, A.card ∧
    ∀ A ∈ groups, ∃ choose : I → Equiv.Perm (Fin 3),
      let X := fun i a => z i (choose i a)
      (∀ i ∈ A, X i 0 < X i 1 ∧ X i 1 < X i 2) ∧
        ((∀ i ∈ A, ∀ j ∈ A, X i 1 < X j 2) ∨
          (∀ i ∈ A, ∀ j ∈ A, X i 0 < X j 1))

end LargeTransversals.Upper.LocalLemma

end

section

/-!
# Common tools for selecting groups of detours

We first replace the contact coordinates by their ranks. A retained class
of rows shares a signature (depth and child indices, or depth and split
direction). Within the class, grouping by the parent interval gives the
required separation.
-/

namespace LargeTransversals.Upper.LocalLemma

open Finset

variable {I : Type*} {r : ℕ}

namespace Blocks

/-- Number of the interval of width `b^k` containing coordinate `x`. -/
def cell (b k x : ℕ) : ℕ := x / b^k

@[simp] theorem cell_zero (b x : ℕ) : cell b 0 x = x := by simp [cell]

theorem cell_succ (b k x : ℕ) : cell b (k + 1) x = cell b k x / b := by
  rw [cell, cell, pow_succ, Nat.div_div_eq_div_mul]

theorem cell_mono (b k : ℕ) : Monotone (cell b k) :=
  fun _ _ h => Nat.div_le_div_right h

theorem lt_of_cell_lt {b k x y : ℕ} (h : cell b k x < cell b k y) : x < y :=
  lt_of_not_ge fun hy => h.not_ge (cell_mono b k hy)

variable [Fintype I]

/-- Compress the ordered coordinates to integers below `n`, preserving
strict comparisons across rows. -/
theorem compress (z : I → Fin r → ℕ)
    (inj : Function.Injective (fun x : I × Fin r => z x.1 x.2))
    {n : ℕ} (bound : Fintype.card I * r ≤ n) :
    ∃ c : I → Fin r → ℕ, (∀ i a, c i a < n) ∧
      (∀ i, Function.Injective (c i)) ∧
      ∀ i j a b, c i a < c j b → z i a < z j b := by
  let f := fun x : I × Fin r => z x.1 x.2
  let B := fun x : I × Fin r => univ.filter fun y => f y < f x
  have hmon (x y : I × Fin r) (h : f x ≤ f y) : B x ⊆ B y := by
    intro a ha
    exact mem_filter.mpr ⟨mem_univ _, lt_of_lt_of_le (mem_filter.mp ha).2 h⟩
  have hstrict (x y : I × Fin r) (h : f x < f y) : (B x).card < (B y).card := by
    apply card_lt_card
    refine ⟨hmon x y h.le, fun hs => ?_⟩
    have hx : x ∈ B x := hs (mem_filter.mpr ⟨mem_univ _, h⟩)
    exact lt_irrefl _ (mem_filter.mp hx).2
  refine ⟨fun i a => (B (i, a)).card, ?_, ?_, ?_⟩
  · intro i a
    have hs : B (i, a) ⊂ univ := by
      refine ⟨subset_univ _, fun hs => ?_⟩
      have h : (i, a) ∈ B (i, a) := hs (mem_univ _)
      exact lt_irrefl _ (mem_filter.mp h).2
    have hc := card_lt_card hs
    rw [card_univ, Fintype.card_prod, Fintype.card_fin] at hc
    exact hc.trans_le bound
  · intro i a b h
    rcases lt_trichotomy (f (i, a)) (f (i, b)) with hab | hab | hab
    · exact ((hstrict _ _ hab).ne h).elim
    · exact congrArg Prod.snd (inj (a₁ := (i, a)) (a₂ := (i, b)) hab)
    · exact ((hstrict _ _ hab).ne h.symm).elim
  · intro i j a b h
    exact lt_of_not_ge fun he => h.not_ge (card_le_card (hmon (j, b) (i, a) he))

variable {C : Type*} [Fintype C] [DecidableEq C] [Nonempty C]

private theorem common_signature (code : I → C) :
    ∃ T : Finset I, Fintype.card I ≤ Fintype.card C * T.card ∧
      ∀ i ∈ T, ∀ j ∈ T, code i = code j := by
  let fiber := fun c => univ.filter fun i => code i = c
  obtain ⟨c, _, hc⟩ := exists_max_image univ (fun a => (fiber a).card) univ_nonempty
  refine ⟨fiber c, ?_, fun i hi j hj =>
    (mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm⟩
  calc
    _ = (univ : Finset I).card := card_univ.symm
    _ = ∑ a, (fiber a).card := card_eq_sum_card_fiberwise (f := code)
      (fun i _ => mem_univ (code i))
    _ ≤ ∑ _a : C, (fiber c).card := sum_le_sum hc
    _ = _ := by simp

/-- Retain a common code, then form a group for each occupied parent.
The comparison hypothesis is only needed for rows with the same code. -/
theorem collect [DecidableEq I] (z : I → Fin r → ℕ) (code : I → C) (parent : I → ℕ)
    (sep : ∀ i j, code i = code j → parent i < parent j → ∀ a b, z i a < z j b) :
    ∃ groups : Finset (Finset I), Ordered z groups ∧
      Fintype.card I ≤ Fintype.card C * ∑ A ∈ groups, A.card ∧
      ∀ A ∈ groups, ∀ i ∈ A, ∀ j ∈ A, code i = code j ∧ parent i = parent j := by
  obtain ⟨T, hT, equal⟩ := common_signature code
  let fiber := fun u => T.filter fun i => parent i = u
  let groups := (T.image parent).image fiber
  have mem (A) (hA : A ∈ groups) : ∃ u ∈ T.image parent, fiber u = A := mem_image.mp hA
  have left (u i) (hi : i ∈ fiber u) : i ∈ T := (mem_filter.mp hi).1
  have key (u i) (hi : i ∈ fiber u) : parent i = u := (mem_filter.mp hi).2
  refine ⟨groups, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro A hA
    obtain ⟨u, hu, rfl⟩ := mem A hA
    obtain ⟨i, hi, hiu⟩ := mem_image.mp hu
    exact ⟨i, mem_filter.mpr ⟨hi, hiu⟩⟩
  · intro A hA B hB hne
    obtain ⟨u, _, rfl⟩ := mem A hA
    obtain ⟨v, _, rfl⟩ := mem B hB
    have hn : u ≠ v := fun h => hne (congrArg fiber h)
    constructor
    · exact disjoint_left.mpr fun i hi hj => hn ((key _ _ hi).symm.trans (key _ _ hj))
    rcases lt_or_gt_of_ne hn with h | h
    · left
      intro i hi j hj
      exact sep i j (equal i (left _ _ hi) j (left _ _ hj)) (by rw [key _ _ hi, key _ _ hj]; exact h)
    · right
      intro i hi j hj a b
      exact sep j i (equal j (left _ _ hj) i (left _ _ hi)) (by rw [key _ _ hi, key _ _ hj]; exact h) b a
  · have sub : T ⊆ groups.biUnion id := by
      intro i hi
      exact mem_biUnion.mpr ⟨fiber (parent i),
        mem_image_of_mem _ (mem_image_of_mem _ hi), mem_filter.mpr ⟨hi, rfl⟩⟩
    exact hT.trans (Nat.mul_le_mul_left _ ((card_le_card sub).trans card_biUnion_le))
  · intro A hA i hi j hj
    obtain ⟨u, _, rfl⟩ := mem A hA
    exact ⟨equal i (left _ _ hi) j (left _ _ hj), (key _ _ hi).trans (key _ _ hj).symm⟩

end Blocks
end LargeTransversals.Upper.LocalLemma

end

section

/-!
# Grouping triples by a binary split

For each triple follow the binary subdivision down to the level where the
first and last contacts separate. Record the level and the side containing
the middle contact. A common signature loses a factor at most twice the
depth of the tree.
-/

namespace LargeTransversals.Upper.LocalLemma

open Finset Blocks

variable {L : ℕ}

private theorem binary_split (x y : ℕ) (h : x < y) (hs : cell 2 L x = cell 2 L y) :
    ∃ k : Fin L, cell 2 k x < cell 2 k y ∧
      cell 2 k x / 2 = cell 2 k y / 2 := by
  induction L with
  | zero => exact (h.ne (by simpa using hs)).elim
  | succ L ih =>
    rcases (cell_mono 2 L h.le).eq_or_lt with he | hlt
    · obtain ⟨k, hk, hk'⟩ := ih he
      exact ⟨⟨k, by omega⟩, hk, hk'⟩
    · exact ⟨⟨L, by omega⟩, hlt, by simpa only [cell_succ] using hs⟩

/-- Group rows in triples, keeping entire rows. In each group the singleton
side of the first splitting cut is the same for all its members. -/
theorem three_groups {I : Type*} [Fintype I] [DecidableEq I] (z : I → Fin 3 → ℕ)
    (inj : Function.Injective (fun x : I × Fin 3 => z x.1 x.2))
    (hL : 2 ≤ L) (size : Fintype.card I * 3 ≤ 2^L) :
    ∃ groups, ThreeGroups z L groups := by
  obtain ⟨c, hc, cinj, order⟩ := compress z inj size
  let pick (i : I) := Tuple.sort (c i)
  let f (i : I) := c i ∘ pick i
  have hs (i : I) : StrictMono (f i) :=
    (Tuple.monotone_sort (c i)).strictMono_of_injective
      ((cinj i).comp (pick i).injective)
  have root (i : I) (a : Fin 3) : cell 2 L (f i a) = 0 :=
    Nat.div_eq_of_lt (hc i (pick i a))
  choose k hk eq using fun i =>
    binary_split (f i 0) (f i 2) (hs i (by decide)) ((root i 0).trans (root i 2).symm)
  let mid (i : I) (a : Fin 3) := cell 2 (k i) (f i a)
  let parent (i : I) := mid i 0 / 2
  let code (i : I) : Fin L × Bool := (k i, decide (mid i 1 = mid i 0))
  have ends (i : I) : mid i 0 = 2 * parent i ∧ mid i 2 = 2 * parent i + 1 := by
    have h : mid i 0 < mid i 2 := hk i
    have e : mid i 0 / 2 = mid i 2 / 2 := eq i
    unfold parent
    omega
  have loc (i : I) (a : Fin 3) :
      2 * parent i ≤ mid i a ∧ mid i a ≤ 2 * parent i + 1 := by
    rw [← (ends i).1, ← (ends i).2.trans (congrArg (· + 1) (ends i).1.symm)]
    have hm : Monotone (mid i) := (cell_mono 2 (k i)).comp (hs i).monotone
    exact ⟨hm (by omega), hm (by omega)⟩
  have sep (i j : I) (e : code i = code j) (h : parent i < parent j)
      (a b : Fin 3) : z i a < z j b := by
    have he : k i = k j := congrArg Prod.fst e
    obtain ⟨a, rfl⟩ := (pick i).surjective a
    obtain ⟨b, rfl⟩ := (pick j).surjective b
    have c₁ := (loc i a).2
    have c₂ := (loc j b).1
    have m : mid i a < mid j b := by omega
    unfold mid at m
    rw [← he] at m
    exact order _ _ _ _ (lt_of_cell_lt m)
  let : NeZero L := ⟨by omega⟩
  obtain ⟨groups, h₁, h₂, h₃⟩ := collect z code parent sep
  refine ⟨groups, h₁, ?_, ?_⟩
  · simpa only [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, Nat.mul_comm L 2] using h₂
  intro A hA
  refine ⟨pick, ?_, ?_⟩
  · intro i _
    exact ⟨order _ _ _ _ (hs i (by decide : (0 : Fin 3) < 1)),
      order _ _ _ _ (hs i (by decide : (1 : Fin 3) < 2))⟩
  obtain ⟨i₀, hi₀⟩ := h₁.1 A hA
  have dir (i : I) (hi : i ∈ A) : (mid i 1 = mid i 0) ↔ (mid i₀ 1 = mid i₀ 0) := by
    have he := congrArg Prod.snd (h₃ A hA i hi i₀ hi₀).1
    simpa [code] using he
  have cmp (i : I) (hi : i ∈ A) (j : I) (hj : j ∈ A) (a b : Fin 3)
      (h : mid i a < mid j b) : z i (pick i a) < z j (pick j b) := by
    have he : k i = k j := congrArg Prod.fst (h₃ A hA i hi j hj).1
    unfold mid at h
    rw [← he] at h
    exact order _ _ _ _ (lt_of_cell_lt h)
  by_cases h : mid i₀ 1 = mid i₀ 0
  · left
    intro i hi j hj
    apply cmp i hi j hj
    rw [(dir i hi).mpr h, (ends i).1, (ends j).2, (h₃ A hA i hi j hj).2]
    omega
  · right
    intro i hi j hj
    apply cmp i hi j hj
    have hm : mid j 1 ≠ mid j 0 := mt (dir j hj).mp h
    rw [(ends i).1, (h₃ A hA i hi j hj).2]
    have hl := (loc j 1).1
    have hj₀ := (ends j).1
    omega

end LargeTransversals.Upper.LocalLemma

end
