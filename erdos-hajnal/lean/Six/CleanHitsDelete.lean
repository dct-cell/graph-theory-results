module

public import Six.Tree
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Finset.Max
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring

/-! Counting all micro-patterns and deleting the neighbours of representatives. -/

@[expose] public section

namespace Six

open Finset

/-- An alphabet-independent count, allowing every pair of sets of leaf sets. -/
theorem patternPairs_card_le {Ω : Type} [Fintype Ω] {D : ℕ}
    (hD : Fintype.card Ω ≤ D) (A : Finset (Pattern Ω × Pattern Ω)) :
    A.card ≤ 2 ^ (2 * 2 ^ D) := by
  classical
  refine (card_le_univ A).trans ?_
  change Fintype.card (Finset (Finset Ω) × Finset (Finset Ω)) ≤ _
  rw [Fintype.card_prod, Fintype.card_finset, Fintype.card_finset,
    ← Nat.pow_add, ← two_mul]
  exact Nat.pow_le_pow_right (by decide)
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hD))

/-- The two factors of alphabet size cover the number of patterns and all
table records. The additional factor of row size accounts for cleaning. -/
theorem cleanHits_load {D N B h : ℕ}
    (hhh : 4 ≤ h) (hN : 0 < N) (hB : 0 < B)
    (hbig : 2 * 2 ^ (2 * 2 ^ D) ≤ N) :
    2 * (2 ^ (2 * 2 ^ D) * ((N ^ B) ^ (2 * h + 1) * N)) * (N ^ B) ≤
      (N ^ B) ^ (3 * h) := by
  let m := N ^ B
  have hn : N ≤ m := Nat.le_self_pow hB.ne' _
  have hm : 0 < m := Nat.pow_pos hN
  calc
    _ = (2 * 2 ^ (2 * 2 ^ D)) * (m ^ (2 * h + 1) * N) * m := by unfold m; ring
    _ ≤ m * (m ^ (2 * h + 1) * m) * m :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul (hbig.trans hn) (Nat.mul_le_mul_left _ hn))
    _ = m ^ (2 * h + 4) := by
      rw [show 2 * h + 4 = (2 * h + 1) + 3 by omega, Nat.pow_add m (2*h+1) 3]
      ring
    _ ≤ m ^ (3 * h) := Nat.pow_le_pow_right hm (by omega)

/-- Simultaneously delete all neighbours of a finite family of representatives.
Only the given degree bound on the larger set is used. -/
theorem delete_rep_neighbours {X : Type} (adj : X → X → Prop) [DecidableRel adj]
    {W W₀ S : Finset X} {m h : ℕ}
    (hne : W₀.Nonempty) (hsub : W₀ ⊆ W) (hs : S ⊆ W₀)
    (hretain : W.card ≤ W₀.card * m)
    (hload : 2 * S.card * m ≤ m ^ (3 * h))
    (hdeg : ∀ x ∈ W, m ^ (3 * h) * (W.filter (adj x)).card < W.card) :
    ∃ W₁ ⊆ W₀, W₁.Nonempty ∧ W₀.card ≤ 2 * W₁.card ∧
      ∀ x ∈ S, ∀ y ∈ W₁, ¬ adj x y := by
  classical
  let bad := S.biUnion fun x => W.filter (adj x)
  obtain ⟨u, hu, hmax⟩ := exists_max_image W (fun x => (W.filter (adj x)).card)
    (hne.mono hsub)
  let Δ := (W.filter (adj u)).card
  have hbad : bad.card ≤ S.card * Δ :=
    card_biUnion_le_card_mul S _ Δ (fun x hx => hmax x (hsub (hs hx)))
  have hsmall : 2 * bad.card < W₀.card := by
    have hmul : 2 * bad.card * m < W₀.card * m := by
      calc
        _ ≤ 2 * (S.card * Δ) * m := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hbad)
        _ = (2 * S.card * m) * Δ := by ring
        _ ≤ m ^ (3 * h) * Δ := Nat.mul_le_mul_right _ hload
        _ < W.card := hdeg u hu
        _ ≤ W₀.card * m := hretain
    by_contra! h
    exact hmul.not_ge (Nat.mul_le_mul_right _ h)
  have hbound : W₀.card ≤ (W₀ \ bad).card + bad.card := card_le_card_sdiff_add_card
  refine ⟨W₀ \ bad, sdiff_subset, card_pos.mp (by omega), by omega, ?_⟩
  intro x hx y hy hxy
  exact (mem_sdiff.mp hy).2 (mem_biUnion.mpr
    ⟨x, hx, mem_filter.mpr ⟨hsub (mem_sdiff.mp hy).1, hxy⟩⟩)

end Six
