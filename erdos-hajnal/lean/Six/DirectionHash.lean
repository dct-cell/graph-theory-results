module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import LongHoles.Lists
public import Six.DirectionDefs

/-! A bounded-collision family, and an asymmetric pair of palettes. -/

@[expose] public section

open Finset Fintype Function

namespace Six.Direction

variable {A Q B J : Type}

def GoodHash [Fintype A] (h : A → Q → B) (k : ℕ) : Prop :=
  ∀ x y, x ≠ y → ∃ s : Finset A, #s ≤ k ∧ ∀ a, h a x = h a y → a ∈ s

theorem exists_goodHash [Fintype A] [Fintype Q] [Fintype B] [Nonempty B]
    (k : ℕ) (hcost : (Fintype.card Q * Fintype.card Q) * 2 ^ Fintype.card A <
      Fintype.card B ^ k) :
    ∃ h : A → Q → B, GoodHash h k := by
  classical
  let C := (Q × Q) × {s : Finset A // #s = k}
  let idx (c : C) (i : Fin k) : ↥(c.2.1) :=
    c.2.1.equivFin.symm (Fin.cast c.2.2.symm i)
  let pos (c : C) (i : Fin k) : A × Q := ((idx c i).1, c.1.1)
  let guess (c : C) (f : A × Q → B) (i : Fin k) : Finset B := {f ((idx c i).1, c.1.2)}
  have hc : Fintype.card C * 1 ^ Fintype.card (Fin k) < Fintype.card B ^ Fintype.card (Fin k) := by
    simp only [C, Fintype.card_prod, one_pow, mul_one, Fintype.card_fin]
    refine lt_of_le_of_lt (Nat.mul_le_mul_left _ ?_) hcost
    rw [← Fintype.card_finset]
    exact Fintype.card_le_of_injective Subtype.val Subtype.val_injective
  obtain ⟨f, hf⟩ := LongHoles.Lists.exists_avoiding 1 pos guess hc
  refine ⟨fun a x => f (a,x), ?_⟩
  intro x y hxy
  let S : Finset A := univ.filter (fun a => f (a,x) = f (a,y))
  have hs : #S < k := by
    by_contra! hn
    obtain ⟨s, hsub, hcard⟩ := exists_subset_card_eq hn
    let c : C := ((x,y),⟨s,hcard⟩)
    apply hf c
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro i j hij
      have e : idx c i = idx c j := Subtype.ext (congrArg Prod.fst hij)
      exact Fin.cast_injective c.2.2.symm (c.2.1.equivFin.symm.injective e)
    · intro g hg
      funext i
      have he : f ((idx c i).1, y) = g ((idx c i).1, y) := by
        apply hg
        rintro ⟨j, hj⟩
        exact hxy (congrArg Prod.snd hj)
      change ({f ((idx c i).1,y)} : Finset B) = {g ((idx c i).1,y)}
      rw [he]
    · intro i
      exact le_of_eq (card_singleton _)
    · intro i
      exact mem_singleton.mpr (mem_filter.mp (hsub (idx c i).2)).2
  exact ⟨S, hs.le, fun a e => mem_filter.mpr ⟨mem_univ a,e⟩⟩

/-- A colour is unusable for the other label when a changed entry collides. -/
def Spoils (h : A → Q → B) (x y : J → Q) (a : A) : Prop :=
  ∃ j, x j ≠ y j ∧ h a (x j) = h a (y j)

theorem GoodHash.spoils [Fintype A] [Fintype J] {h : A → Q → B} {k : ℕ}
    (hh : GoodHash h k) (x y : J → Q) :
    ∃ s : Finset A, #s ≤ Fintype.card J * k ∧ ∀ a, Spoils h x y a → a ∈ s := by
  classical
  have hh' : ∀ j, ∃ s : Finset A, #s ≤ k ∧
      ∀ a, x j ≠ y j → h a (x j) = h a (y j) → a ∈ s := by
    intro j
    by_cases e : x j = y j
    · exact ⟨∅, Nat.zero_le _, fun _ ne => (ne e).elim⟩
    obtain ⟨s, hs, hs'⟩ := hh (x j) (y j) e
    exact ⟨s, hs, fun a _ => hs' a⟩
  choose s hs hp using hh'
  refine ⟨univ.biUnion s, ?_, ?_⟩
  · exact (card_biUnion_le_card_mul univ s k (fun j _ => hs j)).trans_eq (by rw [card_univ])
  · rintro a ⟨j, hj, he⟩
    exact mem_biUnion.mpr ⟨j, mem_univ j, hp j a hj he⟩

abbrev Small (k : ℕ) := Fin (k * k + 1)
abbrev Large (k : ℕ) := {s : Finset (Small k) // #s ≤ k}

instance (k : ℕ) : Nonempty (Large k) := ⟨⟨∅, Nat.zero_le _⟩⟩

/-- Codes for a bipartite orientation. For two labels in increasing order, the
arc goes from the smaller to the larger iff the first colour belongs to the
second. Each side can beat an arbitrary set of at most k opposing colours. -/
theorem exists_palette (k : ℕ)
    (h₁ : Small k → Prop) (h₂ : Large k → Prop)
    (hsmall : ∃ s : Finset (Small k), #s ≤ k ∧ ∀ a, h₁ a → a ∈ s)
    (hlarge : ∃ t : Finset (Large k), #t ≤ k ∧ ∀ b, h₂ b → b ∈ t) :
    ∃ (a : Small k) (b : Large k),
      (∀ i, h₁ i → i ∈ b.1) ∧ (∀ j, h₂ j → a ∉ j.1) := by
  classical
  obtain ⟨s, hs, hf⟩ := hsmall
  obtain ⟨t, ht, hg⟩ := hlarge
  let U : Finset (Small k) := t.biUnion Subtype.val
  have hu : #U ≤ k * k :=
    (card_biUnion_le_card_mul t Subtype.val k (fun j _ => j.2)).trans (Nat.mul_le_mul_right k ht)
  have hx : ∃ a, a ∉ U := by
    by_contra! he
    have hcard := card_le_card (show (univ : Finset (Small k)) ⊆ U from fun i _ => he i)
    rw [card_univ, Fintype.card_fin] at hcard
    omega
  obtain ⟨a, ha⟩ := hx
  exact ⟨a, ⟨s,hs⟩, hf, fun j hj e => ha (mem_biUnion.mpr ⟨j,hg j hj,e⟩)⟩

end Six.Direction
