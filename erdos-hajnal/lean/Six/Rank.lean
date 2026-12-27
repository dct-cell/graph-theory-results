module

public import Six.Base
import Mathlib.Tactic.Linarith

@[expose] public section
open Finset

namespace Six
variable {Ω : Type} [DecidableEq Ω]
namespace Rank
variable (f : Rank Ω) {A B C : Finset Ω}

theorem nonneg (A : Finset Ω) : 0 ≤ f A :=
  f.empty ▸ f.mono (empty_subset A)

theorem subadd (A B : Finset Ω) : f (A ∪ B) ≤ f A + f B :=
  le_trans (le_add_of_nonneg_right (f.nonneg (A ∩ B))) (f.submod A B)

theorem cond_nonneg (A B : Finset Ω) : 0 ≤ f.cond A B :=
  sub_nonneg.mpr (f.mono subset_union_left)

theorem cond_mono (h : A ⊆ B) (C : Finset Ω) : f.cond A C ≤ f.cond B C :=
  sub_le_sub (f.mono (union_subset subset_union_left (h.trans subset_union_right))) le_rfl

theorem cond_anti (h : A ⊆ B) (C : Finset Ω) : f.cond C B ≤ f.cond C A := by
  have h₁ : f A ≤ f ((A ∪ C) ∩ B) :=
    f.mono (subset_inter subset_union_left h)
  have h₂ := f.submod (A ∪ C) B
  have h₃ : f (B ∪ C) ≤ f (A ∪ C ∪ B) :=
    f.mono (union_subset subset_union_right (subset_union_right.trans subset_union_left))
  unfold cond
  linarith

theorem cond_le (A B : Finset Ω) : f.cond A B ≤ f A := by
  unfold cond
  linarith [f.subadd B A]

theorem cond_le_card (A B : Finset Ω) : f.cond A B ≤ A.card :=
  (f.cond_le A B).trans (f.le_card A)

theorem cond_sdiff (A B : Finset Ω) : f.cond (A \ B) B = f.cond A B := by
  unfold cond
  congr 2
  ext x
  simp only [mem_union, mem_sdiff]
  tauto

theorem cond_le_sdiff (A B : Finset Ω) : f.cond A B ≤ (A \ B).card := by
  rw [← f.cond_sdiff]
  exact f.cond_le_card _ _

theorem cond_of_subset (h : A ⊆ B) : f.cond B A = f B - f A := by
  rw [cond, union_eq_right.mpr h]

theorem chain (A B C : Finset Ω) :
    f.cond (A ∪ B) C = f.cond A C + f.cond B (C ∪ A) := by
  unfold cond
  rw [union_assoc]
  linarith

theorem cond_subadd (A B C : Finset Ω) :
    f.cond (A ∪ B) C ≤ f.cond A C + f.cond B C := by
  rw [f.chain]
  exact add_le_add_right (f.cond_anti subset_union_left B) _

end Rank

theorem Good.lower {f : Rank Ω} {level : Finset (Finset Ω)} {η : ℝ} {Z : Finset Ω}
    (g : Good f level η Z) (U : Finset Ω) :
    η * ((U \ Z).card : ℝ) ≤ f.cond U Z := by
  rw [← f.cond_sdiff]
  exact g.ent _ sdiff_disjoint

end Six
