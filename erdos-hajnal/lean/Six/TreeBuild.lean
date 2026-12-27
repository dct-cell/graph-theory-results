module

public import Six.Tree
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! The canonical forest on a finite interval, cut into equal contiguous blocks. -/

namespace Six
open Finset

namespace TreeBuild

variable {N n w i : ℕ}

private def cell (N w i : ℕ) : Finset (Fin N) :=
  univ.filter (fun x => x.val / w = i)

private def cells (N n w : ℕ) : Pattern (Fin N) :=
  (range n).image (cell N w)

private lemma mem_cell {x : Fin N} : x ∈ cell N w i ↔ x.val / w = i := by
  simp only [cell, mem_filter, mem_univ, true_and]

private lemma cell_card (hN : N = n * w) (hw : 0 < w) (hi : i < n) :
    (cell N w i).card = w := by
  have h : (cell N w i).card = (range w).card := by
    apply card_bij (fun x _ => x.val % w)
    · intro x _
      exact mem_range.mpr (Nat.mod_lt _ hw)
    · intro x hx y hy he
      have heq : x.val / w = y.val / w := (mem_cell.mp hx).trans (mem_cell.mp hy).symm
      apply Fin.ext
      calc
        x.val = x.val % w + w*(x.val/w) := (Nat.mod_add_div ..).symm
        _ = y.val % w + w*(y.val/w) := by rw [he,heq]
        _ = y.val := Nat.mod_add_div ..
    · intro z hz
      have hzw := mem_range.mp hz
      have hn : z + w*i < N := by
        calc
          _ < w + w*i := Nat.add_lt_add_right hzw _
          _ = (i+1)*w := by rw [Nat.succ_mul, Nat.mul_comm i w, Nat.add_comm]
          _ ≤ n*w := Nat.mul_le_mul_right _ hi
          _ = N := hN.symm
      refine ⟨⟨z+w*i,hn⟩, mem_cell.mpr ?_, ?_⟩
      · change (z + w*i)/w = i
        rw [Nat.add_mul_div_left _ _ hw, Nat.div_eq_of_lt hzw, Nat.zero_add]
      · exact (Nat.add_mul_mod_self_left z w i).trans (Nat.mod_eq_of_lt hzw)
  exact h.trans (card_range _)

private lemma cells_layer (hN : N = n * w) (hw : 0 < w) : Layer (cells N n w) n w := by
  constructor
  · unfold cells
    rw [card_image_of_injOn, card_range]
    intro i hi j _ he
    have hc := cell_card hN hw (mem_range.mp hi)
    obtain ⟨x,hx⟩ := card_pos.mp (hc.symm ▸ hw : 0 < (cell N w i).card)
    have hy := hx
    rw [he] at hy
    exact (mem_cell.mp hx).symm.trans (mem_cell.mp hy)
  · intro u hu
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hu
    exact cell_card hN hw (mem_range.mp hi)
  · exact hw
  · intro u hu v hv hne
    obtain ⟨i,_,rfl⟩ := mem_image.mp hu
    obtain ⟨j,_,rfl⟩ := mem_image.mp hv
    rw [disjoint_left]
    intro x hx hy
    exact hne (congrArg (cell N w) ((mem_cell.mp hx).symm.trans (mem_cell.mp hy)))
  · apply eq_univ_of_forall
    intro x
    have hx : x.val / w < n := (Nat.div_lt_iff_lt_mul hw).mpr (hN ▸ x.isLt)
    exact mem_biUnion.mpr ⟨_,mem_image_of_mem _ (mem_range.mpr hx),mem_cell.mpr rfl⟩

private lemma splits_of_parent {Ω : Type} [DecidableEq Ω] [Fintype Ω]
    {P C : Pattern Ω} {m n w b W : ℕ}
    (lp : Layer P m W) (lc : Layer C n w) (hs : W = w*b)
    (parent : ∀ v ∈ C, ∃ u ∈ P, v ⊆ u) : Splits P C b := by
  have part (u) (hu : u ∈ P) : (kids C u).biUnion id = u := by
    ext x
    constructor
    · intro hx
      obtain ⟨v,hv,h⟩ := mem_biUnion.mp hx
      exact (mem_filter.mp hv).2 h
    · intro hx
      have h : x ∈ C.biUnion id := by rw [lc.cover]; exact mem_univ _
      obtain ⟨v,hv,hxv⟩ := mem_biUnion.mp h
      obtain ⟨t,ht,hvt⟩ := parent v hv
      have hut : u = t := by
        by_contra hne
        exact (disjoint_left.mp (lp.disj _ hu _ ht hne)) hx (hvt hxv)
      subst t
      exact mem_biUnion.mpr ⟨v,mem_filter.mpr ⟨hv,hvt⟩,hxv⟩
  refine ⟨part,?_,parent⟩
  intro u hu
  have hd : (kids C u : Set (Finset Ω)).PairwiseDisjoint id := by
    intro x hx y hy hne
    exact lc.disj _ (mem_filter.mp hx).1 _ (mem_filter.mp hy).1 hne
  apply Nat.mul_right_cancel lc.pos
  calc
    _ = ∑ _x ∈ kids C u, w := (sum_const_nat (m := w) (fun _ _ => rfl)).symm
    _ = ∑ x ∈ kids C u, (id x).card :=
      sum_congr rfl (fun x hx => (lc.width x (mem_filter.mp hx).1).symm)
    _ = ((kids C u).biUnion id).card := (card_biUnion hd).symm
    _ = _ := by rw [part u hu, lp.width _ hu, hs, Nat.mul_comm]

private lemma cell_parent {b W n' : ℕ} (hW : W = w*b) (hn : n' = n*b) (hb : 0 < b) :
    ∀ v ∈ cells N n' w, ∃ u ∈ cells N n W, v ⊆ u := by
  intro v hv
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hv
  have h : i / b < n := by
    rw [Nat.div_lt_iff_lt_mul hb, ← hn]
    exact mem_range.mp hi
  refine ⟨_, mem_image_of_mem (cell N W) (mem_range.mpr h), ?_⟩
  intro x hx
  rw [mem_cell, hW, ← Nat.div_div_eq_div_mul, mem_cell.mp hx]

private lemma size_eq (d R j : ℕ) (hj : j ≤ R) : num d R = num d j * wt d R j := by
  unfold num wt
  rw [← Nat.pow_add, Nat.add_sub_of_le (Nat.pow_le_pow_right (by decide : 0 < 20) hj)]

private lemma split_size (d j : ℕ) : num d (j+1) = num d j * (num d j)^19 := by
  unfold num
  rw [← Nat.pow_mul, ← Nat.pow_add, Nat.pow_succ]
  congr 1
  omega

private lemma split_width (d R j : ℕ) (hj : j < R) :
    wt d R j = wt d R (j+1) * (num d j)^19 := by
  unfold wt num
  rw [← Nat.pow_mul, ← Nat.pow_add]
  have h := Nat.pow_le_pow_right (by decide : 0 < 20) (show j+1 ≤ R from hj)
  rw [Nat.pow_succ] at h ⊢
  congr 1
  omega

end TreeBuild

open TreeBuild in
/-- The required equal-width layers exist on the canonical interval of leaves. -/
public theorem exists_tree (d R : ℕ) (hd : 1 ≤ d) :
    Nonempty (Tree (Fin (num d R)) d R) := by
  have h (j : ℕ) (hj : j ≤ R) :
      Layer (cells (num d R) (num d j) (wt d R j)) (num d j) (wt d R j) :=
    cells_layer (size_eq d R j hj) (Nat.pow_pos hd)
  refine ⟨⟨fun j => cells (num d R) (num d j) (wt d R j), h, ?_⟩⟩
  intro j hj
  exact splits_of_parent (h j hj.le) (h _ hj) (split_width d R j hj)
    (cell_parent (split_width d R j hj) (split_size d j) (Nat.pow_pos (Nat.pow_pos hd)))

end Six
