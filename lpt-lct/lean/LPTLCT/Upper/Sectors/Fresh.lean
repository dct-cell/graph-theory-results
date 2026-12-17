module

public import LPTLCT.Upper.Sectors.FreshPart1

@[expose] public section

noncomputable section

/-!
# Simultaneous selection of the surviving physical labels

Besides charging the outgoing contacts, prune by the volume of the
entire recorded area. Each area includes the extended start, all slots
and all its recorded exterior vertices. The retained cell may be smaller.
-/

namespace LargeTransversals.Upper.Cube.Fresh.Run
open Finset SimpleGraph Search Grow

variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V} {P : Finset V}
    {σ : ℕ} {t : Track G P σ} {q : Joint.Data t} {front : Finset V} {F : Set (Finset V)}
    {keep Z loss volume : ℕ} (r : Run q front)

theorem prune_generic (fam : Intersecting F) (W Y : Finset ℕ) (sub : Y ⊆ labels q)
    (occ : 6 * r.A.occupied.card ≤ (Z + 1) * Y.card)
    (cost : 6 * (∑ y ∈ Y, (r.cut W y).card) ≤ (loss + 1) * Y.card)
    (vol : 6 * Fintype.card V ≤ (volume + 1) * Y.card)
    (rows : 2 * keep + 2 ≤ Y.card) :
    ∃ K ⊆ Y, keep ≤ K.card ∧ (∀ y ∈ K, (r.A.occ (t.p.length-y)).card ≤ Z) ∧
      (∀ y ∈ K, (r.cut W y).card ≤ loss) ∧ (∀ y ∈ K, (r.area y).card ≤ volume) ∧
      (∀ y ∈ K, ∀ U ∈ F, ¬ U ⊆ r.cell y) := by
  classical
  let R := Y.filter fun y => Z < (r.A.occ (t.p.length-y)).card
  let H := Y.filter fun y => loss < (r.cut W y).card
  let M := Y.filter fun y => volume < (r.area y).card
  let E := Y.filter fun y => ∃ U ∈ F, U ⊆ r.cell y
  have smallR : 6 * R.card ≤ Y.card :=
    Count.sixth ((Nat.mul_le_mul_left 6 (r.occupancy sub)).trans occ)
  have smallH : 6 * H.card ≤ Y.card := Count.sixth cost
  have smallM : 6 * M.card ≤ Y.card :=
    Count.sixth ((Nat.mul_le_mul_left 6 (r.area_sum sub)).trans vol)
  have smallE : E.card ≤ 1 := by
    refine card_le_one.mpr ?_
    intro i hi j hj
    obtain ⟨iy,U,hU,hUi⟩ := mem_filter.mp hi
    obtain ⟨jy,W,hW,hWj⟩ := mem_filter.mp hj
    by_contra ne
    exact fam U hU W hW ((r.apart (sub iy) (sub jy) ne).mono
      (hUi.trans (r.cell_area i)) (hWj.trans (r.cell_area j)))
  let X := R ∪ H ∪ M ∪ E
  let K := Y \ X
  have enough : keep ≤ K.card := by
    have total : X.card ≤ R.card + H.card + M.card + E.card :=
      (card_union_le _ _).trans (Nat.add_le_add_right
        ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _)) _)
    have cover : Y.card ≤ K.card + X.card := card_le_card_sdiff_add_card
    omega
  refine ⟨K,sdiff_subset,enough,?_,?_,?_,?_⟩
  · intro i hi
    obtain ⟨a,b⟩ := mem_sdiff.mp hi
    exact le_of_not_gt fun bad => b (mem_union_left _ (mem_union_left _
      (mem_union_left _ (mem_filter.mpr ⟨a,bad⟩))))
  · intro i hi
    obtain ⟨a,b⟩ := mem_sdiff.mp hi
    exact le_of_not_gt fun bad => b (mem_union_left _ (mem_union_left _
      (mem_union_right _ (mem_filter.mpr ⟨a,bad⟩))))
  · intro i hi
    obtain ⟨a,b⟩ := mem_sdiff.mp hi
    exact le_of_not_gt fun bad => b (mem_union_left _
      (mem_union_right _ (mem_filter.mpr ⟨a,bad⟩)))
  · intro i hi U hU inc
    obtain ⟨a,b⟩ := mem_sdiff.mp hi
    exact b (mem_union_right _ (mem_filter.mpr ⟨a,U,hU,inc⟩))

theorem prune (fam : Intersecting F) (W Y : Finset ℕ) (sub : Y ⊆ labels q)
    (occ : 6 * lists q front (Fintype.card V) ≤ (Z + 1) * Y.card)
    (cost : 6 * (∑ y ∈ Y, (r.cut W y).card) ≤ (loss + 1) * Y.card)
    (vol : 6 * Fintype.card V ≤ (volume + 1) * Y.card)
    (rows : 2 * keep + 2 ≤ Y.card) :
    ∃ K ⊆ Y, keep ≤ K.card ∧ (∀ y ∈ K, (r.A.occ (t.p.length-y)).card ≤ Z) ∧
      (∀ y ∈ K, (r.cut W y).card ≤ loss) ∧ (∀ y ∈ K, (r.area y).card ≤ volume) ∧
      (∀ y ∈ K, ∀ U ∈ F, ¬ U ⊆ r.cell y) :=
  r.prune_generic fam W Y sub
    ((Nat.mul_le_mul_left 6 ((occupied_slots r.A).trans r.slots)).trans occ) cost vol rows

theorem prune_private (fam : Intersecting F) (W Y : Finset ℕ) (sub : Y ⊆ labels q)
    (occ : 6 * occupation q ≤ (Z + 1) * Y.card)
    (cost : 6 * (∑ y ∈ Y, (r.cut W y).card) ≤ (loss + 1) * Y.card)
    (vol : 6 * Fintype.card V ≤ (volume + 1) * Y.card)
    (rows : 2 * keep + 2 ≤ Y.card) :
    ∃ K ⊆ Y, keep ≤ K.card ∧ (∀ y ∈ K, (r.A.occ (t.p.length-y)).card ≤ Z) ∧
      (∀ y ∈ K, (r.cut W y).card ≤ loss) ∧ (∀ y ∈ K, (r.area y).card ≤ volume) ∧
      (∀ y ∈ K, ∀ U ∈ F, ¬ U ⊆ r.cell y) :=
  r.prune_generic fam W Y sub ((Nat.mul_le_mul_left 6 r.occupied).trans occ) cost vol rows

/-- The old solution interface expects search coordinates throughout.
Retain the selected rows and their actual cut sets under reflection. -/
def solution (rts : Count.Rates) (slots : q.fixed.card ≤ rts.singles) (factor : 1 ≤ rts.factor)
    (W K : Finset ℕ) (sparse : Terminal.Keeps r.E (target q) W)
    (sub : K ⊆ labels q) (rows : keep ≤ K.card)
    (cost : ∀ y ∈ K, (r.cut W y).card ≤ loss)
    (vol : ∀ y ∈ K, (r.area y).card ≤ volume)
    (leave : ∀ y ∈ K, ∀ U ∈ F, ¬ U ⊆ r.cell y) :
    Count.Solution r.A F rts keep loss volume where
  time := r.d
  lower := r.lower
  upper := r.dd
  pool := r.pool W
  contacts := r.pool_contact W
  sparse X hX := by
    refine (r.pool_sparse sparse X hX).trans (Nat.add_le_add slots ?_)
    exact (Nat.le_add_left _ _).trans (Nat.le_mul_of_pos_right _ factor)
  dormant x hx i := r.pool_outside hx i
  keep := K.image (t.p.length - ·)
  active := by rw [r.active]; exact (reversed_sub r.valid sub).trans (kept_sub q)
  enough := by rw [card_image_of_injOn (reverse_inj r.valid sub)]; exact rows
  cut := Count.cut r.A r.d (r.pool W)
  small i hi := by
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hi
    exact (h_le_card _ _ _).trans (cost y hy)
  size i hi := by
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hi
    exact (card_le_card (r.cell_area y)).trans (vol y hy)
  exclusions _ _ := Count.ban_subset _ _ _ _
  issue i hi := Count.issued r.done.toRecorded
    (r.active.symm ▸ kept_sub q (reversed_sub r.valid sub hi))
  free i _ := r.free W i
  border i hi _ hu _ hv := r.border W (kept_sub q (reversed_sub r.valid sub hi)) hu hv
  leave i hi := by
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hi
    exact leave y hy

end LargeTransversals.Upper.Cube.Fresh.Run

end
