module

public import LPTLCT.Upper.Search.ForbidContact

@[expose] public section

noncomputable section

/-!
# Delimiting all possible parent cuts in a three-gate comparison

For the fixed gate retain the twenty preselected parents. For the moving
gate take one specified parent. Record their band coordinates and their
older footprints, then map the coordinates into the current orientation.
The resulting set can be chosen before the earlier witness is requested.
-/

namespace LargeTransversals.Upper.Search.Forbid.Arena

open SimpleGraph Finset Inherit Pattern

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} {P D : Finset V}
    {σ : ℕ} {t : Track G P σ} (c : Arena t D) (history : ℕ → Finset ℕ)
    (U : Finset ℕ) (a z : ℕ)

/-- The two fixed young cuts are specified by their leading positions
in the current orientation. The parent sets use original coordinates. -/
def limitsFor (u : ℕ) : Finset ℕ :=
  insert a (insert z ((insert u U).biUnion fun p =>
    ((c.S.band p).cuts ∪ history p).image c.pos))

theorem limitsFor_size {M j : ℕ} (depth : j ≤ M)
    (small : ∀ x ∈ c.prev.roots, (history x).card ≤ footprintBound M j)
    (sub : U ⊆ c.S.pool) (few : U.card = 20) (u : ℕ) (hu : u ∈ c.S.pool) :
    (c.limitsFor history U a z u).card ≤ maxFixed M := by
  let f := fun p => ((c.S.band p).cuts ∪ history p).image c.pos
  have each (p : ℕ) (hp : p ∈ insert u U) : (f p).card ≤ 3 + footprintBound M j := by
    have mem : p ∈ c.S.pool := (insert_subset_iff.mpr ⟨hu,sub⟩) hp
    exact card_image_le.trans ((card_union_le _ _).trans
      (Nat.add_le_add (c.S.band p).cuts_le (small p (c.S.sampled mem))))
  have previous : footprintBound M j ≤ ∑ i ∈ range (M+1), footprintBound M i :=
    Finset.single_le_sum (f := footprintBound M) (fun _ _ => Nat.zero_le _)
      (mem_range.mpr (Nat.lt_succ_of_le depth))
  have count : (insert u U).card ≤ 21 := (card_insert_le u U).trans (by omega)
  have all : ((insert u U).biUnion f).card ≤ 21 * (3 + footprintBound M j) :=
    (card_biUnion_le_card_mul _ f _ each).trans (Nat.mul_le_mul_right _ count)
  have first := card_insert_le z ((insert u U).biUnion f)
  have last := card_insert_le a (insert z ((insert u U).biUnion f))
  change (insert a (insert z ((insert u U).biUnion f))).card ≤ _
  unfold maxFixed
  omega

theorem limitsFor_delimited {d : ℕ} {L : List Direct.Gap} {cs : List Splice.Cut}
    {uses : List Gate} {pos : Fin 2 → ℕ} {E : Finset V}
    {selected : Finset Band} {u v : ℕ}
    (pack : c.Packet d L cs uses pos E)
    (pair : ∀ w ∈ uses, w.parent = u ∨ w.parent = v)
    (hv : v ∈ U)
    (sites : Selected t c.prev E (univ.biUnion fun i => history (pos i)) selected) :
    Delimited (c.walls (c.bands selected uses)) c.line.p.length
      (c.limitsFor history U a z u) := by
  have chosen (w : Gate) (hw : w ∈ uses) : w.parent ∈ insert u U :=
    mem_insert.mpr ((pair _ hw).imp_right fun e : w.parent = v => e.symm ▸ hv)
  apply (c.buffer sites pack.jobs).delimited
  intro band hb x hx
  apply mem_insert_of_mem
  apply mem_insert_of_mem
  apply mem_biUnion.mpr
  rcases mem_union.mp hb with old | parent
  · obtain ⟨i,_,hi⟩ := mem_biUnion.mp (sites.coordinates band old hx)
    obtain ⟨w,hw,eq⟩ := pack.source i
    exact ⟨pos i,eq.symm ▸ chosen w hw,mem_image_of_mem _ (mem_union_right _ hi)⟩
  · obtain ⟨w,hw,rfl⟩ := mem_image.mp parent
    exact ⟨w.parent,chosen _ (List.mem_toFinset.mp hw),
      mem_image_of_mem _ (mem_union_left _ hx)⟩

end LargeTransversals.Upper.Search.Forbid.Arena

end
