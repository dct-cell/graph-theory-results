module

public import LPTLCT.Upper.Physical.Tile

@[expose] public section

section

noncomputable section

namespace LargeTransversals.Upper.Physical

open Finset
open SimpleGraph

variable {V : Type} [DecidableEq V] {G : SimpleGraph V}

/-! # A quantitative upper bound on the independent cable system -/

variable {D Z J P : Finset V} {e : Ear G D} {h w : ℕ}
  {gate : Fin h → Fin 3 → V} {c ε : ℝ}

namespace Cables

variable (C : Cables G Z P gate w) (B : Anchors e Z gate)

def detours (inside : D ∪ e.verts ⊆ Z) : Rail.Detours e.interval (Fin h) 3 w where
  contact := B.contact
  inj := B.contacts_inj
  onPath i a := List.mem_toFinset.mp (B.back i a).hy
  outer := C.outer B
  off i := (C.outer_free B inside i).mono_right (e.I_sub.trans subset_union_right)
  apart _ _ ne := C.outer_apart B ne
  route := C.join B

include C B in
/-- The longest path promised by the ordered detour theorem remains in the
maximal missed block after attachment to the two old ends of the ear. -/
theorem bound [Fintype V] (rail : Rail.Three ε c)
    {x : V} (d : G.Walk x x) (cycle : d.IsCycle)
    (base : d.support.toFinset = D) (dj : D ⊆ J) (block : BlockOff G J P)
    (inside : D ∪ e.verts ⊆ Z) (away : Disjoint P Z) :
    c * (w : ℝ) * h ≤ (h : ℝ)^ε * circumference G J := by
  obtain ⟨q,simple,route,long⟩ :=
    rail e.interval_path (show Fintype.card (Fin h) ≤ h by simp) (C.detours B inside)
  rw [Fintype.card_fin] at long
  have parts : q.support.toFinset ⊆ e.I ∪ univ.biUnion (C.outer B) := route
  have private_off : Disjoint (univ.biUnion (C.outer B)) (D ∪ e.verts) := by
    apply Finset.disjoint_left.mpr
    intro v hv hd
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp hv
    exact Finset.disjoint_left.mp (C.outer_free B inside i) hi hd
  have private_clean : Disjoint (univ.biUnion (C.outer B)) P := by
    apply Finset.disjoint_left.mpr
    intro v hv hd
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp hv
    exact Finset.disjoint_left.mp (C.outer_clean B away i) hi hd
  have safe : Disjoint P e.verts := away.mono_right (subset_union_right.trans inside)
  have meet : q.support.toFinset ∩ e.verts ⊆ e.I := by
    intro v hv
    obtain ⟨h₁,h₂⟩ := mem_inter.mp hv
    exact (mem_union.mp (parts h₁)).resolve_right
      (fun h => Finset.disjoint_left.mp private_off h (mem_union_right _ h₂))
  have off : Disjoint q.support.toFinset D := Disjoint.mono_left parts
    (disjoint_union_left.mpr ⟨e.clear,private_off.mono_right subset_union_left⟩)
  have clean : Disjoint q.support.toFinset P := Disjoint.mono_left parts
    (disjoint_union_left.mpr ⟨safe.symm.mono_left e.I_sub,private_clean⟩)
  have upper := e.middle_bound d cycle base dj block safe simple meet off clean
  exact long.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast upper) (by positivity))

end Cables

end LargeTransversals.Upper.Physical

end

end
