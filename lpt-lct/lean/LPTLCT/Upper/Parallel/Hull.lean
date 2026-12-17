module

public import LPTLCT.Upper.Parallel.Panels

@[expose] public section

noncomputable section

/-!
# Restricting a fixed group to an actual batch

The common terminal code records the endpoints of the full groups.
A smaller interval need no longer have those endpoints, but every
obstacle that missed the larger span still misses the restriction.
Even the actual selected indices can be kept if the representative
labels are subsequently restricted.
-/

namespace LargeTransversals.Upper

open Finset Search Inherit Cube.Hull

variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : Set (Finset V)} {X : Finset V} {a : ArmParams}
    {z : Arms G F X 0 a} {M cap j : ℕ} {fr : Frame z.t} {group : ℕ → ℕ}
    {g : Bool → ℕ} {Y : Bool → Finset ℕ} {hj : 0 < j} {O : Finset Interval}

namespace Cube.Hull

variable {L : Poly.Ladder z M cap j fr group} {full : ∀ b, (L.fiber 0 (g b)).Nonempty}
    (sub : ∀ b, Y b ⊆ L.fiber 0 (g b)) (ne : ∀ b, (Y b).Nonempty)

theorem Family.poly_rank_inside (b : Bool) (i : Fin (Poly.slotCount M)) :
    ((Family.polyBank L hj g full).rank b i).Contains
      ((Family.polyLocal L hj g Y sub ne).rank b i) := by
  let l := lastLevel hj
  let f := fun p => Interval.point ((L.frame j).rank p)
  have non := L.local_nonempty l (ne b) i
  change Interval.Contains _ (Interval.hull (L.localOptions l (Y b) i) f)
  obtain ⟨p,hp,ep⟩ := Interval.hull_lo non f
  obtain ⟨q,hq,eq⟩ := Interval.hull_hi non f
  rw [Interval.Contains,ep,eq]
  exact ⟨(Family.poly_rank_cover L hj g full (last_bottom hj) (L.local_sub l (sub b) i hp)).1,
    (Family.poly_rank_cover L hj g full (last_bottom hj) (L.local_sub l (sub b) i hq)).2⟩

theorem Thin.poly_local (thin : Thin (Family.polyBank L hj g full) O) :
    Thin (Family.polyLocal L hj g Y sub ne) O := by
  intro l b o ho i k ik
  exact (thin l b o ho i k ik).imp
    (fun h => h.sub (Family.poly_local_inside L hj g Y sub ne l b i) (.refl _))
    (fun h => h.sub (Family.poly_local_inside L hj g Y sub ne l b k) (.refl _))

/-- The selected triples and their enclosing intervals stay fixed when
passing to the restricted options of the two actual batches. -/
def Pick.poly_local (p : Pick (Family.polyBank L hj g full) O) :
    Pick (Family.polyLocal L hj g Y sub ne) O where
  ix := p.ix
  span := p.span
  increasing := p.increasing
  holds l b i := (p.holds l b i).trans (Family.poly_local_inside L hj g Y sub ne l b _)
  apart := p.apart
  clear := p.clear
  bottom l hl b i c k diff := (p.bottom l hl b i c k diff).sub
    (Family.poly_rank_inside sub ne b _) (Family.poly_rank_inside sub ne c _)

end Cube.Hull

namespace Poly

theorem Zoned.pick_of_bank {A : Panel j} {L : Ladder z M cap j fr A.group}
    (h : Zoned A L) (hj : 0 < j) {g : Bool → ℕ} {Y : Bool → Finset ℕ}
    (ok : A.Compatible (g false) (g true))
    (sub : ∀ b, Y b ⊆ L.fiber 0 (g b)) (ne : ∀ b, (Y b).Nonempty)
    {O : Finset Interval} (few : O.card ≤ 11)
    {full : ∀ b, (L.fiber 0 (g b)).Nonempty}
    (thin : Thin (Family.polyBank L hj g full) O) :
    Nonempty (Pick (Family.polyLocal L hj g Y sub ne) O) := by
  obtain ⟨p⟩ := h.pick_bank hj g full ok O few thin
  exact ⟨p.poly_local sub ne⟩

end Poly

end LargeTransversals.Upper

end
