module

public import LPTLCT.Upper.Search.CountBound
public import Mathlib.Data.Finset.Lattice.Fold

@[expose] public section

noncomputable section

/-!
# Transporting the sectors to the comparison order

The comparison reads the previous generation forwards. Reflecting all
coordinates therefore also reverses the order of the sector indices.
The maximum used for this reflection is taken only on the label set.
-/

namespace LargeTransversals.Upper.Search.Form.Sectors

open Finset Inherit

variable {T Y : Finset ℕ} {P Q : ℕ → Finset ℕ} {n : ℕ} {rev : Bool}

def restrict (s : Sectors T P) (sub : Y ⊆ T) (shrink : ∀ y ∈ Y, Q y ⊆ P y) :
    Sectors Y Q where
  idx := s.idx
  forward := s.forward
  mono := fun _ hx _ hy h => s.mono (sub hx) (sub hy) h
  same x hx y hy eq p hp := s.same x (sub hx) y (sub hy) eq p (shrink y hy hp)
  across x hx y hy lt p hp q hq := s.across x (sub hx) y (sub hy) lt
    p (shrink x hx hp) q (shrink y hy hq)

def turnPool (P : ℕ → Finset ℕ) (rev : Bool) (n x : ℕ) : Finset ℕ :=
  (P (Pattern.flip rev n x)).image (Pattern.flip rev n)

theorem reflect (s : Sectors T P) (inside : ∀ y ∈ T, y ≤ n)
    (within : ∀ y ∈ T, ∀ p ∈ P y, p ≤ n)
    (sub : Y ⊆ T.image (Pattern.flip true n)) :
    Nonempty (Sectors Y (turnPool P true n)) := by
  let H := T.sup s.idx
  have loc (x) (hx : x ∈ Y) : n-x ∈ T ∧ x ≤ n := by
    obtain ⟨y,hy,rfl⟩ := mem_image.mp (sub hx)
    exact ⟨by simpa only [Pattern.flip,ite_true,Nat.sub_sub_self (inside y hy)] using hy,
      Nat.sub_le _ _⟩
  have top (x) (hx : x ∈ Y) : s.idx (n-x) ≤ H := le_sup (f := s.idx) (loc x hx).1
  let code := fun x => H - s.idx (n-x)
  refine ⟨⟨code,!s.forward,?_,?_,?_⟩⟩
  · intro x hx y hy hxy
    exact Nat.sub_le_sub_left (s.mono (loc y hy).1 (loc x hx).1
      (Nat.sub_le_sub_left hxy n)) H
  · intro x hx y hy eq p hp
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hp
    have eq' : s.idx (n-x) = s.idx (n-y) := by
      have := top x hx
      have := top y hy
      unfold code at eq
      omega
    have xx := (loc x hx).2
    have uu := within _ (loc y hy).1 u hu
    have e := s.same _ (loc x hx).1 _ (loc y hy).1 eq' u hu
    cases flag : s.forward <;> simp [Pattern.flip,flag] at e ⊢ <;> omega
  · intro x hx y hy lt p hp q hq
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hp
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hq
    have lt' : s.idx (n-y) < s.idx (n-x) := by unfold code at lt; omega
    have xx := (loc x hx).2
    have yy := (loc y hy).2
    have uu := within _ (loc x hx).1 u hu
    have vv := within _ (loc y hy).1 v hv
    have e := s.across _ (loc y hy).1 _ (loc x hx).1 lt' v hv u hu
    change x < n-v ∧ n-u < y ∧ n-u < n-v
    omega

theorem orient (s : Sectors T P) (inside : ∀ y ∈ T, y ≤ n)
    (within : ∀ y ∈ T, ∀ p ∈ P y, p ≤ n)
    (sub : Y ⊆ T.image (Pattern.flip rev n)) :
    Nonempty (Sectors Y (turnPool P rev n)) := by
  cases rev
  · have sub' : Y ⊆ T := by
      change Y ⊆ T.image id at sub
      rwa [image_id] at sub
    refine ⟨s.restrict sub' ?_⟩
    intro y _
    change (P y).image id ⊆ P y
    rw [image_id]
  · exact s.reflect inside within sub

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} {D : Finset V}
    {σ cap : ℕ} {base t : Track G D σ} {A : Frame base} {C : Grow.Config t}
    {S : Supply base A C.D cap}

/-- The field required by Count.Supplied. The set of currently retained
labels may be any subset of the flipped gate set. -/
theorem supplied (s : Sectors T S.parents)
    (inside : ∀ y ∈ T, y ≤ base.p.length)
    (within : ∀ p ∈ S.pool, p ≤ base.p.length)
    (reading : t = if rev then base.reverse else base)
    (sub : C.labels ⊆ T.image (Pattern.flip rev base.p.length)) :
    Nonempty (Sectors (Count.Active C false) (Count.Previous.ofSupply S rev).parents) := by
  have loc : Count.Active C false ⊆ T.image (Pattern.flip (!rev) base.p.length) := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    obtain ⟨y,hy,rfl⟩ := mem_image.mp (sub hi)
    refine mem_image.mpr ⟨y,hy,?_⟩
    rw [Count.align_length reading]
    cases rev <;> simp [Shape.view,Pattern.flip,Nat.sub_sub_self (inside y hy)]
  exact s.orient inside (fun y _ p hp => within p (S.options y hp)) loc

end LargeTransversals.Upper.Search.Form.Sectors

end
