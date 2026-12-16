module

public import LPTLCT.Upper.Search.GrowSafe

@[expose] public section

section

noncomputable section

/-!
# Private clearance in search coordinates

The obstacle charge uses each label's own extrema. Other labels' ranges
are not added to the private list.
-/

namespace LargeTransversals.Upper.Search.Clear

open Finset SimpleGraph Grow
variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} {P : Finset V} {σ : ℕ}
variable {t : Track G P σ} {C : Config t} {i x y z s : ℕ}
variable {S : ℕ → Finset ℕ}

theorem fiber_points (A : State C) (hi : i ∈ C.labels) (s : ℕ) :
    fiber A.points C.slot i s = A.tags i s := by
  ext u
  simp only [mem_fiber, State.mem_points, hi, true_and, State.mem_tags]

theorem pairs_slots (A : State C) : pairs A.points C.slot = A.slots := by
  ext ⟨u,b⟩
  rw [mem_pairs, State.mem_slots]
  constructor
  · rintro ⟨v,h,e⟩
    obtain ⟨a,c⟩ := State.mem_points.mp h
    exact ⟨a,v,State.mem_tags.mpr ⟨c,e⟩⟩
  · rintro ⟨a,v,h⟩
    obtain ⟨c,e⟩ := State.mem_tags.mp h
    exact ⟨v,State.mem_points.mpr ⟨a,c⟩,e⟩

theorem pairs_occupied (A : State C) : pairs A.points C.block = A.occupied := by
  ext ⟨u,b⟩
  rw [mem_pairs, State.mem_occupied, State.mem_occ]
  constructor
  · rintro ⟨v,h,e⟩
    obtain ⟨a,c⟩ := State.mem_points.mp h
    exact ⟨a,v,c,e⟩
  · rintro ⟨a,v,c,e⟩
    exact ⟨v,State.mem_points.mpr ⟨a,c⟩,e⟩

theorem mem_extend_points (A : State C) (hi : i ∈ C.labels) :
    x ∈ extend A.points C.slot S i ↔ x ∈ S i ∨
      ∃ s, (A.tags i s).Nonempty ∧
        (x = Clock.low (A.tags i s) ∨ x = Clock.high (A.tags i s)) := by
  simp only [mem_extend, fiber_points A hi]

theorem notMem_extend_points {A : State C} (hi : i ∈ C.labels) (hs : x ∉ S i)
    (miss : ∀ s, ¬ Clock.InRange (A.tags i s) x) : x ∉ extend A.points C.slot S i := by
  rw [mem_extend_points A hi]
  rintro (h | ⟨b,hb,e | e⟩)
  · exact hs h
  · apply miss b
    rw [e, Clock.low, dite_eq_left hb]
    exact Clock.inRange_of_mem (min'_mem _ _)
  · apply miss b
    rw [e, Clock.high, dite_eq_left hb]
    exact Clock.inRange_of_mem (max'_mem _ _)

/-- Between contacts of a label, its own range could enter only via a tip. -/
theorem gap_misses_range {A : State C} (hi : i ∈ C.labels)
    (dis : Disjoint (Icc x z) (extend A.points C.slot S i))
    (miss : ¬ Clock.InRange (A.tags i s) x) (xy : x ≤ y) (yz : y ≤ z) :
    ¬ Clock.InRange (A.tags i s) y := by
  rintro ⟨l,hl,r,hr,ly,yr⟩
  let h : (A.tags i s).Nonempty := ⟨l,hl⟩
  have xl : x < (A.tags i s).min' h := by
    by_contra! le
    exact miss ⟨_,min'_mem _ h,_,hr,le,xy.trans yr⟩
  exact disjoint_left.mp dis
    (mem_Icc.mpr ⟨xl.le, (min'_le _ _ hl).trans (ly.trans yz)⟩)
    ((mem_extend_points A hi).mpr (Or.inr ⟨s,h,Or.inl (by rw [Clock.low, dite_eq_left h])⟩))

end LargeTransversals.Upper.Search.Clear

end

end

section

noncomputable section

/-!
# Private clearance estimates for the whole-region search

The private cost counts label-obstacle incidences. A global cut is
charged only once, even when many labels reach the surrounding block.
-/

namespace LargeTransversals.Upper.Search.Clear
open Finset

variable {Q : Points} {block slot : ℕ → ℕ} {cuts : Finset ℕ} {S : ℕ → Finset ℕ} {n : ℕ}

/-- The number of occupied label-slot pairs, including retired labels. -/
theorem slots_le (conv : Convex block n)
    (bd : ∀ e ∈ Q, e.2 ≤ n ∧ e.2 ∉ S e.1)
    (uniq : ∀ i j x, (i,x) ∈ Q → (j,x) ∈ Q → i = j)
    (split : Cuts Q block slot cuts) (free : NoTriple Q block S) :
    (pairs Q slot).card ≤ (pairs Q block).card + cuts.card +
      8 * ((pairs Q block).card + cost Q S) * (Nat.log 2 (n+1) + 1) := by
  obtain ⟨R,sub,eq,rep⟩ := representatives Q slot
  have bound : ∀ e ∈ R, e.2 ≤ n ∧ e.2 ∉ S e.1 := fun e h => bd e (sub h)
  obtain ⟨B,hB,int⟩ := exceptions block bound
  have le := (free.subset sub).separate conv bound
    (fun _ _ _ a b => uniq _ _ _ (sub a) (sub b)) rep (split.subset sub) B int
  have pair := card_le_card (pairs_mono sub block)
  have cost_le := cost_mono sub S
  rw [← eq]
  calc
    R.card ≤ (R \ B).card + B.card := card_le_card_sdiff_add_card
    _ ≤ (pairs R block).card + cuts.card + 2*B.card := by omega
    _ ≤ (pairs Q block).card + cuts.card +
        2 * (4 * ((pairs Q block).card + cost Q S) * (Nat.log 2 (n+1) + 1)) := by
      exact Nat.add_le_add (Nat.add_le_add_right pair _)
        (Nat.mul_le_mul_left _ (hB.trans (Nat.mul_le_mul_right _
          (Nat.mul_le_mul_left _ (Nat.add_le_add pair cost_le)))))
    _ = _ := by ring

/-- Private contacts that are not covered by common terminal positions.
The obstacles for this estimate can include the tips of the label's ranges. -/
theorem contacts_le (conv : Convex block n)
    (bd : ∀ e ∈ Q, e.2 ≤ n ∧ e.2 ∉ S e.1) (free : NoDouble Q block S) :
    Q.card ≤ (Q.image Prod.snd).card +
      4 * ((pairs Q block).card + cost Q S) * (Nat.log 2 (n+1) + 1) := by
  obtain ⟨B,hB,int⟩ := exceptions block bd
  have sub : (Q \ B).card ≤ (Q.image Prod.snd).card := by
    apply card_le_card_of_injOn Prod.snd
    · exact fun _ h => mem_image_of_mem Prod.snd (mem_sdiff.mp h).1
    · rintro ⟨i,x⟩ hi ⟨j,y⟩ hj e
      change x = y at e
      subst y
      obtain ⟨a,b⟩ := mem_sdiff.mp hi
      obtain ⟨c,d⟩ := mem_sdiff.mp hj
      exact Prod.ext (free.unique conv bd a c (int _ _ a b) (int _ _ c d)) rfl
  exact card_le_card_sdiff_add_card.trans (Nat.add_le_add sub hB)

end LargeTransversals.Upper.Search.Clear

end

end
