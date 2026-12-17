module

public import LPTLCT.Upper.Search.Split
public import LPTLCT.Upper.Search.FormGrowth

@[expose] public section

section

/-! # From separated linear coordinates to a cyclic layout -/

namespace LargeTransversals.Upper.Search.Split

open Finset Form Pattern

/-- Physical positions occurring in a comparison matrix. -/
def coords (x : Matrix) : Finset ℕ :=
  univ.biUnion fun i => univ.image (x i)

@[simp] theorem mem_coords {v : ℕ} {x : Matrix} :
    v ∈ coords x ↔ ∃ i a, x i a = v := by
  simp [coords]

theorem entry (x : Matrix) (i : Fin 4) (a : Fin 2) : x i a ∈ coords x :=
  mem_coords.mpr ⟨i, a, rfl⟩

theorem coords_nonempty (x : Matrix) : (coords x).Nonempty :=
  ⟨_, entry x 0 0⟩

theorem coords_sub {x : Matrix} {S : Finset ℕ} (h : ∀ i a, x i a ∈ S) :
    coords x ⊆ S := by
  rintro v hv
  obtain ⟨i, a, rfl⟩ := mem_coords.mp hv
  exact h i a

/-- Open the circle at the first base. -/
structure Turned (initial : Bool) (N : ℕ) (y p t : Matrix) where
  l : Pattern.Layout
  q : ℕ
  cut : q ≤ N
  kind : l = .initial ↔ initial = true
  arranged : l.Arranged (rotate N q y) (rotate N q p) (rotate N q t)
  base : rotate N q y = y
  parent : ∀ i a j b, rotate N q p i a < rotate N q p j b ↔ p i a < p j b
  contact : ∀ i a j b, rotate N q t i a < rotate N q t j b ↔ t i a < t j b

end LargeTransversals.Upper.Search.Split

end

section

/-!
# Opening the circle at a first coordinate

Rotation of a whole separated set adds the same constant to all its
positions. In particular, the orientation of each receiver gap in the
order table agrees with its orientation on the original track.
-/

namespace LargeTransversals.Upper.Search.Split

open Finset Form

variable {N q : ℕ} {X Y A : Finset ℕ}

theorem Apart.of_image {f : ℕ → ℕ} (h : Apart X (Y.image f))
    (hm : Monotone f) (hf : ∀ x ∈ X, f x = x) : Apart X Y := by
  rcases h with h | h
  · left
    intro x hx y hy
    exact lt_of_not_ge (fun hyx =>
      (h x hx (f y) (mem_image_of_mem f hy)).not_ge ((hm hyx).trans_eq (hf x hx)))
  · right
    intro y hy x hx
    exact lt_of_not_ge (fun hxy =>
      (h (f y) (mem_image_of_mem f hy) x hx).not_ge ((hf x hx).symm.trans_le (hm hxy)))

def TurnBefore (N q : ℕ) (X Y : Finset ℕ) : Prop :=
  ∀ x ∈ X, ∀ y ∈ Y, turn N q x < turn N q y

def Stable (N q : ℕ) (S : Finset ℕ) : Prop :=
  ∀ u ∈ S, ∀ v ∈ S, turn N q u < turn N q v ↔ u < v

private theorem shift {S : Finset ℕ} (hq : q ∈ X) (hm : ∀ x ∈ X, q ≤ x)
    (hN : ∀ x ∈ X, x < N) (h : Apart X S) :
    TurnBefore N q X S ∧ ∃ c : ℕ, (c = 0 ∨ c = N) ∧ ∀ s ∈ S, turn N q s = c + s := by
  rcases h with h | h
  · have hs (s) (hs : s ∈ S) : turn N q s = 0 + s := by
      simp [turn, not_lt_of_ge (h _ hq _ hs).le]
    refine ⟨?_, 0, Or.inl rfl, hs⟩
    intro x hx s hmem
    rw [hs s hmem, Nat.zero_add]
    unfold turn
    rw [ite_eq_right (not_lt_of_ge (hm x hx))]
    exact h x hx s hmem
  · have hs (s) (hs : s ∈ S) : turn N q s = N + s := ite_eq_left (h s hs q hq)
    refine ⟨?_, N, Or.inr rfl, hs⟩
    intro x hx s hmem
    rw [hs s hmem]
    unfold turn
    rw [ite_eq_right (not_lt_of_ge (hm x hx))]
    exact (hN x hx).trans_le (Nat.le_add_right _ _)

private theorem stable_of_shift {c : ℕ} {S : Finset ℕ}
    (h : ∀ s ∈ S, turn N q s = c + s) : Stable N q S := by
  intro x hx y hy
  rw [h x hx, h y hy, Nat.add_lt_add_iff_left]

theorem rotateTwo (hne : X.Nonempty) (hx : ∀ x ∈ X, x < N) (h : Apart X Y) :
    ∃ q ≤ N, (∀ x ∈ X, q ≤ x) ∧ TurnBefore N q X Y ∧ Stable N q Y := by
  let q := X.min' hne
  have hq : q ∈ X := min'_mem _ _
  have hm : ∀ x ∈ X, q ≤ x := fun _ h => min'_le _ _ h
  obtain ⟨h₁, _, _, hs⟩ := shift hq hm hx h
  exact ⟨q, (hx _ hq).le, hm, h₁, stable_of_shift hs⟩

end LargeTransversals.Upper.Search.Split

end

section

/-! ## Rotation places the bases before both receivers -/

namespace LargeTransversals.Upper.Search.Split

open Finset Form Pattern

variable {y p t : Matrix} {N q : ℕ} {z : Scene} {X : Finset ℕ} {M : Edges} {d μ : ℕ}

private theorem rotate_of_fixed (h : ∀ x ∈ coords y, q ≤ x) : rotate N q y = y := by
  funext i a
  exact ite_eq_right (not_lt_of_ge (h _ (entry y i a)))

private theorem Stable.cmp (h : Stable N q (coords t)) :
    ∀ i a j b, rotate N q t i a < rotate N q t j b ↔ t i a < t j b :=
  fun i a j b => h _ (entry t i a) _ (entry t j b)

private theorem Stable.cols (h : Stable N q (coords t)) (ht : ColsOrdered t) :
    ColsOrdered (rotate N q t) :=
  fun a b hab i j => (h.cmp i a j b).mpr (ht a b hab i j)

private theorem TurnBefore.matrices (h : TurnBefore N q (coords y) (coords t)) :
    Pattern.Before (rotate N q y) (rotate N q t) :=
  fun i a j b => h _ (entry y i a) _ (entry t j b)

private theorem hit_range (h : Distinct z X M d μ) (hhit : ∀ i a, (y i a,t i a) ∈ M) :
    (coords y ⊆ X) ∧ (∀ v ∈ coords t, v < 2^d) := by
  refine ⟨coords_sub fun i a => h.send _ (hhit i a), ?_⟩
  intro v hv
  obtain ⟨i, a, rfl⟩ := mem_coords.mp hv
  exact h.reach _ (hhit i a)

/-- The initial two-interval order. -/
theorem turnInitial (h : Distinct z X M d μ)
    (hy : RowsOrdered y) (ht : ColsOrdered t)
    (hhit : ∀ i a, (y i a,t i a) ∈ M)
    (hsep : Apart (coords y) ((coords t).image z.block)) :
    Nonempty (Turned true (2^d) y y t) := by
  have hx := (hit_range h hhit).1
  obtain ⟨q, hq, hm, hbefore, hc⟩ := rotateTwo (coords_nonempty y)
    (fun x hx' => h.range x (hx hx'))
    (hsep.of_image h.ordered fun x hx' => h.fixed x (hx hx'))
  have he := rotate_of_fixed (N := 2^d) hm
  refine ⟨⟨.initial, q, hq, by simp, ⟨?_, hc.cols ht, hbefore.matrices⟩,
    he, ?_, hc.cmp⟩⟩
  · rw [he]
    exact hy
  · rw [he]
    exact fun _ _ _ _ => Iff.rfl

end LargeTransversals.Upper.Search.Split

end
