module

public import LPTLCT.Upper.Quantitative.Scale
public import LPTLCT.Upper.Parallel.HullPart1

@[expose] public section

section

noncomputable section

/-! # Several partitions of the same family of gates -/

namespace LargeTransversals.Upper.Poly
open Finset Search Cube.Hull

/-- The number of panel indices stays fixed through all generations. -/
opaque census (k : ℕ) : {m : ℕ // m = logK k ^ 40} := ⟨_,rfl⟩
def panels (k : ℕ) := (census k).val

theorem panels_eq (k : ℕ) : panels k = logK k ^ 40 := (census k).property

theorem panels_pos (k : ℕ) : 0 < panels k := by
  rw [panels_eq]
  exact Nat.pow_pos (Nat.succ_pos _)

abbrev Index (k : ℕ) := Fin (panels k)

structure Panel (j : ℕ) where
  group : ℕ → ℕ
  zone : ℕ → Fin j → Interval

abbrev Atlas (k j : ℕ) := Index k → Panel j

variable {k j : ℕ}

namespace Panel

variable (A : Panel j)

def Active (g : ℕ) := ∀ l r, l ≠ r → (A.zone g l).Apart (A.zone g r)

def Compatible (g h : ℕ) :=
  A.Active g ∧ A.Active h ∧ ∀ l r, (A.zone g l).Apart (A.zone h r)

def Good (u v : ℕ) := A.Compatible (A.group u) (A.group v)

def Covers (u z : ℕ) := ∃ l, (A.zone (A.group u) l).Has z

theorem Compatible.symm {A : Panel j} {g h : ℕ} (ok : A.Compatible g h) :
    A.Compatible h g := ⟨ok.2.1,ok.1,fun l r => (ok.2.2 r l).symm⟩

theorem Compatible.ne {A : Panel j} {g h : ℕ} (ok : A.Compatible g h) (hj : 0 < j) :
    g ≠ h := by
  rintro rfl
  let b : Fin j := ⟨0,hj⟩
  have t := ok.2.2 b b
  rcases t with t|t <;> exact (A.zone g b).le.not_gt t

end Panel

namespace Atlas

def size (A : Atlas k j) (Y : Finset ℕ) :=
  ∑ w, (Y.image (A w).group).card

def errors (k : ℕ) (f : Index k → Prop) : ℕ := by
  classical
  exact (univ.filter f).card

def tol (k : ℕ) := ((logK k:ℝ)^8)⁻¹
def pointFee (k j : ℕ) : ℝ := 100*j*tol k
def pairFee (k j : ℕ) : ℝ := 1000*(j:ℝ)^2*tol k

structure Regular (A : Atlas k j) (Y : Finset ℕ) (N : ℕ) : Prop where
  point : ∀ x ∈ Y, ∀ p ≤ N,
    (errors k (fun w => (A w).Covers x p) : ℝ) ≤ (panels k:ℝ) * pointFee k j
  single : ∀ x ∈ Y,
    (errors k (fun w => ¬(A w).Active ((A w).group x)) : ℝ) ≤ (panels k:ℝ) * pairFee k j
  pair : ∀ x ∈ Y, ∀ y ∈ Y, x ≠ y →
    (errors k (fun w => ¬(A w).Good x y) : ℝ) ≤ (panels k:ℝ) * pairFee k j

structure Plenty (A : Atlas k j) (Y : Finset ℕ) : Prop where
  many : ∀ x ∈ Y, 8*errors k (fun w => ¬(A w).Active ((A w).group x)) ≤ panels k
  pairs : ∀ x ∈ Y, ∀ y ∈ Y, x ≠ y →
    8*errors k (fun w => ¬(A w).Good x y) ≤ panels k

end Atlas
end LargeTransversals.Upper.Poly

end

end

section

noncomputable section

/-!
# Zones and free assignments through one panel

A raw group records whole ancestor intervals. When the group is used in
a test, the actual columns at any address use only the band of the
selected parent. Their tight spans stay inside that group's zone.
The pair of groups in a test must be compatible in this one panel.
-/

namespace LargeTransversals.Upper.Poly

open Finset Search Inherit Cube.Hull

variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : Set (Finset V)} {X : Finset V} {a : ArmParams}
    {z : Arms G F X 0 a} {M cap j : ℕ} {fr next : Frame z.t}

/-- The zone covers the physical band of every actual option, including
all options at a pointed-to older group. Its endpoints need not coincide
with marked positions. -/
def Zoned (A : Panel j) (L : Ladder z M cap j fr A.group) : Prop :=
  ∀ g l i, ∀ p ∈ L.options l g i, (A.zone g l).Contains (Interval.band ((L.layer l).band p))

theorem Panel.Compatible.distant {A : Panel j} {g : Bool → ℕ}
    (ok : A.Compatible (g false) (g true)) :
    Poly.Hull.Distant (fun l b => A.zone (g b) l) := by
  intro l b m c ne
  cases b <;> cases c
  · exact ok.1 _ _ (ne.resolve_right (not_not.mpr rfl))
  · exact ok.2.2 _ _
  · exact (ok.2.2 _ _).symm
  · exact ok.2.1 _ _ (ne.resolve_right (not_not.mpr rfl))

namespace Zoned

theorem zero (A : Panel 0) (L : Ladder z M cap 0 fr A.group) : Zoned A L :=
  fun _ l => l.elim0

variable {A : Panel j} {L : Ladder z M cap j fr A.group} (h : Zoned A L)

include h

/-- Extension keeps the entire chain of the older raw group. -/
theorem extend (A' : Panel (j+1))
    (S : Layer z.t z.d.support.toFinset M z.d.length cap (decide (j = 0))
      fr next A.group A'.group)
    (top : ∀ y ∈ next.roots, ∀ i a,
      (A'.zone (A'.group y) 0).Contains (Interval.band (S.band (S.option y i a))))
    (tail : ∀ g l, A'.zone g (Fin.succ l) = A.zone (S.prior g) l) :
    Zoned A' (L.extend S) := by
  intro g l i p hp
  cases l using Fin.cases with
  | zero =>
    rw [L.extend_options_zero] at hp
    obtain ⟨y,hy,hsel⟩ := mem_biUnion.mp hp
    obtain ⟨old,rfl⟩ := mem_filter.mp hy
    obtain ⟨a,_,rfl⟩ := mem_image.mp hsel
    rw [L.extend_band_zero]
    exact top _ old i a
  | succ l =>
    rw [L.extend_options_succ] at hp
    rw [tail,L.extend_band_succ]
    exact h _ _ _ _ hp

/-- The bank for a nonempty group has real extremities. -/
theorem slots {g : ℕ} (ne : (L.fiber 0 g).Nonempty) (l : Fin j) (i : Fin (slotCount M)) :
    (A.zone g l).Contains (Poly.Hull.Bank.slots L g l i) := by
  obtain ⟨p,hp,ep⟩ := Poly.Hull.Bank.lo L ne l i
  obtain ⟨q,hq,eq⟩ := Poly.Hull.Bank.hi L ne l i
  rw [Interval.Contains,ep,eq]
  exact ⟨(h _ _ _ _ hp).1, (h _ _ _ _ hq).2⟩

theorem pick_local (hj : 0 < j) (g : Bool → ℕ) (Y : Bool → Finset ℕ)
    (sub : ∀ b, Y b ⊆ L.fiber 0 (g b)) (ne : ∀ b, (Y b).Nonempty)
    (ok : A.Compatible (g false) (g true)) (O : Finset Interval)
    (few : O.card ≤ 11) (thin : Thin (Family.polyLocal L hj g Y sub ne) O) :
    Nonempty (Pick (Family.polyLocal L hj g Y sub ne) O) := by
  refine Poly.Hull.pick (by unfold slotCount; decide) _ _ few thin
    (fun l b => A.zone (g b) l) (Panel.Compatible.distant ok) ?_
  intro l b i
  exact (h.slots ((ne b).mono (sub b)) l i).trans
    (Family.poly_local_inside L hj g Y sub ne l b i)

theorem pick (hj : 0 < j) {g : Bool → ℕ} {Y : Bool → Finset ℕ}
    (ok : A.Compatible (g false) (g true))
    (sub : ∀ b, Y b ⊆ L.fiber 0 (g b)) (ne : ∀ b, (Y b).Nonempty)
    {O : Finset Interval} (few : O.card ≤ 11)
    (thin : Thin (Family.polyLocal L hj g Y sub ne) O) :
    Nonempty (Pick (Family.polyLocal L hj g Y sub ne) O) :=
  h.pick_local hj g Y sub ne ok O few thin

theorem pick_bank (hj : 0 < j) (g : Bool → ℕ) (ne : ∀ b, (L.fiber 0 (g b)).Nonempty)
    (ok : A.Compatible (g false) (g true)) (O : Finset Interval)
    (few : O.card ≤ 11) (thin : Thin (Family.polyBank L hj g ne) O) :
    Nonempty (Pick (Family.polyBank L hj g ne) O) :=
  Poly.Hull.pick (by unfold slotCount; decide) _ _ few thin (fun l b => A.zone (g b) l)
    (Panel.Compatible.distant ok) (fun l b i => h.slots (ne b) l i)

end Zoned

end LargeTransversals.Upper.Poly

end

end
