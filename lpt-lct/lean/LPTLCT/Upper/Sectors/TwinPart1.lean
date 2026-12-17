module

public import LPTLCT.Upper.Sectors.Slot
public import LPTLCT.Upper.Sectors.Ladder

@[expose] public section

section

noncomputable section

/-! # Intervals for two roles and two ordered target gaps -/

namespace LargeTransversals.Upper.Cube.Twin

open Hull Finset

/-- All possible representatives of a given address must lie in the
same small interval. The three outer intervals need only be disjoint. -/
structure Top where
  c : Bool → Fin 2 → Interval
  q : Fin 2 → Interval
  C : Bool → Interval
  Q : Interval
  c_lt : ∀ b, (c b 0).Before (c b 1)
  q_lt : (q 0).Before (q 1)
  c_sub : ∀ b i, (C b).Contains (c b i)
  q_sub : ∀ i, Q.Contains (q i)
  apart : (C false).Apart (C true)
  apartQ : ∀ b, (C b).Apart Q

namespace Top

variable (A : Top)

def obstacles : Finset Interval := {A.C false, A.C true, A.Q}

theorem count : A.obstacles.card ≤ 11 :=
  (card_le_three (a := A.C false) (b := A.C true) (c := A.Q)).trans (by decide)

theorem mem_gate (b : Bool) : A.C b ∈ A.obstacles := by
  cases b <;> simp [obstacles]

theorem mem_gap : A.Q ∈ A.obstacles := by simp [obstacles]

theorem c_apart (b d : Bool) (i j : Fin 2) (h : b ≠ d ∨ i ≠ j) :
    (A.c b i).Apart (A.c d j) := by
  by_cases he : b = d
  · subst d
    have hn : i ≠ j := h.resolve_left (not_not.mpr rfl)
    rcases lt_or_gt_of_ne hn with hlt | hgt
    · have h₁ : i = 0 := by omega
      have h₂ : j = 1 := by omega
      rw [h₁,h₂]
      exact (A.c_lt b).apart
    · have h₁ : i = 1 := by omega
      have h₂ : j = 0 := by omega
      rw [h₁,h₂]
      exact (A.c_lt b).apart.symm
  · have ap : (A.C b).Apart (A.C d) := by
      cases b <;> cases d
      · exact (he rfl).elim
      · exact A.apart
      · exact A.apart.symm
      · exact (he rfl).elim
    exact ap.sub (A.c_sub b i) (A.c_sub d j)

theorem cq_apart (b : Bool) (i j : Fin 2) :
    (A.c b i).Apart (A.q j) := (A.apartQ b).sub (A.c_sub b i) (A.q_sub j)

end Top

variable {E : Terminal.Table} {group target : ℕ → ℕ} {c w : ℕ}
    {X : ℕ → Fin c → ℕ} {T : ℕ → ℕ → Fin w → ℕ}

/-- The gate intervals include the whole physical starting interval.
The two target intervals are the precise gaps to be removed. -/
structure Fit (A : Top) (Z : Slot.Twin E group target X T) (left : ℕ → ℕ) : Prop where
  gate : ∀ u b i, (A.c b i).Has (Z.gate u b i)
  start : ∀ u b i, (A.c b i).Has (left (Z.gate u b i))
  strict : ∀ u b i, left (Z.gate u b i) < Z.gate u b i
  lo : ∀ v : Fin 2, (A.q v).lo = Z.landing (decide (v = 1)) false
  hi : ∀ v : Fin 2, (A.q v).hi = Z.landing (decide (v = 1)) true

end LargeTransversals.Upper.Cube.Twin

end

end

section

noncomputable section

/-!
# A simultaneous envelope for all four gate choices

The search uses the physical interval from the left end of the current
window to its gate. Its left end is one of the coordinates in the tuple.
Consequently it can be compared to either target before the assignment
of the two gates at each role has been made.
-/

namespace LargeTransversals.Upper.Cube.Twin

open Hull Finset Terminal

abbrev width (M : ℕ) : ℕ := M * slotCount M + M * slotCount M + 1

def emptyTargets (_ _ : ℕ) : Fin 0 → ℕ := Fin.elim0

/-- The position of an ordinary contact relative to its own whole band
applies to either landing at the same target. -/
structure Geometry (E : Table) (target left : ℕ → ℕ) : Prop where
  order : Monotone target
  strict : ∀ y ∈ labels E, left y < y
  separate : ∀ y ∈ labels E, ∀ z ∈ labels E, y < z → y < left z
  gap : ∀ y x, (y,x) ∈ E → ∀ a b, target a = target x → target b = target x →
    y < a ∨ b < left y

/-- A tuple records the left end in addition to the base coordinate
included automatically by the paired-list signature. -/
def startTuple {c : ℕ} (X : ℕ → Fin c → ℕ) (left : ℕ → ℕ) : Prop :=
  ∃ p, ∀ y, X y p = left y

variable {E : Table} {group target left : ℕ → ℕ} {c w : ℕ}
    {X : ℕ → Fin c → ℕ} {T : ℕ → ℕ → Fin w → ℕ}

namespace Geometry

variable (g : Geometry E target left) (Z : Slot.Twin E group target X T)

theorem label (u b : Bool) (i : Fin 2) : Z.gate u b i ∈ labels E :=
  mem_image.mpr ⟨_, Z.hit u b i, rfl⟩

theorem point (u b : Bool) : Z.landing u b ∈ points E :=
  mem_image.mpr ⟨_, Z.hit u b 0, rfl⟩

/-- Union of two candidate bands at the same place, filled to an interval. -/
def box (b : Bool) (i : Fin 2) : Interval where
  lo := min (left (Z.gate false b i)) (left (Z.gate true b i))
  hi := max (Z.gate false b i) (Z.gate true b i)
  le := (min_le_left _ _).trans ((g.strict _ (label Z false b i)).le.trans (le_max_left _ _))

theorem box_lo (b : Bool) (i : Fin 2) (u : Bool) :
    (g.box Z b i).lo ≤ left (Z.gate u b i) := by
  cases u
  · exact min_le_left _ _
  · exact min_le_right _ _

theorem box_hi (b : Bool) (i : Fin 2) (u : Bool) : Z.gate u b i ≤ (g.box Z b i).hi := by
  cases u
  · exact le_max_left _ _
  · exact le_max_right _ _

theorem box_before {b b' : Bool} {i i' : Fin 2}
    (h : ∀ u v, Z.gate u b i < Z.gate v b' i') :
    (g.box Z b i).Before (g.box Z b' i') := by
  have hl (u v : Bool) : Z.gate u b i < left (Z.gate v b' i') :=
    g.separate _ (label Z u b i) _ (label Z v b' i') (h _ _)
  exact max_lt (lt_min (hl false false) (hl false true)) (lt_min (hl true false) (hl true true))

theorem box_order (b : Bool) : (g.box Z b 0).Before (g.box Z b 1) :=
  g.box_before Z (fun u v => Z.gate_lt u v b)

/-- Span of both places in one role. -/
def strip (b : Bool) : Interval :=
  ⟨(g.box Z b 0).lo, (g.box Z b 1).hi, (g.box_order Z b).lo.le.trans (g.box Z b 1).le⟩

theorem strip_sub (b : Bool) (i : Fin 2) : (g.strip Z b).Contains (g.box Z b i) := by
  rcases show i = 0 ∨ i = 1 by omega with rfl | rfl
  · exact ⟨le_rfl, (g.box_order Z b).hi.le⟩
  · exact ⟨(g.box_order Z b).lo.le, le_rfl⟩

theorem strips : (g.strip Z false).Apart (g.strip Z true) := by
  rcases Z.separate with h | h
  · exact Or.inl (g.box_before Z (b := false) (b' := true) (i := 1) (i' := 0)
      (fun u v => h u v _ _))
  · exact Or.inr (g.box_before Z (b := true) (b' := false) (i := 1) (i' := 0)
      (fun u v => h v u _ _))

def gapAt (v : Fin 2) : Interval :=
  ⟨Z.landing (decide (v = 1)) false, Z.landing (decide (v = 1)) true, (Z.landing_lt _).le⟩

def span : Interval :=
  ⟨Z.landing false false, Z.landing true true,
    ((Z.landing_lt false).trans ((Z.landing_before g.order).trans (Z.landing_lt true))).le⟩

theorem gaps_sub (v : Fin 2) : (g.span Z).Contains (gapAt Z v) := by
  rcases show v = 0 ∨ v = 1 by omega with rfl | rfl
  · exact ⟨le_rfl, ((Z.landing_before g.order).trans (Z.landing_lt true)).le⟩
  · exact ⟨((Z.landing_lt false).trans (Z.landing_before g.order)).le,le_rfl⟩

theorem strip_span (tuple : startTuple X left) (b : Bool) :
    (g.strip Z b).Apart (g.span Z) := by
  have test := g.gap _ _ (Z.hit false b 0) (Z.landing false false) (Z.landing false true)
    ((Z.landing_target false false).trans (Z.landing_target false b).symm)
    ((Z.landing_target false true).trans (Z.landing_target false b).symm)
  rcases test with h | h
  · have hl (u : Bool) : Z.gate u b 1 < Z.landing false false := by
      have e := Z.to_landing u false b false 1 0
      simp only [Slot.Twin.coordinate_zero] at e
      exact (Slot.mark_lt e).mpr h
    exact Or.inl (max_lt (hl false) (hl true))
  · obtain ⟨p,hp⟩ := tuple
    have hl (u : Bool) : Z.landing true true < left (Z.gate u b 0) := by
      have e := Z.to_landing u true b true 0 p.succ
      simp only [Slot.Twin.coordinate_succ,hp] at e
      exact (Slot.mark_gt e).mpr h
    exact Or.inr (lt_min (hl false) (hl true))

def top (tuple : startTuple X left) : Top where
  c := g.box Z
  q := gapAt Z
  C := g.strip Z
  Q := g.span Z
  c_lt := g.box_order Z
  q_lt := Z.landing_before g.order
  c_sub := g.strip_sub Z
  q_sub := g.gaps_sub Z
  apart := g.strips Z
  apartQ := g.strip_span Z tuple

theorem fit (tuple : startTuple X left) : Fit (g.top Z tuple) Z left where
  gate u b i :=
    ⟨(g.box_lo Z b i u).trans (g.strict _ (label Z u b i)).le, g.box_hi Z b i u⟩
  start u b i :=
    ⟨g.box_lo Z b i u,(g.strict _ (label Z u b i)).le.trans (g.box_hi Z b i u)⟩
  strict u b i := g.strict _ (label Z u b i)
  lo _ := rfl
  hi _ := rfl

end Geometry
end LargeTransversals.Upper.Cube.Twin

end

end
