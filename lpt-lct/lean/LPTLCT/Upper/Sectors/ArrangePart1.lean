module

public import LPTLCT.Upper.Sectors.HullPart1
public import LPTLCT.Upper.Wiring.Realization
public import LPTLCT.Upper.Wiring.Conclusion
public import Mathlib.Data.Finset.Sort

@[expose] public section

section

noncomputable section

/-!
# Upper and ancestral cuts before choosing a representative

Each gate or active gap has a closed interval containing both ends of
its eventual cut. Either orientation of a gap may therefore use its
own physical contacts. At a positive depth the free gate position is
immediately before its root on the original track.
-/

namespace LargeTransversals.Upper.Cube.Arrange

open Search Wiring Hull Finset

variable {j t R n : ℕ}

structure Top (t : ℕ) where
  has : Fin t → Bool
  gate : Bool → Fin t → Interval
  gap : Fin t → Interval
  gg : ∀ b i c k, b ≠ c ∨ i ≠ k → (gate b i).Apart (gate c k)
  gp : ∀ b i k, has k = true → (gate b i).Apart (gap k)
  pp : ∀ i k, has i = true → has k = true → i ≠ k → (gap i).Apart (gap k)

namespace Top

def obstacles (T : Top t) : Finset Interval :=
  (univ.image fun x : Bool × Fin t => T.gate x.1 x.2) ∪
    (univ.filter fun i => T.has i = true).image T.gap

def restrict (T : Top 3) (a : Fin t ↪ Fin 3) : Top t where
  has i := T.has (a i)
  gate b i := T.gate b (a i)
  gap i := T.gap (a i)
  gg b i c k h := T.gg b (a i) c (a k) (h.imp_right a.injective.ne)
  gp b i k := T.gp b (a i) (a k)
  pp i k hi hk neq := T.pp (a i) (a k) hi hk (a.injective.ne neq)

def box (T : Top t) (A : Family j R) (ix : Fin j → Bool → Fin t → Fin R) :
    Index j t → Interval
  | .gate b i => T.gate b i
  | .slot l b i => A.slots l b (ix l b i)
  | .gap i => T.gap i

/-- Actual endpoints of the top cuts for a positive-depth test. -/
structure Fits (T : Top t) (n : ℕ) (top : Bool → Fin t → ℕ) (g h : Fin t → ℕ) : Prop where
  gate : ∀ b i, 0 < top b i ∧ top b i ≤ n ∧
    (T.gate b i).lo ≤ top b i - 1 ∧ top b i ≤ (T.gate b i).hi
  gap : ∀ i, T.has i = true → g i < h i ∧ h i ≤ n ∧
    (T.gap i).lo ≤ g i ∧ h i ≤ (T.gap i).hi

end Top

def low (top : Bool → Fin t → ℕ) (g : Fin t → ℕ)
    (slotLo : Fin j → Bool → Fin t → ℕ) : Index j t → ℕ
  | .gate b i => if j = 0 then top b i else top b i - 1
  | .gap i => g i
  | .slot l b i => slotLo l b i

def high (top : Bool → Fin t → ℕ) (h : Fin t → ℕ)
    (slotHi : Fin j → Bool → Fin t → ℕ) : Index j t → ℕ
  | .gate b i => if j = 0 then top b i + 1 else top b i
  | .gap i => h i
  | .slot l b i => slotHi l b i

section
variable {top : Bool → Fin t → ℕ} {g : Fin t → ℕ} {s : Fin j → Bool → Fin t → ℕ}
  {i : Fin t} {b : Bool} {l : Fin j}

@[simp] theorem low_gate (hj : 0 < j) : low top g s (.gate b i) = top b i - 1 :=
  ite_eq_right hj.ne'

@[simp] theorem high_gate (hj : 0 < j) : high top g s (.gate b i) = top b i :=
  ite_eq_right hj.ne'

@[simp] theorem low_root {s : Fin 0 → Bool → Fin t → ℕ} :
    low top g s (.gate b i) = top b i := rfl

@[simp] theorem high_root {s : Fin 0 → Bool → Fin t → ℕ} :
    high top g s (.gate b i) = top b i + 1 := rfl

@[simp] theorem low_gap : low top g s (.gap i) = g i := rfl
@[simp] theorem high_gap : high top g s (.gap i) = g i := rfl
@[simp] theorem low_slot : low top g s (.slot l b i) = s l b i := rfl
@[simp] theorem high_slot : high top g s (.slot l b i) = s l b i := rfl

end

/-- A fixed order and fixed rank valid throughout every choice of
representatives in the indicated intervals. -/
structure Plan (A : Family j R) (T : Top t) where
  O : Order j t
  r : Rank t
  ix : Fin j → Bool → Fin t → Fin R
  π : Step j t
  depth : 0 < j
  size : t = 2 ∨ t = 3
  has : O.has = T.has
  order : O.line.Pairwise (fun x y => (T.box A ix x).Before (T.box A ix y))
  ranks : ∀ l : Fin j, l.val + 1 = j → ∀ m k, m < k →
    (A.rank (r.symm m).1 (ix l (r.symm m).1 (r.symm m).2)).Before
      (A.rank (r.symm k).1 (ix l (r.symm k).1 (r.symm k).2))

/-- A direct test or a test with independently reversible gaps. -/
structure PairPlan (A : Family j R) (T : Top t) extends Plan A T where
  f : Flips t
  circuit : Splice.Circuit (O.line.map (word O r π f))

/-- A two-target test with an independent assignment in each role. -/
structure TerminalPlan (A : Family j R) (T : Top 2) extends Plan A T where
  a : Assign
  all : ∀ i, O.has i = true
  circuit : Splice.Circuit (O.line.map (terminalWord j r π a))

end LargeTransversals.Upper.Cube.Arrange

end

end

section

noncomputable section

/-!
# Priorities of the formal cuts

The lower endpoint of a box gives a priority before the final cuts are
chosen. The whole span of each strip is kept clear, so all of its slots
are consecutive. For a terminal test the three larger boxes give the
corresponding assertion for gates and gaps.
-/

namespace LargeTransversals.Upper.Cube.Arrange

open Search Wiring Hull Finset

variable {j t R : ℕ} {A : Family j R} {T : Top t} {obs : Finset Interval}

theorem Top.mem_gate (T : Top t) (b : Bool) (i : Fin t) :
    T.gate b i ∈ T.obstacles :=
  mem_union_left _ (mem_image.mpr ⟨(b,i),mem_univ _,rfl⟩)

theorem Top.mem_gap (T : Top t) (i : Fin t) (hi : T.has i = true) :
    T.gap i ∈ T.obstacles :=
  mem_union_right _ (mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ i,hi⟩))

theorem Top.small (T : Top 3) : T.obstacles.card ≤ 11 := by
  have h := card_union_le (univ.image fun x : Bool × Fin 3 => T.gate x.1 x.2)
    ((univ.filter fun i => T.has i = true).image T.gap)
  apply h.trans
  apply (Nat.add_le_add card_image_le (card_image_le.trans (card_filter_le _ _))).trans
  simp

/-- Every top box is contained in one of the intervals avoided by all
parent strips. The intervals themselves may include unused positions. -/
structure Protected (T : Top t) (obs : Finset Interval) : Prop where
  gate : ∀ b i, ∃ o ∈ obs, o.Contains (T.gate b i)
  gap : ∀ i, T.has i = true → ∃ o ∈ obs, o.Contains (T.gap i)

theorem Top.protected (T : Top t) : Protected T T.obstacles :=
  ⟨fun b i => ⟨_,T.mem_gate b i,.refl _⟩,fun i hi => ⟨_,T.mem_gap i hi,.refl _⟩⟩

def priority (T : Top t) (A : Family j R) (ix : Fin j → Bool → Fin t → Fin R)
    (x : Index j t) := (T.box A ix x).lo

namespace Boxes

variable (p : Pick A obs) (pr : Protected T obs) (ht : t ≤ 3)

def ix (p : Pick A obs) (ht : t ≤ 3) (l : Fin j) (b : Bool) (i : Fin t) :=
  p.ix l b (Fin.castLE ht i)

theorem inside (l b i) :
    (p.span l b).Contains (T.box A (ix p ht) (.slot l b i)) :=
  p.contains _ _ _

theorem slot_order (l : Fin j) (b : Bool) (i k : Fin t) (h : i < k) :
    (T.box A (ix p ht) (.slot l b i)).Before (T.box A (ix p ht) (.slot l b k)) :=
  p.strict _ _ (show Fin.castLE ht i < Fin.castLE ht k from h)

include pr

theorem outside (l : Fin j) (b : Bool) (x : Index j t) (hx : x.active T.has)
    (other : ∀ i, x ≠ .slot l b i) :
    (T.box A (ix p ht) x).Apart (p.span l b) := by
  cases x with
  | gate c i =>
    obtain ⟨o,ho,sub⟩ := pr.gate c i
    exact (p.clear _ _ _ ho).symm.sub sub (.refl _)
  | gap i =>
    obtain ⟨o,ho,sub⟩ := pr.gap i hx
    exact (p.clear _ _ _ ho).symm.sub sub (.refl _)
  | slot m c i =>
    have h : m ≠ l ∨ c ≠ b := by
      by_cases e : m = l
      · subst m
        exact .inr (fun eq => other i (by rw [eq]))
      · exact .inl e
    exact (p.apart _ _ _ _ h).sub (p.contains _ _ _) (.refl _)

theorem slot_apart (l : Fin j) (b : Bool) (i : Fin t)
    (x : Index j t) (hx : x.active T.has) (ne : x ≠ .slot l b i) :
    (T.box A (ix p ht) x).Apart (T.box A (ix p ht) (.slot l b i)) := by
  by_cases same : ∃ k, x = .slot l b k
  · obtain ⟨k,rfl⟩ := same
    have kn : k ≠ i := fun e => ne (by rw [e])
    rcases lt_or_gt_of_ne kn with h | h
    · exact (slot_order p ht l b k i h).apart
    · exact (slot_order p ht l b i k h).apart.symm
  · exact (outside p pr ht l b x hx (fun k e => same ⟨k,e⟩)).sub (.refl _) (p.contains _ _ _)

theorem apart (x : Index j t) (hx : x.active T.has)
    (y : Index j t) (hy : y.active T.has) (ne : x ≠ y) :
    (T.box A (ix p ht) x).Apart (T.box A (ix p ht) y) := by
  cases y with
  | slot l b i => exact slot_apart p pr ht l b i x hx ne
  | gate c k =>
    cases x with
    | slot l b i => exact (slot_apart p pr ht l b i _ hy ne.symm).symm
    | gate b i =>
      apply T.gg
      by_cases h : b = c
      · exact .inr (fun e => ne (by rw [h,e]))
      · exact .inl h
    | gap i => exact (T.gp c k i hx).symm
  | gap k =>
    cases x with
    | slot l b i => exact (slot_apart p pr ht l b i _ hy ne.symm).symm
    | gate b i => exact T.gp b i k hy
    | gap i => exact T.pp i k hx hy (fun e => ne (by rw [e]))

theorem priorities : Priorities T.has (priority T A (ix p ht)) := by
  constructor
  · intro x hx y hy eq
    by_contra ne
    rcases apart p pr ht x hx y hy ne with h | h
    · exact h.lo.ne eq
    · exact h.lo.ne eq.symm
  · intro l b i k h
    exact (slot_order p ht l b i k h).lo
  · intro l b x hx ne
    rcases outside p pr ht l b x hx ne with h | h
    · exact .inl fun i => (h.sub (.refl _) (p.contains _ _ (Fin.castLE ht i))).lo
    · exact .inr fun i => (h.sub (p.contains _ _ (Fin.castLE ht i)) (.refl _)).lo

theorem order {O : Order j t} (has : O.has = T.has)
    (sorted : O.line.Pairwise (fun x y => priority T A (ix p ht) x < priority T A (ix p ht) y)) :
    O.line.Pairwise (fun x y => (T.box A (ix p ht) x).Before (T.box A (ix p ht) y)) := by
  apply sorted.imp_of_mem
  intro x y hx hy lt
  rw [O.mem,has] at hx hy
  have ne : x ≠ y := by rintro rfl; exact lt_irrefl _ lt
  rcases apart p pr ht x hx y hy ne with h | h
  · exact h
  · exact (lt_asymm lt h.lo).elim

end Boxes
end LargeTransversals.Upper.Cube.Arrange

end

end

section

noncomputable section

/-!
# Ranks on the short piece of the missed cycle

The rank is chosen from the disjoint intervals of possible coordinates,
independently of the assignments. This applies twice, to the three-slot
order and to the order using the first two slots of each strip.
-/

namespace LargeTransversals.Upper.Cube.Arrange
open Search Wiring Hull Finset

variable {j t R : ℕ} {A : Family j R} {obs : Finset Interval}

theorem rank_intervals (B : Bool × Fin t → Interval)
    (h : ∀ a b, a ≠ b → (B a).Apart (B b)) :
    ∃ r : Rank t, ∀ m k, m < k → (B (r.symm m)).Before (B (r.symm k)) := by
  let f (a : Bool × Fin t) := (B a).lo
  let s := univ.image f
  have inj : Function.Injective f := by
    intro x y eq
    by_contra ne
    rcases h _ _ ne with h | h
    · exact h.lo.ne eq
    · exact h.lo.ne eq.symm
  have card : s.card = 2*t := by
    rw [show s = univ.image f from rfl,card_image_of_injective _ inj,card_univ,
      Fintype.card_prod,Fintype.card_bool,Fintype.card_fin]
  let g (a : Bool × Fin t) : s := ⟨f a,mem_image_of_mem _ (mem_univ a)⟩
  let r : Rank t := Equiv.ofBijective (fun a => (s.orderIsoOfFin card).symm (g a))
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨fun _ _ eq => inj (congrArg Subtype.val ((s.orderIsoOfFin card).symm.injective eq)),
        by simp⟩)
  have order (a : Bool × Fin t) : (s.orderIsoOfFin card) (r a) = g a :=
    (s.orderIsoOfFin card).apply_symm_apply _
  refine ⟨r,?_⟩
  intro m k mk
  have lt := (s.orderIsoOfFin card).strictMono mk
  have eq (a : Fin (2*t)) : (s.orderIsoOfFin card) a = g (r.symm a) := by
    simpa only [Equiv.apply_symm_apply] using order (r.symm a)
  rw [eq m,eq k] at lt
  have left : (B (r.symm m)).lo < (B (r.symm k)).lo := lt
  rcases h _ _ (r.symm.injective.ne mk.ne) with ord | ord
  · exact ord
  · exact (lt_asymm left ord.lo).elim

def Ranked (A : Family j R) (ix : Fin j → Bool → Fin t → Fin R) (r : Rank t) : Prop :=
  ∀ l : Fin j, l.val + 1 = j → ∀ m k, m < k →
    (A.rank (r.symm m).1 (ix l (r.symm m).1 (r.symm m).2)).Before
      (A.rank (r.symm k).1 (ix l (r.symm k).1 (r.symm k).2))

theorem Boxes.rank (p : Pick A obs) (hj : 0 < j) (ht : t ≤ 3) :
    ∃ r : Rank t, Ranked A (Boxes.ix p ht) r := by
  let l : Fin j := ⟨j-1,by omega⟩
  have last : l.val + 1 = j := by dsimp [l]; omega
  let B (z : Bool × Fin t) := p.rank l z.1 (Fin.castLE ht z.2)
  have separate (x y : Bool × Fin t) (ne : x ≠ y) : (B x).Apart (B y) := by
    apply p.rank_apart l last
    by_cases he : x.1 = y.1
    · exact Or.inr (fun eq => ne (Prod.ext he (Fin.castLE_injective ht eq)))
    · exact Or.inl he
  obtain ⟨r,h⟩ := rank_intervals B separate
  refine ⟨r,?_⟩
  intro q hq
  have e : q = l := Fin.ext (by omega)
  subst q
  exact h

end LargeTransversals.Upper.Cube.Arrange

end

end

section

noncomputable section

/-!
# A choice of three or two pairs on a physical family of strips

The restriction maps the upper indices by the selected embedding.
Within every old strip it always keeps slots zero and one. The two
rank assignments are independently computed before the circuit test.
-/

namespace LargeTransversals.Upper.Cube.Arrange
open Search Wiring Hull

variable {j t R : ℕ} {A : Family j R}

theorem box_restrict (T : Top 3) (p : Pick A T.obstacles) (s : Fin 2 ↪ Fin 3)
    (x : Index j 2) :
    (T.restrict s).box A (Boxes.ix p (by decide : 2 ≤ 3)) x =
      T.box A (Boxes.ix p le_rfl) (Index.incl s x) := by
  cases x <;> rfl

theorem parity (T : Top 3) (hj : 0 < j) (p : Pick A T.obstacles) :
    ∃ t : ℕ, ∃ s : Fin t ↪ Fin 3, Nonempty (PairPlan A (T.restrict s)) := by
  obtain ⟨O,has,sorted⟩ := Wiring.arrange (Boxes.priorities p T.protected le_rfl)
  have ord := Boxes.order p T.protected le_rfl has sorted
  obtain ⟨r,hr⟩ := Boxes.rank p hj (le_rfl : 3 ≤ 3)
  obtain ⟨q,hq⟩ := Boxes.rank p hj (by decide : 2 ≤ 3)
  rcases Wiring.parity hj O r q with ⟨π,f,h⟩ | ⟨s,U,part,π,f,h⟩
  · refine ⟨3,Function.Embedding.refl _,⟨?_⟩⟩
    exact ⟨⟨O,r,Boxes.ix p le_rfl,π,hj,Or.inr rfl,has,ord,hr⟩,f,h⟩
  · refine ⟨2,s,⟨⟨⟨U,q,Boxes.ix p (by decide),π,hj,Or.inl rfl,?_,?_,hq⟩,f,h⟩⟩⟩
    · funext i
      rw [part.1 i,has]
      rfl
    · have sub := List.pairwise_map.mp (ord.sublist part.2)
      apply sub.imp
      intro x y hxy
      rw [box_restrict,box_restrict]
      exact hxy

end LargeTransversals.Upper.Cube.Arrange

end

end
