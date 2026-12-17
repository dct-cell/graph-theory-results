module

public import LPTLCT.Upper.Parallel.Ladder
public import LPTLCT.Upper.Sectors.Hull
public import Mathlib.Data.Fintype.Card

@[expose] public section

section

noncomputable section

/-!
# The fixed physical column coordinates of a raw group

The two-target argument records these coordinates before selecting
any batch. Only unoccupied group names require padding. All other
column endpoints belong to actual ancestral bands.
-/

namespace LargeTransversals.Upper.Poly.Hull

open Finset Search Inherit Cube.Hull

variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : Set (Finset V)} {X : Finset V} {a : ArmParams}
    {z : Arms G F X 0 a} {M cap j : ℕ} {fr : Frame z.t} {group : ℕ → ℕ}
    (L : Ladder z M cap j fr group)

namespace Bank

def slots (g : ℕ) (l : Fin j) (i : Fin (slotCount M)) :=
  Interval.hull (L.options l g i) (fun p => Interval.band ((L.layer l).band p))

variable {g : ℕ}

theorem lo (hnon : (L.fiber 0 g).Nonempty) (l : Fin j) (i : Fin (slotCount M)) :
    ∃ p ∈ L.options l g i, (slots L g l i).lo = ((L.layer l).band p).lo :=
  Interval.hull_lo (L.nonempty l hnon i) (fun p => Interval.band ((L.layer l).band p))

theorem hi (hnon : (L.fiber 0 g).Nonempty) (l : Fin j) (i : Fin (slotCount M)) :
    ∃ p ∈ L.options l g i, (slots L g l i).hi = ((L.layer l).band p).hi :=
  Interval.hull_hi (L.nonempty l hnon i) (fun p => Interval.band ((L.layer l).band p))

theorem cover {l : Fin j} {g : ℕ} {i : Fin (slotCount M)} {p : ℕ}
    (hp : p ∈ L.options l g i) :
    (slots L g l i).lo ≤ ((L.layer l).band p).lo ∧
      ((L.layer l).band p).hi ≤ (slots L g l i).hi :=
  Interval.hull_contains hp (fun p => Interval.band ((L.layer l).band p))

theorem bound (g : ℕ) (l : Fin j) (i : Fin (slotCount M)) :
    (slots L g l i).hi ≤ z.t.p.length :=
  Interval.hull_le (s := L.options l g i) (f := fun p => Interval.band ((L.layer l).band p))
    (fun p hp => (L.layer l).length p (L.eligible hp))

end Bank

end LargeTransversals.Upper.Poly.Hull

end

end

section

noncomputable section

/-!
# The fixed-width ladder as a family of physical intervals

Rank orientation is required for options within one common group.
The two roles may have different orientations. Full group intervals
and intervals restricted to the current occurrences are both available.
-/

namespace LargeTransversals.Upper.Cube.Hull

open Finset Search Inherit

variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : Set (Finset V)} {X : Finset V} {a : ArmParams}
    {z : Arms G F X 0 a} {M cap j : ℕ} {fr : Frame z.t} {group : ℕ → ℕ}

namespace Family

variable (L : Poly.Ladder z M cap j fr group) (hj : 0 < j) (g : Bool → ℕ)

def polyBuild (U : Fin j → Bool → Fin (Poly.slotCount M) → Finset ℕ)
    (sub : ∀ l b i, U l b i ⊆ L.options l (g b) i)
    (ne : ∀ l b i, (U l b i).Nonempty) : Family j (Poly.slotCount M) where
  slots l b i := Interval.hull (U l b i) (fun p => Interval.band ((L.layer l).band p))
  rank b i := Interval.hull (U (lastLevel hj) b i) (fun p => Interval.point ((L.frame j).rank p))
  ordered l b i k ik := by
    apply Interval.hull_before (ne l b i) (ne l b k)
    exact fun _ hp _ hq => L.before l (g b) ik (sub l b i hp) (sub l b k hq)
  ranked b i k diff := by
    let l := lastLevel hj
    let f (r) := Interval.hull (U l b r) (fun p => Interval.point ((L.frame j).rank p))
    have ord (x y) (lt : x < y) : (f x).Apart (f y) := by
      rcases L.bottom l (last_bottom hj) (g b) lt with left | right
      · left
        apply Interval.hull_before (ne l b x) (ne l b y)
        exact fun _ hp _ hq => left _ (sub l b x hp) _ (sub l b y hq)
      · right
        apply Interval.hull_before (ne l b y) (ne l b x)
        exact fun _ hq _ hp => right _ (sub l b x hp) _ (sub l b y hq)
    exact (lt_or_gt_of_ne diff).elim (ord i k) fun h => (ord k i h).symm

/-- A whole group is used in the coordinate bank of the signature
argument. In particular the endpoints are independent of a later choice
of two actual labels. -/
def polyBank (ne : ∀ b, (L.fiber 0 (g b)).Nonempty) : Family j (Poly.slotCount M) :=
  polyBuild L hj g (fun l b => L.options l (g b))
    (fun _ _ _ => Subset.refl _) (fun l b i => L.nonempty l (ne b) i)

variable (ne : ∀ b, (L.fiber 0 (g b)).Nonempty)

theorem polySlots (l : Fin j) (b : Bool) (i : Fin (Poly.slotCount M)) :
    (polyBank L hj g ne).slots l b i = Poly.Hull.Bank.slots L (g b) l i := rfl

theorem poly_cover {l : Fin j} {b : Bool} {i : Fin (Poly.slotCount M)} {p : ℕ}
    (hp : p ∈ L.options l (g b) i) :
    ((polyBank L hj g ne).slots l b i).lo ≤ ((L.layer l).band p).lo ∧
      ((L.layer l).band p).hi ≤ ((polyBank L hj g ne).slots l b i).hi :=
  Poly.Hull.Bank.cover L hp

theorem poly_rank_cover {l : Fin j} {b : Bool} {i : Fin (Poly.slotCount M)} {p : ℕ}
    (hl : l.val + 1 = j) (hp : p ∈ L.options l (g b) i) :
    ((polyBank L hj g ne).rank b i).Has ((L.frame j).rank p) := by
  rw [← last_eq hj hl] at hp
  exact Interval.hull_contains hp (fun p => Interval.point ((L.frame j).rank p))

section Local

variable (Y : Bool → Finset ℕ) (sub : ∀ b, Y b ⊆ L.fiber 0 (g b))
    (used : ∀ b, (Y b).Nonempty)

/-- Restrict the bank to the two finite sets of top labels if desired.
The groups and the two roles need not be distinct. -/
def polyLocal : Family j (Poly.slotCount M) :=
  polyBuild L hj g (fun l b => L.localOptions l (Y b))
    (fun l b i => L.local_sub l (sub b) i) (fun l b i => L.local_nonempty l (used b) i)

theorem poly_lo_local (l : Fin j) (b : Bool) (i : Fin (Poly.slotCount M)) :
    ∃ p ∈ L.localOptions l (Y b) i,
      ((polyLocal L hj g Y sub used).slots l b i).lo = ((L.layer l).band p).lo :=
  Interval.hull_lo (L.local_nonempty l (used b) i)
    (fun p => Interval.band ((L.layer l).band p))

theorem poly_hi_local (l : Fin j) (b : Bool) (i : Fin (Poly.slotCount M)) :
    ∃ p ∈ L.localOptions l (Y b) i,
      ((polyLocal L hj g Y sub used).slots l b i).hi = ((L.layer l).band p).hi :=
  Interval.hull_hi (L.local_nonempty l (used b) i)
    (fun p => Interval.band ((L.layer l).band p))

theorem poly_cover_local {l : Fin j} {b : Bool} {i : Fin (Poly.slotCount M)} {p : ℕ}
    (hp : p ∈ L.localOptions l (Y b) i) :
    ((polyLocal L hj g Y sub used).slots l b i).lo ≤ ((L.layer l).band p).lo ∧
      ((L.layer l).band p).hi ≤ ((polyLocal L hj g Y sub used).slots l b i).hi :=
  Interval.hull_contains hp (fun p => Interval.band ((L.layer l).band p))

theorem poly_rank_local {l : Fin j} {b : Bool} {i : Fin (Poly.slotCount M)} {p : ℕ}
    (hl : l.val + 1 = j) (hp : p ∈ L.localOptions l (Y b) i) :
    ((polyLocal L hj g Y sub used).rank b i).Has ((L.frame j).rank p) := by
  rw [← last_eq hj hl] at hp
  exact Interval.hull_contains hp (fun p => Interval.point ((L.frame j).rank p))

theorem poly_local_inside (l : Fin j) (b : Bool) (i : Fin (Poly.slotCount M)) :
    (Poly.Hull.Bank.slots L (g b) l i).Contains ((polyLocal L hj g Y sub used).slots l b i) := by
  obtain ⟨p,hp,ep⟩ := poly_lo_local L hj g Y sub used l b i
  obtain ⟨q,hq,eq⟩ := poly_hi_local L hj g Y sub used l b i
  rw [Interval.Contains,ep,eq]
  exact ⟨(Poly.Hull.Bank.cover L (L.local_sub l (sub b) i hp)).1,
    (Poly.Hull.Bank.cover L (L.local_sub l (sub b) i hq)).2⟩

end Local

end Family

end LargeTransversals.Upper.Cube.Hull

end

end

section

/-!
# Free assignments in a fixed number of columns

Each raw group supplies sixteen successive blocks of six columns. A
single obstacle can invalidate at most one such block. The ancestor zones
are disjoint for the two groups in a test, so the choices in all their
levels are independent. The two bottom triples are then separated on
the arc of the missed cycle.
-/

namespace LargeTransversals.Upper.Poly.Hull

open Finset Cube.Hull

variable {j : ℕ}

/-- Enclosing intervals for distinct addresses in a two-role trial. -/
def Distant (Z : Fin j → Bool → Interval) : Prop :=
  ∀ l b m c, l ≠ m ∨ b ≠ c → (Z l b).Apart (Z m c)

def place (r : Fin 16) (i : Fin 6) : Fin 96 :=
  ⟨6*r.val+i.val, by omega⟩

theorem place_mono (r : Fin 16) : StrictMono (place r) :=
  fun _ _ h => Nat.add_lt_add_left h _

theorem place_next {r t : Fin 16} (lt : r < t) (i k : Fin 6) :
    place r i < place t k := by
  simp only [place, Fin.mk_lt_mk]
  omega

/-- The closed span includes all positions between the columns. -/
def strip (A : Family j 96) (l : Fin j) (b : Bool) (r : Fin 16) : Interval :=
  ⟨(A.slots l b (place r 0)).lo, (A.slots l b (place r 5)).hi,
    (A.ordered _ _ _ _ (place_mono r (by decide : (0 : Fin 6) < 5))).lo.le.trans
      (Interval.le _)⟩

theorem strip_contains (A : Family j 96) (l b r i) :
    (strip A l b r).Contains (A.slots l b (place r i)) := by
  constructor
  · rcases (show (0 : Fin 6) ≤ i from Fin.zero_le _).eq_or_lt with h | h
    · subst i
      exact le_rfl
    · exact (A.ordered _ _ _ _ (place_mono r h)).lo.le
  · rcases (show i ≤ (5 : Fin 6) from i.le_last).eq_or_lt with h | h
    · subst i
      exact le_rfl
    · exact (A.ordered _ _ _ _ (place_mono r h)).hi.le

theorem strip_inside (A : Family j 96) (l b r) {Z : Interval}
    (inside : ∀ i, Z.Contains (A.slots l b i)) :
    Z.Contains (strip A l b r) :=
  ⟨(inside (place r 0)).1,(inside (place r 5)).2⟩

variable {A : Family j 96} {O : Finset Interval}

/-- An obstacle intersecting two block spans would touch the sixth
column of the earlier block and the first of the later one. -/
theorem strip_free (h : Thin A O) (l b) {r t : Fin 16} (lt : r < t)
    {o : Interval} (ho : o ∈ O) : (strip A l b r).Apart o ∨ (strip A l b t).Apart o := by
  have ord := A.ordered l b _ _ (place_next lt 5 0)
  have alt := h l b o ho _ _ (place_next lt 5 0)
  have lo := (A.slots l b (place r 5)).le
  have hi := (A.slots l b (place t 0)).le
  simp only [strip,Interval.Apart,Interval.Before] at *
  omega

theorem free_strip (few : O.card ≤ 11) (h : Thin A O) (l b) :
    ∃ r : Fin 16, ∀ o ∈ O, (strip A l b r).Apart o := by
  classical
  let bad (o : Interval) := univ.filter fun r => ¬(strip A l b r).Apart o
  have one (o) (ho : o ∈ O) : (bad o).card ≤ 1 := by
    apply card_le_one.mpr
    intro r hr t ht
    have nr := (mem_filter.mp hr).2
    have nt := (mem_filter.mp ht).2
    rcases lt_trichotomy r t with lt | eq | gt
    · exact ((strip_free h l b lt ho).elim nr nt).elim
    · exact eq
    · exact ((strip_free h l b gt ho).elim nt nr).elim
  have avail : ¬(univ : Finset (Fin 16)) ⊆ O.biUnion bad := by
    intro covers
    have count := (card_le_card covers).trans (card_biUnion_le_card_mul O bad 1 one)
    rw [card_univ,Fintype.card_fin,mul_one] at count
    omega
  obtain ⟨r,_,clear⟩ := not_subset.mp avail
  refine ⟨r,?_⟩
  intro o ho
  by_contra hit
  exact clear (mem_biUnion.mpr ⟨o,ho,mem_filter.mpr ⟨mem_univ _,hit⟩⟩)

/-- The number of slots is independent of the depth of the ladder. -/
theorem pick96 (A : Family j 96) (O : Finset Interval) (few : O.card ≤ 11) (thin : Thin A O)
    (Z : Fin j → Bool → Interval) (apart : Distant Z)
    (hold : ∀ l b i, (Z l b).Contains (A.slots l b i)) : Nonempty (Pick A O) := by
  choose f clear using free_strip few thin
  let ix (l : Fin j) (b : Bool) := place (f l b)
  have inc (l b) : StrictMono (ix l b) := place_mono _
  let B (l : Fin j) (b : Bool) (i : Fin 6) := A.rank b (ix l b i)
  have sep (l b i k) (ne : i ≠ k) : (B l b i).Apart (B l b k) :=
    A.ranked _ _ _ ((inc _ _).injective.ne ne)
  choose take increasing sides using fun l => split_six (B l) (sep l)
  refine ⟨⟨fun l b => ix l b ∘ take l b,
    fun l b => strip A l b (f l b), ?_, ?_, ?_, clear, ?_⟩⟩
  · exact fun l b => (inc l b).comp (increasing l b)
  · exact fun l b i => strip_contains A l b _ (take l b i)
  · exact fun l b m c ne => (apart l b m c ne).sub
      (strip_inside A l b _ (hold l b)) (strip_inside A m c _ (hold m c))
  · exact fun l _ b i c k ne => sides l b i c k ne

/-- A wider menu can use its first ninety-six columns. -/
theorem pick {R : ℕ} (room : 96 ≤ R) (A : Family j R) (O : Finset Interval)
    (few : O.card ≤ 11) (thin : Thin A O) (Z : Fin j → Bool → Interval) (apart : Distant Z)
    (hold : ∀ l b i, (Z l b).Contains (A.slots l b i)) : Nonempty (Pick A O) := by
  let ix : Fin 96 → Fin R := Fin.castLE room
  have inc : StrictMono ix := fun _ _ h => h
  let B : Family j 96 :=
    { slots := fun l b i => A.slots l b (ix i)
      rank := fun b i => A.rank b (ix i)
      ordered := fun l b _ _ lt => A.ordered l b _ _ (inc lt)
      ranked := fun b _ _ ne => A.ranked b _ _ (inc.injective.ne ne) }
  have thin' : Thin B O := fun l b o ho _ _ h => thin l b o ho _ _ (inc h)
  obtain ⟨p⟩ := pick96 B O few thin' Z apart (fun l b _ => hold l b _)
  exact ⟨⟨fun l b => ix ∘ p.ix l b,p.span,fun l b => inc.comp (p.increasing l b),
    p.holds,p.apart,p.clear,p.bottom⟩⟩

end LargeTransversals.Upper.Poly.Hull

end
