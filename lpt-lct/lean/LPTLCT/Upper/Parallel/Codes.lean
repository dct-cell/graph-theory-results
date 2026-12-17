module

public import LPTLCT.Upper.Parallel.Twin
public import LPTLCT.Upper.Search.PickOrder
public import Mathlib.Data.Finset.Sort
public import Mathlib.Combinatorics.Pigeonhole

@[expose] public section

section

noncomputable section

namespace LargeTransversals.Upper.Poly.IdCode
open Finset Filter Cube Cube.Terminal Search

/-- A physical interval stable under replacing its second supplier by
the one in a different occurrence of the same code. -/
structure Wing (left : ℕ → ℕ) (Z : Finset ℕ) (x y anchor other depth : ℕ)
    (before : Bool) : Prop where
  ordered : anchor < other
  upper : other ≤ anchor + 2^depth
  clear : ∀ z ∈ Z, z < left anchor ∨ anchor + 2^depth < z
  side : if before then anchor + 2^depth < x else y < left anchor

/-- The left and right role intervals are disjoint. Both avoid the
landing interval and the old cut positions. -/
structure Pick (left : ℕ → ℕ) (Z : Finset ℕ) (x y a b : ℕ)
    (da db : ℕ) (sa sb : Bool) where
  a' : ℕ
  b' : ℕ
  first : Wing left Z x y a a' da sa
  second : Wing left Z x y b b' db sb
  apart : a + 2^da < left b ∨ b + 2^db < left a

def ends {j : ℕ} (A : Panel j) (X : ℕ → Finset ℕ) (a b : ℕ) :=
  X (A.group a) ∪ X (A.group b)

def rank (Z : Finset ℕ) (x : ℕ) := (Z.filter fun z => z < x).card

/-- Data witnessed at one landing interval, with two fixed anchors. -/
structure Occ {j : ℕ} (A : Panel j) (E : Terminal.Table)
    (target left : ℕ → ℕ) (X : ℕ → Finset ℕ)
    (a b da db : ℕ) (sa sb : Bool) (r : ℕ) where
  x : ℕ
  y : ℕ
  lt : x < y
  same : target x = target y
  good : A.Good a b
  pick : Pick left (ends A X a b) x y a b da db sa sb
  a0 : (a,x) ∈ E
  a1 : (pick.a',x) ∈ E
  b0 : (b,y) ∈ E
  b1 : (pick.b',y) ∈ E
  groupA : A.group pick.a' = A.group a
  groupB : A.group pick.b' = A.group b
  region : rank (ends A X a b) x = r

end LargeTransversals.Upper.Poly.IdCode

end

end

section

noncomputable section

namespace LargeTransversals.Upper.Poly.IdCode
open Finset Filter Cube Cube.Terminal Search

/-! ## Coding the two issuing intervals

The physical anchors are supplied separately. Each interval costs one
depth and one side. The final coordinate is the number of earlier
endpoints strictly preceding the lower landing.
-/

abbrev Word (k j : ℕ) :=
  Fin (4*logK k) × Fin (4*logK k) × Bool × Bool × Fin (576*j+1)

variable {k j : ℕ} {A : Panel j} {E : Terminal.Table} {target left : ℕ → ℕ}
  {X : ℕ → Finset ℕ} {a b da db r : ℕ} {sa sb : Bool}

theorem word_bound (big : 10000 ≤ logK k) (hj : j ≤ rounds k) :
    Fintype.card (Word k j) ≤ words k := by
  simp only [Word,Fintype.card_prod,Fintype.card_bool,Fintype.card_fin,words]
  have low : 1 ≤ logK k := by omega
  have small : 64*(576*j+1) ≤ logK k := by unfold rounds at hj; omega
  calc
    _ = (logK k)^2 * (64*(576*j+1)) := by ring
    _ ≤ (logK k)^2 * logK k := Nat.mul_le_mul_left _ small
    _ = logK k ^ 3 := (pow_succ _ _).symm
    _ ≤ logK k ^ 10 := Nat.pow_le_pow_right low (by decide)

theorem encoder (big : 10000 ≤ logK k) (hj : j ≤ rounds k) :
    Nonempty (Word k j ↪ Fin (words k)) :=
  Function.Embedding.nonempty_of_card_le (by rw [Fintype.card_fin]; exact word_bound big hj)

theorem end_count (cap : ∀ p, (X p).card ≤ 2*j*144) (a b : ℕ) :
    (ends A X a b).card ≤ 576*j := by
  apply (card_union_le _ _).trans
  have x := cap (A.group a)
  have y := cap (A.group b)
  omega

theorem rank_bound (cap : ∀ p, (X p).card ≤ 2*j*144) (a b x : ℕ) :
    rank (ends A X a b) x < 576*j+1 :=
  Nat.lt_succ_of_le ((card_filter_le _ _).trans (end_count cap a b))

/-- A witness for a particular integer target and a particular pair
of anchors. Storing the anchors outside the word avoids any dependence
on the size of their groups. -/
def Names (A : Panel j) (E : Terminal.Table) (target left : ℕ → ℕ)
    (X : ℕ → Finset ℕ) (a b : ℕ) (w : Word k j) (u : ℕ) : Prop :=
  ∃ p : Occ A E target left X a b w.1 w.2.1 w.2.2.1 w.2.2.2.1 w.2.2.2.2, target p.x = u

/-- Extend the partial decoding function by zero on unused words. -/
def decode (A : Panel j) (E : Terminal.Table) (target left : ℕ → ℕ)
    (X : ℕ → Finset ℕ) (code : Word k j ↪ Fin (words k))
    (a b : ℕ) (i : Fin (words k)) : ℕ := by
  classical
  exact if h : ∃ u, ∃ w, code w = i ∧ Names A E target left X a b w u then
    Classical.choose h else 0

theorem decode_hit (code : Word k j ↪ Fin (words k)) {w : Word k j} {u : ℕ}
    (named : Names A E target left X a b w u)
    (unique : ∀ v, Names A E target left X a b w v → u = v) :
    decode A E target left X code a b (code w) = u := by
  classical
  have h : ∃ v, ∃ w', code w' = code w ∧ Names A E target left X a b w' v :=
    ⟨u,w,rfl,named⟩
  unfold decode
  rw [dite_eq_left h]
  obtain ⟨w',eq,mark⟩ := Classical.choose_spec h
  have same := code.injective eq
  subst w'
  exact (unique _ mark).symm

variable {x y : ℕ} {S T : Finset ℕ}

theorem picked_name (cap : ∀ p, (X p).card ≤ 2*j*144)
    (lt : x < y) (same : target x = target y)
    (sup : Supplies E A.group x S) (sup' : Supplies E A.group y T)
    (ha : a ∈ S) (hb : b ∈ T) (good : A.Good a b)
    (l : da < 4*logK k) (l' : db < 4*logK k)
    (p : Pick left (ends A X a b) x y a b da db sa sb) (sa' : p.a' ∈ S) (sb' : p.b' ∈ T) :
    ∃ w : Word k j, Names A E target left X a b w (target x) := by
  let t : Fin (576*j+1) := ⟨_,rank_bound (A := A) cap a b x⟩
  let w : Word k j := (⟨da,l⟩,⟨db,l'⟩,sa,sb,t)
  exact ⟨w,⟨x,y,lt,same,good,p,sup.1 a ha,sup.1 _ sa',sup'.1 b hb,sup'.1 _ sb',
    sup.2 _ sa' _ ha,sup'.2 _ sb' _ hb,rfl⟩,rfl⟩

end LargeTransversals.Upper.Poly.IdCode

end

end

section

noncomputable section

/-!
# The two positions in one role

The first position is the common anchor. For the second position take
the interval from the earlier of the two alternative starting points
up to the common dyadic bound. The two positions are disjoint for either
choice of the landing.
-/

namespace LargeTransversals.Upper.Poly.IdCode.Glue

open Finset Cube Cube.Terminal Cube.Hull

variable {j n g a b da db r : ℕ} {sa sb : Bool} {A : Panel j} {E : Terminal.Table}
    {target left : ℕ → ℕ} {X : ℕ → Finset ℕ}
    (rows : Cube.Land.Rows E target left n g)
    (p q : Occ A E target left X a b da db sa sb r)

def anchor (a b : ℕ) (u : Bool) := if u then b else a

def depth (da db : ℕ) (u : Bool) := if u then db else da

def side (sa sb : Bool) (u : Bool) := if u then sb else sa

def other (u : Bool) := if u then p.pick.b' else p.pick.a'

def atGap (v : Fin 2) := if v = 0 then p else q

def gate (v : Fin 2) (u : Bool) (i : Fin 2) :=
  if i = 0 then anchor a b u else other (atGap p q v) u

theorem wing (u : Bool) : Wing left (ends A X a b) p.x p.y (anchor a b u)
    (other p u) (depth da db u) (side sa sb u) := by
  cases u
  · exact p.pick.first
  · exact p.pick.second

include p in
theorem mem_anchor (u : Bool) : anchor a b u ∈ labels E := by
  cases u
  · exact mem_image.mpr ⟨_,p.a0,rfl⟩
  · exact mem_image.mpr ⟨_,p.b0,rfl⟩

theorem mem_other (u : Bool) : other p u ∈ labels E := by
  cases u
  · exact mem_image.mpr ⟨_,p.a1,rfl⟩
  · exact mem_image.mpr ⟨_,p.b1,rfl⟩

theorem grouped (v : Fin 2) (u : Bool) (i : Fin 2) :
    A.group (gate p q v u i) = A.group (anchor a b u) := by
  unfold gate
  split
  · rfl
  · cases u
    · exact (atGap p q v).groupA
    · exact (atGap p q v).groupB

theorem low (v i : Fin 2) : (gate p q v false i, (atGap p q v).x) ∈ E := by
  unfold gate
  split
  · exact (atGap p q v).a0
  · exact (atGap p q v).a1

theorem high (v i : Fin 2) : (gate p q v true i, (atGap p q v).y) ∈ E := by
  unfold gate
  split
  · exact (atGap p q v).b0
  · exact (atGap p q v).b1

def lowPoint (u : Bool) := min (left (other p u)) (left (other q u))

def highPoint (a b da db : ℕ) (u : Bool) :=
  anchor a b u + 2^(depth da db u)

theorem lowPoint_le (v : Fin 2) (u : Bool) :
    lowPoint p q u ≤ left (other (atGap p q v) u) := by
  unfold atGap
  split
  · exact min_le_left _ _
  · exact min_le_right _ _

include rows in
theorem ordered (u : Bool) : anchor a b u < lowPoint p q u := by
  apply lt_min
  · exact rows.separate _ (mem_anchor p u) _ (mem_other p u) (wing p u).ordered
  · exact rows.separate _ (mem_anchor q u) _ (mem_other q u) (wing q u).ordered

include p rows in
theorem anchor_pos (u : Bool) : left (anchor a b u) < anchor a b u :=
  rows.positive _ (mem_anchor p u)

include rows in
theorem other_pos (u : Bool) : left (other p u) < other p u :=
  rows.positive _ (mem_other p u)

def firstBand (rows : Cube.Land.Rows E target left n g)
    (p : Occ A E target left X a b da db sa sb r) (u : Bool) : Interval :=
  ⟨left (anchor a b u), anchor a b u, (anchor_pos rows p u).le⟩

def secondBand (rows : Cube.Land.Rows E target left n g)
    (p q : Occ A E target left X a b da db sa sb r) (u : Bool) : Interval :=
  ⟨lowPoint p q u, highPoint a b da db u,
    (min_le_left _ _).trans ((other_pos rows p u).le.trans (wing p u).upper)⟩

def band (rows : Cube.Land.Rows E target left n g)
    (p q : Occ A E target left X a b da db sa sb r) (u : Bool) (i : Fin 2) : Interval :=
  if i = 0 then firstBand rows p u else secondBand rows p q u

def whole (rows : Cube.Land.Rows E target left n g)
    (p : Occ A E target left X a b da db sa sb r) (u : Bool) : Interval :=
  ⟨left (anchor a b u), highPoint a b da db u,
    (anchor_pos rows p u).le.trans (Nat.le_add_right _ _)⟩

theorem band_lt (u : Bool) : (band rows p q u 0).Before (band rows p q u 1) := by
  simp only [band, ite_eq_right (by decide : (1 : Fin 2) ≠ 0)]
  exact ordered rows p q u

theorem band_sub (u : Bool) (i : Fin 2) :
    (whole rows p u).Contains (band rows p q u i) := by
  unfold band
  split
  · exact ⟨le_rfl, Nat.le_add_right _ _⟩
  · exact ⟨(anchor_pos rows p u).le.trans (ordered rows p q u).le, le_rfl⟩

theorem position (v : Fin 2) (u : Bool) (i : Fin 2) :
    (band rows p q u i).Has (gate p q v u i) := by
  unfold band gate
  split
  · exact ⟨(anchor_pos rows p u).le,le_rfl⟩
  · exact ⟨(lowPoint_le p q v u).trans (other_pos rows (atGap p q v) u).le,
      (wing (atGap p q v) u).upper⟩

theorem start (v : Fin 2) (u : Bool) (i : Fin 2) :
    (band rows p q u i).Has (left (gate p q v u i)) := by
  unfold band gate
  split
  · exact ⟨le_rfl, (anchor_pos rows p u).le⟩
  · exact ⟨lowPoint_le p q v u,
      (other_pos rows (atGap p q v) u).le.trans (wing (atGap p q v) u).upper⟩

theorem wings_apart : (whole rows p false).Apart (whole rows p true) :=
  p.pick.apart

theorem wing_miss (u : Bool) (z : ℕ) (hz : z ∈ ends A X a b) :
    ¬ (whole rows p u).Has z := by
  intro inBand
  exact ((wing p u).clear _ hz).elim
    (fun h => h.not_ge inBand.1) (fun h => h.not_ge inBand.2)

end LargeTransversals.Upper.Poly.IdCode.Glue

end

end

section

noncomputable section

/-!
# Combining equal codes at distinct targets

The anchors and both dyadic widths fix the two issuing intervals. The
common rank fixes the component of the landing gap after exclusion of
the old cuts. We can therefore make both choices at either role with
the same three obstacles.
-/

namespace LargeTransversals.Upper.Poly.IdCode

open Finset Cube Cube.Terminal Cube.Hull

variable {j n g a b da db r : ℕ} {sa sb : Bool} {A : Panel j} {E : Terminal.Table}
    {target left : ℕ → ℕ} {X : ℕ → Finset ℕ}

namespace Glue

variable (rows : Cube.Land.Rows E target left n g)
    (p q : Occ A E target left X a b da db sa sb r)
    (order : target p.x < target q.x)

include rows order in
theorem gaps_ordered : p.y < q.x := by
  by_contra! h
  exact order.not_ge ((rows.ordered h).trans_eq p.same.symm)

def gap (v : Fin 2) : Interval :=
  ⟨(atGap p q v).x, (atGap p q v).y, (atGap p q v).lt.le⟩

def joint (rows : Cube.Land.Rows E target left n g)
    (p q : Occ A E target left X a b da db sa sb r)
    (order : target p.x < target q.x) : Interval :=
  ⟨p.x, q.y, (p.lt.trans ((gaps_ordered rows p q order).trans q.lt)).le⟩

theorem gap_lt (rows : Cube.Land.Rows E target left n g)
    (p q : Occ A E target left X a b da db sa sb r)
    (order : target p.x < target q.x) : (gap p q 0).Before (gap p q 1) :=
  gaps_ordered rows p q order

theorem gap_sub (v : Fin 2) : (joint rows p q order).Contains (gap p q v) := by
  have sep := gaps_ordered rows p q order
  unfold gap atGap
  split
  · exact ⟨le_rfl,(sep.trans q.lt).le⟩
  · exact ⟨(p.lt.trans sep).le,le_rfl⟩

theorem wings_gap (u : Bool) : (whole rows p u).Apart (joint rows p q order) := by
  have hp := (wing p u).side
  have hq := (wing q u).side
  cases h : side sa sb u <;> simp only [h, Bool.false_eq_true, ↓reduceIte] at hp hq
  · exact Or.inr hq
  · exact Or.inl hp

/-- No old endpoint can lie between the two left landing positions
if their ranks in the common endpoint set agree. -/
theorem rank_clear {Z : Finset ℕ} {x u : ℕ} (le : x ≤ u)
    (eq : rank Z x = rank Z u) {z : ℕ} (hz : z ∈ Z) (lo : x ≤ z) : u ≤ z := by
  have sub : Z.filter (fun a => a < x) ⊆ Z.filter (fun a => a < u) :=
    fun _ h => mem_filter.mpr ⟨(mem_filter.mp h).1, (mem_filter.mp h).2.trans_le le⟩
  have same := eq_of_subset_of_card_le sub eq.ge
  by_contra! h
  have mem : z ∈ Z.filter (fun a => a < u) := mem_filter.mpr ⟨hz,h⟩
  rw [← same] at mem
  exact lo.not_gt (mem_filter.mp mem).2

theorem joint_miss (clear : ∀ y ∈ labels E, ∀ x ∈ X (A.group y),
    Cube.Twin.Clear E target left x)
    (z : ℕ) (hz : z ∈ ends A X a b) : ¬ (joint rows p q order).Has z := by
  intro h
  have away : Cube.Twin.Clear E target left z :=
    (mem_union.mp hz).elim (clear a (mem_anchor p false) z)
      (clear b (mem_anchor p true) z)
  have later : q.x ≤ z := rank_clear
    (p.lt.trans (gaps_ordered rows p q order)).le (p.region.trans q.region.symm) hz h.1
  have contact : q.x ∈ points E := mem_image.mpr ⟨_,q.a0,rfl⟩
  exact away.gap _ contact (le_antisymm (rows.ordered later)
    ((rows.ordered (show z ≤ q.y from h.2)).trans_eq q.same.symm))

def top (rows : Cube.Land.Rows E target left n g)
    (p q : Occ A E target left X a b da db sa sb r)
    (order : target p.x < target q.x) : Cube.Twin.Top where
  c := band rows p q
  q := gap p q
  C := whole rows p
  Q := joint rows p q order
  c_lt := band_lt rows p q
  q_lt := gap_lt rows p q order
  c_sub := band_sub rows p q
  q_sub := gap_sub rows p q order
  apart := wings_apart rows p
  apartQ := wings_gap rows p q order

theorem clearance (clear : ∀ y ∈ labels E, ∀ x ∈ X (A.group y),
    Cube.Twin.Clear E target left x) (u : Bool) (z : ℕ)
    (hz : z ∈ X (A.group (anchor a b u))) (I : Interval)
    (mem : I ∈ (top rows p q order).obstacles) : ¬I.Has z := by
  have inZ : z ∈ ends A X a b := by
    cases u
    · exact mem_union_left _ hz
    · exact mem_union_right _ hz
  simp only [Cube.Twin.Top.obstacles, mem_insert, mem_singleton] at mem
  rcases mem with rfl | rfl | rfl
  · exact wing_miss rows p false z inZ
  · exact wing_miss rows p true z inZ
  · exact joint_miss rows p q order clear z inZ

end Glue

/-- Two occurrences with the same anchors and the same code give a
simultaneous trial whenever their targets differ. -/
theorem merge (rows : Cube.Land.Rows E target left n g)
    (clear : ∀ y ∈ labels E, ∀ x ∈ X (A.group y), Cube.Twin.Clear E target left x)
    (p q : Occ A E target left X a b da db sa sb r)
    (order : target p.x < target q.x) : Nonempty (Collision A E target left X) := by
  exact ⟨{
    top := Glue.top rows p q order
    role := fun u => A.group (Glue.anchor a b u)
    compat := p.good
    gate := Glue.gate p q
    grouped := Glue.grouped p q
    position := Glue.position rows p q
    start := Glue.start rows p q
    order := fun v => (Glue.atGap p q v).lt
    same := fun v => (Glue.atGap p q v).same
    low := Glue.low p q
    high := Glue.high p q
    clear := Glue.clearance rows p q order clear
  }⟩

end LargeTransversals.Upper.Poly.IdCode

end

end

section

noncomputable section

namespace LargeTransversals.Upper.Poly.IdCode
open Finset Filter Cube Cube.Terminal Search

/-! ## Decoding an anchor pair

The geometric collision check is applied only to two different targets.
There can be many choices for the physical labels at a single target.
-/

variable {k j n g : ℕ} {A : Panel j} {E : Terminal.Table} {target left : ℕ → ℕ}
    {X : ℕ → Finset ℕ}

theorem names_unique (rows : Cube.Land.Rows E target left n g)
    (clear : ∀ y ∈ labels E, ∀ x ∈ X (A.group y), Cube.Twin.Clear E target left x)
    (free : Collision A E target left X → False)
    {a b u v : ℕ} {w : Word k j}
    (first : Names A E target left X a b w u)
    (second : Names A E target left X a b w v) : u = v := by
  obtain ⟨p,rfl⟩ := first
  obtain ⟨q,rfl⟩ := second
  by_contra different
  rcases lt_or_gt_of_ne different with lt | gt
  · exact (merge rows clear p q lt).elim free
  exact (merge rows clear q p gt).elim free

variable {x y a b : ℕ} {S T : Finset ℕ}

/-- The endpoints used in a batch depend only on its two groups. -/
theorem same_ends (sup : Supplies E A.group x S) (sup' : Supplies E A.group y T)
    (X : ℕ → Finset ℕ) {a' b' : ℕ} (ha : a ∈ S) (hb : b ∈ T)
    (ha' : a' ∈ S) (hb' : b' ∈ T) :
    ends A X a b = ends A X a' b' := by
  unfold ends
  rw [sup.2 _ ha _ ha',sup'.2 _ hb _ hb']

theorem clear_ends (clear : ∀ y ∈ labels E, ∀ x ∈ X (A.group y), Cube.Twin.Clear E target left x)
    (ha : (a,x) ∈ E) (hb : (b,y) ∈ E) :
    ∀ z ∈ ends A X a b, Cube.Twin.Clear E target left z := by
  intro z hz
  exact (mem_union.mp hz).elim (clear _ (mem_image.mpr ⟨_,ha,rfl⟩) z)
    (clear _ (mem_image.mpr ⟨_,hb,rfl⟩) z)

end LargeTransversals.Upper.Poly.IdCode

end

end

section

noncomputable section

/-!
# Two ordered batches avoiding a finite set of boundaries

Each side retains a sufficiently large fraction before the terminal code
is assigned. Nothing is assumed about how the two original sets interlace.
-/

namespace LargeTransversals.Upper.Poly.IdCode

open Finset Cube Cube.Terminal Search

variable {m k j x y n g : ℕ} {S T Z : Finset ℕ}
  {E : Table} {target left : ℕ → ℕ}

private theorem halves (many : 2*m ≤ S.card) :
    ∃ U ⊆ S, ∃ V ⊆ S, U.card = m ∧ V.card = m ∧
      ∀ a ∈ U, ∀ b ∈ V, a < b := by
  let f := S.orderEmbOfFin rfl
  let first (i : Fin m) : Fin S.card := ⟨i.val,by omega⟩
  let last (i : Fin m) : Fin S.card := ⟨m+i.val,by omega⟩
  let a := fun i => f (first i)
  let b := fun i => f (last i)
  have ai : Function.Injective a :=
    fun _ _ h => Fin.ext (congrArg (fun z : Fin S.card => z.val) (f.injective h))
  have bi : Function.Injective b := by
    intro i l h
    have eq : m+i.val = m+l.val :=
      congrArg (fun z : Fin S.card => z.val) (f.injective h)
    exact Fin.ext (Nat.add_left_cancel eq)
  refine ⟨univ.image a,?_,univ.image b,?_,?_,?_,?_⟩
  · intro u hu
    obtain ⟨i,_,rfl⟩ := mem_image.mp hu
    exact S.orderEmbOfFin_mem rfl _
  · intro u hu
    obtain ⟨i,_,rfl⟩ := mem_image.mp hu
    exact S.orderEmbOfFin_mem rfl _
  · rw [card_image_of_injective _ ai,card_univ,Fintype.card_fin]
  · rw [card_image_of_injective _ bi,card_univ,Fintype.card_fin]
  · intro u hu v hv
    obtain ⟨i,_,rfl⟩ := mem_image.mp hu
    obtain ⟨l,_,rfl⟩ := mem_image.mp hv
    exact f.strictMono (show first i < last l from
      (show i.val < m+l.val by omega))

theorem ordered_batches (s : 2*m ≤ S.card) (t : 2*m ≤ T.card) :
    ∃ U ⊆ S, ∃ V ⊆ T, U.card = m ∧ V.card = m ∧
      ((∀ a ∈ U, ∀ b ∈ V, a < b) ∨ (∀ a ∈ U, ∀ b ∈ V, b < a)) := by
  obtain ⟨L,sl,H,sh,cl,ch,lh⟩ := halves s
  obtain ⟨A,ta,B,tb,ca,cb,ab⟩ := halves t
  by_cases ordered : ∀ a ∈ L, ∀ b ∈ B, a < b
  · exact ⟨L,sl,B,tb,cl,cb,Or.inl ordered⟩
  push Not at ordered
  obtain ⟨a,ha,b,hb,ba⟩ := ordered
  exact ⟨H,sh,A,ta,ch,ca,Or.inr fun u hu v hv => (ab v hv b hb).trans_le
    (ba.trans (lh a ha u hu).le)⟩

/-- The complement of all protected points has at most one more component
than the number of those points. Its components are identified by rank. -/
theorem one_region (many : (Z.card+1)*m ≤ S.card)
    (strict : ∀ a ∈ S, left a ≤ a)
    (away : ∀ a ∈ S, ∀ z ∈ Z, z < left a ∨ a < z) :
    ∃ U ⊆ S, m ≤ U.card ∧ ∀ a ∈ U, ∀ b ∈ U, ∀ z ∈ Z, z < left a ∨ b < z := by
  let rank := LevelPick.ReplayOrder.rank Z
  obtain ⟨v,_,large⟩ := exists_le_card_fiber_of_mul_le_card_of_maps_to
    (s := S) (t := range (Z.card+1)) (f := rank)
    (fun i _ => mem_range.mpr (Nat.lt_succ_of_le (LevelPick.ReplayOrder.rank_le Z i)))
    (nonempty_range_iff.mpr (Nat.succ_ne_zero _)) (by rwa [card_range])
  refine ⟨_,filter_subset _ _,large,?_⟩
  intro a ha b hb z hz
  obtain ⟨sa,ea⟩ := mem_filter.mp ha
  obtain ⟨sb,eb⟩ := mem_filter.mp hb
  have eq : z < a ↔ z < b := LevelPick.ReplayOrder.same_rank (ea.trans eb.symm) hz
  rcases away a sa z hz with h | h
  · exact Or.inl h
  rcases away b sb z hz with h' | h'
  · exact ((eq.mpr (h'.trans_le (strict b sb))).not_ge h.le).elim
  · exact Or.inr h'

end LargeTransversals.Upper.Poly.IdCode

end

end

section

noncomputable section

/-!
# Locating two supplier intervals with short descriptions

After passing to ordered subsets and avoiding all old ends, sort the
remaining suppliers by the binary order of their distance to the last one.
Two in the same class fit in an interval specified by its first supplier
and one depth. The interval still ends no later than the last supplier.
-/

namespace LargeTransversals.Upper.Poly.IdCode
open Finset Cube Cube.Terminal Search

variable {k j n g x y : ℕ} {E : Terminal.Table} {target left group : ℕ → ℕ}
    {Z S T : Finset ℕ}

private theorem depth_pair {L : ℕ} (pos : 0 < L)
    (many : 2*L+1 ≤ S.card) (small : ∀ i ∈ S, i < 2^L) :
    ∃ a ∈ S, ∃ b ∈ S, ∃ u ∈ S, ∃ d < L,
      a < b ∧ b ≤ a + 2^d ∧ a + 2^d ≤ u := by
  have ne : S.Nonempty := card_pos.mp (by omega)
  let u := S.max' ne
  have hu : u ∈ S := S.max'_mem _
  let f (i : ℕ) := Nat.log 2 (u-i)
  have before (i : ℕ) (hi : i ∈ S.erase u) : i < u :=
    lt_of_le_of_ne (S.le_max' i (mem_of_mem_erase hi)) (mem_erase.mp hi).1
  have map (i : ℕ) (hi : i ∈ S.erase u) : f i ∈ range L :=
    mem_range.mpr (Nat.log_lt_of_lt_pow (Nat.sub_ne_zero_of_lt (before i hi))
      ((Nat.sub_le u i).trans_lt (small u hu)))
  have size : (range L).card * 2 ≤ (S.erase u).card := by
    rw [card_range,card_erase_of_mem hu]
    omega
  obtain ⟨d,hd,h⟩ := exists_le_card_fiber_of_mul_le_card_of_maps_to map
    (nonempty_range_iff.mpr pos.ne') size
  obtain ⟨i,hi,l,hl,neq⟩ := one_lt_card.mp h
  have order : ∃ a ∈ S.erase u, ∃ b ∈ S.erase u, a < b ∧ f a = d ∧ f b = d := by
    obtain ⟨si,fi⟩ := mem_filter.mp hi
    obtain ⟨sl,fl⟩ := mem_filter.mp hl
    rcases lt_or_gt_of_ne neq with il|li
    · exact ⟨i,si,l,sl,il,fi,fl⟩
    · exact ⟨l,sl,i,si,li,fl,fi⟩
  obtain ⟨a,ha,b,hb,ab,fa,fb⟩ := order
  have gap : 2^d ≤ u-b := by
    rw [← fb]
    exact Nat.pow_log_le_self 2 (Nat.sub_ne_zero_of_lt (before b hb))
  have span : u-a < 2^d*2 := by
    rw [← fa,← pow_succ]
    exact Nat.lt_pow_succ_log_self (by decide) _
  refine ⟨a,mem_of_mem_erase ha,b,mem_of_mem_erase hb,u,hu,d,mem_range.mp hd,ab,?_⟩
  have := before b hb
  omega

private theorem capacity (big : 10000 ≤ logK k) (hj : j ≤ rounds k)
    (cap : Z.card ≤ 576*j) :
    2 * (((insert x Z).card + 1) * (2*(4*logK k)+1)) ≤ batch k := by
  have hj' : j ≤ logK k := hj.trans (Nat.div_le_self _ _)
  have cc := card_insert_le x Z
  have power : 10404 ≤ logK k ^ 6 :=
    le_trans (show 10404 ≤ 10^6 by decide)
      (Nat.pow_le_pow_left (by omega) 6)
  calc
    _ ≤ 2 * ((578 * logK k) * (9 * logK k)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul (by omega) (by omega))
    _ = 10404 * logK k ^ 2 := by ring
    _ ≤ logK k ^ 6 * logK k ^ 2 := Nat.mul_le_mul_right _ power
    _ = batch k := by rw [← pow_add]; rfl

private theorem pick_wing {q : ℕ} (big : 10000 ≤ logK k) (hn : n ≤ k^3)
    (rows : Land.Rows E target left n g) (clear : ∀ z ∈ Z, Twin.Clear E target left z)
    (lt : x < y) (same : target x = target y) (eq : target q = target x)
    (many : ((insert x Z).card + 1) * (2*(4*logK k)+1) ≤ S.card)
    (hits : ∀ i ∈ S, (i,q) ∈ E) :
    ∃ a ∈ S, ∃ b ∈ S, ∃ u ∈ S, ∃ d < 4*logK k, ∃ side : Bool,
      Wing left Z x y a b d side ∧ a + 2^d ≤ u := by
  have valid (i : ℕ) (hi : i ∈ S) := Land.label (hits i hi)
  have outside (i : ℕ) (hi : i ∈ S) : i < x ∨ y < left i :=
    rows.off (o := ⟨x,y,lt.le⟩) (hits i hi) eq (eq.trans same)
  have away (i : ℕ) (hi : i ∈ S) (z : ℕ) (hz : z ∈ insert x Z) :
      z < left i ∨ i < z := by
    rcases mem_insert.mp hz with rfl | hz
    · rcases outside i hi with h|h
      · exact Or.inr h
      · exact Or.inl (lt.trans h)
    · exact (clear z hz).gate i (valid i hi)
  obtain ⟨U,sub,size,free⟩ := one_region many
    (fun i hi => (rows.positive i (valid i hi)).le) away
  have small (i : ℕ) (hi : i ∈ U) : i < 2^(4*logK k) :=
    ((rows.labels_le i (valid i (sub hi))).trans_lt (Form.depth hn)).trans_le
      (Nat.pow_le_pow_right (by decide) (by omega))
  obtain ⟨a,ha,b,hb,u,hu,d,hd,ab,up,stop⟩ := depth_pair (by omega) size small
  have clean (z : ℕ) (hz : z ∈ Z) : z < left a ∨ a + 2^d < z :=
    (free a ha u hu z (mem_insert_of_mem hz)).imp_right (stop.trans_lt ·)
  refine ⟨a,sub ha,b,sub hb,u,sub hu,d,hd,?_⟩
  rcases free a ha u hu x (mem_insert_self _ _) with lo|hi
  · have lo' := (outside a (sub ha)).resolve_left
      (not_lt.mpr (lo.trans (rows.positive a (valid a (sub ha)))).le)
    exact ⟨false,⟨ab,up,clean,lo'⟩,stop⟩
  · exact ⟨true,⟨ab,up,clean,stop.trans_lt hi⟩,stop⟩

/-- Reserve two ordered suppliers on each side of a target pair.
The two intervals specified by the code remain disjoint even when
extended all the way to the encoded dyadic endpoints. -/
theorem pick (big : 10000 ≤ logK k) (hj : j ≤ rounds k) (hn : n ≤ k^3)
    (rows : Land.Rows E target left n g) (cap : Z.card ≤ 576*j)
    (clear : ∀ z ∈ Z, Twin.Clear E target left z)
    (lt : x < y) (same : target x = target y)
    (ls : S.card = batch k) (lt' : T.card = batch k) (_dis : Disjoint S T)
    (sup : Supplies E group x S) (sup' : Supplies E group y T) :
    ∃ a ∈ S, ∃ b ∈ T, ∃ da < 4*logK k, ∃ db < 4*logK k, ∃ sa sb : Bool,
      ∃ p : Pick left Z x y a b da db sa sb, p.a' ∈ S ∧ p.b' ∈ T := by
  have size := capacity (x := x) big hj cap
  obtain ⟨U,su,V,tv,hu,hv,order⟩ := ordered_batches (size.trans_eq ls.symm)
    (size.trans_eq lt'.symm)
  obtain ⟨a,ha,a',ha',u,us,da,hda,sa,wa,stop⟩ := pick_wing big hn rows clear
    lt same rfl hu.ge (fun i hi => sup.1 i (su hi))
  obtain ⟨b,hb,b',hb',v,vs,db,hdb,sb,wb,stop'⟩ := pick_wing big hn rows clear
    lt same same.symm hv.ge (fun i hi => sup'.1 i (tv hi))
  have apart : a + 2^da < left b ∨ b + 2^db < left a := by
    rcases order with low | high
    · exact Or.inl (stop.trans_lt (rows.separate u (Land.label (sup.1 u (su us)))
        b (Land.label (sup'.1 b (tv hb))) (low u us b hb)))
    · exact Or.inr (stop'.trans_lt (rows.separate v (Land.label (sup'.1 v (tv vs)))
        a (Land.label (sup.1 a (su ha))) (high a ha v vs)))
  exact ⟨a,su ha,b,tv hb,da,hda,db,hdb,sa,sb,⟨a',b',wa,wb,apart⟩,su ha',tv hb'⟩

end LargeTransversals.Upper.Poly.IdCode

end

end

section

/-!
# Identifying the target from two anchor labels

Each supplying group contributes at most 288j old endpoints.
The anchors identify the two groups and a short word records the
separated issuing intervals and the region containing the target.
-/

namespace LargeTransversals.Upper.Poly
open Finset Filter Cube Cube.Terminal Search

theorem identify : Identify := by
  unfold Identify
  filter_upwards [tendsto_logK.eventually_ge_atTop 10000] with k big
  intro j n g A E target left X _pos height order rows cap clear free
  obtain ⟨code⟩ := IdCode.encoder big height
  refine ⟨IdCode.decode A E target left X code,?_⟩
  intro x y lt same S T ls lt' dis sup sup' good
  have one : 0 < batch k := Nat.pow_pos (by omega)
  obtain ⟨u,hu⟩ := card_pos.mp (one.trans_eq ls.symm)
  obtain ⟨v,hv⟩ := card_pos.mp (one.trans_eq lt'.symm)
  have ce := IdCode.clear_ends clear (sup.1 _ hu) (sup'.1 _ hv)
  obtain ⟨a,ha,b,hb,da,hda,db,hdb,sa,sb,pick⟩ :=
    IdCode.pick big height order rows (IdCode.end_count cap u v) ce lt same ls lt' dis sup sup'
  rw [IdCode.same_ends sup sup' X hu hv ha hb] at pick
  obtain ⟨p,ha',hb'⟩ := pick
  obtain ⟨w,name⟩ :=
    IdCode.picked_name cap lt same sup sup' ha hb (good _ ha _ hb) hda hdb p ha' hb'
  exact ⟨a,ha,b,hb,code w,IdCode.decode_hit code name
    (fun _ second => IdCode.names_unique rows clear free name second)⟩

end LargeTransversals.Upper.Poly

end
