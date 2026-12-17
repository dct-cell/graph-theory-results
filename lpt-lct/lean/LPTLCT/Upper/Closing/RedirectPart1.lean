module

public import LPTLCT.Upper.Closing.Interface
public import LPTLCT.Upper.Physical.ShortRows

@[expose] public section

section

noncomputable section
namespace LargeTransversals.Upper.Cube
open SimpleGraph Finset Physical Search
open scoped Classical

variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : Set (Finset V)} {D X P : Finset V} {m s L b T k j : ℕ}
    {R : Field G F D m s L} {A : LineFamily R b T} {C : Class A}
    {ξ : ℝ}

variable {o : V} {d : Donor C} {t : Track G P 0} {c : G.Walk o o}

/-- One old line stopped on first hitting the avoided member. -/
structure First (d : Donor C) (t : Track G P 0) (c : G.Walk o o)
    (y : V) where
  old : y ∈ touched d P
  stem : Link G c.support.toFinset P
  part : stem.verts ⊆ d.spoke y
  inside : stem.verts ⊆ (R.row d.i).C
  source : stem.x ∈ (R.row d.i).A
  onRow : stem.x ∈ d.ear.I

abbrev First.index {y : V} (l : First d t c y) := t.idx l.stem.y

/-- The part of the track in the row extends to a first new exit. -/
structure Turn {y : V} (l : First d t c y) where
  last : ℕ
  after : l.index < last
  small : 100*(last-l.index) ≤ c.length
  valid : last < t.p.length
  ray : Link G (R.row d.i).A (R.row d.i).exits
  terminal : ray.y = t.p.getVert last
  via : ray.verts ⊆ (R.row d.i).C ∪ {ray.y}
  part : ray.verts ⊆ l.stem.verts ∪ t.span l.index last

end LargeTransversals.Upper.Cube

end

end

section

noncomputable section

/-!
# Preserving many roots in a short interval

Divide the integer coordinates 0 through n into bins of size
⌊n/B⌋+1. A most populated bin accounts for at least one thousandth
of the labels, allowing repeated coordinates and also the empty family.
-/

namespace LargeTransversals.Upper.Cube.Redirect

open Finset SimpleGraph Physical Search

theorem sector {Y : Type*} [Fintype Y] [DecidableEq Y] (n B : ℕ) (positive : 0 < B)
    (pos : Y → ℕ) (bounded : ∀ y, pos y ≤ n) :
    ∃ (q : ℕ) (e : Fin q → Y) (lo hi : ℕ), Function.Injective e ∧
      Fintype.card Y ≤ B*q ∧ lo ≤ hi ∧ hi ≤ n ∧ B*(hi-lo) ≤ n ∧
      ∀ i, lo ≤ pos (e i) ∧ pos (e i) ≤ hi := by
  let width := n / B + 1
  have hwidth : 0 < width := Nat.succ_pos _
  let bin := fun k => univ.filter (fun i => pos i / width = k)
  obtain ⟨k, _, largest⟩ := exists_max_image (range B) (fun k => (bin k).card)
    (nonempty_range_iff.mpr positive.ne')
  have cover : univ ⊆ (range B).biUnion bin := by
    intro y hy
    refine mem_biUnion.mpr ⟨pos y / width, mem_range.mpr ?_, mem_filter.mpr ⟨hy,rfl⟩⟩
    apply (Nat.div_lt_iff_lt_mul hwidth).mpr
    rw [Nat.mul_comm B]
    exact (bounded y).trans_lt ((Nat.div_lt_iff_lt_mul positive).mp (Nat.lt_succ_self _))
  have bound := (card_le_card cover).trans (card_biUnion_le_card_mul (range B) bin _ largest)
  rw [card_univ, card_range] at bound
  let e := (Finset.equivFinOfCardEq (s := bin k) rfl).symm
  refine ⟨(bin k).card, fun i => (e i).val, min n (k*width),
    min n (k*width + n/B), fun _ _ h => e.injective (Subtype.ext h),
    bound, by omega, min_le_left _ _, ?_, ?_⟩
  · exact (Nat.mul_le_mul_left B (show min n (k * width + n / B) - min n (k * width)
      ≤ n / B by omega)).trans (Nat.mul_div_le n B)
  intro i
  let y := (e i).val
  have h : pos y / width = k := (mem_filter.mp (e i).property).2
  have low := Nat.div_mul_le_self (pos y) width
  rw [h] at low
  have high : pos y < (k+1)*width := (Nat.div_lt_iff_lt_mul hwidth).mp (by omega)
  rw [add_mul, one_mul] at high
  have inside := bounded y
  have value : width = n/B + 1 := rfl
  change min n (k*width) ≤ pos y ∧ pos y ≤ min n (k*width + n/B)
  omega

variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : Set (Finset V)} {D P : Finset V} {m s L b T : ℕ}
    {R : Field G F D m s L} {A : LineFamily R b T} {C : Class A}
    {o : V} {d : Donor C} {t : Track G P 0} {c : G.Walk o o}

/-- Reindex the selected family while keeping the actual marks on the
opened cycle. We do not choose the cut points on the track afresh. -/
theorem select {U : Finset V} (l : ∀ y : U, First d t c y.val) (cy : c.IsCycle) :
    ∃ (q : ℕ) (e : Fin q → U) (lo hi : ℕ), Function.Injective e ∧
      U.card ≤ 1000*q ∧ lo ≤ hi ∧ hi ≤ c.tail.length ∧ 1000*(hi-lo) ≤ c.length ∧
      ∀ i, (l (e i)).stem.x ∈ walkSpan c.tail lo hi := by
  let pos := fun y : U => c.tail.support.idxOf (l y).stem.x
  have tail (y : U) : (l y).stem.x ∈ c.tail.support :=
    List.mem_toFinset.mp ((cycle_open cy).ge (l y).stem.hx)
  have bounded (y : U) : pos y ≤ c.tail.length := by
    have h := List.idxOf_lt_length_of_mem (tail y)
    rw [Walk.length_support] at h
    exact Nat.le_of_lt_succ h
  obtain ⟨q, e, lo, hi, inj, count, order, fits, size, loc⟩ := sector _ 1000 (by decide) pos bounded
  rw [Fintype.card_coe] at count
  refine ⟨q, e, lo, hi, inj, count, order, fits, size.trans ?_, ?_⟩
  · rw [Walk.length_tail]
    exact Nat.sub_le _ _
  · intro i
    exact mem_walkSpan.mpr ⟨pos (e i), (loc i).1, (loc i).2,
      c.tail.getVert_support_idxOf (tail _)⟩

end LargeTransversals.Upper.Cube.Redirect

end

end

section

noncomputable section

/-!
# Reindexing redirected links by their actual exits

The underlying linkage is indexed by the old labels, but a fan is
indexed by new terminals. Disjointness gives the injectivity needed
to keep their numbers equal. The separating set is unchanged when
the protected cycle and initial stems are enlarged to the full wall.
-/

namespace LargeTransversals.Upper.Cube.Redirect

open Finset SimpleGraph Physical Search
open scoped Classical

variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : Set (Finset V)} {D P : Finset V} {m s L b T q : ℕ}
    {R : Field G F D m s L} {A : LineFamily R b T} {C : Class A}
    {o : V} {d : Donor C} {t : Track G P 0} {c : G.Walk o o}

theorem fan_of_links {i : Fin m} (endAt : Fin q → V)
    (ray : Fin q → Link G (R.row i).A (R.row i).exits)
    (target : ∀ j, (ray j).y = endAt j)
    (via : ∀ j, (ray j).verts ⊆ (R.row i).C ∪ {(ray j).y})
    (apart : Pairwise fun j k => Disjoint (ray j).verts (ray k).verts)
    (short : ∀ j, (ray j).verts.card ≤ T) :
    ∃ f : Fan R i T, f.ends = univ.image endAt ∧ f.ends.card = q := by
  have inj : Function.Injective endAt := by
    intro j k eq
    by_contra ne
    exact Link.y_ne (apart ne) ((target j).trans (eq.trans (target k).symm))
  let S := univ.image endAt
  have select (y : V) (hy : y ∈ S) : ∃ j, endAt j = y := by
    obtain ⟨j, _, eq⟩ := mem_image.mp hy
    exact ⟨j, eq⟩
  choose idx hit using select
  have eq (y : V) (hy : y ∈ S) : (ray (idx y hy)).y = y :=
    (target _).trans (hit y hy)
  refine ⟨{
    ends := S
    sub := fun y hy => (eq y hy) ▸ (ray (idx y hy)).hy
    ray := fun y hy => ray (idx y hy)
    target := eq
    via := fun y hy => by simpa only [eq y hy] using via (idx y hy)
    apart := ?_
    short := fun _ _ => short _
  }, rfl, ?_⟩
  · intro y hy z hz ne
    refine apart (fun same => ne ?_)
    exact (hit y hy).symm.trans ((congrArg endAt same).trans (hit z hz))
  · change (univ.image endAt).card = q
    rw [card_image_of_injective _ inj, card_univ, Fintype.card_fin]

theorem shield_of_input (clean : CleanEar d) (hp : Avoids d P)
    (sub : c.support.toFinset ⊆ d.H) (wide : 10000 ≤ c.length)
    (a : CubeSeparate.Input t c q) (stems : a.links.verts ⊆ (R.row d.i).C)
    (f : Fan R d.i T) (exactEnds : f.ends = univ.image (fun j => t.p.getVert (a.last j)))
    (size : f.ends.card = q) :
    Nonempty (Shield R C.rows d.i f.ends
      (CubeSeparate.limit (Fintype.card V) f.ends.card c.length)) := by
  obtain ⟨Z, small, free, blocks⟩ := CubeSeparate.separate a wide
  let wall := d.H ∪ (R.row d.i).C
  have subset : c.support.toFinset ∪ a.links.verts ⊆ wall :=
    union_subset_union sub stems
  have pick (y : V) (hy : y ∈ f.ends) : ∃ j, t.p.getVert (a.last j) = y := by
    rw [exactEnds] at hy
    obtain ⟨j, _, eq⟩ := mem_image.mp hy
    exact ⟨j, eq⟩
  refine ⟨{
    aux := d.j
    wall := wall
    cut := Z
    small := by rw [size]; exact small
    free := ?_
    others := ?_
    split := ?_
  }⟩
  · apply Finset.disjoint_left.mpr
    intro y hy
    obtain ⟨j, rfl⟩ := pick _ hy
    intro h
    rcases mem_union.mp h with inWall | out
    · rcases mem_union.mp inWall with ear | body
      · exact Finset.disjoint_left.mp hp.clear (t.mem _) ear
      · exact Finset.disjoint_left.mp (R.external d.i) (R.sites d.i (f.sub hy)) body
    · exact free _ out
  · intro l hl li lj
    exact disjoint_union_right.mpr ⟨clean _ hl li lj, (R.cells li.symm).symm⟩
  · intro y hy z hz ne
    obtain ⟨i,rfl⟩ := pick _ hy
    obtain ⟨j,rfl⟩ := pick _ hz
    intro p miss
    obtain ⟨wallFree, cutFree⟩ := disjoint_union_right.mp miss
    exact blocks i j (fun eq => ne (by rw [eq])) p (wallFree.mono_right subset) cutFree

end LargeTransversals.Upper.Cube.Redirect

end

end
