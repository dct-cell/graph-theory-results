module

public import LPTLCT.Upper.Search.CountSelect
public import LPTLCT.Upper.Search.ReserveAnchor

@[expose] public section

section

noncomputable section

/-!
# The geometry used in first-arrival comparisons

Every protected prefix is stopped. In the first generation each issuing
window instead starts immediately after its base, which is stationary.
This gives the same comparison geometry in both cases.
-/

namespace LargeTransversals.Upper.Search.Grid.Data
open Finset SimpleGraph Grow Forbid _root_.LargeTransversals.Upper.Search.Count

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} {P : Finset V} {σ : ℕ}
    {t base : Track G P σ} {A : Data t} {frame : Inherit.Frame base}
    {d cap k i j x : ℕ} {rev : Bool}

theorem singleBlock (hx : x ∈ A.stations) : SingleBlock A.cfg x :=
  fun _ _ same => (block_single hx same.symm).symm

namespace Valid

variable (q : A.Valid)
include q

theorem separation (hi : i ∈ A.bases) (hj : j ∈ A.bases) (lt : i < j) :
    (A.W i).hi < j := by
  by_contra! le
  obtain ⟨a,b,_⟩ := q.bounds j hj
  exact lt.ne (q.disjoint i hi j hj j lt.le le le_rfl (a.le.trans b))

theorem core (pre : ∀ i ∈ A.labels, i ∈ A.pool ∨ (A.W i).lo = i+1) :
    Core A.cfg A.barriers A.W A.g where
  toTerrain := q.terrain
  forward _ hi := (q.bounds _ (label_base hi)).1
  separation _ hi _ hj lt := q.separation (label_base hi) (label_base hj) lt
  prefixStop i hi x ix lx := by
    rcases pre i hi with pool | first
    · exact pre_stop pool (mem_Ico.mpr ⟨ix,lx⟩)
    · have eq : x = i := by omega
      subst x
      obtain ⟨a,b,c⟩ := q.bounds _ (label_base hi)
      exact station_stop (station_base (label_base hi)) (a.le.trans (b.trans c))

theorem geometry (pre : ∀ i ∈ A.labels, i ∈ A.pool ∨ (A.W i).lo = i+1)
    (shortBlock : 50*A.g ≤ d)
    (narrow : ∀ i ∈ A.labels, 50*((A.W i).hi-i) ≤ d)
    (covered : ∀ i ∈ A.labels, A.T+((A.W i).hi-(A.W i).lo)+2 ≤ cap)
    (length : t.p.length < 2^k) :
    Geometry A.cfg A.barriers A.W A.g d cap k where
  toCore := q.core pre
  shortBlock := shortBlock
  narrow := narrow
  covered := covered
  single _ hi := singleBlock (station_base (label_base hi))
  length := length

/-- Supply data can be checked against the old reservation as a whole.
Individual parent areas then need no additional collision tests. -/
theorem supplied {S : Inherit.Supply base frame A.D cap}
    (geom : Geometry A.cfg A.barriers A.W A.g d cap k)
    (reading : t = if rev then base.reverse else base)
    (old : frame.reserve ⊆ A.R)
    (away : ∀ i ∈ A.labels, Disjoint (t.span i (A.W i).hi) A.R)
    (parts : ∀ p ∈ S.pool, S.area p ⊆ A.R)
    (pins : ∀ p ∈ S.pool, Pattern.flip rev base.p.length p ∈ A.stations)
    (direction : ∀ p ∈ S.pool, (S.band p).Directed rev)
    (width : ∀ p ∈ S.pool, 50 * ((S.band p).hi - (S.band p).lo) ≤ d)
    (sectors : Nonempty (Form.Sectors (Active A.cfg false) (Previous.ofSupply S rev).parents))
    (many : ∀ i ∈ A.labels, Form.demand k 1 ≤ (S.parents (Pattern.flip rev base.p.length i)).card) :
    Supplied A.cfg A.barriers A.W A.g d cap k S rev where
  toGeometry := geom
  reading := reading
  miss := q.miss
  reserved _ h _ := old_stop (old h)
  unreserved i hi := (away i hi).mono_right old
  stopped p hp _ h _ := old_stop (parts p hp h)
  separate i hi p hp := (away i hi).mono_right (parts p hp)
  stationary p hp := singleBlock (pins p hp)
  direction := direction
  width := width
  sectors := sectors
  many := many

end Valid
end LargeTransversals.Upper.Search.Grid.Data

end

end

section

noncomputable section

/-! # Converting an oriented search into a scene in the original orientation

The root restriction is applied only to the selected positions. This lets
a single completed search supply any retained parent class.
-/

namespace LargeTransversals.Upper.Search.Reserve

open Finset SimpleGraph Grow

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} {P : Finset V}
    {σ : ℕ} {t base : Track G P σ}

/-- The geometry needed before selecting a collection of supplying labels.
Membership in the frame is tested only when its tail is used. -/
structure Start (base : Track G P σ) (fr : Inherit.Frame base) (A : Grid.Data t)
    (rev : Bool) (d cap w L : ℕ) : Prop where
  valid : A.Valid
  pre : ∀ i ∈ A.labels, i ∈ A.pool ∨ (A.W i).lo = i+1
  geometry : Count.Geometry A.cfg A.barriers A.W A.g d cap L
  reading : t = if rev then base.reverse else base
  spaced : ∀ i ∈ A.labels, ∀ j ∈ A.labels, i ≠ j → d ≤ 2 * Nat.dist i j
  width : ∀ i ∈ A.labels, (A.W i).hi - i ≤ w
  short : w ≤ cap
  old : fr.reserve ⊆ A.R
  free : ∀ i ∈ A.labels, Disjoint (t.span i (A.W i).hi) fr.reserve
  locked : ∀ p ∈ fr.roots, fr.tail p ⊆ A.cfg.stop
  exterior : ∀ p ∈ fr.roots, Disjoint (fr.tail p) (fr.reserve ∪ A.D ∪ P)
  separate : ∀ p ∈ fr.roots, ∀ q ∈ fr.roots, p ≠ q → Disjoint (fr.tail p) (fr.tail q)

namespace Start

variable {fr : Inherit.Frame base} {A : Grid.Data t} {rev : Bool} {d cap w L : ℕ}
    (st : Start base fr A rev d cap w L)

theorem restrict (T : Finset ℕ) (sub : T ⊆ fr.roots) (st : Start base fr A rev d cap w L) :
    Start base (fr.restrict T sub) A rev d cap w L where
  valid := st.valid
  pre := st.pre
  geometry := st.geometry
  reading := st.reading
  spaced := st.spaced
  width := st.width
  short := st.short
  old := st.old
  free := st.free
  locked _ hp := st.locked _ (sub hp)
  exterior _ hp := st.exterior _ (sub hp)
  separate _ hp _ hq := st.separate _ (sub hp) _ (sub hq)

include st in
theorem length : t.p.length = base.p.length := by
  rw [st.reading]
  cases rev
  · rfl
  · exact reverse_length _

include st in
theorem get (x : ℕ) : t.p.getVert x = base.p.getVert (Pattern.flip rev base.p.length x) := by
  rw [st.reading]
  cases rev
  · rfl
  · exact reverse_get _ x

include st in
theorem injective {i j : ℕ} (hi : i ∈ A.labels) (hj : j ∈ A.labels)
    (e : Pattern.flip rev base.p.length i = Pattern.flip rev base.p.length j) : i = j := by
  have ai := (st.geometry.toCore.root_le hi).trans_eq st.length
  have aj := (st.geometry.toCore.root_le hj).trans_eq st.length
  exact (Pattern.flip_flip rev ai).symm.trans
    ((congrArg (Pattern.flip rev base.p.length) e).trans (Pattern.flip_flip rev aj))

variable [Fintype V] {F : Set (Finset V)} {U : State A.cfg}
    {r : Count.Rates} {q loss volume m : ℕ}

theorem selected (S : Count.Solution U F r q loss volume)
    {i : ℕ} (kept : i ∈ S.keep) : i ∈ A.labels :=
  (State.mem_active.mp (S.active kept)).1

/-- No remapping of the owner or of any clock is needed. The conversion
to original coordinates takes place in `Scene.pos`. -/
def scene (safe : U.Safe A.barriers.walls)
    (S : Count.Solution U F r q loss volume) (pos : Fin m ↪ ℕ)
    (kept : ∀ i, pos i ∈ S.keep)
    (roots : ∀ i, Pattern.flip rev base.p.length (pos i) ∈ fr.roots) :
    Scene base fr m A.g d cap w where
  t := t
  rev := rev
  track := st.reading
  C := A.cfg
  A := U
  B := A.barriers
  W := A.W
  core := st.geometry.toCore
  safe := safe
  label := pos
  labels i := selected S (kept i)
  roots := roots
  spaced i j ne := st.spaced _ (selected S (kept i)) _ (selected S (kept j))
    (pos.injective.ne ne)
  width i := st.width _ (selected S (kept i))
  narrow i := st.geometry.narrow _ (selected S (kept i))
  short i := (st.width _ (selected S (kept i))).trans st.short
  timed i := st.geometry.covered _ (selected S (kept i))
  refineGrid _ _ _ _ eq := (Grid.refined_parts eq).1
  miss := st.valid.miss
  old _ hold _ := Grid.Data.old_stop (st.old hold)
  free i := st.free _ (selected S (kept i))
  locked i := st.locked _ (roots i)
  exterior i := st.exterior _ (roots i)
  separate i j ne := st.separate _ (roots i) _ (roots j)
    (fun e => ne (pos.injective (st.injective (selected S (kept i)) (selected S (kept j)) e)))

end Start

end LargeTransversals.Upper.Search.Reserve

end

end
