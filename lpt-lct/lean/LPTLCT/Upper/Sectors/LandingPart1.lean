module

public import LPTLCT.Upper.Sectors.ArrangePart1
public import LPTLCT.Upper.Sectors.BisectPart1

@[expose] public section

section

noncomputable section

/-!
# Fresh contacts in physical track coordinates

Each label has a common support for all its contacts. A terminal can
belong to a different issuing band. Outside that band it misses even
the ordinary recorded ranges of the label. The comparisons below
will only require avoidance of the bands in their own test.
-/

namespace LargeTransversals.Upper.Cube.Land
open SimpleGraph Finset Search Search.Inherit Terminal

variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : Set (Finset V)} {X : Finset V} {a : ArmParams}

structure Resources (z : Arms G F X 0 a) (j cap : ℕ)
    (frame : Frame z.t) (E : Table) where
  band : ℕ → Band
  area : ℕ → Finset V
  roots : labels E ⊆ frame.roots
  root : ∀ y ∈ labels E, (band y).root = y
  port : ∀ y ∈ labels E, (band y).port = if j = 0 then y+1 else y-1
  aligned : ∀ y ∈ labels E, (band y).Directed (decide (j = 0))
  length : ∀ y ∈ labels E, (band y).hi ≤ z.t.p.length
  narrow : ∀ y ∈ labels E, 50 * ((band y).hi - (band y).lo) ≤ z.d.length
  held : ∀ y ∈ labels E, (band y).span z.t ⊆ area y
  away : ∀ y ∈ labels E, Disjoint (area y) (frame.reserve ∪ z.d.support.toFinset)
  tails : ∀ y ∈ labels E, ∀ i ∈ labels E, ∀ v ∈ area y, v ∉ z.P → v ∉ frame.tail i
  separate : ∀ y ∈ labels E, ∀ u ∈ labels E, y ≠ u → Disjoint (area y) (area u)
  bounded : ∀ x ∈ points E, x ≤ z.t.p.length
  stopped : ∀ x ∈ points E, ∀ y ∈ labels E, z.t.p.getVert x ∈ area y → x ∈ (band y).points
  own : ∀ y x, (y,x) ∈ E → x ∉ (band y).points
  history : ∀ y x, (y,x) ∈ E →
    ∃ job, Registered z.t (band y) (area y) x cap job ∧
      ∀ b p, Clock.InRange (job.file.book.tags b) p → p ≠ job.stop

variable {z : Arms G F X 0 a} {j cap : ℕ} {frame : Frame z.t}
    {E : Table} {x y i : ℕ}

theorem label (h : (y,x) ∈ E) : y ∈ labels E :=
  mem_image.mpr ⟨(y,x),h,rfl⟩

theorem point (h : (y,x) ∈ E) : x ∈ points E :=
  mem_image.mpr ⟨(y,x),h,rfl⟩

namespace Resources
variable (r : Resources z j cap frame E)

theorem free (hx : x ∈ points E) (hy : y ∈ labels E) (hne : x ∉ (r.band y).points) :
    z.t.p.getVert x ∉ r.area y :=
  fun h => hne (r.stopped x hx y hy h)

theorem self_free (h : (y,x) ∈ E) : z.t.p.getVert x ∉ r.area y :=
  r.free (point h) (label h) (r.own _ _ h)

theorem link (h : (y,x) ∈ E) :
    ∃ job, Registered z.t (r.band y) (r.area y) x cap job := by
  obtain ⟨job,reg,_⟩ := r.history y x h
  exact ⟨job,reg⟩

end Resources

end LargeTransversals.Upper.Cube.Land

end

end

section

noncomputable section

/-!
# Three pairs of crossings with independently movable landing points

The two endpoints chosen in a given receiver may depend on the order
requested by the circuit. All four possible endpoints are confined to
a common interval that misses all six extended starts.
-/

namespace LargeTransversals.Upper.Cube.Land
open Finset Terminal Hull

/-- All positions in physical coordinates. The extended issuing band is
the interval from `left i` to `i`. A target containing any landing
avoids both boundaries of every such band. -/
structure Rows (E : Table) (target left : ℕ → ℕ) (n g : ℕ) : Prop where
  ordered : Monotone target
  labels_le : ∀ i ∈ labels E, i ≤ n
  points_le : ∀ x ∈ points E, x ≤ n
  positive : ∀ i ∈ labels E, left i < i
  separate : ∀ i ∈ labels E, ∀ j ∈ labels E, i < j → i < left j
  own : ∀ i x, (i,x) ∈ E → x < left i ∨ i < x
  avoids : ∀ x ∈ points E, ∀ i ∈ labels E, target x ≠ target (left i) ∧ target x ≠ target i
  short : ∀ x ∈ points E, ∀ y ∈ points E, target x = target y → y-x ≤ g

/-- A positive depth parity test. For `f = false` the low coordinate
is supplied by the first role and the high one by the second.
For `f = true` these roles are interchanged. -/
structure Three (E : Table) (group target left : ℕ → ℕ) (n g : ℕ) where
  top : Arrange.Top 3
  gate : Bool → Fin 3 → ℕ
  lo : Fin 3 → Bool → ℕ
  hi : Fin 3 → Bool → ℕ
  all : ∀ i, top.has i = true
  valid : ∀ b i, gate b i ∈ labels E
  grouped : ∀ b i k, group (gate b i) = group (gate b k)
  distinct : ∀ i k, group (gate false i) ≠ group (gate true k)
  injective : ∀ b i c k, gate b i = gate c k → b = c ∧ i = k
  gates : ∀ b i, (top.gate b i).lo = left (gate b i) ∧ (top.gate b i).hi = gate b i
  bounds : ∀ b i, 0 < gate b i ∧ gate b i ≤ n ∧ left (gate b i) < gate b i
  low : ∀ i f, (gate f i, lo i f) ∈ E
  high : ∀ i f, (gate (!f) i, hi i f) ∈ E
  order : ∀ i f, lo i f < hi i f ∧ hi i f ≤ n
  within : ∀ i f, (top.gap i).lo ≤ lo i f ∧ hi i f ≤ (top.gap i).hi
  ends : ∀ i, (top.gap i).lo ∈ points E ∧ (top.gap i).hi ∈ points E
  same : ∀ i, target (top.gap i).lo = target (top.gap i).hi
  narrow : ∀ i, (top.gap i).hi - (top.gap i).lo ≤ g

namespace Three
variable {E : Table} {group target left : ℕ → ℕ} {n g t : ℕ}
    (C : Three E group target left n g)

theorem fits (s : Fin t ↪ Fin 3) (f : Fin t → Bool) :
    (C.top.restrict s).Fits n (fun b i => C.gate b (s i))
      (fun i => C.lo (s i) (f i)) (fun i => C.hi (s i) (f i)) := by
  constructor
  · intro b i
    obtain ⟨p,h,l⟩ := C.bounds b (s i)
    refine ⟨p,h,?_,?_⟩
    · change (C.top.gate b (s i)).lo ≤ _
      rw [(C.gates b (s i)).1]
      omega
    · exact (C.gates b (s i)).2.ge
  · intro i _
    exact ⟨(C.order _ _).1,(C.order _ _).2,C.within _ _⟩

end Three

def NoThree (E : Table) (group target left : ℕ → ℕ) (n g : ℕ) : Prop :=
  Three E group target left n g → False

end LargeTransversals.Upper.Cube.Land

end

end

section

noncomputable section

/-!
# Receiver geometry for physical contacts

A target supporting an incidence from a label lies wholly on one side
of its initial band. Any target intersects at most one such band.
-/

namespace LargeTransversals.Upper.Cube.Land
open Finset Terminal Hull

variable {E : Table} {target left : ℕ → ℕ} {n g x y i j : ℕ}

theorem same_between (ord : Monotone target) (e : target x = target y)
    (h : x ≤ i) (k : i ≤ y) : target i = target x :=
  le_antisymm ((ord k).trans_eq e.symm) (ord h)

namespace Rows
variable (r : Rows E target left n g)

def start (i : ℕ) (hi : i ∈ labels E) : Interval :=
  ⟨left i,i,(r.positive _ hi).le⟩

theorem apart (hi : i ∈ labels E) (hj : j ∈ labels E) (ne : i ≠ j) :
    (r.start i hi).Apart (r.start j hj) := by
  rcases lt_or_gt_of_ne ne with lt|gt
  · exact Or.inl (r.separate _ hi _ hj lt)
  · exact Or.inr (r.separate _ hj _ hi gt)

include r

theorem side (h : (i,x) ∈ E) (e : target x = target y) : y < left i ∨ i < y := by
  obtain ⟨a,b⟩ := r.avoids x (point h) i (label h)
  rcases r.own i x h with l|l
  · exact Or.inl (lt_of_not_ge fun k => a (same_between r.ordered e l.le k).symm)
  · exact Or.inr (lt_of_not_ge fun k => b (e.trans (same_between r.ordered e.symm k l.le).symm))

theorem not_inside (h : (i,x) ∈ E) (e : target x = target y) :
    y ∉ Icc (left i) i := by
  have := r.side h e
  rw [mem_Icc]
  omega

theorem off (h : (i,x) ∈ E) {o : Interval}
    (e : target x = target o.lo) (f : target x = target o.hi) :
    (r.start _ (label h)).Apart o := by
  have a := r.side h e
  have b := r.side h f
  have z := (r.avoids x (point h) i (label h)).1
  change i < o.lo ∨ o.hi < left i
  rcases a with l|l
  · rcases b with k|k
    · exact Or.inr k
    · exact False.elim (z (e.trans
        (same_between r.ordered (e.symm.trans f) l.le
          ((r.positive _ (label h)).le.trans k.le)).symm))
  · exact Or.inl l

theorem touched {o : Interval} (startAt : o.lo ∈ points E)
    (same : target o.lo = target o.hi) (hi : i ∈ labels E)
    (hit : ¬(r.start i hi).Apart o) : (r.start i hi).Contains o := by
  have av := r.avoids _ startAt _ hi
  change ¬(i < o.lo ∨ o.hi < left i) at hit
  change left i ≤ o.lo ∧ o.hi ≤ i
  constructor
  · by_contra! h
    exact av.1 (same_between r.ordered same h.le (by omega)).symm
  · by_contra! h
    exact av.2 (same_between r.ordered same (by omega) h.le).symm

theorem atMostOne {o : Interval} (startAt : o.lo ∈ points E)
    (same : target o.lo = target o.hi) (hi : i ∈ labels E) (hj : j ∈ labels E)
    (a : ¬(r.start i hi).Apart o) (b : ¬(r.start j hj).Apart o) : i = j := by
  have A := r.touched startAt same hi a
  have B := r.touched startAt same hj b
  exact by_contra fun ne =>
    (r.apart hi hj ne).disjoint (A.has (show o.Has o.lo from ⟨le_rfl,o.le⟩))
      (B.has ⟨le_rfl,o.le⟩)

end Rows

end LargeTransversals.Upper.Cube.Land

end

end
