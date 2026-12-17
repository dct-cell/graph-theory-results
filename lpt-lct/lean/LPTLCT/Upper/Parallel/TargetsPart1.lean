module

public import LPTLCT.Upper.Parallel.ContactsPart1
public import LPTLCT.Upper.Sectors.Landing
public import LPTLCT.Upper.Parallel.Arrange
public import LPTLCT.Upper.Parallel.OneRole

@[expose] public section

section

noncomputable section

/-!
# Common fresh histories at positive depth

The supports of the fresh search are independent of the chosen panel.
The only information needed here from a ladder is that the top frame
has empty tails, even at a label with no useful membership in a panel.
-/

namespace LargeTransversals.Upper.Poly.Land
open SimpleGraph Finset Search Search.Inherit Cube.Terminal

variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : Set (Finset V)} {X : Finset V} {a : ArmParams}
    {z : Arms G F X 0 a} {M j cap : ℕ} {fr : Frame z.t}
    {q : Cube.Joint.Data z.t.reverse} {front : Finset V} {group : ℕ → ℕ} {y x : ℕ}

def resources (r : Cube.Fresh.Run q front) (h : Cube.Land.Input z fr q cap)
    (L : Ladder z M cap j fr group) (hj : 0 < j) : Cube.Land.Resources z j cap fr r.E where
  band := Cube.Land.band q
  area := r.area
  roots := fun _ hy => h.root r.valid (r.E_labels hy)
  root := fun _ _ => rfl
  port := fun _ _ => (ite_eq_right hj.ne').symm
  aligned := by
    intro y hy
    rw [decide_eq_false hj.ne']
    exact Cube.Land.band_direction r.valid (r.E_labels hy)
  length := fun _ hy => Cube.Land.band_length r.valid (r.E_labels hy)
  narrow := fun _ hy => h.width_le r.valid (r.E_labels hy)
  held := fun _ hy => Cube.Land.band_held r (r.E_labels hy)
  away := fun _ hy => h.safe r (r.E_labels hy)
  tails := by
    intro y _ i hi v _ _
    rw [L.empty_tail hj (h.root r.valid (r.E_labels hi))]
    exact notMem_empty _
  separate := fun _ hy _ hu => r.apart (r.E_labels hy) (r.E_labels hu)
  bounded := fun _ hx => ((Cube.Land.rows r).points_le _ hx).trans_eq (Cube.Land.reverse_length z)
  stopped := fun _ hx _ hy => Cube.Land.stopped r hx (r.E_labels hy)
  own := by
    intro y x hit
    rw [Cube.Land.band_points r.valid (r.mem_E.mp hit).1]
    exact (Cube.Land.rows r).not_inside hit rfl
  history := fun _ _ => h.entry r

/-- All actual exits, including those at pinned stations, are eligible
for the subsequent search. -/
theorem actual_at (h : Cube.Land.Input z fr q cap) (r : Cube.Fresh.Run q front)
    (L : Ladder z M cap j fr group) (hj : 0 < j)
    (hy : y ∈ Cube.Fresh.labels q) (hx : x ≤ z.t.p.length)
    (hit : ∃ i, r.A.Contact (z.t.reverse.p.length-y) r.d i ∧
      z.t.reverse.p.getVert i = z.t.p.getVert x)
    (miss : z.t.p.getVert x ∉ r.area y) :
    ∃ job, Registered z.t (Cube.Land.band q y) (r.area y \ fr.tail y) x cap job := by
  obtain ⟨i,hi,e⟩ := hit
  have xle := hx.trans_eq (Cube.Land.reverse_length z).symm
  rw [Cube.Land.point_rev xle] at e
  have hit' : r.A.Contact (z.t.reverse.p.length-y) r.d (z.t.reverse.p.length-x) :=
    (z.t.reverse.hp.getVert_injOn hi.1 (Nat.sub_le _ _) e) ▸ hi
  have ne : z.t.reverse.p.length-x ≠ z.t.reverse.p.length-y+1 := by
    intro p
    apply miss
    rw [Cube.Land.point_rev xle,p]
    exact Count.area_of_start (z.t.reverse.mem_span.mpr
      ⟨_,Nat.le_succ _,(r.valid.window _ (Cube.Land.member r.valid hy)).1,rfl⟩)
  obtain ⟨job,hjob⟩ := h.verified r hy xle hit' ne
  rw [L.empty_tail hj (h.root r.valid hy),sdiff_empty]
  exact ⟨job,hjob.toRegistered⟩

end LargeTransversals.Upper.Poly.Land

end

end

section

noncomputable section

/-!
# The terminal tests available in a single panel

An active group is tested on all its entries in the common table.
The matching test refers to the original table, with compatibility
required only of the two named groups.
-/

namespace LargeTransversals.Upper.Poly.Land

open Cube.Bisect Cube.Terminal Contacts

structure Tests {j : ℕ} (A : Panel j) (E : Table) (target : ℕ → ℕ) (b : ℕ) : Prop where
  direct : Direct (atPanel A E) A.group target
  first : FirstBound (atPanel A E) A.group target b
  matching : ∀ d, NoMatch A (Cross E target d) 12

variable {j b : ℕ} {A : Panel j} {E Q : Table} {target : ℕ → ℕ}

theorem Tests.mono (h : Tests A E target b) (sub : Q ⊆ E) : Tests A Q target b where
  direct := h.direct.mono (atPanel_mono _ sub)
  first := h.first.mono (atPanel_mono _ sub)
  matching := by
    intro d a c ne ok nodes u v unique hu hv cross
    exact h.matching d a c ne ok nodes u v unique hu hv (fun i =>
      ⟨(cross i).1.mono sub,(cross i).2.1.mono sub,(cross i).2.2⟩)

theorem Tests.weaken (h : Tests A E target b) {b' : ℕ} (le : b ≤ b') :
    Tests A E target b' :=
  ⟨h.direct,fun u Q sub role ind => (h.first u Q sub role ind).trans le,h.matching⟩

end LargeTransversals.Upper.Poly.Land

end

end

section

noncomputable section

/-!
# The one-group tests need only an active group

The two contacts can be chosen within the common table. The earlier
realization is requested only after the group of the two labels is
known. For the first-arrival estimate, an empty selection needs no
realization.
-/

namespace LargeTransversals.Upper.Poly.Land

open Finset Search Inherit Cube.Terminal Contacts

variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : Set (Finset V)} {X : Finset V} {a : ArmParams}
    {z : Arms G F X 0 a} {M j cap : ℕ} {fr : Frame z.t}
    {E : Table} {target left : ℕ → ℕ} {g i k d : ℕ} {K : Finset ℕ} {A : Panel j}

def Realizes (A : Panel j) (z : Arms G F X 0 a) (M cap : ℕ) (fr : Frame z.t) : Prop :=
  ∀ u, A.Active u → Realization z M cap j (groupFrame fr A.group u)

private theorem impossible (c : Cube.Land.Choice E target i k)
    (r : Cube.Land.Rows E target left z.t.p.length g)
    (R : Cube.Land.Resources z j cap fr E) (hj : 0 < j)
    (eq : ∀ y ∈ labels E, (R.band y).points = Icc (left y) y)
    (real : Realizes A z M cap fr)
    (charge : 4*((z.hi-z.lo)+12*M*cap+12*cap) < z.d.length)
    (hg : 0 < g) (short : 50*g ≤ z.d.length)
    (same : A.group i = A.group k) (ok : A.Active (A.group k)) : False := by
  have hi : i ∈ (groupFrame fr A.group (A.group k)).roots :=
    mem_groupFrame.mpr ⟨R.roots (Cube.Land.label c.first),same⟩
  have hk : k ∈ (groupFrame fr A.group (A.group k)).roots :=
    mem_groupFrame.mpr ⟨R.roots (Cube.Land.label c.second),rfl⟩
  obtain ⟨pos,order,test⟩ := c.test r hi hk hg short
  obtain ⟨_,_,give⟩ := real _ ok
  obtain ⟨_,_,_,trial⟩ := give test
  obtain ⟨bundle⟩ := c.jobs r R hj eq (A.group k) A.group order
  exact bundle.impossible test trial (by simpa only [Nat.add_zero] using charge)

theorem direct (r : Cube.Land.Rows E target left z.t.p.length g)
    (R : Cube.Land.Resources z j cap fr E) (hj : 0 < j)
    (eq : ∀ y ∈ labels E, (R.band y).points = Icc (left y) y)
    (real : Realizes A z M cap fr)
    (charge : 4*((z.hi-z.lo)+12*M*cap+12*cap) < z.d.length)
    (hg : 0 < g) (short : 50*g ≤ z.d.length) :
    Direct (atPanel A E) A.group target := by
  intro i k ne same x y u v xy uv sy su sv ix ky ku iv
  obtain ⟨ix',ok⟩ := mem_atPanel.mp ix
  obtain ⟨ky',ok'⟩ := mem_atPanel.mp ky
  have ku' := atPanel_sub _ _ ku
  have iv' := atPanel_sub _ _ iv
  rcases lt_or_gt_of_ne ne with lt|lt
  · obtain ⟨c⟩ := Cube.Land.choose r lt xy uv sy su sv ix' ky' ku' iv'
    exact impossible c r R hj eq real charge hg short same ok'
  · obtain ⟨c⟩ := Cube.Land.choose r lt uv xy (su.symm.trans sv) su.symm (su.symm.trans sy)
      ku' iv' ix' ky'
    exact impossible c r R hj eq real charge hg short same.symm ok

theorem first (R : Cube.Land.Resources z j cap fr E)
    (hj : 0 < j) (len : z.t.p.length < 2^d) (hg : 0 < g) (short : 50*g ≤ z.d.length)
    (real : Realizes A z M cap fr)
    (charge : 4*((z.hi-z.lo)+12*M*cap+12*cap) < z.d.length)
    (pins : ∀ y ∈ labels E, z.t.p.length-y ∈ K)
    (limit : ∀ u, A.Active u → (groupFrame fr A.group u).roots.card ≤ k) :
    FirstBound (atPanel A E) A.group (physical z.t.p.length (Grid.refined z.t.p.length g K))
      (groupCost k z.t.p.length g K.card d) := by
  intro u Q sub role ind
  rcases Q.eq_empty_or_nonempty with empty|⟨e,he⟩
  · rw [empty,card_empty]
    exact Nat.zero_le _
  have ok : A.Active u := (role e he) ▸ (mem_atPanel.mp (sub he)).2
  have sub' := sub.trans (atPanel_sub A E)
  have piece := group_resources R u sub' role
  have count := Scene.first piece hj len hg short (real u ok) charge
    (fun y hy => pins y (labels_mono sub' hy)) ind
  exact count.trans (Nat.mul_le_mul_right _ (Nat.add_le_add_right
    ((card_le_card piece.roots).trans (limit u ok)) _))

end LargeTransversals.Upper.Poly.Land

end

end

section

noncomputable section

/-!
# A fixed compatible pair for all six labels

Restrict the contact table to the two proposed groups before choosing
any independent triple. Every triple on this smaller table uses both
groups, with either possible orientation. Lift it back to the original
table without changing any gate or landing interval.
-/

namespace LargeTransversals.Upper.Poly.Land

open Finset Cube.Terminal Cube.Land Contacts

variable {j : ℕ} {A : Panel j}
    {E Q : Table} {target left group : ℕ → ℕ} {n g : ℕ}

theorem restrict_rows (r : Rows E target left n g) (sub : Q ⊆ E) :
    Rows Q target left n g where
  ordered := r.ordered
  labels_le _ hi := r.labels_le _ (labels_mono sub hi)
  points_le _ hx := r.points_le _ (image_subset_image sub hx)
  positive _ hi := r.positive _ (labels_mono sub hi)
  separate _ hi _ hj := r.separate _ (labels_mono sub hi) _ (labels_mono sub hj)
  own _ _ hit := r.own _ _ (sub hit)
  avoids _ hx _ hi := r.avoids _ (image_subset_image sub hx) _ (labels_mono sub hi)
  short _ hx _ hy := r.short _ (image_subset_image sub hx) _ (image_subset_image sub hy)

def promote (C : Three Q group target left n g) (sub : Q ⊆ E) :
    Three E group target left n g where
  top := C.top
  gate := C.gate
  lo := C.lo
  hi := C.hi
  all := C.all
  valid b i := labels_mono sub (C.valid b i)
  grouped := C.grouped
  distinct := C.distinct
  injective := C.injective
  gates := C.gates
  bounds := C.bounds
  low i f := sub (C.low i f)
  high i f := sub (C.high i f)
  order := C.order
  within := C.within
  ends i := ⟨image_subset_image sub (C.ends i).1,image_subset_image sub (C.ends i).2⟩
  same := C.same
  narrow := C.narrow

private theorem opposite {a b i k : ℕ} (ok : A.Compatible a b)
    (hi : i = a ∨ i = b) (hk : k = a ∨ k = b) (ne : i ≠ k) :
    A.Compatible i k := by
  rcases hi with rfl|rfl <;> rcases hk with h|h
  · exact False.elim (ne h.symm)
  · exact h.symm ▸ ok
  · exact h.symm ▸ ok.symm
  · exact False.elim (ne h.symm)

theorem matching (r : Rows E target left n g)
    (direct : Direct (atPanel A E) A.group target)
    (exclude : ∀ C : Three E A.group target left n g,
      A.Compatible (A.group (C.gate false 0)) (A.group (C.gate true 0)) → False)
    (d : ℕ) : NoMatch A (Cube.Bisect.Cross E target d) 12 := by
  intro a b ne ok nodes u v unique hu hv cross
  let Q := E.filter (fun e => A.group e.1 = a ∨ A.group e.1 = b)
  have sub : Q ⊆ E := filter_subset _ _
  have active : Q ⊆ atPanel A E := by
    intro e he
    obtain ⟨ee,role⟩ := mem_filter.mp he
    refine mem_atPanel.mpr ⟨ee,?_⟩
    rcases role with h|h
    · exact h.symm ▸ ok.1
    · exact h.symm ▸ ok.2.1
  have member (i) (hi : i ∈ labels Q) : A.group i = a ∨ A.group i = b := by
    obtain ⟨e,he,rfl⟩ := mem_image.mp hi
    exact (mem_filter.mp he).2
  have no : NoThree Q A.group target left n g := by
    intro C
    apply exclude (promote C sub)
    change A.Compatible (A.group (C.gate false 0)) (A.group (C.gate true 0))
    exact opposite ok (member _ (C.valid false 0)) (member _ (C.valid true 0)) (C.distinct 0 0)
  have transfer {s i} (x : Cube.Bisect.Cross E target d s i)
      (role : A.group i = a ∨ A.group i = b) : Cube.Bisect.Cross Q target d s i := by
    obtain ⟨p,q,hp,hq,rest⟩ := x
    exact ⟨p,q,mem_filter.mpr ⟨hp,role⟩,mem_filter.mpr ⟨hq,role⟩,rest⟩
  apply (controlled (restrict_rows r sub) (direct.mono active) no d).small
    a b ne nodes u v unique hu hv
  intro i
  obtain ⟨x,y,e,f⟩ := cross i
  exact ⟨transfer x (Or.inl e),transfer y (Or.inr f),e,f⟩

end LargeTransversals.Upper.Poly.Land

end

end

section

noncomputable section

/-!
# Combining the physical terminal tests on the common fresh table

Use a single active group only to compare records in that group.
For a matching of crossings choose the two original groups first and
use the corresponding compatible chains throughout the parity test.
-/

namespace LargeTransversals.Upper.Poly.Land

open Finset Search Inherit Cube.Terminal

variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : Set (Finset V)} {X : Finset V} {a : ArmParams}
    {z : Arms G F X 0 a} {M j cap k d : ℕ} {fr : Frame z.t}
    {q : Cube.Joint.Data z.t.reverse} {front : Finset V}

/-- The bound uses the view of the unrefined receiver partition in
physical order. The fine slots of the fresh search play no role here. -/
theorem tests_of_realization (A : Panel j) (L : Ladder z M cap j fr A.group)
    (zn : Zoned A L) (r : Cube.Fresh.Run q front)
    (input : Cube.Land.Input z fr q cap) (pinned : Reserve.Anchored fr)
    (fixed : Reserve.fixed fr true ⊆ q.fixed) (hj : 0 < j) (depth : j ≤ M)
    (charge : 4*((z.hi-z.lo)+12*M*cap+12*cap) < z.d.length)
    (short : 50*q.g ≤ z.d.length) (time : q.g ≤ cap)
    (len : z.t.p.length < 2^d)
    (limit : ∀ u, A.Active u → (groupFrame fr A.group u).roots.card ≤ k)
    (real : Realizes A z M cap fr) :
    Tests A r.E (Cube.Fresh.target q) (groupCost k z.t.p.length q.g q.fixed.card d) := by
  let R := resources r input L hj
  have rows : Cube.Land.Rows r.E (Cube.Fresh.target q) (Cube.Land.left q) z.t.p.length q.g := by
    rw [← Cube.Land.reverse_length z]
    exact Cube.Land.rows r
  have eq (y) (hy : y ∈ labels r.E) :
      (R.band y).points = Icc (Cube.Land.left q y) y :=
    Cube.Land.band_points r.valid (r.E_labels hy)
  have di := direct rows R hj eq real charge r.valid.pos short
  refine ⟨di,?_,matching rows di ?_⟩
  · have pins (y) (hy : y ∈ labels r.E) : z.t.p.length-y ∈ q.fixed := by
      rw [← Cube.Land.reverse_length z]
      exact (r.valid.pin (Cube.Land.member r.valid (r.E_labels hy))).1
    have view : Cube.Fresh.target q =
        physical z.t.p.length (Grid.refined z.t.p.length q.g q.fixed) := by
      rw [← Cube.Land.reverse_length z]
      rfl
    rw [view]
    exact first R hj len r.valid.pos short real charge pins limit
  · exact fun C ok =>
      C.polyExclude R L hj depth charge (r.valid.pos.trans_le time) time (fun _ _ => rfl)
        eq rows.ordered pinned (Cube.Land.Input.anchors r pinned fixed) zn ok

end LargeTransversals.Upper.Poly.Land

end

end

section

noncomputable section

/-!
# Physical terminal controls at a positive generation

The contact table is common to every panel. The choice of a panel and
the compatibility test precede all permutations of the selected gates.
-/

namespace LargeTransversals.Upper.Poly.Land

open Finset Search Inherit Cube.Terminal

variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : Set (Finset V)} {X : Finset V} {a : ArmParams}
    {z : Arms G F X 0 a} {M j cap k d : ℕ} {fr : Frame z.t}
    {q : Cube.Joint.Data z.t.reverse} {front : Finset V}

theorem tests (A : Panel j) (L : Ladder z M cap j fr A.group) (zn : Zoned A L)
    (r : Cube.Fresh.Run q front) (input : Cube.Land.Input z fr q cap)
    (pinned : Reserve.Anchored fr) (fixed : Reserve.fixed fr true ⊆ q.fixed)
    (hj : 0 < j) (depth : j ≤ M)
    (charge : 4*((z.hi-z.lo)+12*M*cap+12*cap) < z.d.length)
    (short : 50*q.g ≤ z.d.length) (time : q.g ≤ cap)
    (len : z.t.p.length < 2^d)
    (limit : ∀ u, A.Active u → (groupFrame fr A.group u).roots.card ≤ k) :
    Tests A r.E (Cube.Fresh.target q) (groupCost k z.t.p.length q.g q.fixed.card d) :=
  tests_of_realization A L zn r input pinned fixed hj depth charge short time len limit
    (fun g ok => solo A L zn g ok depth)

end LargeTransversals.Upper.Poly.Land

end

end
