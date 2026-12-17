module

public import LPTLCT.Upper.Sectors.Twin
public import LPTLCT.Upper.Parallel.Hull
public import LPTLCT.Upper.Parallel.TargetsPart1

@[expose] public section

section

noncomputable section

namespace LargeTransversals.Upper.Poly

open Finset Filter Cube Cube.Terminal Search

/-- Only the first generation needs the rank order on the arc itself.
Here every generation is positive. -/
structure Collision {j : ℕ} (A : Panel j) (E : Terminal.Table)
    (target left : ℕ → ℕ) (X : ℕ → Finset ℕ) where
  top : Cube.Twin.Top
  role : Bool → ℕ
  compat : A.Compatible (role false) (role true)
  gate : Fin 2 → Bool → Fin 2 → ℕ
  grouped : ∀ v b i, A.group (gate v b i) = role b
  position : ∀ v b i, (top.c b i).Has (gate v b i)
  start : ∀ v b i, (top.c b i).Has (left (gate v b i))
  order : ∀ v, (top.q v).lo < (top.q v).hi
  same : ∀ v, target (top.q v).lo = target (top.q v).hi
  low : ∀ v i, (gate v false i, (top.q v).lo) ∈ E
  high : ∀ v i, (gate v true i, (top.q v).hi) ∈ E
  clear : ∀ b, ∀ x ∈ X (role b), ∀ o ∈ top.obstacles, ¬o.Has x

def batch (k : ℕ) := logK k ^ 8
def words (k : ℕ) := logK k ^ 10

def Coding {j : ℕ} (A : Panel j) (E : Terminal.Table)
    (target : ℕ → ℕ) (r c : ℕ) : Prop :=
  ∃ decode : ℕ → ℕ → Fin c → ℕ,
    ∀ x y, x < y → target x = target y →
      ∀ S T : Finset ℕ, S.card = r → T.card = r → Disjoint S T →
        Supplies E A.group x S → Supplies E A.group y T →
        (∀ i ∈ S, ∀ j ∈ T, A.Good i j) →
          ∃ i ∈ S, ∃ j ∈ T, ∃ u, decode i j u = target x

def Identify : Prop :=
  ∀ᶠ k : ℕ in atTop, ∀ {j n g : ℕ} (A : Panel j) (E : Terminal.Table)
    (target left : ℕ → ℕ) (X : ℕ → Finset ℕ),
    0 < j → j ≤ rounds k → n ≤ k^3 → Cube.Land.Rows E target left n g →
    (∀ p, (X p).card ≤ 2*j*144) →
    (∀ y ∈ labels E, ∀ x ∈ X (A.group y), Cube.Twin.Clear E target left x) →
    (Collision A E target left X → False) →
    Poly.Coding A E target (batch k) (words k)

end LargeTransversals.Upper.Poly

end

end

section

noncomputable section

/-!
# Physical endpoint sets for the two-target code

The code only records the two extreme coordinates of every column of a
raw group. In an occupied group those coordinates are attained by actual
older bands. They are stationary and avoid the entire current band of
every label in the table.
-/

namespace LargeTransversals.Upper.Poly.Twin

open Finset Filter Search Inherit Cube.Terminal

/-- The pointwise statement available at every sufficiently large k. -/
def Identifies (k : ℕ) : Prop :=
  ∀ {j n g : ℕ} (A : Panel j) (E : Table) (target left : ℕ → ℕ) (X : ℕ → Finset ℕ),
    0 < j → j ≤ rounds k → n ≤ k^3 → Cube.Land.Rows E target left n g →
    (∀ p, (X p).card ≤ 2*j*144) →
    (∀ y ∈ labels E, ∀ x ∈ X (A.group y), Cube.Twin.Clear E target left x) →
    (Collision A E target left X → False) →
    Poly.Coding A E target (batch k) (words k)

theorem eventually_identifies (h : Identify) :
    ∀ᶠ k : ℕ in atTop, Identifies k := h

variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : Set (Finset V)} {X : Finset V} {a : ArmParams}
    {z : Arms G F X 0 a} {M cap j : ℕ} {fr : Frame z.t}
    {E : Table} {group target left : ℕ → ℕ}
    (L : Ladder z M cap j fr group)

/-- The two ends of each slot are recorded even if they agree with
coordinates of slots on other levels. Duplicates need only be paid once. -/
def endpoints (b : ℕ) : Finset ℕ :=
  (univ : Finset (Fin j × Fin (slotCount M))).biUnion fun q =>
    {(Hull.Bank.slots L b q.1 q.2).lo,(Hull.Bank.slots L b q.1 q.2).hi}

theorem mem_endpoints {b x : ℕ} :
    x ∈ endpoints L b ↔ ∃ l i, x = (Hull.Bank.slots L b l i).lo ∨
      x = (Hull.Bank.slots L b l i).hi := by
  simp only [endpoints,mem_biUnion,mem_univ,true_and,mem_insert,mem_singleton,Prod.exists]

theorem count (b : ℕ) : (endpoints L b).card ≤ 2*j*144 := by
  unfold endpoints
  refine (card_biUnion_le_card_mul _ _ 2 (fun _ _ => card_le_two)).trans ?_
  rw [card_univ,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin]
  unfold slotCount
  omega

theorem used {y : ℕ} (r : Cube.Land.Resources z j cap fr E) (hy : y ∈ labels E) :
    (L.fiber 0 (group y)).Nonempty := by
  rw [L.fiber_top]
  exact ⟨y,mem_filter.mpr ⟨r.roots hy,rfl⟩⟩

/-- The two extremes of a real band are stationary, irrespective of its
orientation. They are in the old reservation by propagation up the ladder. -/
theorem clear_band (r : Cube.Land.Resources z j cap fr E)
    (ends : Cube.Twin.Ends r left) (anchors : Cube.Twin.Anchors fr E target)
    {l : Fin j} {p x : ℕ} (hp : p ∈ (L.layer l).pool)
    (hx : x = ((L.layer l).band p).lo ∨ x = ((L.layer l).band p).hi) :
    Cube.Twin.Clear E target left x := by
  let B := (L.layer l).band p
  have pinned := L.fixed_sub (Nat.zero_le _) l.isLt.le
  have covered := L.reserve_sub (Nat.zero_le _) l.isLt.le
  rw [L.top] at pinned covered
  change x = B.lo ∨ x = B.hi at hx
  have old : x ∈ B.cuts := by
    simp only [Band.cuts,mem_insert,mem_singleton]
    unfold Band.lo Band.hi at hx
    omega
  have lohi := mem_Icc.mp (((L.layer l).aligned p hp).cuts old)
  have hold : z.t.p.getVert x ∈ fr.reserve :=
    covered ((L.layer l).enlarge p hp ((L.layer l).held p hp
      (z.t.mem_span.mpr ⟨x,lohi.1,lohi.2,rfl⟩)))
  refine ⟨?_,anchors B (pinned ((L.layer l).fixed p hp)) x old⟩
  intro y hy
  by_contra! inside
  obtain ⟨e,f⟩ := ends y hy
  exact disjoint_left.mp (r.away y hy)
    (r.held y hy (z.t.mem_span.mpr ⟨x,e.trans_le inside.1,inside.2.trans_eq f.symm,rfl⟩))
    (mem_union_left _ hold)

theorem clear (r : Cube.Land.Resources z j cap fr E) (ends : Cube.Twin.Ends r left)
    (anchors : Cube.Twin.Anchors fr E target) :
    ∀ y ∈ labels E, ∀ x ∈ endpoints L (group y), Cube.Twin.Clear E target left x := by
  intro y hy x hx
  obtain ⟨l,i,lo|hi⟩ := (mem_endpoints L).mp hx
  · obtain ⟨p,hp,eq⟩ := Hull.Bank.lo L (used L r hy) l i
    exact clear_band L r ends anchors (L.eligible hp) (Or.inl (lo.trans eq))
  · obtain ⟨p,hp,eq⟩ := Hull.Bank.hi L (used L r hy) l i
    exact clear_band L r ends anchors (L.eligible hp) (Or.inr (hi.trans eq))

end LargeTransversals.Upper.Poly.Twin

end

end

section

noncomputable section

/-!
# Reading the two occurrence choices at physical gates

For each role the wiring chooses a bijection from the two target gaps
to the two gate positions. Its inverse specifies the actual source
occurrence of each gate. Both choices of a gate have their entire start
in the prescribed interval, so neither target endpoint meets it.
-/

namespace LargeTransversals.Upper.Poly.Collision

open Finset Search Inherit Wiring Cube.Terminal

variable {j : ℕ} {A : Panel j} {E : Table} {target left : ℕ → ℕ}
    {X : ℕ → Finset ℕ} {n g : ℕ} (C : Collision A E target left X)

theorem label (v : Fin 2) (b : Bool) (i : Fin 2) : C.gate v b i ∈ labels E := by
  cases b
  · exact Cube.Land.label (C.low v i)
  · exact Cube.Land.label (C.high v i)

theorem points_at (v : Fin 2) : C.top.lower v ∈ points E ∧ C.top.upper v ∈ points E :=
  ⟨Cube.Land.point (C.low v 0),Cube.Land.point (C.high v 0)⟩

theorem short (rows : Cube.Land.Rows E target left n g) (v : Fin 2) :
    C.top.upper v - C.top.lower v ≤ g :=
  rows.short _ (C.points_at v).1 _ (C.points_at v).2 (C.same v)

def chosen (p : Assign) (b : Bool) (i : Fin 2) := C.gate ((p b).symm i) b i

theorem selected (p : Assign) (b : Bool) (i : Fin 2) : C.chosen p b i ∈ labels E :=
  C.label _ _ _

theorem current (p : Assign) (b : Bool) (i : Fin 2) : A.group (C.chosen p b i) = C.role b :=
  C.grouped _ _ _

theorem fits (rows : Cube.Land.Rows E target left n g) (p : Assign) :
    C.top.asTop.Fits n (C.chosen p) C.top.lower C.top.upper := by
  constructor
  · intro b i
    have hy := C.selected p b i
    have lt := rows.positive _ hy
    change 0 < C.chosen p b i ∧ C.chosen p b i ≤ n ∧
      (C.top.c b i).lo ≤ C.chosen p b i - 1 ∧ C.chosen p b i ≤ (C.top.c b i).hi
    exact ⟨by omega, rows.labels_le _ hy,
      (C.start ((p b).symm i) b i).1.trans (Nat.le_sub_one_of_lt lt),
      (C.position ((p b).symm i) b i).2⟩
  · intro v _
    exact ⟨C.order v, rows.points_le _ (C.points_at v).2, le_rfl, le_rfl⟩

theorem outside (p : Assign) (b : Bool) (i v : Fin 2) :
    C.top.upper v < left (C.chosen p b i) ∨ C.chosen p b i < C.top.lower v := by
  rcases C.top.cq_apart b i v with h | h
  · exact Or.inr ((C.position ((p b).symm i) b i).2.trans_lt h)
  · exact Or.inl (Nat.lt_of_lt_of_le h (C.start ((p b).symm i) b i).1)

theorem incident (p : Assign) (s u : Fin j → Bool → Fin 2 → ℕ) :
    ∀ b i, (C.chosen p b i,
      terminalMate (Cube.Arrange.low (C.chosen p) C.top.lower s)
        (Cube.Arrange.high (C.chosen p) C.top.upper u) p b i) ∈ E := by
  intro b i
  cases b
  · exact C.low _ _
  · exact C.high _ _

variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : Set (Finset V)} {Y : Finset V} {a : ArmParams}
    {z : Arms G F Y 0 a} {cap : ℕ} {fr : Frame z.t}

theorem landings (r : Cube.Land.Resources z j cap fr E) (ends : Cube.Twin.Ends r left)
    {O : Order j 2} (all : ∀ v, O.has v = true) (p : Assign)
    (s u : Fin j → Bool → Fin 2 → ℕ) :
    Cube.Opening.Landings r O (Cube.Arrange.low (C.chosen p) C.top.lower s)
      (Cube.Arrange.high (C.chosen p) C.top.upper u) (C.chosen p)
      (Cube.Twin.exceptions z.t C.top) := by
  refine ⟨by decide,all,fun _ _ => rfl,fun _ _ => rfl,?_,Cube.Twin.exceptions_free C.top⟩
  intro b i v
  have side := C.outside p b i v
  have le : C.top.lower v ≤ C.top.upper v := (C.top.q v).le
  obtain ⟨hl,hr⟩ := ends _ (C.selected p b i)
  simp only [Cube.Arrange.low_gap,Cube.Arrange.high_gap,Band.points,mem_Icc,hl,hr]
  omega

end LargeTransversals.Upper.Poly.Collision

end

end

section

noncomputable section

/-!
# Exclusion of a collision in a compatible pair of groups

A terminal signature is tested using a single panel. Its group data
refer to the full ancestral columns, before the actual gates and
permutations are known. Restricting to the reachable parent chains
only shrinks the column intervals. The same obstacles therefore permit
a simultaneous choice of strips through every generation.
-/

namespace LargeTransversals.Upper.Poly

open Finset Search Inherit Wiring Cube.Terminal Cube.Hull

variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : Set (Finset V)} {X : Finset V} {a : ArmParams}
    {z : Arms G F X 0 a} {M cap j : ℕ} {fr : Frame z.t}
    {E : Table} {target left : ℕ → ℕ} {g : ℕ}
    {A : Panel j} {L : Ladder z M cap j fr A.group}

namespace Collision

variable (C : Collision A E target left (Twin.endpoints L))
    (r : Cube.Land.Resources z j cap fr E) (hj : 0 < j)

abbrev members (b : Bool) := L.fiber 0 (C.role b)

include r in
theorem nonempty (b : Bool) : (C.members b).Nonempty := by
  unfold members
  rw [L.fiber_top]
  exact ⟨C.gate 0 b 0,mem_filter.mpr ⟨r.roots (C.label 0 b 0),C.grouped 0 b 0⟩⟩

include r in
theorem assigned (p : Assign) (b : Bool) (i : Fin 2) : C.chosen p b i ∈ C.members b := by
  unfold members
  rw [L.fiber_top]
  exact mem_filter.mpr ⟨r.roots (C.selected p b i),C.current p b i⟩

def family := Family.polyLocal L hj C.role C.members (fun _ => Subset.rfl) (C.nonempty r)

/-- Every full column has its two endpoints in the list of the
appropriate group. A top obstacle can therefore meet at most one
column per group and level. -/
theorem bank_thin :
    Thin (Family.polyBank L hj C.role (C.nonempty r)) C.top.obstacles := by
  apply thin_of_endpoints
  intro o ho l b i
  rw [Family.polySlots]
  exact ⟨C.clear b _ ((Twin.mem_endpoints L).mpr ⟨l,i,Or.inl rfl⟩) _ ho,
    C.clear b _ ((Twin.mem_endpoints L).mpr ⟨l,i,Or.inr rfl⟩) _ ho⟩

theorem thin : Thin (C.family r hj) C.top.obstacles :=
  (C.bank_thin r hj).poly_local (fun _ => Subset.rfl) (C.nonempty r)

theorem plan (zn : Zoned A L) :
    Nonempty (Cube.Arrange.TerminalPlan (C.family r hj) C.top.asTop) := by
  obtain ⟨p⟩ := zn.pick_local hj C.role C.members (fun _ => Subset.rfl)
    (C.nonempty r) C.compat C.top.obstacles C.top.count (C.thin r hj)
  exact Cube.Arrange.terminal C.top hj p

end Collision

namespace Twin

theorem noCollision (L : Ladder z M cap j fr A.group) (zn : Zoned A L)
    (r : Cube.Land.Resources z j cap fr E) (rows : Cube.Land.Rows E target left z.t.p.length g)
    (ends : Cube.Twin.Ends r left) (hj : 0 < j) (depth : j ≤ M)
    (charge : 4*((z.hi-z.lo)+12*M*cap+12*cap) < z.d.length)
    (pos : 0 < cap) (budget : g ≤ cap) :
    Collision A E target left (endpoints L) → False := by
  intro C
  obtain ⟨P⟩ := C.plan r hj zn
  unfold Collision.family at P
  let B := Cube.Twin.exceptions z.t C.top
  have few : B.card ≤ 100 := (Cube.Twin.exceptions_card z.t C.top).trans (by decide)
  refine P.polyExclude depth charge pos (C.fits rows P.a) (C.assigned r P.a) few
    (fun i _ => (C.short rows i).trans budget)
    (fun b i => Cube.Twin.gate_free r ends rows.positive B (C.selected P.a b i))
    (fun i _ => Cube.Twin.exceptions_free _ i) ?_
  intro s u lo hi R ports v p circuit
  exact Cube.Opening.terminal circuit (C.landings r ends P.all P.a s u) ports
    (C.incident P.a s u)

end Twin

end LargeTransversals.Upper.Poly

end

end

section

noncomputable section

/-!
# Identification of the terminal target in every panel

The identification threshold is common to all panels. Each application
uses the complete column sets of its own ladder and the common physical
history of the fresh search.
-/

namespace LargeTransversals.Upper.Poly.Twin

open Finset Filter Search Inherit Cube.Terminal

variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : Set (Finset V)} {X : Finset V} {a : ArmParams}
    {z : Arms G F X 0 a} {M cap j k : ℕ} {fr : Frame z.t}
    {E : Table} {target left : ℕ → ℕ} {g : ℕ}
    {A : Panel j}

theorem coding (id : Identifies k) (L : Ladder z M cap j fr A.group) (zn : Zoned A L)
    (r : Cube.Land.Resources z j cap fr E) (rows : Cube.Land.Rows E target left z.t.p.length g)
    (ends : Cube.Twin.Ends r left) (anchors : Cube.Twin.Anchors fr E target)
    (hj : 0 < j) (depth : j ≤ M)
    (charge : 4*((z.hi-z.lo)+12*M*cap+12*cap) < z.d.length)
    (pos : 0 < cap) (budget : g ≤ cap) (size : z.t.p.length ≤ k^3)
    (order : M ≤ rounds k) :
    Poly.Coding A E target (batch k) (words k) :=
  id A E target left (endpoints L) hj (depth.trans order) size rows
    (count L) (clear L r ends anchors)
    (noCollision L zn r rows ends hj depth charge pos budget)

variable {q : Cube.Joint.Data z.t.reverse} {front : Finset V}

/-- No order data are required from a second panel. -/
theorem coding_fresh (id : Identifies k) (L : Ladder z M cap j fr A.group) (zn : Zoned A L)
    (r : Cube.Fresh.Run q front) (input : Cube.Land.Input z fr q cap)
    (ha : Reserve.Anchored fr) (fixed : Reserve.fixed fr true ⊆ q.fixed)
    (hj : 0 < j) (depth : j ≤ M)
    (charge : 4*((z.hi-z.lo)+12*M*cap+12*cap) < z.d.length)
    (pos : 0 < cap) (budget : q.g ≤ cap) (size : z.t.p.length ≤ k^3)
    (order : M ≤ rounds k) :
    Poly.Coding A r.E (Cube.Fresh.target q) (batch k) (words k) :=
  coding id L zn (Land.resources r input L hj) (Cube.Twin.fresh_rows r)
    (Cube.Twin.fresh_ends r _ rfl) (Cube.Twin.fresh_anchors r ha fixed)
    hj depth charge pos budget size order

/-- The physical inputs are shared, while the previous column choices
may depend on the current panel index. -/
theorem coding_all (id : Identifies k) {A : Atlas k j}
    (L : ∀ w, Ladder z (rounds k) cap j fr (A w).group)
    (zn : ∀ w, Zoned (A w) (L w))
    (r : Cube.Fresh.Run q front) (input : Cube.Land.Input z fr q cap)
    (ha : Reserve.Anchored fr) (fixed : Reserve.fixed fr true ⊆ q.fixed)
    (hj : 0 < j) (depth : j ≤ rounds k)
    (charge : 4*((z.hi-z.lo)+12*rounds k*cap+12*cap) < z.d.length)
    (pos : 0 < cap) (budget : q.g ≤ cap) (size : z.t.p.length ≤ k^3) :
    ∀ w, Poly.Coding (A w) r.E (Cube.Fresh.target q) (batch k) (words k) :=
  fun w => coding_fresh id (L w) (zn w) r input ha fixed hj depth charge pos budget size le_rfl

end LargeTransversals.Upper.Poly.Twin

end

end
