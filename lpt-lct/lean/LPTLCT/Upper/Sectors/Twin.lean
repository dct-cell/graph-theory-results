module

public import LPTLCT.Upper.Sectors.LandingPart2

@[expose] public section

section

noncomputable section

/-!
# Assigning the two possible occurrences after the order is fixed

Each role uses its own permutation of the two gaps. All the gate
choices in the previous construction remain available for either
permutation, even if the two roles belong to the same supplying group.
-/

namespace LargeTransversals.Upper.Cube.Twin

open Hull Finset Terminal Search Wiring

variable {E : Table} {group target left : ℕ → ℕ} {c w n g j : ℕ}
    {X : ℕ → Fin c → ℕ} {T : ℕ → ℕ → Fin w → ℕ}

theorem geometry (r : Land.Rows E target left n g) : Geometry E target left where
  order := r.ordered
  strict := r.positive
  separate := r.separate
  gap := by
    intro i x h a b ha hb
    obtain ⟨h₁,h₂⟩ := r.avoids _ (Land.point h) _ (Land.label h)
    rcases r.own i x h with hx | hx
    · right
      by_contra! hge
      exact h₁ (le_antisymm (r.ordered hx.le) ((r.ordered hge).trans_eq hb))
    · left
      by_contra! hge
      exact h₂ (le_antisymm (ha.symm.trans_le (r.ordered hge)) (r.ordered hx.le))

def selected (Z : Slot.Twin E group target X T) (a : Assign) (b : Bool) (i : Fin 2) :=
  Z.gate (decide ((a b).symm i = 1)) b i

def Top.lower (A : Top) (i : Fin 2) : ℕ := (A.q i).lo

def Top.upper (A : Top) (i : Fin 2) : ℕ := (A.q i).hi

variable {A : Top} {Z : Slot.Twin E group target X T}

theorem selected_label (Z : Slot.Twin E group target X T) (a : Assign) (b : Bool) (i : Fin 2) :
    selected Z a b i ∈ labels E :=
  Geometry.label Z _ _ _

theorem selected_group (Z : Slot.Twin E group target X T) (a : Assign) (b : Bool) (i : Fin 2) :
    group (selected Z a b i) = Z.role b :=
  Z.member _ _ _

theorem selected_inj (Z : Slot.Twin E group target X T) (a : Assign)
    (b : Bool) (i : Fin 2) (b' : Bool) (i' : Fin 2)
    (h : selected Z a b i = selected Z a b' i') : b = b' ∧ i = i' := by
  by_contra! bad
  exact Z.gate_ne _ _ _ _ _ _ (or_iff_not_imp_left.mpr fun he => bad (by simpa using he)) h

namespace Fit

variable (f : Fit A Z left)
include f

theorem low_point (i : Fin 2) : A.lower i ∈ points E := by
  rw [Top.lower, f.lo]
  exact Geometry.point Z _ _

theorem high_point (i : Fin 2) : A.upper i ∈ points E := by
  rw [Top.upper, f.hi]
  exact Geometry.point Z _ _

theorem same (i : Fin 2) : target (A.lower i) = target (A.upper i) := by
  rw [Top.lower,Top.upper,f.lo,f.hi,Z.landing_target,Z.landing_target]

theorem narrow (r : Land.Rows E target left n g) (i : Fin 2) : A.upper i - A.lower i ≤ g :=
  r.short _ (f.low_point i) _ (f.high_point i) (f.same i)

theorem fits (a : Assign) (hy : ∀ u b i, Z.gate u b i ≤ n)
    (hp : ∀ u b, Z.landing u b ≤ n) : A.asTop.Fits n (selected Z a) A.lower A.upper := by
  constructor
  · intro b i
    let u := decide ((a b).symm i = 1)
    have h := f.strict u b i
    change 0 < Z.gate u b i ∧ Z.gate u b i ≤ n ∧
      (A.c b i).lo ≤ Z.gate u b i - 1 ∧ Z.gate u b i ≤ (A.c b i).hi
    exact ⟨by omega,hy u b i,(f.start u b i).1.trans (by omega),(f.gate u b i).2⟩
  · intro i _
    change (A.q i).lo < (A.q i).hi ∧ (A.q i).hi ≤ n ∧
      (A.q i).lo ≤ (A.q i).lo ∧ (A.q i).hi ≤ (A.q i).hi
    rw [f.lo,f.hi]
    exact ⟨Z.landing_lt _,hp _ _,le_rfl,le_rfl⟩

theorem fits_rows (a : Assign) (r : Land.Rows E target left n g) :
    A.asTop.Fits n (selected Z a) A.lower A.upper :=
  f.fits a (fun u b i => r.labels_le _ (Geometry.label Z u b i))
    (fun u b => r.points_le _ (Geometry.point Z u b))

theorem mate {lo hi : Index j 2 → ℕ} (a : Assign)
    (hlo : ∀ i, lo (.gap i) = A.lower i) (hhi : ∀ i, hi (.gap i) = A.upper i)
    (b : Bool) (i : Fin 2) :
    terminalMate lo hi a b i = Z.landing (decide ((a b).symm i = 1)) b := by
  cases b
  · exact (hlo _).trans (f.lo _)
  · exact (hhi _).trans (f.hi _)

theorem incident {lo hi : Index j 2 → ℕ} (a : Assign)
    (hlo : ∀ i, lo (.gap i) = A.lower i) (hhi : ∀ i, hi (.gap i) = A.upper i) :
    ∀ b i, (selected Z a b i,terminalMate lo hi a b i) ∈ E := by
  intro b i
  rw [f.mate a hlo hhi]
  exact Z.hit _ _ _

theorem outside (a : Assign) (b : Bool) (i k : Fin 2) :
    A.upper k < left (selected Z a b i) ∨ selected Z a b i < A.lower k := by
  let u := decide ((a b).symm i = 1)
  rcases A.cq_apart b i k with h | h
  · exact Or.inr ((f.gate u b i).2.trans_lt h)
  · exact Or.inl (Nat.lt_of_lt_of_le h (f.start u b i).1)

end Fit
end LargeTransversals.Upper.Cube.Twin

end

end

section

noncomputable section

/-!
# Clearance of the full role and target spans

Each old hull extremity is a constant coordinate of one role. Its
comparison with a gate, a window boundary or a landing does not depend
on the occurrence. Thus excluding it at one band and one target
excludes it from their entire spans, including the intervening track.
-/

namespace LargeTransversals.Upper.Cube.Twin

open Finset Hull Terminal Search

variable {E : Table} {group target left : ℕ → ℕ} {c w j R : ℕ}
    {X : ℕ → Fin c → ℕ} {T : ℕ → ℕ → Fin w → ℕ}
    {Z : Slot.Twin E group target X T}

/-- An old end records a physical position disjoint from every selected
issuing band. Its target contains no ordinary landing. -/
structure Clear (E : Table) (target left : ℕ → ℕ) (x : ℕ) : Prop where
  gate : ∀ y ∈ labels E, x < left y ∨ y < x
  gap : ∀ v ∈ points E, target v ≠ target x

namespace Geometry

variable (g : Geometry E target left) {x : ℕ} {b : Bool}

theorem strip_clear (tuple : startTuple X left) (old : Z.Fixed b x) (away : Clear E target left x)
    (d : Bool) : ¬ (g.strip Z d).Has x := by
  rcases away.gate _ (label Z false d 0) with h | h
  · obtain ⟨p,hp⟩ := tuple
    have side (u : Bool) : x < left (Z.gate u d 0) := by
      have e := old.compare u d 0 p.succ
      simp only [Slot.Twin.coordinate_succ,hp] at e
      exact (Slot.mark_gt e).mpr h
    exact fun hx => (lt_min (side false) (side true)).not_ge hx.1
  · have side (u : Bool) : Z.gate u d 1 < x := old.gate_lt h u 1
    exact fun hx => (max_lt (side false) (side true)).not_ge hx.2

theorem span_clear (old : Z.Fixed b x) (away : Clear E target left x) :
    ¬ (g.span Z).Has x := by
  have hg : x < Z.landing false false ∨ Z.landing false true < x := by
    by_contra! h
    apply away.gap _ (point Z false false)
    exact le_antisymm (g.order h.1)
      ((g.order h.2).trans_eq ((Z.landing_target false true).trans
        (Z.landing_target false false).symm))
  rcases hg with h | h
  · exact fun hx => h.not_ge hx.1
  · have h' : Z.landing true true < x := (Slot.mark_gt (old.gap true true)).mpr h
    exact fun hx => h'.not_ge hx.2

theorem clear (tuple : startTuple X left) (old : Z.Fixed b x) (away : Clear E target left x)
    (o : Interval) (ho : o ∈ (g.top Z tuple).obstacles) : ¬ o.Has x := by
  simp only [Top.obstacles,mem_insert,mem_singleton] at ho
  rcases ho with rfl | rfl | rfl
  · exact g.strip_clear tuple old away false
  · exact g.strip_clear tuple old away true
  · exact g.span_clear old away

theorem endpoints (tuple : startTuple X left) (A : Family j R)
    (fixed : ∀ l b i, Z.Fixed b (A.slots l b i).lo ∧ Z.Fixed b (A.slots l b i).hi)
    (away : ∀ l b i, Clear E target left (A.slots l b i).lo ∧
      Clear E target left (A.slots l b i).hi) :
    ∀ o ∈ (g.top Z tuple).obstacles, ∀ l b i,
      ¬o.Has (A.slots l b i).lo ∧ ¬o.Has (A.slots l b i).hi := by
  intro o ho l b i
  exact ⟨g.clear tuple (fixed l b i).1 (away l b i).1 o ho,
    g.clear tuple (fixed l b i).2 (away l b i).2 o ho⟩

end Geometry

namespace Fit

variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : Set (Finset V)} {D : Finset V} {a : ArmParams}
    {z : Arms G F D 0 a} {cap : ℕ} {fr : Inherit.Frame z.t}
    {A : Top} (f : Fit A Z left)
include f

theorem miss (r : Land.Resources z j cap fr E)
    (ends : ∀ y ∈ labels E, (r.band y).lo = left y ∧ (r.band y).hi = y)
    (p : Wiring.Assign) (b : Bool) (i k : Fin 2) :
    A.lower k ∉ (r.band (selected Z p b i)).points ∧
    A.upper k ∉ (r.band (selected Z p b i)).points := by
  have ord : A.lower k ≤ A.upper k := (A.q k).le
  have e := ends _ (selected_label Z p b i)
  have out := f.outside p b i k
  simp only [Inherit.Band.points,mem_Icc,e.1,e.2]
  omega

theorem free (r : Land.Resources z j cap fr E)
    (ends : ∀ y ∈ labels E, (r.band y).lo = left y ∧ (r.band y).hi = y)
    (p : Wiring.Assign) (b : Bool) (i k : Fin 2) :
    z.t.p.getVert (A.lower k) ∉ r.area (selected Z p b i) ∧
    z.t.p.getVert (A.upper k) ∉ r.area (selected Z p b i) := by
  have h := f.miss r ends p b i k
  exact ⟨r.free (f.low_point k) (selected_label Z p b i) h.1,
    r.free (f.high_point k) (selected_label Z p b i) h.2⟩

end Fit
end LargeTransversals.Upper.Cube.Twin

end

end

section

noncomputable section

/-!
# A fixed-length signature covering every previous family

Depths are padded to M. The first coordinate is the physical left
boundary of the current gate. The next two blocks record the lower and
upper endpoint of each earlier slot of the entire supplying group.
-/

namespace LargeTransversals.Upper.Cube.Twin

open Finset Hull Search Inherit Terminal

variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : Set (Finset V)} {X : Finset V} {a : ArmParams}
    {z : Arms G F X 0 a} {M cap j : ℕ} {fr : Frame z.t}
    {E : Table} {group target left : ℕ → ℕ} {n g k : ℕ}
    (L : Ladder z M cap j fr group)

/-- A padded slot coordinate for a group on the current track. -/
def slot (b : ℕ) (p : Fin (M * slotCount M)) : Interval :=
  let s : Fin M × Fin (slotCount M) := finProdFinEquiv.symm p
  if h : s.1.val < j then Bank.slots L b ⟨s.1.val,h⟩ s.2 else .point 0

def index (h : j ≤ M) (l : Fin j) (i : Fin (slotCount M)) : Fin (M * slotCount M) :=
  finProdFinEquiv (l.castLE h, i)

theorem slot_index (h : j ≤ M) (b : ℕ) (l : Fin j) (i : Fin (slotCount M)) :
    slot L b (index h l i) = Bank.slots L b l i := by
  simp only [slot, index, Equiv.symm_apply_apply, Fin.val_castLE, dite_eq_left l.isLt]

theorem slot_bound (b : ℕ) (p : Fin (M * slotCount M)) :
    (slot L b p).hi ≤ z.t.p.length := by
  unfold slot
  dsimp only
  split
  · exact Bank.bound L _ _ _
  · exact Nat.zero_le _

def coordinates (left : ℕ → ℕ) (y : ℕ) : Fin (width M) → ℕ :=
  Fin.cons (left y) (Fin.append (fun p => (slot L (group y) p).lo)
    (fun p => (slot L (group y) p).hi))

theorem coord_left (left : ℕ → ℕ) (y : ℕ) : coordinates L left y 0 = left y := by
  simp only [coordinates,Fin.cons_zero]

theorem tuple (left : ℕ → ℕ) : startTuple (coordinates L left) left :=
  ⟨0, coord_left L left⟩

theorem coord_lo (left : ℕ → ℕ) (y : ℕ) (h : j ≤ M) (l : Fin j) (i : Fin (slotCount M)) :
    coordinates L left y ((index h l i).castAdd (M * slotCount M)).succ =
      (Bank.slots L (group y) l i).lo := by
  rw [coordinates, Fin.cons_succ, Fin.append_left, slot_index]

theorem coord_hi (left : ℕ → ℕ) (y : ℕ) (h : j ≤ M) (l : Fin j) (i : Fin (slotCount M)) :
    coordinates L left y ((index h l i).natAdd (M * slotCount M)).succ =
      (Bank.slots L (group y) l i).hi := by
  rw [coordinates, Fin.cons_succ, Fin.append_right, slot_index]

theorem coordinate_le {y : ℕ} (h : left y ≤ z.t.p.length) :
    ∀ p, coordinates L left y p ≤ z.t.p.length := by
  intro p
  refine Fin.cases ?_ (fun q => ?_) p
  · rwa [coord_left]
  rw [coordinates,Fin.cons_succ]
  refine Fin.addCases (fun i => ?_) (fun i => ?_) q
  · rw [Fin.append_left]
    exact (slot L _ i).le.trans (slot_bound L _ _)
  · rw [Fin.append_right]
    exact slot_bound L _ _

theorem small (r : Land.Rows E target left z.t.p.length g) (hn : z.t.p.length ≤ k^3) :
    ∀ y ∈ labels E, y ≤ k^3 ∧ ∀ p, coordinates L left y p ≤ k^3 := by
  intro y hy
  have h := r.labels_le _ hy
  exact ⟨h.trans hn, fun p => (coordinate_le L ((r.positive _ hy).le.trans h) p).trans hn⟩

abbrev Repeat (L : Ladder z M cap j fr group) (E : Table) (target left : ℕ → ℕ) :=
  Slot.Twin E group target (coordinates L left) emptyTargets

variable {L} (Z : Repeat L E target left)

theorem fixed (h : j ≤ M) (l : Fin j) (b : Bool) (i : Fin (slotCount M)) :
    Z.Fixed b (Bank.slots L (Z.role b) l i).lo ∧
    Z.Fixed b (Bank.slots L (Z.role b) l i).hi := by
  constructor
  · refine Z.fixed_extra b ((index h l i).castAdd (M * slotCount M)).succ ?_
    intro y _ eq
    rw [coord_lo, eq]
  · refine Z.fixed_extra b ((index h l i).natAdd (M * slotCount M)).succ ?_
    intro y _ eq
    rw [coord_hi, eq]

theorem role_nonempty (act : labels E ⊆ fr.roots) (b : Bool) :
    (L.fiber 0 (Z.role b)).Nonempty := by
  rw [L.fiber_top]
  exact ⟨Z.gate false b 0,mem_filter.mpr ⟨act (Geometry.label Z false b 0),rfl⟩⟩

end LargeTransversals.Upper.Cube.Twin

end

end

section

noncomputable section

/-!
# Old slot endpoints are excluded from every obstacle

The bank uses every possible parent of a role's group. Its two
extremities are attained by real bands, possibly different ones.
Each such band is held in the old reservation and both ends are
stationary. The first fact keeps it out of the current starts, and
the second keeps each extremity out of the targets of the test.
-/

namespace LargeTransversals.Upper.Cube.Twin

open Finset Hull Search Inherit Terminal

variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : Set (Finset V)} {X : Finset V} {a : ArmParams}
    {z : Arms G F X 0 a} {M cap j : ℕ} {fr : Frame z.t}
    {E : Table} {group target left : ℕ → ℕ} {g : ℕ}
    (L : Ladder z M cap j fr group)

/-- Ordinary targets cannot contain a stationary position from an
earlier band. The whole intervening interval may be reserved. -/
def Anchors (fr : Frame z.t) (E : Table) (target : ℕ → ℕ) : Prop :=
  ∀ B ∈ fr.anchors, ∀ v ∈ B.cuts, ∀ x ∈ points E, target x ≠ target v

def Ends (r : Land.Resources z j cap fr E) (left : ℕ → ℕ) : Prop :=
  ∀ y ∈ labels E, (r.band y).lo = left y ∧ (r.band y).hi = y

theorem inherited {l : ℕ} (hl : l ≤ j) :
    (L.frame l).anchors ⊆ fr.anchors ∧ (L.frame l).reserve ⊆ fr.reserve := by
  induction l with
  | zero => rw [L.top]; exact ⟨Subset.rfl, Subset.rfl⟩
  | succ l ih =>
    let u : Fin j := ⟨l,hl⟩
    obtain ⟨ha,hr⟩ := ih (Nat.le_of_succ_le hl)
    exact ⟨(L.layer u).inheritAnchors.trans ha,(L.layer u).inheritReserve.trans hr⟩

theorem endpoint_clear (r : Land.Resources z j cap fr E) (ends : Ends r left)
    (anchors : Anchors fr E target)
    {l : Fin j} {p v : ℕ} (hp : p ∈ (L.layer l).pool)
    (hv : v = ((L.layer l).band p).lo ∨ v = ((L.layer l).band p).hi) :
    Clear E target left v := by
  let B := (L.layer l).band p
  obtain ⟨ha,hr⟩ := inherited L l.isLt.le
  have hc : v ∈ B.cuts := by
    change v = B.lo ∨ v = B.hi at hv
    simp only [Band.cuts,mem_insert,mem_singleton]
    unfold Band.lo Band.hi at hv
    omega
  have hi : B.lo ≤ v ∧ v ≤ B.hi := by
    have hl : B.lo ≤ B.hi := (min_le_left _ _).trans (le_max_left _ _)
    change v = B.lo ∨ v = B.hi at hv
    omega
  have hres : z.t.p.getVert v ∈ fr.reserve :=
    hr ((L.layer l).enlarge p hp ((L.layer l).held p hp
      (z.t.mem_span.mpr ⟨v,hi.1,hi.2,rfl⟩)))
  refine ⟨?_,anchors B (ha ((L.layer l).fixed p hp)) v hc⟩
  intro y hy
  by_contra! hin
  obtain ⟨h₁,h₂⟩ := ends _ hy
  exact disjoint_left.mp (r.away _ hy) (r.held _ hy
    (z.t.mem_span.mpr ⟨v,h₁.trans_le hin.1,hin.2.trans_eq h₂.symm,rfl⟩))
    (mem_union_left _ hres)

theorem bank_clear (r : Land.Resources z j cap fr E) (ends : Ends r left)
    (anchors : Anchors fr E target) (b : ℕ) (active : (L.fiber 0 b).Nonempty)
    (l : Fin j) (i : Fin (slotCount M)) :
    Clear E target left (Bank.slots L b l i).lo ∧
      Clear E target left (Bank.slots L b l i).hi := by
  obtain ⟨p,hp,ep⟩ := Bank.lo L active l i
  obtain ⟨q,hq,eq⟩ := Bank.hi L active l i
  exact ⟨endpoint_clear L r ends anchors (L.eligible hp) (Or.inl ep),
    endpoint_clear L r ends anchors (L.eligible hq) (Or.inr eq)⟩

variable {L} (Z : Repeat L E target left) (rows : Land.Rows E target left z.t.p.length g)
    (r : Land.Resources z j cap fr E) (hj : 0 < j)

/-- Current choices and all old slots for both roles. -/
def top : Top := (geometry rows).top Z (tuple L left)

def family := Family.ofLadder L hj Z.role (role_nonempty Z r.roots)

theorem fits : Fit (top Z rows) Z left := (geometry rows).fit Z (tuple L left)

theorem endpoints (ends : Ends r left) (anchors : Anchors fr E target) (h : j ≤ M) :
    ∀ o ∈ (top Z rows).obstacles, ∀ l b i,
      ¬o.Has ((family Z r hj).slots l b i).lo ∧ ¬o.Has ((family Z r hj).slots l b i).hi := by
  apply (geometry rows).endpoints (tuple L left)
  · exact fixed Z h
  · exact fun l b i => bank_clear L r ends anchors (Z.role b) (role_nonempty Z r.roots b) l i

theorem available (ends : Ends r left) (anchors : Anchors fr E target) (h : j ≤ M) :
    Nonempty (Pick (family Z r hj) (top Z rows).obstacles) :=
  Hull.selection h (by unfold slotCount; omega) _ _ (top Z rows).count
    (thin_of_endpoints (endpoints Z rows r hj ends anchors h))

end LargeTransversals.Upper.Cube.Twin

end

end

section

noncomputable section

/-! # Passing a repeated signature to the terminal wiring test -/

namespace LargeTransversals.Upper.Cube.Twin

open Finset Hull Search Inherit Terminal Wiring

variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : Set (Finset V)} {X : Finset V} {a : ArmParams}
    {z : Arms G F X 0 a} {M cap j : ℕ} {fr : Frame z.t}
    {E : Table} {group target left : ℕ → ℕ} {g : ℕ}
    {L : Ladder z M cap j fr group}

def members (Z : Repeat L E target left) (b : Bool) := L.fiber 0 (Z.role b)

def localFamily (Z : Repeat L E target left) (r : Land.Resources z j cap fr E) (hj : 0 < j) :=
  Family.ofLocal L hj Z.role (members Z) (fun _ => Subset.rfl) (role_nonempty Z r.roots)

/-- Shrinking an old slot to the options actually available from a role
preserves the bound of one affected slot for each obstacle. -/
theorem local_thin (Z : Repeat L E target left) (rows : Land.Rows E target left z.t.p.length g)
    (r : Land.Resources z j cap fr E) (ends : Ends r left)
    (anchors : Anchors fr E target) (hj : 0 < j) (h : j ≤ M) :
    Thin (localFamily Z r hj) (top Z rows).obstacles := by
  have thin := thin_of_endpoints (A := family Z r hj) (endpoints Z rows r hj ends anchors h)
  intro l b o ho i k hik
  have sub (u) : ((family Z r hj).slots l b u).Contains ((localFamily Z r hj).slots l b u) :=
    Family.local_inside L hj Z.role (members Z) (fun _ => Subset.rfl)
      (role_nonempty Z r.roots) l b u
  exact (thin l b o ho i k hik).imp (fun hi => hi.sub (sub i) (.refl _))
    (fun hk => hk.sub (sub k) (.refl _))

theorem plan (Z : Repeat L E target left) (rows : Land.Rows E target left z.t.p.length g)
    (r : Land.Resources z j cap fr E) (ends : Ends r left)
    (anchors : Anchors fr E target) (hj : 0 < j) (h : j ≤ M) :
    Nonempty (Arrange.TerminalPlan (localFamily Z r hj) (top Z rows).asTop) := by
  obtain ⟨p⟩ := Hull.selection h (by unfold slotCount; omega) _ _ (top Z rows).count
    (local_thin Z rows r ends anchors hj h)
  exact Arrange.terminal (top Z rows) hj p

theorem roots (Z : Repeat L E target left) (r : Land.Resources z j cap fr E)
    (a : Assign) (b : Bool) (i : Fin 2) : selected Z a b i ∈ fr.roots :=
  r.roots (selected_label Z a b i)

theorem assigned (Z : Repeat L E target left) (r : Land.Resources z j cap fr E)
    (a : Assign) (b : Bool) (i : Fin 2) : selected Z a b i ∈ L.fiber 0 (Z.role b) := by
  rw [L.fiber_top]
  exact mem_filter.mpr ⟨roots Z r a b i,selected_group Z a b i⟩

/-- All contacts of the selected test can be protected before choosing
the older assignments. Four exceptional vertices suffice. -/
def exceptions {P : Finset V} (t : Track G P 0) (A : Top) : Finset V :=
  (univ.image (fun i => t.p.getVert (A.lower i))) ∪
    (univ.image (fun i => t.p.getVert (A.upper i)))

omit [Fintype V] in
theorem exceptions_card {P : Finset V} (t : Track G P 0) (A : Top) :
    (exceptions t A).card ≤ 4 :=
  (card_union_le _ _).trans ((Nat.add_le_add card_image_le card_image_le).trans (by simp))

theorem exceptions_free (A : Top) (k : Fin 2) :
    z.t.p.getVert (A.lower k) ∉ region fr (exceptions z.t A) ∧
    z.t.p.getVert (A.upper k) ∉ region fr (exceptions z.t A) := by
  constructor
  · exact fun h => (mem_sdiff.mp h).2 (mem_union_left _
      (mem_image_of_mem (fun i => z.t.p.getVert (A.lower i)) (mem_univ k)))
  · exact fun h => (mem_sdiff.mp h).2 (mem_union_right _
      (mem_image_of_mem (fun i => z.t.p.getVert (A.upper i)) (mem_univ k)))

variable {c w : ℕ} {coords : ℕ → Fin c → ℕ} {T : ℕ → ℕ → Fin w → ℕ}
    {Z : Slot.Twin E group target coords T} {A : Top}

theorem Fit.landings (f : Fit A Z left) (r : Land.Resources z j cap fr E)
    (ends : Ends r left) {O : Order j 2} (all : ∀ i, O.has i = true)
    (p : Assign) (s u : Fin j → Bool → Fin 2 → ℕ) :
    Opening.Landings r O (Arrange.low (selected Z p) A.lower s)
      (Arrange.high (selected Z p) A.upper u) (selected Z p) (exceptions z.t A) :=
  ⟨by decide, all, fun _ _ => rfl, fun _ _ => rfl,
    f.miss r ends p, exceptions_free A⟩

theorem Fit.edges (f : Fit A Z left) (p : Assign) (s u : Fin j → Bool → Fin 2 → ℕ) :
    ∀ b i, (selected Z p b i, terminalMate (Arrange.low (selected Z p) A.lower s)
      (Arrange.high (selected Z p) A.upper u) p b i) ∈ E :=
  f.incident p (fun _ => rfl) (fun _ => rfl)

end LargeTransversals.Upper.Cube.Twin

end

end

section

noncomputable section

/-! # Original track coordinates of a fresh run -/

namespace LargeTransversals.Upper.Cube.Twin

open Finset Hull Search Inherit Terminal Wiring

variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : Set (Finset V)} {X : Finset V} {a : ArmParams}
    {z : Arms G F X 0 a} {M cap j : ℕ} {fr : Frame z.t}
    {q : Joint.Data z.t.reverse} {front : Finset V} {group : ℕ → ℕ}
    {E : Table} {target left : ℕ → ℕ} {k : ℕ}

theorem fresh_anchors (r : Fresh.Run q front) (ha : Reserve.Anchored fr)
    (fixed : Reserve.fixed fr true ⊆ q.fixed) :
    Anchors fr r.E (Fresh.target q) :=
  Land.Input.anchors r ha fixed

theorem fresh_rows (r : Fresh.Run q front) :
    Land.Rows r.E (Fresh.target q) (Land.left q) z.t.p.length q.g :=
  (Land.reverse_length z) ▸ Land.rows r

theorem fresh_ends (r : Fresh.Run q front)
    (s : Land.Resources z j cap fr r.E) (eq : s.band = Land.band q) :
    Ends s (Land.left q) := by
  intro y hy
  have lt := Land.lower r.valid (r.E_labels hy)
  rw [eq]
  exact ⟨min_eq_right lt.le,max_eq_left lt.le⟩

theorem fresh_small (L : Ladder z M cap j fr group) (r : Fresh.Run q front)
    (size : z.t.p.length ≤ k^3) :
    ∀ y ∈ labels r.E, y ≤ k^3 ∧ ∀ p, coordinates L (Land.left q) y p ≤ k^3 :=
  small L (fresh_rows r) size

/-- The two exposed ends of any selected gate are already in its
current physical area, hence free of every ancestral reservation. -/
theorem gate_free (r : Land.Resources z j cap fr E) (ends : Ends r left)
    (u : ∀ y ∈ labels E, left y < y)
    (B : Finset V) {y : ℕ} (hy : y ∈ labels E) :
    z.t.p.getVert (y-1) ∉ region fr B ∧ z.t.p.getVert y ∉ region fr B := by
  obtain ⟨hl,hr⟩ := ends _ hy
  have h := u _ hy
  have area (p : ℕ) (lo : left y ≤ p) (hi : p ≤ y) : z.t.p.getVert p ∉ region fr B := by
    intro hv
    exact disjoint_left.mp (r.away y hy)
      (r.held y hy (z.t.mem_span.mpr ⟨p,hl.trans_le lo,hi.trans_eq hr.symm,rfl⟩))
      (mem_union_left _ (mem_sdiff.mp hv).1)
  exact ⟨area _ (by omega) (by omega),area _ h.le le_rfl⟩

end LargeTransversals.Upper.Cube.Twin

end

end

section

noncomputable section

/-!
# A repeated two-role signature contradicts maximality

First choose the ancestral strips and a terminal plan. Only then select
the actual occurrence at each place, according to that plan. Exclude the
four physical landing vertices from every older job and replay all four
fresh histories. This works also when both roles have the same group.
-/

namespace LargeTransversals.Upper.Cube.Twin

open Finset Hull Search Inherit Terminal Wiring

variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : Set (Finset V)} {X : Finset V} {a : ArmParams}
    {z : Arms G F X 0 a} {M cap j : ℕ} {fr : Frame z.t}
    {E : Table} {group target left : ℕ → ℕ} {g : ℕ}

/-- Exclusion in physical coordinates for arbitrary ordinary contacts. -/
theorem noRepeat (L : Ladder z M cap j fr group)
    (rows : Land.Rows E target left z.t.p.length g)
    (r : Land.Resources z j cap fr E) (ends : Ends r left)
    (anchors : Anchors fr E target) (hj : 0 < j) (depth : j ≤ M)
    (charge : 4*((z.hi-z.lo)+12*M*cap+12*cap) < z.d.length)
    (pos : 0 < cap) (budget : g ≤ cap) :
    Repeat L E target left → False := by
  intro Z
  obtain ⟨P⟩ := plan Z rows r ends anchors hj depth
  unfold localFamily at P
  have f := fits Z rows
  let B := exceptions z.t (top Z rows)
  have small : B.card ≤ 100 := (exceptions_card z.t (top Z rows)).trans (by decide)
  refine P.exclude depth charge pos (f.fits_rows P.a rows) (assigned Z r P.a) small
    (fun i _ => (f.narrow rows i).trans budget)
    (fun b i => gate_free r ends rows.positive B (selected_label Z P.a b i))
    (fun i _ => exceptions_free _ i) ?_
  intro s u lo hi R ports v p circuit
  exact Opening.terminal circuit (f.landings r ends P.all P.a s u) ports
    (f.edges P.a s u)

variable {q : Joint.Data z.t.reverse} {front : Finset V}

/-- Application to the physical terminal table of a completed search. -/
theorem noRepeat_fresh (L : Ladder z M cap j fr group) (r : Fresh.Run q front)
    (input : Land.Input z fr q cap) (ha : Reserve.Anchored fr)
    (fixed : Reserve.fixed fr true ⊆ q.fixed) (hj : 0 < j) (depth : j ≤ M)
    (charge : 4*((z.hi-z.lo)+12*M*cap+12*cap) < z.d.length)
    (pos : 0 < cap) (budget : q.g ≤ cap) :
    Repeat L r.E (Fresh.target q) (Land.left q) → False :=
  noRepeat L (fresh_rows r) (Land.resources r input L hj)
    (fresh_ends r _ rfl) (fresh_anchors r ha fixed) hj depth charge pos budget

end LargeTransversals.Upper.Cube.Twin

end

end
