module

public import LPTLCT.Upper.Sectors.SlotPart1
public import LPTLCT.Upper.Sectors.TerminalPart1

@[expose] public section

section

noncomputable section

/-!
# A repeated two-list signature

The two lists may belong to the same group. Pair them in increasing order
before extraction, keeping only the first component at places 0 and 1
and the second at places 2 and 3 for the physical test. The anchor itself
still records both components of place 0.
-/

namespace LargeTransversals.Upper.Cube.Slot

open Finset Terminal

variable {E : Table} {group target : ℕ → ℕ} {c w : ℕ}

/-- A pair of ordered supplier lists at a single target. -/
structure Occurrence (E : Table) (group target : ℕ → ℕ) where
  x : ℕ
  y : ℕ
  lt : x < y
  same : target x = target y
  first : Fin 4 → ℕ
  second : Fin 4 → ℕ
  increasing : StrictMono first
  increasing' : StrictMono second
  separate : ∀ i j, first i ≠ second j
  left : ∀ i, (first i,x) ∈ E
  right : ∀ i, (second i,y) ∈ E
  classL : ∀ i, group (first i) = group (first 0)
  classR : ∀ i, group (second i) = group (second 0)

namespace Occurrence

variable (A : Occurrence E group target)

def label (i : Fin 4) := if i.val < 2 then A.first i else A.second i

def land (i : Fin 4) := if i.val < 2 then A.x else A.y

theorem supplies (i : Fin 4) : (A.label i,A.land i) ∈ E := by
  unfold label land
  split
  · exact A.left _
  · exact A.right _

theorem injective : Function.Injective A.label := by
  intro i j
  unfold label
  split <;> split
  · exact fun e => A.increasing.injective e
  · exact fun e => (A.separate _ _ e).elim
  · exact fun e => (A.separate _ _ e.symm).elim
  · exact fun e => A.increasing'.injective e

theorem role (i : Fin 4) : group (A.label i) =
    if i.val < 2 then group (A.first 0) else group (A.second 0) := by
  unfold label
  split
  · exact A.classL _
  · exact A.classR _

end Occurrence

/-- Always include the label itself as coordinate zero. -/
def line (X : ℕ → Fin c → ℕ) (p : ℕ) : Fin (c+1) → ℕ := Fin.cons p (X p)

@[simp] theorem line_zero (X : ℕ → Fin c → ℕ) (p : ℕ) : line X p 0 = p := by
  simp [line]

@[simp] theorem line_succ (X : ℕ → Fin c → ℕ) (p : ℕ) (i : Fin c) :
    line X p i.succ = X p i := by
  simp [line]

/-- The two observations are always available as the first target coordinates. -/
def receiver (T : ℕ → ℕ → Fin w → ℕ) (x y : ℕ) : Fin (w+2) → ℕ :=
  Fin.cons x (Fin.cons y (T x y))

/-- First two places supply the left landing, last two the right one. -/
def SameRole (i j : Fin 4) : Prop := i.val < 2 ↔ j.val < 2

/-- For each place one can independently use either occurrence. Every
comparison, including against the target boundaries of either occurrence,
agrees with that at the first occurrence. -/
structure Twin (E : Table) (group target : ℕ → ℕ) (X : ℕ → Fin c → ℕ)
    (T : ℕ → ℕ → Fin w → ℕ) where
  atTarget : Bool → Occurrence E group target
  earlier : (atTarget false).x < (atTarget true).x
  different : target (atTarget false).x ≠ target (atTarget true).x
  anchorL : ∀ u, (atTarget u).first 0 = (atTarget false).first 0
  anchorR : ∀ u, (atTarget u).second 0 = (atTarget false).second 0
  compare : ∀ u v i j, (i = j → u = v) → ∀ p q,
    mark (line X ((atTarget u).label i) p) (line X ((atTarget v).label j) q) =
    mark (line X ((atTarget false).label i) p) (line X ((atTarget false).label j) q)
  inside : ∀ i j, SameRole i j → ∀ p q,
    mark (line X ((atTarget false).label i) p) (line X ((atTarget false).label i) q) =
    mark (line X ((atTarget false).label j) p) (line X ((atTarget false).label j) q)
  pairs : ∀ i j i' j', i < j → i' < j' → SameRole i i' → SameRole j j' → ∀ p q,
    mark (line X ((atTarget false).label i) p) (line X ((atTarget false).label j) q) =
    mark (line X ((atTarget false).label i') p) (line X ((atTarget false).label j') q)
  boundary : ∀ u v i j, SameRole i j → ∀ p q,
    mark (line X ((atTarget u).label i) p)
      (receiver T (atTarget v).x (atTarget v).y q) =
    mark (line X ((atTarget false).label j) p)
      (receiver T (atTarget false).x (atTarget false).y q)

namespace Twin

variable {X : ℕ → Fin c → ℕ} {T : ℕ → ℕ → Fin w → ℕ} (Z : Twin E group target X T)

def selected (take : Fin 4 → Bool) (i : Fin 4) := (Z.atTarget (take i)).label i

theorem compare_selected (take : Fin 4 → Bool) (i j : Fin 4) (p q : Fin (c+1)) :
    mark (line X (Z.selected take i) p) (line X (Z.selected take j) q) =
    mark (line X ((Z.atTarget false).label i) p)
      (line X ((Z.atTarget false).label j) q) :=
  Z.compare _ _ i j (congrArg take) p q

theorem positions (take : Fin 4 → Bool) (i j : Fin 4) :
    mark (Z.selected take i) (Z.selected take j) =
    mark ((Z.atTarget false).label i) ((Z.atTarget false).label j) := by
  simpa using Z.compare_selected take i j 0 0

theorem injective (take : Fin 4 → Bool) : Function.Injective (Z.selected take) := by
  intro i j e
  exact (Z.atTarget false).injective ((mark_eq (Z.positions take i j)).mp e)

theorem group_eq (u v : Bool) (i : Fin 4) :
    group ((Z.atTarget u).label i) = group ((Z.atTarget v).label i) := by
  rw [(Z.atTarget u).role i, (Z.atTarget v).role i, Z.anchorL u, Z.anchorL v,
    Z.anchorR u, Z.anchorR v]

theorem supplies (take : Fin 4 → Bool) (i : Fin 4) :
    (Z.selected take i,(Z.atTarget (take i)).land i) ∈ E :=
  (Z.atTarget _).supplies _

end Twin

end LargeTransversals.Upper.Cube.Slot

end

end

section

noncomputable section

/-!
# The four current gates in a terminal test

The occurrence bit selects the target. The role bit selects its earlier
or later landing. Each role has two gates in fixed increasing order, and
the two role pairs do not interlace.
-/

namespace LargeTransversals.Upper.Cube.Slot.Twin

open Finset Terminal

variable {E : Table} {group target : ℕ → ℕ} {c w : ℕ}
    {X : ℕ → Fin c → ℕ} {T : ℕ → ℕ → Fin w → ℕ}

def addr (b : Bool) (i : Fin 2) : Fin 4 :=
  if b then ⟨2+i.val, by omega⟩ else ⟨i.val, by omega⟩

theorem addr_same (b : Bool) (i j : Fin 2) : SameRole (addr b i) (addr b j) := by
  cases b <;> simp [addr, SameRole] <;> omega

theorem addr_lt (i j : Fin 2) : addr false i < addr true j := by
  simp [addr]
  omega

theorem addr_strict (b : Bool) : StrictMono (addr b) := by
  intro i j h
  cases b <;> simpa [addr] using h

theorem addr_inj {b d : Bool} {i j : Fin 2} (e : addr b i = addr d j) : b = d ∧ i = j := by
  by_cases h : b = d
  · subst d
    exact ⟨rfl, (addr_strict b).injective e⟩
  cases b <;> cases d
  · exact (h rfl).elim
  · exact ((addr_lt i j).ne e).elim
  · exact ((addr_lt j i).ne' e).elim
  · exact (h rfl).elim

variable (Z : Twin E group target X T)

def gate (u b : Bool) (i : Fin 2) := (Z.atTarget u).label (addr b i)

def landing (u b : Bool) := if b then (Z.atTarget u).y else (Z.atTarget u).x

def role (b : Bool) := group (Z.gate false b 0)

def coordinate (u b : Bool) (i : Fin 2) (p : Fin (c+1)) :=
  line X (Z.gate u b i) p

@[simp] theorem coordinate_zero (u b : Bool) (i : Fin 2) :
    Z.coordinate u b i 0 = Z.gate u b i := line_zero _ _

@[simp] theorem coordinate_succ (u b : Bool) (i : Fin 2) (p : Fin c) :
    Z.coordinate u b i p.succ = X (Z.gate u b i) p := line_succ _ _ _

theorem hit (u b : Bool) (i : Fin 2) : (Z.gate u b i,Z.landing u b) ∈ E := by
  have h := (Z.atTarget u).supplies (addr b i)
  have he : (Z.atTarget u).land (addr b i) = Z.landing u b := by
    cases b <;> simp [addr,Occurrence.land,landing] <;> omega
  rw [he] at h
  exact h

theorem landing_lt (u : Bool) : Z.landing u false < Z.landing u true := (Z.atTarget u).lt

theorem landing_target (u b : Bool) : target (Z.landing u b) = target (Z.atTarget u).x := by
  cases b
  · rfl
  · exact (Z.atTarget u).same.symm

theorem landing_before (ord : Monotone target) : Z.landing false true < Z.landing true false := by
  have h := (ord Z.earlier.le).lt_of_ne Z.different
  rw [← Z.landing_target false true, ← Z.landing_target true false] at h
  exact lt_of_not_ge (fun e => (ord e).not_gt h)

theorem member (u b : Bool) (i : Fin 2) : group (Z.gate u b i) = Z.role b := by
  unfold role gate
  rw [Z.group_eq u false, (Z.atTarget false).role, (Z.atTarget false).role]
  simp only [show (addr b i).val < 2 ↔ (addr b 0).val < 2 from addr_same b i 0]

theorem cross (u v b d : Bool) (i j : Fin 2) (hne : b ≠ d ∨ i ≠ j)
    (p q : Fin (c+1)) :
    mark (Z.coordinate u b i p) (Z.coordinate v d j q) =
    mark (Z.coordinate false b i p) (Z.coordinate false d j q) := by
  apply Z.compare
  intro he
  obtain ⟨h,r⟩ := addr_inj he
  exact (hne.elim (· h) (· r)).elim

theorem gate_ne (u v b d : Bool) (i j : Fin 2) (hne : b ≠ d ∨ i ≠ j) :
    Z.gate u b i ≠ Z.gate v d j := by
  have h := Z.cross u v b d i j hne 0 0
  simp only [coordinate_zero] at h
  intro e
  have he := (Z.atTarget false).injective ((mark_eq h).mp e)
  obtain ⟨r,s⟩ := addr_inj he
  exact hne.elim (· r) (· s)

theorem gate_lt (u v b : Bool) : Z.gate u b 0 < Z.gate v b 1 := by
  have e := Z.cross u v b b 0 1 (Or.inr (by decide)) 0 0
  simp only [coordinate_zero] at e
  apply (mark_lt e).mpr
  have h := addr_strict b (by decide : (0 : Fin 2) < 1)
  cases b
  · exact (Z.atTarget false).increasing h
  · exact (Z.atTarget false).increasing' h

theorem two_roles (u v : Bool) (i j : Fin 2) (p q : Fin (c+1)) :
    mark (Z.coordinate u false i p) (Z.coordinate v true j q) =
    mark (Z.coordinate false false 0 p) (Z.coordinate false true 0 q) :=
  (Z.cross u v false true i j (Or.inl (by decide)) p q).trans
    (Z.pairs _ _ _ _ (addr_lt i j) (addr_lt 0 0) (addr_same false _ _)
      (addr_same true _ _) p q)

/-- All gates of one role lie strictly before all gates of the other,
independently of which occurrence supplies each gate. -/
theorem separate :
    (∀ u v i j, Z.gate u false i < Z.gate v true j) ∨
    (∀ u v i j, Z.gate v true j < Z.gate u false i) := by
  have e (u v : Bool) (i j : Fin 2) :
      mark (Z.gate u false i) (Z.gate v true j) =
      mark (Z.gate false false 0) (Z.gate false true 0) := by
    simpa using Z.two_roles u v i j 0 0
  rcases lt_or_gt_of_ne (Z.gate_ne false false false true 0 0 (Or.inl (by decide))) with h | h
  · exact Or.inl (fun u v i j => (mark_lt (e u v i j)).mpr h)
  · exact Or.inr (fun u v i j => (mark_gt (e u v i j)).mpr h)

theorem same_role (u b : Bool) (i : Fin 2) (p q : Fin (c+1)) :
    mark (Z.coordinate u b i p) (Z.coordinate u b i q) =
    mark (Z.coordinate false b 0 p) (Z.coordinate false b 0 q) :=
  (Z.compare u u (addr b i) (addr b i) (fun _ => rfl) p q).trans
    (Z.inside _ _ (addr_same b i 0) p q)

theorem against (u v b : Bool) (i : Fin 2) (p : Fin (c+1)) (q : Fin (w+2)) :
    mark (Z.coordinate u b i p) (receiver T (Z.atTarget v).x (Z.atTarget v).y q) =
    mark (Z.coordinate false b 0 p)
      (receiver T (Z.atTarget false).x (Z.atTarget false).y q) :=
  Z.boundary u v _ _ (addr_same b i 0) p q

theorem to_landing (u v b d : Bool) (i : Fin 2) (p : Fin (c+1)) :
    mark (Z.coordinate u b i p) (Z.landing v d) =
    mark (Z.coordinate false b 0 p) (Z.landing false d) := by
  cases d
  · simpa [receiver,landing] using Z.against u v b i p 0
  · simpa [receiver,landing] using Z.against u v b i p (0 : Fin (w+1)).succ

theorem against_extra (u v b : Bool) (i : Fin 2) (p : Fin (c+1)) (q : Fin w) :
    mark (Z.coordinate u b i p) (T (Z.atTarget v).x (Z.atTarget v).y q) =
    mark (Z.coordinate false b 0 p)
      (T (Z.atTarget false).x (Z.atTarget false).y q) := by
  simpa [receiver] using Z.against u v b i p q.succ.succ

/-- If a role's representative lies outside the first landing gap, every
representative of that role lies on the same side of both gaps. -/
theorem away (b : Bool)
    (h : Z.gate false b 0 < Z.landing false false ∨ Z.landing false true < Z.gate false b 0) :
    (∀ u v i, Z.gate u b i < Z.landing v false) ∨
    (∀ u v i, Z.landing v true < Z.gate u b i) := by
  rcases h with h | h
  · left
    intro u v i
    have e := Z.to_landing u v b false i 0
    simp only [coordinate_zero] at e
    exact (mark_lt e).mpr h
  · right
    intro u v i
    have e := Z.to_landing u v b true i 0
    simp only [coordinate_zero] at e
    exact (mark_gt e).mpr h

theorem outside (ord : Monotone target) (off : ∀ i x, (i,x) ∈ E → target i ≠ target x)
    (b : Bool) :
    (∀ u v i, Z.gate u b i < Z.landing v false) ∨
    (∀ u v i, Z.landing v true < Z.gate u b i) := by
  apply Z.away b
  by_contra! inside
  apply off _ _ (Z.hit false b 0)
  rw [Z.landing_target false b]
  exact le_antisymm ((ord inside.2).trans_eq (Z.landing_target false true))
    ((Z.landing_target false false).symm.trans_le (ord inside.1))

end LargeTransversals.Upper.Cube.Slot.Twin

end

end

section

noncomputable section

/-!
# Fixed endpoints of earlier intervals

A coordinate constant in a group, for instance the end of an old slot
interval, compares in the same way with every gate of a given role.
Both gaps can be handled at once. In particular, avoiding one representative
point suffices to place an entire earlier interval on a fixed side of all
choices of the role.
-/

namespace LargeTransversals.Upper.Cube.Slot.Twin

open Finset Terminal

variable {E : Table} {group target : ℕ → ℕ} {c w : ℕ}
    {X : ℕ → Fin c → ℕ} {T : ℕ → ℕ → Fin w → ℕ}
    {Z : Twin E group target X T} {b d : Bool} {x lo hi : ℕ}

/-- A position recorded as a constant in one of the two roles. -/
def Fixed (Z : Twin E group target X T) (d : Bool) (x : ℕ) : Prop :=
  ∃ q : Fin (c+1), ∀ u i, Z.coordinate u d i q = x

theorem fixed_extra (Z : Twin E group target X T) (d : Bool) (q : Fin c)
    (const : ∀ y ∈ labels E, group y = Z.role d → X y q = x) :
    Z.Fixed d x := by
  refine ⟨q.succ, ?_⟩
  intro u i
  rw [coordinate_succ]
  exact const _ (mem_image.mpr ⟨_, Z.hit u d i, rfl⟩) (Z.member u d i)

namespace Fixed

theorem compare (hx : Z.Fixed d x) (u b : Bool) (i : Fin 2) (p : Fin (c+1)) :
    mark (Z.coordinate u b i p) x = mark (Z.coordinate false b 0 p) x := by
  obtain ⟨q, e⟩ := hx
  by_cases h : b = d
  · subst b
    simpa only [e] using Z.same_role u d i p q
  cases b <;> cases d
  · exact (h rfl).elim
  · simpa only [e] using Z.two_roles u false i 0 p q
  · have r := congrArg Prod.swap (Z.two_roles false u 0 i q p)
    simp only [e] at r
    exact r
  · exact (h rfl).elim

theorem gate (hx : Z.Fixed d x) (u b : Bool) (i : Fin 2) :
    mark (Z.gate u b i) x = mark (Z.gate false b 0) x := by
  simpa using hx.compare u b i 0

theorem gap (hx : Z.Fixed d x) (v b : Bool) :
    mark x (Z.landing v b) = mark x (Z.landing false b) := by
  obtain ⟨q, e⟩ := hx
  simpa only [e] using Z.to_landing false v d b 0 q

theorem gate_lt (hx : Z.Fixed d x) (h : Z.gate false b 0 < x) (u : Bool) (i : Fin 2) :
    Z.gate u b i < x := (mark_lt (hx.gate u b i)).mpr h

theorem lt_gate (hx : Z.Fixed d x) (h : x < Z.gate false b 0) (u : Bool) (i : Fin 2) :
    x < Z.gate u b i := (mark_gt (hx.gate u b i)).mpr h

theorem gate_side (hl : Z.Fixed d lo) (hh : Z.Fixed d hi)
    (h : Z.gate false b 0 < lo ∨ hi < Z.gate false b 0) :
    (∀ u i, Z.gate u b i < lo) ∨ (∀ u i, hi < Z.gate u b i) :=
  h.imp hl.gate_lt hh.lt_gate

theorem gap_side (hl : Z.Fixed d lo) (hh : Z.Fixed d hi)
    (h : Z.landing false false < lo ∨ hi < Z.landing false false) :
    (∀ v, Z.landing v false < lo) ∨ (∀ v, hi < Z.landing v false) :=
  h.imp (fun h v => (mark_gt (hl.gap v false)).mpr h)
    (fun h v => (mark_lt (hh.gap v false)).mpr h)

theorem interval_side (hl : Z.Fixed d lo) (hh : Z.Fixed d hi)
    (h : Z.landing false true < lo ∨ hi < Z.landing false false) :
    (∀ v, Z.landing v true < lo) ∨ (∀ v, hi < Z.landing v false) :=
  h.imp (fun h v => (mark_gt (hl.gap v true)).mpr h)
    (fun h v => (mark_lt (hh.gap v false)).mpr h)

end Fixed

end LargeTransversals.Upper.Cube.Slot.Twin

end

end

section

noncomputable section

/-!
# Paired lists and their mixed comparisons

The ordered pairing is only used for extraction. The final test takes its
four labels from four different places, so all mixed comparisons follow
from the one-list interchange lemma.
-/

namespace LargeTransversals.Upper.Cube.Slot

open Finset Terminal

variable {E : Table} {group target : ℕ → ℕ} {c w H B : ℕ}
    {X : ℕ → Fin c → ℕ} {T : ℕ → ℕ → Fin w → ℕ}

abbrev pairSize (c : ℕ) := c+1+(c+1)

def pairLine (X : ℕ → Fin c → ℕ) (x y : ℕ) : Fin (pairSize c) → ℕ :=
  Fin.append (line X x) (line X y)

theorem line_le {z n : ℕ} (small : z ≤ n ∧ ∀ i, X z i ≤ n) :
    ∀ p, line X z p ≤ n := by
  intro p
  refine Fin.cases ?_ (fun q => ?_) p
  · simpa using small.1
  · simpa using small.2 q

theorem pairLine_le {x y n : ℕ}
    (small : x ≤ n ∧ ∀ i, X x i ≤ n) (small' : y ≤ n ∧ ∀ i, X y i ≤ n) :
    ∀ p, pairLine X x y p ≤ n := by
  intro p
  refine Fin.addCases (fun q => ?_) (fun q => ?_) p
  · rw [pairLine, Fin.append_left]
    exact line_le small q
  · rw [pairLine, Fin.append_right]
    exact line_le small' q

def component (i : Fin 4) (p : Fin (c+1)) : Fin (pairSize c) :=
  if i.val < 2 then p.castAdd (c+1) else p.natAdd (c+1)

theorem component_eq {i j : Fin 4} (h : SameRole i j) (p : Fin (c+1)) :
    component i p = component j p := by
  unfold component
  simp only [show i.val < 2 ↔ j.val < 2 from h]

def rows (X : ℕ → Fin c → ℕ) (A : Occurrence E group target) (i : Fin 4) :=
  pairLine X (A.first i) (A.second i)

theorem read_component (X : ℕ → Fin c → ℕ) (A : Occurrence E group target)
    (i : Fin 4) (p : Fin (c+1)) :
    line X (A.label i) p = rows X A i (component i p) := by
  unfold Occurrence.label rows pairLine component
  split
  · rw [Fin.append_left]
  · rw [Fin.append_right]

abbrev PairCode (c w H B : ℕ) := Code 4 (pairSize c) (w+2) H B

def Signed (X : ℕ → Fin c → ℕ) (T : ℕ → ℕ → Fin w → ℕ)
    (u : PairCode c w H B) (A : Occurrence E group target) :=
  Logged (rows X A) (receiver T A.x A.y) u

/-- Equality of signatures including the anchor pair produces a repeat
with the full comparison information needed by the physical test. -/
theorem repeated {u : PairCode c w H B} {A D : Occurrence E group target}
    (left : A.first 0 = D.first 0) (right : A.second 0 = D.second 0)
    (ha : Signed X T u A) (hd : Signed X T u D) (lo : A.x < D.x)
    (ne : target A.x ≠ target D.x) :
    Nonempty (Twin E group target X T) := by
  let Z (v : Bool) := if v then D else A
  have log (v : Bool) : Logged (rows X (Z v)) (receiver T (Z v).x (Z v).y) u := by
    cases v
    · exact ha
    · exact hd
  have left' (v : Bool) : (Z v).first 0 = (Z false).first 0 := by
    cases v
    · rfl
    · exact left.symm
  have right' (v : Bool) : (Z v).second 0 = (Z false).second 0 := by
    cases v
    · rfl
    · exact right.symm
  have anchor (v z : Bool) : rows X (Z v) 0 = rows X (Z z) 0 :=
    congrArg₂ (pairLine X) ((left' v).trans (left' z).symm)
      ((right' v).trans (right' z).symm)
  refine ⟨⟨Z, lo, ne, left', right', ?_, ?_, ?_, ?_⟩⟩
  · intro v z i j same p q
    rw [read_component, read_component, read_component, read_component]
    have comp := (log v).preserve (log false) rfl i j (component i p) (component j q)
    by_cases e : i = j
    · obtain rfl := same e
      exact comp
    · exact ((log v).mix (log z) rfl (anchor v z) e _ _).trans comp
  · intro i j hij p q
    rw [read_component, read_component, read_component, read_component,
      component_eq hij p, component_eq hij q]
    exact ((log false).within i _ _).trans ((log false).within j _ _).symm
  · intro i j i' j' h h' hi hj p q
    rw [read_component, read_component, read_component, read_component,
      component_eq hi, component_eq hj]
    exact ((log false).across h _ _).trans ((log false).across h' _ _).symm
  · intro v z i j h p q
    rw [read_component, read_component, component_eq h]
    exact ((log v).target (log z) rfl (anchor v z) i (component j p) q).trans
      ((log false).against j (component j p) q).symm

end LargeTransversals.Upper.Cube.Slot

end

end

section

noncomputable section

/-!
# From the absence of a repeated signature to terminal accounting

Each pair of disjoint supplier batches determines a signed occurrence.
An actual pair of anchor labels and its unanchored code then determine a
unique target, unless there is a four-place repeat.
-/

namespace LargeTransversals.Upper.Cube.Slot

open Finset Terminal Search

variable {E : Table} {group target : ℕ → ℕ} {c w H B k : ℕ} {δ ξ : ℝ}
    {X : ℕ → Fin c → ℕ} {T : ℕ → ℕ → Fin w → ℕ}

abbrev batchSize (c w H : ℕ) := demand 4 (pairSize c) (w+2) H

abbrev ScalePair (c w k H B : ℕ) (δ : ℝ) := Scale 4 (pairSize c) (w+2) k H B δ

theorem occurrence (s : ScalePair c w k H B δ) (T : ℕ → ℕ → Fin w → ℕ)
    (small : ∀ i ∈ labels E, i ≤ k^3 ∧ ∀ p, X i p ≤ k^3)
    {x y : ℕ} (lt : x < y) (same : target x = target y)
    {S U : Finset ℕ} (hs : S.card = batchSize c w H) (hu : U.card = batchSize c w H)
    (disj : Disjoint S U) (l : Supplies E group x S) (r : Supplies E group y U) :
    ∃ (A : Occurrence E group target) (u : PairCode c w H B), Signed X T u A ∧
      A.first 0 ∈ S ∧ A.second 0 ∈ U ∧ A.x = x := by
  let f := S.orderEmbOfFin hs
  let g := U.orderEmbOfFin hu
  have hf (i) : f i ∈ S := S.orderEmbOfFin_mem hs _
  have hg (i) : g i ∈ U := U.orderEmbOfFin_mem hu _
  have small' (i) (_ : i ∈ (univ : Finset (Fin (batchSize c w H)))) (p) :
      pairLine X (f i) (g i) p < B^H := by
    have hf' : f i ∈ labels E := mem_image.mpr ⟨_,l.1 _ (hf i),rfl⟩
    have hg' : g i ∈ labels E := mem_image.mpr ⟨_,r.1 _ (hg i),rfl⟩
    exact (pairLine_le (small _ hf') (small _ hg') p).trans_lt s.span
  have many : demand 4 (pairSize c) (w+2) H ≤
      (univ : Finset (Fin (batchSize c w H))).card := by
    rw [card_univ, Fintype.card_fin]
  obtain ⟨a, u, inc, _, log⟩ := extract s.base (fun i => pairLine X (f i) (g i))
    (receiver T x y) small' many
  let A : Occurrence E group target :=
    ⟨x, y, lt, same, f ∘ a, g ∘ a, f.strictMono.comp inc, g.strictMono.comp inc,
      fun i j e => disjoint_left.mp disj (hf (a i)) (by
        change f (a i) = g (a j) at e
        rw [e]
        exact hg _),
      fun _ => l.1 _ (hf _), fun _ => r.1 _ (hg _),
      fun _ => l.2 _ (hf _) _ (hf _), fun _ => r.2 _ (hg _) _ (hg _)⟩
  exact ⟨A, u, log, hf _, hg _, rfl⟩

/-- An unanchored signature together with both real anchors identifies
the target uniquely. -/
theorem coding (s : ScalePair c w k H B δ)
    (small : ∀ i ∈ labels E, i ≤ k^3 ∧ ∀ p, X i p ≤ k^3)
    (exclude : Twin E group target X T → False) :
    Coding (batchSize c w H) (Fintype.card (PairCode c w H B)) E group target := by
  classical
  let f := Fintype.equivFin (PairCode c w H B)
  let ok (i j : ℕ) (u : PairCode c w H B) (A : Occurrence E group target) :=
    A.first 0 = i ∧ A.second 0 = j ∧ Signed X T u A
  let decode (i j : ℕ) (u : PairCode c w H B) :=
    if h : ∃ A, ok i j u A then target (Classical.choose h).x else 0
  have value (i j : ℕ) (u : PairCode c w H B) (A : Occurrence E group target)
      (ha : ok i j u A) : decode i j u = target A.x := by
    have hex : ∃ D, ok i j u D := ⟨A, ha⟩
    unfold decode
    rw [dite_eq_left hex]
    let D := Classical.choose hex
    change target D.x = _
    have hd : ok i j u D := Classical.choose_spec hex
    have hl := hd.1.trans ha.1.symm
    have hr := hd.2.1.trans ha.2.1.symm
    by_contra ne
    rcases lt_trichotomy D.x A.x with h | h | h
    · exact (repeated hl hr hd.2.2 ha.2.2 h ne).elim exclude
    · exact ne (congrArg target h)
    · exact (repeated hl.symm hr.symm ha.2.2 hd.2.2 h (Ne.symm ne)).elim exclude
  refine ⟨fun i j z => decode i j (f.symm z), ?_⟩
  intro x y lt same S U hs hu disj l r
  obtain ⟨A, u, log, left, right, e⟩ := occurrence s T small lt same hs hu disj l r
  refine ⟨_, left, _, right, f u, ?_⟩
  change decode (A.first 0) (A.second 0) (f.symm (f u)) = _
  rw [Equiv.symm_apply_apply, value _ _ u A ⟨rfl,rfl,log⟩, e]

/-- The complete terminal estimate with the physical repeat exclusion
as the only order-test input besides the two-label direct test. -/
theorem bound (s : ScalePair c w k H B (η ξ)) (h : Terminal.Large ξ k)
    (small : ∀ i ∈ labels E, i ≤ k^3 ∧ ∀ p, X i p ≤ k^3)
    (exclude : Twin E group target X T → False)
    (direct : Direct E group target) {m : ℕ} (mass : (labels E).card ≤ m)
    (num : ((targets E target).card:ℝ) ≤ (k:ℝ)^(2-ξ+5*η ξ))
    (instances : ((cells E group).card:ℝ) ≤ m * (k:ℝ)^(1-ξ+500*η ξ)) :
    ∃ W, Keeps E target W ∧ ((missed E W).card:ℝ) ≤ m * (k:ℝ)^(1-ξ/3) :=
  Terminal.bound h direct (coding s small exclude) (demand_pos _ _ _ _)
    ((Nat.cast_le.mpr s.enough).trans h.log) s.count mass num instances

end LargeTransversals.Upper.Cube.Slot

end

end
