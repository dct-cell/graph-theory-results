module

public import LPTLCT.Upper.Marks
public import LPTLCT.Upper.Search.ClockReplay

@[expose] public section

section

/-!
# Local certificates for the backward resolution of a formal edge

A rail is an oriented path `r`. A provisional circuit can also contain
vertices off that rail, including the subdivision vertices of formal edges.
The same local assertions apply after opening such a circuit into a path.
-/

namespace LargeTransversals.Upper.Search.Restore

open SimpleGraph Finset

variable {V : Type*} {G : SimpleGraph V} {u w a b : V}

/-- Rail edge at a zero-based index. -/
def edge (r : G.Walk u w) (i : ℕ) : Sym2 V :=
  s(r.getVert i, r.getVert (i+1))

/-- Both incidences at a surviving position are unchanged. -/
def Sound (r : G.Walk u w) (p : G.Walk a b) (x : ℕ) : Prop :=
  r.getVert x ∈ p.support →
    ∀ i, i < r.length → (x = i ∨ x = i+1) → edge r i ∈ p.edges

/-- All rail edges in a closed interval survive. -/
def Intact (r : G.Walk u w) (p : G.Walk a b) (l h : ℕ) : Prop :=
  ∀ i, l ≤ i → i < h → edge r i ∈ p.edges

/-- Even the endpoints of this closed interval are absent. -/
def Absent (r : G.Walk u w) (p : G.Walk a b) (l h : ℕ) : Prop :=
  ∀ x, l ≤ x → x ≤ h → r.getVert x ∉ p.support

/-- Rail coordinate between two sites, in either order. -/
def Between (x y j : ℕ) : Prop := min x y ≤ j ∧ j ≤ max x y

/-- Rail edge between two sites, in either order. -/
def Cross (x y i : ℕ) : Prop := min x y ≤ i ∧ i < max x y

end LargeTransversals.Upper.Search.Restore

end

section

/-!
# A one-sided record for the restoration procedure

Integer coordinates are read on the original path. The targets of ordinary
cables are actual tags. The extra connection used at the first step can end
at an off-rail vertex, for example the midpoint of a provisional edge.
-/

namespace LargeTransversals.Upper.Search.Restore

open SimpleGraph Finset Clock

variable {I V : Type*} [DecidableEq V] {G : SimpleGraph V} {u w a b v : V}
    {r : G.Walk u w}

/-- A cable, read from its transmitting pivot to its target. -/
structure Cable (r : G.Walk u w) (v : V) where
  pivot : ℕ
  path : G.Walk (r.getVert pivot) v
  bound : pivot ≤ r.length
  exterior : Exterior r.support.toFinset path
  positive : 0 < path.length

def Cable.inside (c : Cable r v) : Finset V :=
  (c.path.support.toFinset.erase (r.getVert c.pivot)).erase v

theorem Cable.mem_inside (c : Cable r v) (z : V) :
    z ∈ c.inside ↔ z ∈ c.path.support ∧ z ≠ r.getVert c.pivot ∧ z ≠ v := by
  simp only [inside,mem_erase,List.mem_toFinset]
  tauto

theorem Cable.outside (c : Cable r v) {z : V} (hz : z ∈ c.inside) :
    z ∉ r.support := by
  obtain ⟨mem,h1,h2⟩ := (c.mem_inside z).mp hz
  exact fun ha => (c.exterior.2 z mem (List.mem_toFinset.mpr ha)).elim h1 h2

/-- A record of one label. The live flags in the clock will be chosen
from the specific path being modified. -/
structure File (I : Type*) (r : G.Walk u w) where
  book : Book I
  start : Finset ℕ
  horizon : ℕ
  start_le : ∀ x ∈ start, x ≤ r.length
  tag_le : ∀ i, ∀ y ∈ book.tags i, y ≤ r.length
  early : ∀ i, ∀ y ∈ book.tags i, book.time y ≤ horizon
  link : ∀ i, ∀ y ∈ book.tags i, Cable r (r.getVert y)
  rule : ∀ i y hy, let c := link i y hy
    (c.pivot ∈ start ∧ c.path.length ≤ book.time y) ∨
    ∃ j, c.pivot ∈ book.tags j ∧ book.Ticket j c.pivot c.path.length (book.time y)
  separate : ∀ i y hy j z hz, (link i y hy).pivot ≠ (link j z hz).pivot →
    Disjoint (link i y hy).inside (link j z hz).inside

namespace File

variable (F : File I r)

/-- The choice of a free end is separate from the history. This permits
using the opposite boundary of the same issuing interval. -/
structure Fits (port trim : ℕ) : Prop where
  port_le : port ≤ r.length
  short : ∀ x ∈ F.start, Nat.dist port x ≤ trim
  separate : ∀ x ∈ F.start, ∀ j, Between port x j →
    ∀ i, ¬ InRange (F.book.tags i) j

def OnRail (port j : ℕ) : Prop :=
  (∃ x ∈ F.start, Between port x j) ∨ ∃ i, InRange (F.book.tags i) j

/-- The evidence needed to use a temporary first cable. It may come
from an untagged pivot, in which case its departure clock can be large. -/
structure Entry (c : Cable r v) (budget : ℕ) : Prop where
  source : (c.pivot ∈ F.start ∧ c.path.length ≤ budget) ∨
    ∃ i, F.book.Ticket i c.pivot c.path.length budget
  separate : ∀ i y hy, c.pivot ≠ (F.link i y hy).pivot →
    Disjoint c.inside (F.link i y hy).inside

/-- The relevant parts of the open path at the start. A missing slot
has no vertices at all. A surviving interval is tested on every edge. -/
structure Free (port : ℕ) (p : G.Walk a b) : Prop where
  start : ∀ x ∈ F.start, Intact r p (min port x) (max port x)
  slots : ∀ i,
    Intact r p (low (F.book.tags i)) (high (F.book.tags i)) ∨
    Absent r p (low (F.book.tags i)) (high (F.book.tags i))
  clear : ∀ i y hy, Disjoint (F.link i y hy).inside p.support.toFinset

end File

end LargeTransversals.Upper.Search.Restore

end

section

/-!
# Contract for replacing one provisional connection

The first cable is part of the test, hence separate from the record.
The set of sites counts endpoints of changes and actual cable vertices,
not all the rail vertices in the intervals cut away or reinserted.
-/

namespace LargeTransversals.Upper.Search.Restore

open SimpleGraph Finset Clock

variable {I V : Type*} [DecidableEq V] {G : SimpleGraph V} {u w v : V}
    {r : G.Walk u w} {port trim budget : ℕ}

namespace File

variable (F : File I r)

/-- One cable of the record, or an issuing or ordinary rail position. -/
def Owned (port : ℕ) (z : V) : Prop :=
  (∃ j, F.OnRail port j ∧ r.getVert j = z) ∨
  ∃ i y hy, z ∈ (F.link i y hy).inside

/-- A rail edge that this history is allowed to remove. -/
def UsedEdge (port : ℕ) (e : Sym2 V) : Prop :=
  ∃ i, i < r.length ∧ e = edge r i ∧ F.OnRail port i ∧ F.OnRail port (i+1)

/-- The exact outputs exported to the formal-circuit argument. -/
structure Result (port trim budget : ℕ) (c : Cable r v)
    (p : G.Walk (r.getVert port) v) (sites : Finset V)
    {z : V} (q : G.Walk z z) : Prop where
  cycle : q.IsCycle
  length : p.length ≤ q.length + budget + trim
  small : sites.card ≤ 3*c.path.length + 3*F.horizon + 2
  touched : ∀ y ∈ sites, y ∈ c.path.support ∨ F.Owned port y
  keep : ∀ e ∈ p.edges, ¬ F.UsedEdge port e → e ∈ q.edges
  inserted : ∀ e ∈ c.path.edges, ¬ F.UsedEdge port e → e ∈ q.edges
  sound : ∀ j, j ≤ r.length → r.getVert j ∉ sites → Sound r p j → Sound r q j
  support : ∀ y ∈ q.support, y ∈ p.support ∨ y ∈ sites ∨
    ∃ j, F.OnRail port j ∧ r.getVert j = y

/-- All initial requirements for resolving one open connection. -/
structure Open (port trim budget : ℕ) (c : Cable r v)
    (p : G.Walk (r.getVert port) v) : Prop where
  simple : p.IsPath
  long : budget + trim + 2 ≤ p.length
  free : F.Free port p
  clear : Disjoint c.inside p.support.toFinset

/-- Resolution for one arbitrary rail, including the graph with temporary
markers. The output does not depend on any choice of a live flag in `F`. -/
def Resolution (r : G.Walk u w) (I : Type*) : Prop :=
  ∀ (F : File I r) {port trim budget : ℕ} {v : V} (c : Cable r v)
      (p : G.Walk (r.getVert port) v), r.IsPath → F.Fits port trim →
    F.Entry c budget → F.Open port trim budget c p →
    ∃ (sites : Finset V) (z : V) (q : G.Walk z z), F.Result port trim budget c p sites q

end File

end LargeTransversals.Upper.Search.Restore

end

section

/-! # A single resolution plan for all paths with the same retained order -/

namespace LargeTransversals.Upper.Search.Restore.File

open SimpleGraph Finset

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} {u w : V}

/-- Read a common output order and common actual sites from only the
initial order of the positions used by this history. In particular other
markers and positions of other histories may also be retained. -/
def Synchronized (r : G.Walk u w) (I : Type*) : Prop :=
  ∀ (F : File I r) {port trim budget : ℕ} {v : V} (c : Cable r v)
      (p : G.Walk (r.getVert port) v) (keep : V → Bool),
    r.IsPath → F.Fits port trim → F.Entry c budget → F.Open port trim budget c p →
    (∀ j, F.OnRail port j → keep (r.getVert j) = true) →
    ∃ (sites : Finset V) (z : V) (word : List V),
      ∀ p' : G.Walk (r.getVert port) v, F.Open port trim budget c p' →
        p'.support.filter keep = p.support.filter keep →
        ∃ q : G.Walk z z, F.Result port trim budget c p' sites q ∧
          q.support.filter keep = word

theorem Synchronized.resolution {r : G.Walk u w} {I : Type*}
    (h : Synchronized r I) : Resolution r I := by
  intro F port trim budget v c p hr fit ent op
  obtain ⟨sites,z,word,all⟩ := h F c p (fun _ => true) hr fit ent op (fun _ _ => rfl)
  obtain ⟨q,hq,_⟩ := all p op rfl
  exact ⟨sites,z,q,hq⟩

end LargeTransversals.Upper.Search.Restore.File

end

section

/-! # Arcs of the protected rail, in either orientation -/

namespace LargeTransversals.Upper.Search.Restore

open SimpleGraph Finset

variable {V : Type*} {G : SimpleGraph V} {u w a b : V}
    {r : G.Walk u w} {x z i j : ℕ}

theorem edge_injective (hr : r.IsPath) (hi : i < r.length) (hj : j < r.length)
    (eq : edge r i = edge r j) : i = j := by
  rcases Sym2.eq_iff.mp eq with ⟨h,_⟩ | ⟨h,h'⟩
  · exact hr.getVert_injOn hi.le hj.le h
  · have e₁ := hr.getVert_injOn hi.le (show j+1 ≤ r.length from hj) h
    have e₂ := hr.getVert_injOn (show i+1 ≤ r.length from hi) hj.le h'
    omega

theorem edge_mem (r : G.Walk u w) (hi : i < r.length) : edge r i ∈ r.edges :=
  (r.mk_mem_edges_iff_exists).mpr ⟨i,hi,rfl⟩

theorem edges_iff (r : G.Walk u w) (e : Sym2 V) :
    e ∈ r.edges ↔ ∃ i < r.length, e = edge r i := by
  constructor
  · intro h
    obtain ⟨i,hi,eq⟩ := List.mem_iff_getElem.mp h
    exact ⟨i,by rwa [Walk.length_edges] at hi,eq.symm.trans (Walk.getElem_edges hi)⟩
  · rintro ⟨i,hi,rfl⟩
    exact edge_mem r hi

structure Arc (r : G.Walk u w) (x z : ℕ)
    (g : G.Walk (r.getVert x) (r.getVert z)) : Prop where
  start : x ≤ r.length
  finish : z ≤ r.length
  simple : g.IsPath
  length : g.length = Nat.dist x z
  vertices : ∀ v, v ∈ g.support ↔ ∃ j, Between x z j ∧ r.getVert j = v
  edges : ∀ e, e ∈ g.edges ↔ ∃ i, Cross x z i ∧ edge r i = e

theorem forward (hr : r.IsPath) (h : x ≤ z) (hz : z ≤ r.length) :
    Arc r x z (walkSlice r h) := by
  classical
  have len := walkSlice_length r h hz
  refine ⟨h.trans hz,hz,walkSlice_path hr h,?_,?_,?_⟩
  · rw [len,Nat.dist]
    omega
  · intro v
    rw [← List.mem_toFinset,walkSlice_verts r h hz,mem_walkSpan]
    simp only [Between,min_eq_left h,max_eq_right h,and_assoc]
  · intro e
    rw [edges_iff,len]
    have sub : ∀ i, i < z-x → edge (walkSlice r h) i = edge r (x+i) := by
      intro i hi
      unfold edge
      rw [walkSlice_getVert _ _ hi.le,walkSlice_getVert _ _ hi,Nat.add_assoc]
    constructor
    · rintro ⟨i,hi,rfl⟩
      exact ⟨x+i,by unfold Cross; omega,(sub _ hi).symm⟩
    · rintro ⟨i,hi,rfl⟩
      unfold Cross at hi
      have lt : i-x < z-x := by omega
      refine ⟨i-x,lt,?_⟩
      rw [sub _ lt,Nat.add_sub_of_le (by omega : x ≤ i)]

theorem Arc.reverse {g : G.Walk (r.getVert x) (r.getVert z)}
    (h : Arc r x z g) : Arc r z x g.reverse := by
  refine ⟨h.finish,h.start,h.simple.reverse,?_,?_,?_⟩
  · rw [Walk.length_reverse,h.length,Nat.dist_comm]
  · intro v
    rw [Walk.support_reverse,List.mem_reverse,h.vertices]
    simp only [Between,min_comm z x,max_comm z x]
  · intro e
    rw [Walk.edges_reverse,List.mem_reverse,h.edges]
    simp only [Cross,min_comm z x,max_comm z x]

theorem arc (hr : r.IsPath) (hx : x ≤ r.length) (hz : z ≤ r.length) :
    ∃ g, Arc r x z g := by
  rcases le_total x z with h | h
  · exact ⟨_,forward hr h hz⟩
  · exact ⟨_,(forward hr h hx).reverse⟩

namespace Arc

variable {g : G.Walk (r.getVert x) (r.getVert z)} {p : G.Walk a b}

theorem support (h : Arc r x z g) : g.support ⊆ r.support := by
  intro v hv
  obtain ⟨j,_,rfl⟩ := (h.vertices v).mp hv
  exact r.getVert_mem_support _

theorem mem_iff (h : Arc r x z g) (hr : r.IsPath) (hj : j ≤ r.length) :
    r.getVert j ∈ g.support ↔ Between x z j := by
  rw [h.vertices]
  constructor
  · rintro ⟨k,hk,eq⟩
    have sub := hk.2.trans (max_le h.start h.finish)
    rwa [← hr.getVert_injOn sub hj eq]
  · exact fun hj => ⟨j,hj,rfl⟩

theorem edge_iff (h : Arc r x z g) (hr : r.IsPath) (hi : i < r.length) :
    edge r i ∈ g.edges ↔ Cross x z i := by
  rw [h.edges]
  constructor
  · rintro ⟨k,hk,eq⟩
    have sub := hk.2.trans_le (max_le h.start h.finish)
    rwa [← edge_injective hr sub hi eq]
  · exact fun hi => ⟨i,hi,rfl⟩

theorem intact (h : Arc r x z g) (ok : Intact r p (min x z) (max x z)) :
    g.edges ⊆ p.edges := by
  intro e he
  obtain ⟨i,hi,rfl⟩ := (h.edges e).mp he
  exact ok i hi.1 hi.2

theorem absent (h : Arc r x z g) (off : Absent r p (min x z) (max x z)) :
    g.support.Disjoint p.support := by
  apply List.disjoint_left.mpr
  intro v hv
  obtain ⟨j,hj,rfl⟩ := (h.vertices v).mp hv
  exact off j hj.1 hj.2

theorem snd_ne {l h : ℕ} {left : G.Walk (r.getVert x) (r.getVert l)}
    {right : G.Walk (r.getVert x) (r.getVert h)} (hr : r.IsPath)
    (L : Arc r x l left) (R : Arc r x h right) (lx : l < x) (xh : x < h) :
    left.snd ≠ right.snd := by
  have n : r.getVert x ≠ r.getVert l :=
    fun e => lx.ne (hr.getVert_injOn L.finish L.start e.symm)
  have m : r.getVert x ≠ r.getVert h :=
    fun e => xh.ne (hr.getVert_injOn R.start R.finish e)
  intro eq
  have le := Walk.mk_start_snd_mem_edges (Walk.not_nil_of_ne n (p := left))
  have re := Walk.mk_start_snd_mem_edges (Walk.not_nil_of_ne m (p := right))
  rw [eq] at le
  obtain ⟨i,hi,ei⟩ := (L.edges _).mp le
  obtain ⟨j,hj,ej⟩ := (R.edges _).mp re
  have e := edge_injective hr (hi.2.trans_le (max_le L.start L.finish))
    (hj.2.trans_le (max_le R.start R.finish)) (ei.trans ej.symm)
  unfold Cross at hi hj
  omega

end Arc

end LargeTransversals.Upper.Search.Restore

end
