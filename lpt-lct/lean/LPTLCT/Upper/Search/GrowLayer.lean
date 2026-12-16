module

public import LPTLCT.Upper.Search.ForbidDelivery
public import LPTLCT.Upper.Search.Clear
public import LPTLCT.Upper.Search.ClockBillReport

@[expose] public section

section

noncomputable section

/-! # Stationary geometry used by the forward search -/

namespace LargeTransversals.Upper.Search.Grow
open Finset SimpleGraph Forbid

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} {P : Finset V} {σ : ℕ}
variable {t : Track G P σ} {C : Config t}

def Config.Regular (C : Config t) (x : ℕ) : Prop :=
  x ≤ t.p.length ∧ t.p.getVert x ∉ C.stop ∧ t.p.getVert x ∉ C.starts

/-- The geometric hypotheses use the slots only at regular positions.
The values given to slot indices elsewhere can be arbitrary. -/
structure Terrain (C : Config t) (B : Count.Barriers)
    (W : ℕ → Window) (g : ℕ) : Prop extends Setup C where
  bounds : ∀ i ∈ C.labels, (W i).lo ≤ (W i).hi ∧ (W i).hi ≤ t.p.length
  start_eq : ∀ i ∈ C.labels, C.I i = t.span (W i).lo (W i).hi
  short : ∀ x z, x ≤ z → z ≤ t.p.length → C.block x = C.block z → z - x ≤ g
  convex : Clear.Convex C.block t.p.length
  slot : ∀ x y z, C.Regular x → C.Regular z → C.slot x = C.slot z → x ≤ y → y ≤ z →
    C.Regular y ∧ C.slot x = C.slot y ∧ C.block x = C.block y
  own : ∀ i ∈ C.labels, ∀ x y, x ≤ t.p.length → y ≤ t.p.length →
    C.block x = C.block y → (W i).contains x → (W i).contains y
  ban : ∀ i ∈ C.labels, ∀ x ∈ B.walls i, t.p.getVert x ∈ C.ban i
  stop : ∀ i ∈ C.labels, ∀ x ∈ B.walls i, t.p.getVert x ∈ C.stop
  outside : ∀ x, C.Regular x → C.block x ∉ B.pref
  split : ∀ x z, C.Regular x → C.Regular z → x < z → C.block x = C.block z →
    C.slot x ≠ C.slot z → ∃ c ∈ C.labels.biUnion B.walls, x < c ∧ c ≤ z

variable {A : State C} {B : Count.Barriers} {W : ℕ → Window} {g i j x y z s : ℕ}

theorem State.Recorded.regular (h : A.Recorded) (hx : x ∈ A.coords i) : C.Regular x := by
  obtain ⟨bd,hv,hn,_⟩ := State.mem_coords.mp hx
  exact ⟨bd,(h.valid _ hv).2.1,hn⟩

theorem State.Recorded.tag_regular (h : A.Recorded) (hx : x ∈ A.tags i s) : C.Regular x :=
  h.regular (State.mem_tags.mp hx).1

namespace Terrain

variable (q : Terrain C B W g)
include q

theorem source_iff (hi : i ∈ C.labels) (hx : x ≤ t.p.length) :
    t.p.getVert x ∈ C.I i ↔ (W i).contains x := by
  rw [q.start_eq i hi,t.mem_span_iff (q.bounds _ hi).2,t.idx_getVert hx]
  exact and_iff_right (t.mem _)

theorem distinct (hi : i ∈ C.labels) (hj : j ∈ C.labels) (ne : i ≠ j)
    (a : (W i).contains x) (b : (W j).contains x) : False := by
  have le := a.2.trans (q.bounds _ hi).2
  exact ne (q.unique i hi j hj _ ((q.source_iff hi le).mpr a) ((q.source_iff hj le).mpr b))

theorem no_start (hi : i ∈ C.labels) (hh : C.Regular x) : ¬ (W i).contains x :=
  fun f => hh.2.2 (Config.mem_starts.mpr ⟨i,hi,(q.source_iff hi hh.1).mpr f⟩)

theorem range (h : A.Recorded) (hx : Clock.InRange (A.tags i s) x) :
    C.Regular x ∧ C.slot x = s := by
  obtain ⟨l,hl,r,hr,lx,xr⟩ := hx
  have ls := (State.mem_tags.mp hl).2
  have rs := (State.mem_tags.mp hr).2
  obtain ⟨hc,he,_⟩ := q.slot l x r (h.tag_regular hl) (h.tag_regular hr)
    (ls.trans rs.symm) lx xr
  exact ⟨hc,he.symm.trans ls⟩

theorem occupied_of_range (h : A.Recorded) (hx : Clock.InRange (A.tags i s) x) :
    C.block x ∈ A.occ i := by
  obtain ⟨l,hl,r,hr,lx,xr⟩ := hx
  obtain ⟨cl,ls⟩ := State.mem_tags.mp hl
  have rs := (State.mem_tags.mp hr).2
  obtain ⟨_,_,he⟩ := q.slot l x r (h.tag_regular hl) (h.tag_regular hr)
    (ls.trans rs.symm) lx xr
  exact State.mem_occ.mpr ⟨l,cl,he⟩

theorem same_block (a : C.Regular x) (b : C.Regular z) (eq : C.slot x = C.slot z) :
    C.block x = C.block z := by
  rcases le_total x z with h | h
  · exact (q.slot x z z a b eq h le_rfl).2.2
  · exact (q.slot z x x b a eq.symm h le_rfl).2.2.symm

theorem cuts (h : A.Recorded) :
    Clear.Cuts A.points C.block C.slot (C.labels.biUnion B.walls) := by
  intro i x z hx hz
  exact q.split x z (h.regular (State.mem_points.mp hx).2) (h.regular (State.mem_points.mp hz).2)

theorem unoccupied (h : A.Recorded) : ∀ e ∈ A.occupied, e.2 ∉ B.pref := by
  rintro ⟨i,b⟩ he
  obtain ⟨x,hx,rfl⟩ := State.mem_occ.mp (State.mem_occupied.mp he).2
  exact q.outside x (h.regular hx)

theorem clear (hi : i ∈ C.labels) (hh : C.Regular x) : x ∉ B.walls i :=
  fun f => hh.2.1 (q.stop _ hi _ f)

end Terrain
end LargeTransversals.Upper.Search.Grow

end

end

section

noncomputable section

/-! # Global reservations and the two application modes of the search -/

namespace LargeTransversals.Upper.Search.Grow
open Finset SimpleGraph Forbid

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} {P : Finset V} {σ : ℕ}
variable {t : Track G P σ} {C : Config t}

/-- Lightweight side conditions on the stationary partition. These are
independent of the proof that the actual two-ended tests are forbidden. -/
structure Reservations (C : Config t) (B : Count.Barriers) (W : ℕ → Window)
    (pool : Finset ℕ) (key : ℕ → Finset V) (R : Finset V) (fixed : Finset ℕ) : Prop where
  miss : Disjoint P C.D
  old : ∀ v ∈ R, v ∉ C.D → v ∈ C.stop
  obstacle : ∀ i ∈ C.labels, ∀ v ∈ key i, v ∉ C.D → v ∈ C.stop
  forbidden : ∀ i ∈ C.labels, ∀ v ∈ key i, v ∉ C.D → v ∈ C.ban i
  wall : ∀ i ∈ C.labels, ∀ x ≤ t.p.length, t.p.getVert x ∈ key i → x ∈ B.walls i
  fixed_stop : ∀ x ∈ fixed, x ≤ t.p.length → t.p.getVert x ∈ C.stop
  single : ∀ x ∈ fixed, ∀ y, x ≤ t.p.length → y ≤ t.p.length → C.block x = C.block y → x = y
  prefix_stop : ∀ b ∈ pool, ∀ x ≤ t.p.length, b ≤ x → x < (W b).lo → t.p.getVert x ∈ C.stop
  prefix_ban : ∀ b ∈ pool, b ∈ C.labels → ∀ x ≤ t.p.length,
    b ≤ x → x < (W b).lo → t.p.getVert x ∈ C.ban b
  prefix_block : ∀ b ∈ pool, ∀ x y, x ≤ t.p.length → y ≤ t.p.length →
    C.block x = C.block y → b ≤ x → x < (W b).lo → b ≤ y ∧ y < (W b).lo
  prefix_unique : ∀ b ∈ pool, ∀ c ∈ pool, ∀ x ≤ t.p.length,
    b ≤ x → x < (W b).lo → c ≤ x → x < (W c).lo → b = c

/-- The additional data in the first generation. A test pays for no
meeting with an old link. The one-sided exclusion is used first. -/
structure Original (C : Config t) (W : ℕ → Window) (R : Finset V) (fixed : Finset ℕ)
    (link : ℕ → Finset V) : Prop where
  rail : ∀ x ≤ t.p.length, t.p.getVert x ∈ R → x ∈ fixed
  links : ∀ v ∈ R, v ∉ P → v ∉ C.D → ∃ i ∈ C.labels, v ∈ link i
  ban : ∀ i ∈ C.labels, ∀ v ∈ link i, v ∉ P → v ∉ C.D → v ∈ C.ban i
  single : Forbid.Single t C.labels W link C.D R fixed C.T

end LargeTransversals.Upper.Search.Grow

end

end

section

noncomputable section

/-! # A physical arrival and the earlier history of its label -/

namespace LargeTransversals.Upper.Search.Grow.State
open Finset SimpleGraph Forbid

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} {P : Finset V} {σ : ℕ}
variable {t : Track G P σ} {C : Config t} {A : State C}
    {v : V} {i d x : ℕ} {H : Head t.p v}

/-- The head seen immediately before arrival time d.
Its file omits *all* tags arriving simultaneously with the final cable. -/
structure AtHead (A : State C) (i : ℕ) (v : V) (d : ℕ) (H : Head t.p v) : Prop where
  label : i ∈ C.labels
  horizon : H.F.horizon ≤ C.T
  budget : H.budget = d
  timely : d ≤ C.T
  start : ∀ x ∈ H.F.start, t.p.getVert x ∈ C.I i ∧ t.p.getVert x ∉ C.stop
  tags : ∀ s, H.F.book.tags s = (A.tags i s).filter (fun w => A.stamp w < d)
  outside : ∀ z, H.Off z → z ∉ P ∧ z ∈ A.owned ∧ A.owner z = i ∧ A.time z < d
  free : ¬ H.Off v

theorem AtHead.ordinary (a : A.AtHead i v d H) (hx : Ordinary H.F x) :
    ∃ s, Clock.InRange ((A.tags i s).filter (fun w => A.stamp w < d)) x := by
  obtain ⟨s,hx⟩ := hx
  exact ⟨s,by rwa [← a.tags s]⟩

theorem AtHead.range (a : A.AtHead i v d H) (hx : Ordinary H.F x) :
    ∃ s, Clock.InRange (A.tags i s) x := by
  obtain ⟨s,hx⟩ := a.ordinary hx
  exact ⟨s,hx.mono (filter_subset _ _)⟩

theorem AtHead.no_block {B : Count.Barriers} {W : ℕ → Window} {g : ℕ}
    (a : A.AtHead i v d H) (h : A.Recorded) (q : Terrain C B W g)
    (cut : ∀ x ∈ A.coords i, A.stamp x < d → C.block x ≠ C.block (t.idx v))
    (hx : Ordinary H.F x) : C.block x ≠ C.block (t.idx v) := by
  obtain ⟨s,l,hl,r,hr,lx,xr⟩ := a.ordinary hx
  obtain ⟨lm,lt⟩ := mem_filter.mp hl
  have rm := (mem_filter.mp hr).1
  obtain ⟨lc,ls⟩ := mem_tags.mp lm
  obtain ⟨rc,rs⟩ := mem_tags.mp rm
  exact fun e => cut _ lc lt ((q.slot _ _ _ (h.regular lc) (h.regular rc)
    (ls.trans rs.symm) lx xr).2.2.trans e)

end LargeTransversals.Upper.Search.Grow.State

end

end

section

noncomputable section

/-! # The off-track predecessor forest

For an off-track vertex one can follow the unique predecessor up to the
first transmitting coordinate. Thus all cables sharing an interior point
have the same pivot, with the same departure time.
-/

namespace LargeTransversals.Upper.Search.Grow.State
open Finset SimpleGraph Restore

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} {P : Finset V} {σ : ℕ}
variable {t : Track G P σ} {C : Config t} {A : State C}
    {v u w : V} {i j d b x y : ℕ}

/-- `Stem A v x` follows the unique chain of predecessors, stopping at
the very first point of the track. -/
inductive Stem (A : State C) : V → ℕ → Prop
  | rail (v : V) (hp : v ∈ P) : Stem A v (t.idx v)
  | step {w : V} {x : ℕ} (off : w ∉ P) (pred : Stem A (A.prev w) x) : Stem A w x

theorem Stem.unique (a : A.Stem v x) (b : A.Stem v y) : x = y := by
  induction a with
  | rail w hp =>
    cases b with
    | rail => rfl
    | step h _ => exact False.elim (h hp)
  | step h _ ih =>
    cases b with
    | rail _ hp => exact False.elim (h hp)
    | step _ f => exact ih f

structure TreePath (A : State C) (v : V) where
  pivot : ℕ
  walk : G.Walk (t.p.getVert pivot) v
  bound : pivot ≤ t.p.length
  simple : walk.IsPath
  clock : A.send (t.p.getVert pivot) + walk.length = A.send v
  along : ∀ w ∈ walk.support, w ∈ A.owned ∧ A.owner w = A.owner v ∧
    A.send w ≤ A.send v ∧ A.Stem w pivot

theorem TreePath.rail (p : A.TreePath v) (hw : w ∈ p.walk.support) (loc : w ∈ P) :
    w = t.p.getVert p.pivot := by
  have e := (p.along w hw).2.2.2.unique (.rail w loc)
  rw [e,t.getVert_idx loc]

def TreePath.here (bd : x ≤ t.p.length) (hv : t.p.getVert x ∈ A.owned) :
    A.TreePath (t.p.getVert x) where
  pivot := x
  walk := .nil
  bound := bd
  simple := Walk.IsPath.nil
  clock := Nat.add_zero _
  along := by
    intro w hw
    have e : w = t.p.getVert x := List.mem_singleton.mp hw
    subst w
    refine ⟨hv,rfl,le_rfl,?_⟩
    have h := Stem.rail (A := A) _ (t.mem x)
    rwa [t.idx_getVert bd] at h

omit [DecidableEq V] in
private theorem join_one {a : V} {p : G.Walk a u} (path : p.IsPath)
    (e : G.Adj u v) (fresh : v ∉ p.support) :
    (p.append (.cons e .nil)).IsPath := by
  apply join_path path (Walk.IsPath.of_adj e)
  intro z hz old
  exact (List.mem_cons.mp old).resolve_right (fun h =>
    fresh ((List.mem_singleton.mp h) ▸ hz))

theorem TreePath.grow (p : A.TreePath (A.prev v)) (h : A.Recorded)
    (hs : Setup C) (own : v ∈ A.owned) (off : v ∉ P) :
    Nonempty (A.TreePath v) := by
  have ns : v ∉ C.starts := fun hm => off (Config.starts_sub hs hm)
  obtain ⟨_,same,e,arrive⟩ := h.pred v own ns
  have send : A.send (A.prev v) + 1 = A.send v :=
    arrive.trans (A.send_eq_time (Or.inl off)).symm
  have fresh : v ∉ p.walk.support := by
    intro hm
    have a := (p.along _ hm).2.2.1
    omega
  refine ⟨⟨p.pivot,p.walk.append (.cons e .nil),p.bound,join_one p.simple e fresh,?_,?_⟩⟩
  · rw [Walk.length_append,Walk.length_cons,Walk.length_nil,← Nat.add_assoc,p.clock,send]
  · intro z hz
    have endp := (p.along _ p.walk.end_mem_support).2.2.2
    have finish : z = v → z ∈ A.owned ∧ A.owner z = A.owner v ∧
        A.send z ≤ A.send v ∧ A.Stem z p.pivot :=
      fun eq => eq.symm ▸ (show v ∈ A.owned ∧ A.owner v = A.owner v ∧
        A.send v ≤ A.send v ∧ A.Stem v p.pivot from ⟨own,rfl,le_rfl,.step off endp⟩)
    have along : z ∈ p.walk.support ∨ z = v := by
      rcases (Walk.mem_support_append_iff _ _).mp hz with hm | hm
      · exact Or.inl hm
      · rcases List.mem_cons.mp hm with rfl | eq
        · exact Or.inl p.walk.end_mem_support
        · exact Or.inr (List.mem_singleton.mp eq)
    rcases along with a | a
    · obtain ⟨f,g,m,s⟩ := p.along _ a
      exact ⟨f,g.trans same,by omega,s⟩
    · exact finish a

theorem Recorded.tree (h : A.Recorded) (hs : Setup C) (hv : v ∈ A.owned) :
    Nonempty (A.TreePath v) := by
  suffices aux : ∀ n, ∀ v ∈ A.owned, A.time v ≤ n → Nonempty (A.TreePath v) from
    aux _ _ hv le_rfl
  intro n
  induction n with
  | zero =>
    intro w own lo
    have on : w ∈ P := by
      by_contra off
      have a := h.pred_lt own (fun hm => off (Config.starts_sub hs hm))
      omega
    have init : t.p.getVert (t.idx w) ∈ A.owned := by rwa [t.getVert_idx on]
    have ans := Nonempty.intro (TreePath.here (t.idx_le on) init)
    rwa [t.getVert_idx on] at ans
  | succ n ih =>
    intro w own lo
    by_cases on : w ∈ P
    · have init : t.p.getVert (t.idx w) ∈ A.owned := by rwa [t.getVert_idx on]
      have ans := Nonempty.intro (TreePath.here (t.idx_le on) init)
      rwa [t.getVert_idx on] at ans
    · have ns : w ∉ C.starts := fun hm => on (Config.starts_sub hs hm)
      have pred := h.pred_lt own ns
      obtain ⟨p⟩ := ih _ (h.pred _ own ns).1 (by omega)
      exact p.grow h hs own on

/-- Clock and owner information on a cable just before its last step. -/
structure ValidCable (A : State C) (i d : ℕ) (c : Cable t.p v) : Prop where
  source : t.p.getVert c.pivot ∈ A.owned
  label : A.owner (t.p.getVert c.pivot) = i
  cost : A.send (t.p.getVert c.pivot) + c.path.length = d
  inside : ∀ z ∈ c.inside, z ∈ A.owned ∧ A.owner z = i ∧ A.time z < d ∧ A.Stem z c.pivot

theorem ValidCable.separate {c : Cable t.p u} {e : Cable t.p v}
    (a : A.ValidCable i d c) (b : A.ValidCable j x e)
    (hne : c.pivot ≠ e.pivot) : Disjoint c.inside e.inside :=
  Finset.disjoint_left.mpr fun _ hm hn =>
    hne ((a.inside _ hm).2.2.2.unique (b.inside _ hn).2.2.2)

theorem Offer.cable (a : A.Offer i d u v) (hs : Setup C) (h : A.Recorded)
    (fresh : v ∈ A.owned → A.owner v = i → A.send u < A.time v) :
    ∃ c : Cable t.p v, A.ValidCable i (A.send u + 1) c := by
  obtain ⟨p⟩ := h.tree hs a.1
  have nv : v ∉ p.walk.support := by
    intro hm
    obtain ⟨mv,lv,le,_⟩ := p.along _ hm
    exact Nat.not_le_of_gt (fresh mv (lv.trans a.2.1)) ((A.time_le_send _).trans le)
  let w := p.walk.append (.cons a.2.2.2.1 .nil)
  have backed : ∀ z ∈ w.support, z ≠ v → z ∈ p.walk.support := by
    intro z hz ne
    rcases (Walk.mem_support_append_iff _ _).mp hz with x | x
    · exact x
    · have e := (List.mem_cons.mp x).resolve_right fun m => ne (List.mem_singleton.mp m)
      exact e.symm ▸ p.walk.end_mem_support
  have ext : Exterior t.p.support.toFinset w := by
    refine ⟨join_one p.simple _ nv,?_⟩
    intro z hz inside
    by_cases eq : z = v
    · exact Or.inr eq
    · exact Or.inl (p.rail (backed z hz eq) (t.verts.le inside))
  have len : w.length = p.walk.length + 1 := by
     unfold w; rw [Walk.length_append,Walk.length_cons,Walk.length_nil]
  let c : Cable t.p v := ⟨p.pivot,w,p.bound,ext,by rw [len]; exact Nat.zero_lt_succ _⟩
  obtain ⟨mu,eu,_⟩ := p.along _ p.walk.start_mem_support
  refine ⟨c,mu,eu.trans a.2.1,?_,?_⟩
  · change A.send (t.p.getVert p.pivot) + w.length = A.send u + 1
    rw [len,← Nat.add_assoc,p.clock]
  · intro z hz
    obtain ⟨mw,_,ne⟩ := (c.mem_inside z).mp hz
    obtain ⟨m,e,le,s⟩ := p.along _ (backed z mw ne)
    exact ⟨m,e.trans a.2.1,Nat.lt_succ_of_le ((A.time_le_send _).trans le),s⟩

end LargeTransversals.Upper.Search.Grow.State

end

end

section

noncomputable section

/-! # Inserting a new vertex and preserving all early departures -/

namespace LargeTransversals.Upper.Search.Grow.State
open Finset SimpleGraph

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} {P : Finset V} {σ : ℕ}
variable {t : Track G P σ} {C : Config t}
variable {u v w : V} {i j s x d : ℕ} {A : State C}

/-- One new record. The source can be either on or off the track. -/
def extend (A : State C) (u v : V) : State C where
  owned := insert v A.owned
  owner w := if w = v then A.owner u else A.owner w
  time w := if w = v then A.send u + 1 else A.time w
  prev w := if w = v then u else A.prev w

@[simp] theorem mem_extend : w ∈ (A.extend u v).owned ↔ w = v ∨ w ∈ A.owned :=
  mem_insert

@[simp] theorem owner_new (A : State C) (u v : V) :
    (A.extend u v).owner v = A.owner u := by simp [extend]

@[simp] theorem time_new (A : State C) (u v : V) :
    (A.extend u v).time v = A.send u + 1 := by simp [extend]

@[simp] theorem prev_new (A : State C) (u v : V) :
    (A.extend u v).prev v = u := by simp [extend]

theorem owner_ne (hne : w ≠ v) : (A.extend u v).owner w = A.owner w := by
  simp [extend,hne]

theorem time_ne (hne : w ≠ v) : (A.extend u v).time w = A.time w := by
  simp [extend,hne]

theorem prev_ne (hne : w ≠ v) : (A.extend u v).prev w = A.prev w := by
  simp [extend,hne]

theorem coords_mono (hv : v ∉ A.owned) : A.coords i ⊆ (A.extend u v).coords i := by
  intro x hx
  obtain ⟨bd,h,hn,ho⟩ := mem_coords.mp hx
  have ne : t.p.getVert x ≠ v := ne_of_mem_of_not_mem h hv
  exact mem_coords.mpr ⟨bd,mem_extend.mpr (Or.inr h),hn,(owner_ne ne).trans ho⟩

theorem tags_mono (hv : v ∉ A.owned) : A.tags i s ⊆ (A.extend u v).tags i s := by
  intro x hx
  obtain ⟨hm,hs⟩ := mem_tags.mp hx
  exact mem_tags.mpr ⟨coords_mono hv hm,hs⟩

theorem coords_split (hx : x ∈ (A.extend u v).coords i) :
    (t.p.getVert x = v ∧ A.owner u = i) ∨ x ∈ A.coords i := by
  obtain ⟨hbd,hv,hn,ho⟩ := mem_coords.mp hx
  by_cases h : t.p.getVert x = v
  · exact Or.inl ⟨h,by simpa only [h,owner_new] using ho⟩
  · exact Or.inr (mem_coords.mpr ⟨hbd,(mem_extend.mp hv).resolve_left h,hn,(owner_ne h).symm.trans ho⟩)

theorem tags_split (hx : x ∈ (A.extend u v).tags i s) :
    (t.p.getVert x = v ∧ A.owner u = i) ∨ x ∈ A.tags i s := by
  obtain ⟨ha,hb⟩ := mem_tags.mp hx
  exact (coords_split ha).imp_right (fun h => mem_tags.mpr ⟨h,hb⟩)

theorem occ_mono (hv : v ∉ A.owned) : A.occ i ⊆ (A.extend u v).occ i :=
  image_mono C.block (coords_mono hv)

theorem active_anti (hv : v ∉ A.owned) : (A.extend u v).active ⊆ A.active := by
  intro i hi
  obtain ⟨hl,hc⟩ := mem_active.mp hi
  exact mem_active.mpr ⟨hl,(card_le_card (occ_mono hv)).trans hc⟩

theorem occ_subset : (A.extend u v).occ i ⊆ insert (C.block (t.idx v)) (A.occ i) := by
  intro b hb
  obtain ⟨x,hx,rfl⟩ := mem_occ.mp hb
  rcases coords_split hx with ⟨rfl,_⟩ | h
  · rw [t.idx_getVert (mem_coords.mp hx).1]
    exact mem_insert_self _ _
  · exact mem_insert_of_mem (mem_occ.mpr ⟨x,h,rfl⟩)

theorem occ_other (hne : A.owner u ≠ i) : (A.extend u v).occ i ⊆ A.occ i := by
  intro b hb
  obtain ⟨x,hx,rfl⟩ := mem_occ.mp hb
  exact mem_occ.mpr ⟨x,(coords_split hx).resolve_left (fun h => hne h.2),rfl⟩

theorem capped_extend (h : A.Recorded) (hi : A.owner u ∈ A.active) (i : ℕ) :
    ((A.extend u v).occ i).card ≤ C.Z+1 := by
  by_cases he : A.owner u = i
  · exact (card_le_card occ_subset).trans ((card_insert_le _ _).trans
      (Nat.add_le_add_right (mem_active.mp (he ▸ hi)).2 _))
  · exact (card_le_card (occ_other he)).trans (h.capped _)

theorem stamp_extend (hv : v ∉ A.owned) (hx : x ∈ A.coords i) :
    (A.extend u v).stamp x = A.stamp x :=
  time_ne (ne_of_mem_of_not_mem (mem_coords.mp hx).2.1 hv)

/-- A new tag arriving strictly after d changes neither the predicate
of readiness at d, nor the old timestamps in its witnesses. -/
theorem ready_extend (hv : v ∉ A.owned) (hd : d ≤ A.send u) :
    Clock.Ready ((A.extend u v).tags i s) (A.extend u v).stamp x d ↔
      Clock.Ready (A.tags i s) A.stamp x d := by
  constructor
  · rintro ⟨l,hl,r,hr,lo,hi,bd⟩
    have earlier : ∀ y ∈ (A.extend u v).tags i s, (A.extend u v).stamp y ≤ d → y ∈ A.tags i s := by
      intro y hy ht
      rcases tags_split hy with ⟨he,_⟩ | h
      · rw [stamp,he,time_new] at ht
        omega
      · exact h
    have m := earlier _ hl (by omega)
    have n := earlier _ hr (by omega)
    rw [stamp_extend hv (mem_tags.mp m).1,stamp_extend hv (mem_tags.mp n).1] at bd
    exact ⟨l,m,r,n,lo,hi,bd⟩
  · rintro ⟨l,hl,r,hr,lo,hi,bd⟩
    refine ⟨l,tags_mono hv hl,r,tags_mono hv hr,lo,hi,?_⟩
    rwa [stamp_extend hv (mem_tags.mp hl).1,stamp_extend hv (mem_tags.mp hr).1]

theorem send_le_extend_iff (hv : v ∉ A.owned) (hw : w ∈ A.owned) (hd : d ≤ A.send u) :
    (A.extend u v).send w ≤ d ↔ A.send w ≤ d := by
  have ne := ne_of_mem_of_not_mem hw hv
  by_cases hh : w ∈ P ∧ w ∉ C.starts
  · simp only [send,ite_eq_left hh,Clock.depart_le_iff,owner_ne ne,ready_extend hv hd]
    rw [stamp_extend hv (coords_mem hw hh.1 hh.2)]
  · simp only [send,ite_eq_right hh,time_ne ne]

theorem send_extend_eq (hv : v ∉ A.owned) (hw : w ∈ A.owned) (hd : A.send w ≤ A.send u) :
    (A.extend u v).send w = A.send w := by
  have e := (send_le_extend_iff hv hw hd).mpr le_rfl
  exact le_antisymm e ((send_le_extend_iff hv hw (e.trans hd)).mp le_rfl)

theorem send_extend_eq' (hv : v ∉ A.owned) (hw : w ∈ A.owned)
    (hd : (A.extend u v).send w ≤ A.send u) : (A.extend u v).send w = A.send w :=
  send_extend_eq hv hw ((send_le_extend_iff hv hw le_rfl).mp hd)

end LargeTransversals.Upper.Search.Grow.State

end

end

section

noncomputable section

/-! # The forward event queue

A pending edge to a fresh vertex has key its departure time. Only the
smallest key may be processed. Different minimum choices merely order
simultaneous arrivals. Closing this queue recovers every rejected offer
to a vertex of another label.
-/

namespace LargeTransversals.Upper.Search.Grow.State
open Finset SimpleGraph

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} {P : Finset V} {σ : ℕ}
variable {t : Track G P σ} {C : Config t}
variable {u v w : V} {A : State C}

/-- A live delivery to a fresh nonstopping vertex. -/
structure Pending (A : State C) (u v : V) : Prop where
  active : A.owner u ∈ A.active
  owned : u ∈ A.owned
  adj : G.Adj u v
  free : C.Open (A.owner u) v
  live : A.send u < C.T
  fresh : v ∉ A.owned
  move : v ∉ C.stop

structure First (A : State C) (u v : V) : Prop extends Pending A u v where
  early : ∀ w z, A.Pending w z → A.send u ≤ A.send w

def Apart (A : State C) : Prop :=
  ∀ i s j r, (i,s) ≠ (j,r) → ∀ z,
    Clock.InRange (A.tags i s) z → Clock.InRange (A.tags j r) z → False

theorem Pending.offer (e : A.Pending u v) : A.Offer (A.owner u) (A.send u) u v :=
  ⟨e.owned,rfl,le_rfl,e.adj,e.free⟩

theorem Pending.late (e : A.Pending u v) (h : A.Good) (hw : w ∈ A.owned) :
    A.time w ≤ A.send u + 1 :=
  (h.queue _ e.active _ _ e.offer e.move).2 e.fresh w hw

theorem Pending.late_all (e : A.Pending u v) (h : A.Good) (hw : w ∈ (A.extend u v).owned) :
    (A.extend u v).time w ≤ A.send u + 1 := by
  rcases mem_extend.mp hw with rfl | h'
  · exact (time_new _ _ _).le
  · rw [time_ne (ne_of_mem_of_not_mem h' e.fresh)]
    exact e.late h h'

theorem Pending.not_start (e : A.Pending u v) (h : A.Recorded) : v ∉ C.starts := by
  intro f
  obtain ⟨i,hi,hm⟩ := Config.mem_starts.mp f
  exact e.fresh (h.start _ hi _ hm e.move).1

theorem Pending.recorded (e : A.Pending u v) (h : A.Good) (ap : (A.extend u v).Apart) :
    (A.extend u v).Recorded := by
  refine ⟨?_,?_,?_,fun i => capped_extend h.toRecorded e.active i,ap⟩
  · intro w hw
    rcases mem_extend.mp hw with rfl | old
    · rw [owner_new,time_new]
      exact ⟨(mem_active.mp e.active).1,e.move,e.free,e.live⟩
    · have ne := ne_of_mem_of_not_mem old e.fresh
      rw [owner_ne ne,time_ne ne]
      exact h.valid w old
  · intro i hi w hm hn
    obtain ⟨hw,ho,ht⟩ := h.start _ hi _ hm hn
    have ne := ne_of_mem_of_not_mem hw e.fresh
    rw [owner_ne ne,time_ne ne]
    exact ⟨mem_extend.mpr (Or.inr hw),ho,ht⟩
  · intro w hw ns
    rcases mem_extend.mp hw with rfl | old
    · have ne := ne_of_mem_of_not_mem e.owned e.fresh
      rw [prev_new,owner_new,owner_ne ne,time_new,send_extend_eq e.fresh e.owned le_rfl]
      exact ⟨mem_extend.mpr (Or.inr e.owned),rfl,e.adj,rfl⟩
    · have ne := ne_of_mem_of_not_mem old e.fresh
      obtain ⟨p,o,a,tm⟩ := h.pred _ old ns
      have late := e.late h old
      have s : A.send (A.prev w) ≤ A.send u := by omega
      rw [prev_ne ne,owner_ne ne,owner_ne (ne_of_mem_of_not_mem p e.fresh),
        time_ne ne,send_extend_eq e.fresh p s]
      exact ⟨mem_extend.mpr (Or.inr p),o,a,tm⟩

theorem First.good (e : A.First u v) (h : A.Good) (ap : (A.extend u v).Apart) :
    (A.extend u v).Good := by
  refine ⟨e.toPending.recorded h ap,?_⟩
  intro i hi w z ho hz
  by_cases lt : (A.extend u v).send w < A.send u
  · have old : w ∈ A.owned := by
      rcases mem_extend.mp ho.1 with rfl | a
      · have c := (A.extend u w).time_le_send w
        rw [time_new] at c
        omega
      · exact a
    have wn := ne_of_mem_of_not_mem old e.fresh
    have same := send_extend_eq' e.fresh old lt.le
    have owner : A.owner w = i := (owner_ne wn).symm.trans ho.2.1
    subst i
    have prev : A.owner w ∈ A.active := active_anti e.fresh hi
    have orig : A.Offer (A.owner w) (A.send w) w z := ⟨old,rfl,le_rfl,ho.2.2.2⟩
    have seen : z ∈ A.owned := by
      by_contra fresh
      have p : A.Pending w z :=
        ⟨prev,old,orig.2.2.2.1,orig.2.2.2.2,same ▸ (lt.trans e.live),fresh,hz⟩
      have early := e.early _ _ p
      omega
    have mem : z ∈ (A.extend u v).owned := mem_extend.mpr (Or.inr seen)
    rw [same,time_ne (ne_of_mem_of_not_mem seen e.fresh)]
    exact ⟨fun _ => (h.queue _ prev _ _ orig hz).1 seen,fun hn => False.elim (hn mem)⟩
  · have le := Nat.add_le_add_right (le_of_not_gt lt) 1
    exact ⟨fun a => (e.toPending.late_all h a).trans le,
      fun _ _ a => (e.toPending.late_all h a).trans le⟩

theorem Good.done_or_first [Fintype V] (h : A.Good) :
    A.Done ∨ ∃ u v, A.First u v := by
  classical
  let Q := (univ : Finset (V × V)).filter fun p => A.Pending p.1 p.2
  by_cases live : Q.Nonempty
  · obtain ⟨⟨u,v⟩,p,opt⟩ := Q.exists_min_image (fun e => A.send e.1) live
    exact Or.inr ⟨u,v,(mem_filter.mp p).2,fun w z hz =>
      opt (w,z) (mem_filter.mpr ⟨mem_univ _,hz⟩)⟩
  · left
    refine ⟨h,?_⟩
    intro i hi u v ho ht hm
    by_contra fresh
    rcases ho with ⟨own,rfl,_,adj,free⟩
    exact live ⟨(u,v),mem_filter.mpr ⟨mem_univ _,hi,own,adj,free,ht,fresh,hm⟩⟩

end LargeTransversals.Upper.Search.Grow.State

end

end

section

noncomputable section

/-! # Existence of a maximal chronological run -/

namespace LargeTransversals.Upper.Search.Grow
open Finset SimpleGraph

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} {P : Finset V} {σ : ℕ}
variable {t : Track G P σ} {C : Config t}

/-- Initialization before the first contact. -/
def initial (C : Config t) : State C where
  owned := C.sources
  owner v := if hv : v ∈ C.starts then (Config.mem_starts.mp hv).choose else 0
  time _ := 0
  prev := id

theorem initial_owner {v : V} (hv : v ∈ C.starts) :
    (initial C).owner v ∈ C.labels ∧ v ∈ C.I ((initial C).owner v) := by
  simp only [initial,dite_eq_left hv]
  exact (Config.mem_starts.mp hv).choose_spec

@[simp] theorem initial_coords (C : Config t) (i : ℕ) : (initial C).coords i = ∅ := by
  refine eq_empty_iff_forall_notMem.mpr (fun x hx => ?_)
  obtain ⟨_,hm,hn,_⟩ := State.mem_coords.mp hx
  exact hn (Config.mem_sources.mp hm).1

theorem initial_good (hs : Setup C) : (initial C).Good := by
  refine ⟨⟨?_,?_,?_,?_,?_⟩,?_⟩
  · intro v hv
    obtain ⟨ha,hb⟩ := Config.mem_sources.mp hv
    obtain ⟨hi,hm⟩ := initial_owner ha
    exact ⟨hi,hb,hs.free _ hi _ hm hb,Nat.zero_le _⟩
  · intro i hi v hm hn
    have ha : v ∈ C.starts := Config.mem_starts.mpr ⟨i,hi,hm⟩
    obtain ⟨hj,hjv⟩ := initial_owner ha
    exact ⟨Config.mem_sources.mpr ⟨ha,hn⟩,hs.unique _ hj _ hi v hjv hm,rfl⟩
  · exact fun _ hv hn => False.elim (hn (Config.mem_sources.mp hv).1)
  · intro i
    simp only [State.occ,initial_coords,image_empty,card_empty,Nat.zero_le]
  · rintro i s j r _ z ⟨l,hl,_⟩
    simp only [State.tags,initial_coords,filter_empty,notMem_empty] at hl
  · exact fun _ _ _ _ _ _ => ⟨fun _ => Nat.zero_le _,fun _ _ _ => Nat.zero_le _⟩

/-- An input to the queue algorithm. Only a one-event geometric test is
needed. It will be proved from the exclusions for pairs of histories. -/
def CanExtend (C : Config t) : Prop :=
  ∀ A : State C, A.Recorded → ∀ u v, A.Pending u v → (A.extend u v).Apart

theorem finish [Fintype V] (ok : CanExtend C) (A : State C) (h : A.Good) :
    ∃ B : State C, B.Done := by
  suffices aux : ∀ r : ℕ, ∀ A : State C, A.Good →
      Fintype.card V ≤ r + A.owned.card → ∃ B : State C, B.Done from
    aux (Fintype.card V) A h (Nat.le_add_right _ _)
  intro r
  induction r with
  | zero =>
    intro A g l
    rcases g.done_or_first with ans | ⟨u,v,e⟩
    · exact ⟨A,ans⟩
    have b := card_le_univ (insert v A.owned)
    rw [card_insert_of_notMem e.fresh] at b
    omega
  | succ r ih =>
    intro A g l
    rcases g.done_or_first with ans | ⟨u,v,e⟩
    · exact ⟨A,ans⟩
    apply ih (A.extend u v) (e.good g (ok _ g.toRecorded u v e.toPending))
    change Fintype.card V ≤ r + (insert v A.owned).card
    rw [card_insert_of_notMem e.fresh]
    omega

theorem run [Fintype V] (hs : Setup C) (ok : CanExtend C) : ∃ A : State C, A.Done :=
  finish ok _ (initial_good hs)

end LargeTransversals.Upper.Search.Grow

end

end

section

noncomputable section

/-!
# Local forms of the geometric exclusion

Each claim concerns one existing partial snapshot. A terminal may be
unreached or an old tag of another label. An old tag of the same label
always uses its actual recorded incoming edge.
-/

namespace LargeTransversals.Upper.Search.Grow.State
open Finset SimpleGraph

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} {P : Finset V} {σ : ℕ}
variable {t : Track G P σ} {C : Config t} {A : State C}
  {B : Count.Barriers} {W : ℕ → Forbid.Window} {g i j x d s : ℕ}

def Delivered (A : State C) (i : ℕ) (v : V) : Prop :=
  ∃ u, A.Offer i (A.send u) u v ∧ A.send u < C.T

def Hit (A : State C) (i x : ℕ) : Prop :=
  x ∈ A.coords i ∨ (x ≤ t.p.length ∧ A.Delivered i (t.p.getVert x) ∧
    (t.p.getVert x ∈ A.owned → A.owner (t.p.getVert x) ≠ i))

def Covers (A : State C) (i x : ℕ) : Prop := ∃ s, Clock.InRange (A.tags i s) x

/-- Local tests. The last one includes the extra temporary bracket,
whose interior misses the bracketing label, and whose ends miss the
other label. It need not be a single slot. -/
structure Clean (A : State C) (B : Count.Barriers) : Prop where
  meet : ∀ i j v, A.Delivered i v → A.Delivered j v → v ∉ P → v ∉ A.owned → i = j
  seen : ∀ i v, A.Delivered i v → v ∉ P → v ∈ A.owned → A.owner v = i
  bare : ∀ i j x, i ≠ j → j ∈ C.labels → A.Hit i x → t.p.getVert x ∈ C.I j →
    x ∉ B.walls j → False
  inner : ∀ i j x s, i ≠ j → A.Hit i x → ∀ l ∈ A.tags j s, ∀ r ∈ A.tags j s,
    l < x → x < r → False
  gap : ∀ i j x y z, i ≠ j → A.Hit i x → A.Hit j y → A.Hit i z →
    x < y → y < z → C.block x = C.block y → C.block y = C.block z →
    Disjoint (Icc x z) (B.walls i ∪ B.walls j) →
    t.p.getVert y ∉ C.I i → t.p.getVert y ∉ C.I j →
    (∀ w, x < w → w < z → ¬ A.Covers i w) →
    ¬ A.Covers j x → ¬ A.Covers j z → False

variable {v u : V}

theorem Offer.delivered (ho : A.Offer i d u v) (hd : d < C.T) : A.Delivered i v :=
  ⟨u,ho.tight,ho.2.2.1.trans_lt hd⟩

theorem Delivered.label (e : A.Delivered i v) (h : A.Recorded) : i ∈ C.labels := by
  obtain ⟨_,a,_⟩ := e
  exact a.label h

theorem Hit.label (e : A.Hit i x) (h : A.Recorded) : i ∈ C.labels :=
  e.elim h.coords_label (fun z => z.2.1.label h)

theorem Hit.bound (e : A.Hit i x) : x ≤ t.p.length :=
  e.elim (fun z => (mem_coords.mp z).1) And.left

theorem Hit.delivered (e : A.Hit i x) (h : A.Recorded) : A.Delivered i (t.p.getVert x) := by
  rcases e with old | new
  · obtain ⟨_,hm,ns,rfl⟩ := mem_coords.mp old
    have t := (h.pred _ hm ns).2.2.2
    have l := (h.valid _ hm).2.2.2
    exact ⟨_,h.toOffer hm ns,by omega⟩
  · exact new.2.1

theorem Contact.hit (hc : A.Contact i d x) (h : A.Recorded) (hd : d < C.T) :
    A.Hit i x := by
  obtain ⟨bd,⟨u,ho⟩,ha⟩ := hc
  exact Or.inr ⟨bd,ho.delivered hd,fun hv => (ha.resolve_left (h.valid _ hv).2.1).2⟩

theorem Pending.hit (e : A.Pending u (t.p.getVert x)) (bd : x ≤ t.p.length) :
    A.Hit (A.owner u) x :=
  Or.inr ⟨bd,⟨u,e.offer,e.live⟩,fun h => False.elim (e.fresh h)⟩

theorem coords_covers (hx : x ∈ A.coords i) : A.Covers i x :=
  ⟨C.slot x,Clock.inRange_of_mem (mem_tags.mpr ⟨hx,rfl⟩)⟩

theorem Recorded.covers_disjoint (h : A.Recorded) (ne : i ≠ j) (hx : A.Covers i x) :
    ¬ A.Covers j x := by
  obtain ⟨s,hs⟩ := hx
  rintro ⟨r,hr⟩
  exact h.apart i s j r (fun e => ne (Prod.mk.inj e).1) x hs hr

theorem Clean.tip (cl : A.Clean B) (h : A.Recorded) (q : Terrain C B W g)
    (hd : d < C.T) (hc : A.Contact i d x) (hn : t.p.getVert x ∉ C.stop) :
    t.p.getVert x ∉ C.starts ∧
    ∀ l ∈ A.tags (A.owner (t.p.getVert x)) (C.slot x),
    ∀ u ∈ A.tags (A.owner (t.p.getVert x)) (C.slot x), l < x → x < u → False := by
  obtain ⟨_,an⟩ := hc.2.2.resolve_left hn
  have hit := hc.hit h hd
  refine ⟨?_,cl.inner i _ x _ an.symm hit⟩
  intro hs
  obtain ⟨j,hj,hm⟩ := Config.mem_starts.mp hs
  have ne : i ≠ j := by
    intro ei
    exact an ((h.start j hj _ hm hn).2.1.trans ei.symm)
  exact cl.bare _ _ _ ne hj hit hm (fun hf => hn (q.stop j hj x hf))

theorem Clean.miss (cl : A.Clean B) (h : A.Recorded) (q : Terrain C B W g)
    (hd : d < C.T) (hc : A.Contact i d x) : ¬ A.Covers i x := by
  rintro ⟨s,hs⟩
  have ns := (q.range h hs).1.2.1
  obtain ⟨hv,ne⟩ := hc.2.2.resolve_left ns
  have tags := coords_covers (mem_coords.mpr ⟨hc.1,hv,(cl.tip h q hd hc ns).1,rfl⟩)
  exact h.covers_disjoint ne tags ⟨s,hs⟩

theorem Clean.pending_miss (cl : A.Clean B) (e : A.Pending u (t.p.getVert x))
    (bd : x ≤ t.p.length) (ne : A.owner u ≠ j) : ¬ A.Covers j x := by
  rintro ⟨s,l,hl,r,hr,lx,xr⟩
  have a : l ≠ x := fun he => e.fresh (he ▸ (mem_coords.mp (mem_tags.mp hl).1).2.1)
  have b : r ≠ x := fun he => e.fresh (he ▸ (mem_coords.mp (mem_tags.mp hr).1).2.1)
  exact cl.inner _ _ _ _ ne (e.hit bd) l hl r hr (lt_of_le_of_ne lx a) (lt_of_le_of_ne xr b.symm)

end LargeTransversals.Upper.Search.Grow.State

end

end

section

noncomputable section

/-!
# Actual histories for a fixed search label

The effective clock agrees with every real departure. It also gives
a legal large first budget at untagged, or unsent, temporary pivots.
-/

namespace LargeTransversals.Upper.Search.Grow.State
open Finset SimpleGraph Restore Forbid

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} {P : Finset V} {σ : ℕ}
variable {t : Track G P σ} {C : Config t} {A : State C}
    {v u w : V} {i j d g x y s : ℕ}

def issuers (A : State C) (i : ℕ) :=
  (Iic t.p.length).filter (fun x =>
    t.p.getVert x ∈ A.owned ∧ t.p.getVert x ∈ C.starts ∧ A.owner (t.p.getVert x) = i)

theorem mem_issuers : x ∈ A.issuers i ↔ x ≤ t.p.length ∧ t.p.getVert x ∈ A.owned ∧
    t.p.getVert x ∈ C.starts ∧ A.owner (t.p.getVert x) = i := by
  simp only [issuers,mem_filter,mem_Iic]

theorem Recorded.issuer (h : A.Recorded) (hx : x ∈ A.issuers i) :
    t.p.getVert x ∈ C.I i ∧ t.p.getVert x ∉ C.stop := by
  obtain ⟨_,own,hs,rfl⟩ := mem_issuers.mp hx
  exact ⟨(h.source own hs).1,(h.valid _ own).2.1⟩

def Recorded.book (h : A.Recorded) (i g : ℕ) : Clock.Book ℕ where
  tags := A.tags i
  time := A.stamp
  send x := if x ∈ A.coords i ∧ A.send (t.p.getVert x) < C.T then A.send (t.p.getVert x)
    else C.T + g + 1
  live _ := true
  apart s r ne := h.apart i s i r (fun e => ne (Prod.mk.inj e).2)

theorem Recorded.sent (h : A.Recorded) (a : x ∈ A.coords i)
    (b : A.send (t.p.getVert x) < C.T) :
    (h.book i g).send x = A.send (t.p.getVert x) := by
  simp only [book,ite_eq_left (And.intro a b)]

theorem Recorded.cable (h : A.Recorded) (hs : Setup C) (hy : y ∈ A.coords i) :
    ∃ c : Cable t.p (t.p.getVert y), A.ValidCable i (A.stamp y) c := by
  obtain ⟨_,m,n,rfl⟩ := mem_coords.mp hy
  have arr := (h.pred _ m n).2.2.2
  have early : A.send (A.prev (t.p.getVert y)) < A.time (t.p.getVert y) := by omega
  obtain ⟨c,hc⟩ := (h.toOffer m n).cable hs h (fun _ _ => early)
  exact ⟨c,by rwa [stamp,← arr]⟩

theorem ValidCable.source_rule {c : Cable t.p v} (hc : A.ValidCable i d c)
    (h : A.Recorded) (g : ℕ) (bd : d ≤ C.T) :
    (c.pivot ∈ A.issuers i ∧ c.path.length ≤ d) ∨
    ∃ s, c.pivot ∈ A.tags i s ∧ (h.book i g).Ticket s c.pivot c.path.length d := by
  have time := hc.cost
  have pos := c.positive
  by_cases init : t.p.getVert c.pivot ∈ C.starts
  · exact Or.inl ⟨mem_issuers.mpr ⟨c.bound,hc.source,init,hc.label⟩,by omega⟩
  · have a := mem_coords.mpr ⟨c.bound,hc.source,init,hc.label⟩
    have b : A.send (t.p.getVert c.pivot) < C.T := by omega
    have e := h.sent (g:=g) a b
    have m : c.pivot ∈ A.tags i (C.slot c.pivot) := mem_tags.mpr ⟨a,rfl⟩
    refine Or.inr ⟨_,m,pos,?_,?_,?_⟩
    · rw [e,time]
    · intro _
      rw [e]
      exact A.time_le_send _
    · rw [e]
      exact tagged_ready m b

/-- A complete per-label file before applying the cutoff at the requested
arrival. Reuse the same chosen predecessor chain for any two callers. -/
def Recorded.file (h : A.Recorded) (hs : Setup C) (i g : ℕ) : File ℕ t.p where
  book := h.book i g
  start := A.issuers i
  horizon := C.T
  start_le _ h := (mem_issuers.mp h).1
  tag_le _ _ h := (mem_coords.mp (mem_tags.mp h).1).1
  early _ _ hy := h.coord_at (mem_tags.mp hy).1
  link _ _ hy := (h.cable hs (mem_tags.mp hy).1).choose
  rule _ _ hy := (h.cable hs (mem_tags.mp hy).1).choose_spec.source_rule h g
    (h.coord_at (mem_tags.mp hy).1)
  separate _ _ hy _ _ hz := (h.cable hs (mem_tags.mp hy).1).choose_spec.separate
    (h.cable hs (mem_tags.mp hz).1).choose_spec

theorem Recorded.link (h : A.Recorded) (hs : Setup C) (i g s y : ℕ)
    (hy : y ∈ (h.file hs i g).book.tags s) :
    A.ValidCable i (A.stamp y) ((h.file hs i g).link s y hy) :=
  (h.cable hs (mem_tags.mp hy).1).choose_spec

theorem ValidCable.entry {c : Cable t.p v} (hc : A.ValidCable i d c)
    (h : A.Recorded) (hs : Setup C) (g : ℕ) (bd : d ≤ C.T) :
    (h.file hs i g).Entry c d where
  source := (hc.source_rule h g bd).imp_right (fun ⟨s,_,ht⟩ => ⟨s,ht⟩)
  separate s y hy := hc.separate (h.link hs i g s y hy)

theorem Recorded.truncated (h : A.Recorded) (hs : Setup C)
    (ext : Interior ((h.file hs i g).truncate d) w) :
    w ∉ P ∧ w ∈ A.owned ∧ A.owner w = i ∧ A.time w < d := by
  obtain ⟨s,y,hy,ho⟩ := ext
  have hm := ((h.file hs i g).truncate_sub d s hy)
  have bd : A.stamp y < d := (mem_filter.mp hy).2
  rw [File.truncate_link] at ho
  obtain ⟨m,l,tm,_⟩ := (h.link hs i g s y hm).inside _ ho
  have miss := ((h.file hs i g).link s y hm).outside ho
  exact ⟨fun hp => miss (List.mem_toFinset.mp (t.verts.ge hp)),m,l,tm.trans bd⟩

theorem Recorded.interior (h : A.Recorded) (hs : Setup C)
    (ext : Interior (h.file hs i g) w) :
    w ∉ P ∧ w ∈ A.owned ∧ A.owner w = i := by
  obtain ⟨s,y,hy,ho⟩ := ext
  obtain ⟨m,l,_⟩ := (h.link hs i g s y hy).inside _ ho
  have miss := ((h.file hs i g).link s y hy).outside ho
  exact ⟨fun hp => miss (List.mem_toFinset.mp (t.verts.ge hp)),m,l⟩

theorem Offer.head (a : A.Offer i (A.send u) u v) (hs : Setup C) (h : A.Recorded)
    (live : A.send u < C.T)
    (fresh : v ∈ A.owned → A.owner v = i → A.send u < A.time v) :
    ∃ H, A.AtHead i v (A.send u + 1) H := by
  obtain ⟨c,hc⟩ := a.cable hs h fresh
  let F := (h.file hs i 0).truncate (A.send u + 1)
  let H : Head t.p v := ⟨F,c,A.send u+1,(hc.entry h hs 0 live).truncate le_rfl⟩
  have out : ∀ w, H.Off w → w ∉ P ∧ w ∈ A.owned ∧ A.owner w = i ∧ A.time w < A.send u+1 := by
    rintro w (m|e)
    · obtain ⟨o,l,tm,_⟩ := hc.inside w m
      exact ⟨fun hp => c.outside m (List.mem_toFinset.mp (t.verts.ge hp)),o,l,tm⟩
    · exact h.truncated hs e
  refine ⟨H,a.label h,le_rfl,rfl,live,fun _ hx => h.issuer hx,fun _ => rfl,out,?_⟩
  intro hit
  obtain ⟨_,m,l,tv⟩ := out _ hit
  have := fresh m l
  omega

theorem Hit.head (a : A.Hit i x) (hs : Setup C) (h : A.Recorded) :
    ∃ d H, A.AtHead i (t.p.getVert x) d H ∧ (x ∈ A.coords i → d = A.stamp x) := by
  rcases a with hm | ⟨_,⟨u,ho,lt⟩,ne⟩
  · obtain ⟨_,m,n,rfl⟩ := mem_coords.mp hm
    have arr := (h.pred _ m n).2.2.2
    have live := (h.valid _ m).2.2.2
    obtain ⟨H,ok⟩ := (h.toOffer m n).head hs h (by omega) (fun _ _ => by omega)
    exact ⟨_,H,ok,fun _ => arr⟩
  · obtain ⟨H,ok⟩ := ho.head hs h lt (fun o el => False.elim (ne o el))
    exact ⟨_,H,ok,fun m => False.elim (ne (mem_coords.mp m).2.1 (mem_coords.mp m).2.2.2)⟩

end LargeTransversals.Upper.Search.Grow.State

end

end

section

noncomputable section

/-!
# The complete support of a single recorded label

All occupied ranges of the label are included, but the initial interval
contributes only its available sources. The extra terminal of an offer
is never included as an exterior vertex unless the label actually owns it.
-/

namespace LargeTransversals.Upper.Search.Grow.State
open Finset SimpleGraph Forbid

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} {P : Finset V} {σ : ℕ}
variable {t : Track G P σ} {C : Config t} {A : State C}
    {B : Count.Barriers} {W : ℕ → Window} {g i j d x s : ℕ} {v : V}
    {pool fixed : Finset ℕ} {key : ℕ → Finset V} {R : Finset V}

def zone (A : State C) (i : ℕ) : Finset ℕ := by
  classical
  exact (Iic t.p.length).filter (A.Covers i)

def exterior (A : State C) (i : ℕ) : Finset V :=
  A.owned.filter (fun v => v ∉ P ∧ A.owner v = i)

def layer (A : State C) (i : ℕ) : Mask V :=
  ⟨A.issuers i,A.zone i,A.zone i,A.exterior i⟩

theorem covers_bound (hx : A.Covers i x) : x ≤ t.p.length := by
  obtain ⟨s,_,_,r,hr,_,xr⟩ := hx
  exact xr.trans (mem_coords.mp (mem_tags.mp hr).1).1

@[simp] theorem mem_zone : x ∈ A.zone i ↔ A.Covers i x := by
  classical
  simp only [zone,mem_filter,mem_Iic]
  exact and_iff_right_of_imp covers_bound

@[simp] theorem mem_exterior : v ∈ A.exterior i ↔ v ∈ A.owned ∧ v ∉ P ∧ A.owner v = i :=
  mem_filter

theorem Recorded.regular_zone (h : A.Recorded) (q : Terrain C B W g) (hx : x ∈ A.zone i) :
    C.Regular x := by
  obtain ⟨_,hr⟩ := mem_zone.mp hx
  exact (q.range h hr).1

theorem Recorded.zone_blocks (h : A.Recorded) (q : Terrain C B W g) (i : ℕ) :
    ((A.zone i).image C.block).card ≤ C.Z+1 := by
  refine (card_le_card ?_).trans (h.capped i)
  intro b hb
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hb
  obtain ⟨s,hr⟩ := mem_zone.mp hy
  exact q.occupied_of_range h hr

theorem Recorded.on_start (h : A.Recorded) (q : Terrain C B W g)
    (hi : i ∈ C.labels) (hx : x ∈ (A.layer i).starts) :
    (W i).contains x ∧ t.p.getVert x ∉ C.stop :=
  ⟨(q.source_iff hi (mem_issuers.mp hx).1).mp (h.issuer hx).1,(h.issuer hx).2⟩

theorem Recorded.clear_zone (h : A.Recorded) (q : Terrain C B W g)
    (old : Reservations C B W pool key R fixed) (i : ℕ) : Disjoint (A.zone i) fixed :=
  Finset.disjoint_left.mpr (fun _ hx hf =>
    (h.regular_zone q hx).2.1 (old.fixed_stop _ hf (h.regular_zone q hx).1))

theorem Recorded.outside_layer (h : A.Recorded)
    (old : Reservations C B W pool key R fixed) (i : ℕ) :
    Disjoint (A.layer i).outside (C.D ∪ R) := by
  apply Finset.disjoint_left.mpr
  intro v hv bad
  obtain ⟨_,ns,op,_⟩ := h.valid v (mem_exterior.mp hv).1
  exact ns (old.old v ((mem_union.mp bad).resolve_left op.1) op.1)

theorem AtHead.bounded {H : Head t.p v} (a : A.AtHead i v d H) (h : A.Recorded)
    (q : Terrain C B W g) : H.Bounded (A.layer i) (W i) C.T := by
  have all : ∀ w, H.Off w → w ∈ (A.layer i).outside := by
    intro w he
    obtain ⟨n,m,l,_⟩ := a.outside _ he
    exact mem_exterior.mpr ⟨m,n,l⟩
  refine ⟨⟨a.horizon,?_,fun _ e => mem_zone.mpr (a.range e),
    fun _ e => all _ (Or.inr e)⟩,a.budget.le.trans a.timely,fun _ e => all _ (Or.inl e)⟩
  intro x hx
  obtain ⟨m,n⟩ := a.start _ hx
  have b := H.F.start_le _ hx
  obtain ⟨v0,v1,_⟩ := h.start _ a.label _ m n
  exact ⟨(q.source_iff a.label b).mp m,mem_issuers.mpr
    ⟨b,v0,Config.mem_starts.mpr ⟨_,a.label,m⟩,v1⟩⟩

theorem Recorded.layer_disjoint (h : A.Recorded) (q : Terrain C B W g) (ne : i ≠ j) :
    (∀ x, (x ∈ (A.layer i).starts ∨ x ∈ (A.layer i).incident) →
      ¬ (x ∈ (A.layer j).starts ∨ x ∈ (A.layer j).incident)) ∧
    Disjoint (A.layer i).outside (A.layer j).outside := by
  constructor
  · rintro x (a|a) (b|b)
    · exact ne ((mem_issuers.mp a).2.2.2.symm.trans (mem_issuers.mp b).2.2.2)
    · exact (h.regular_zone q b).2.2 (mem_issuers.mp a).2.2.1
    · exact (h.regular_zone q a).2.2 (mem_issuers.mp b).2.2.1
    · exact h.covers_disjoint ne (mem_zone.mp a) (mem_zone.mp b)
  · exact Finset.disjoint_left.mpr fun _ a b =>
      ne ((mem_exterior.mp a).2.2.symm.trans (mem_exterior.mp b).2.2)

theorem AtHead.apart {H : Head t.p v} {u : V} {H' : Head t.p u} {d' : ℕ}
    (a : A.AtHead i v d H) (b : A.AtHead j u d' H') (h : A.Recorded)
    (q : Terrain C B W g) (ne : i ≠ j) : Forbid.Apart H.F H'.F H.Off H'.Off := by
  have p := a.bounded h q
  have r := b.bounded h q
  have sep := h.layer_disjoint q ne
  exact ⟨fun x e f =>
      sep.1 x (e.imp (fun k => (p.source x k).2) (p.ordinary x))
        (f.imp (fun k => (r.source x k).2) (r.ordinary x)),
    fun _ e f => Finset.disjoint_left.mp sep.2
      (e.elim (fun k => p.last k) (p.exterior _)) (f.elim (fun k => r.last k) (r.exterior _))⟩

/-- No successful offer reaches an off-track part of an original link.
This is used before the two-sided test and again in boundary counting. -/
theorem Delivered.avoid_original {link : ℕ → Finset V} (e : A.Delivered i v)
    (h : A.Recorded) (q : Terrain C B W g) (old : Reservations C B W pool key R fixed)
    (orig : Original C W R fixed link) (off : v ∉ P) : v ∉ R := by
  intro mem
  obtain ⟨u,a,lt⟩ := e
  have openV := a.2.2.2.2
  have hi := a.label h
  obtain ⟨j,hj,linkv⟩ := orig.links _ mem off openV.1
  have ne : i ≠ j := by
    intro eq
    subst j
    exact openV.2 (orig.ban _ hi _ linkv off openV.1)
  have ns := old.old _ mem openV.1
  obtain ⟨H,aH⟩ := a.head q.toSetup h lt (fun m _ => False.elim ((h.valid _ m).2.1 ns))
  apply orig.single _ hi _ hj ne _ linkv off openV.1 H (A.layer i) (aH.bounded h q)
    _ (h.clear_zone q old i) (fun _ hm => (mem_exterior.mp hm).2.1) (h.outside_layer old i)
  intro x hx
  have rx := h.regular_zone q hx
  exact ⟨rx.1,q.no_start hi rx⟩

end LargeTransversals.Upper.Search.Grow.State

end

end
