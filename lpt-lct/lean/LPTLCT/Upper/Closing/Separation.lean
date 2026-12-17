module

public import LPTLCT.Upper.Search.GrowParents

@[expose] public section

section

noncomputable section

/-! # A track with prescribed cuts

Each root is the contact of one link from a missed cycle. The position
after the prescribed gap may be an endpoint of arbitrarily many paths.
The separator will miss every such position. -/

namespace LargeTransversals.Upper.Search.CubeSeparate
open Finset SimpleGraph

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} {P : Finset V} {o : V}

structure Input (t : Track G P 0) (d : G.Walk o o) (q : ℕ) where
  cycle : d.IsCycle
  miss : Disjoint d.support.toFinset P
  links : Linkage G d.support.toFinset P q
  lo : ℕ
  hi : ℕ
  ordered : lo ≤ hi
  inRange : hi ≤ d.tail.length
  pieceWidth : 1000*(hi-lo) ≤ d.length
  locate : ∀ i, (links.link i).x ∈ walkSpan d.tail lo hi
  rootPos : Fin q → ℕ
  last : Fin q → ℕ
  root_eq : ∀ i, t.p.getVert (rootPos i) = (links.link i).y
  left : ∀ i, d.length ≤ 2*rootPos i
  right : ∀ i, d.length ≤ 2*(t.p.length-rootPos i)
  spaced : ∀ i j, i ≠ j → d.length ≤ 2 * Nat.dist (rootPos i) (rootPos j)
  bounds : ∀ i, rootPos i < last i ∧ last i < t.p.length ∧
    100*(last i-rootPos i) ≤ d.length

/-- A linear bound in the number of cuts and the number of short blocks,
up to the same logarithmic factor as in the first-arrival theorem. -/
def limit (n q d : ℕ) : ℕ :=
  256 * (q + 1 + n / (d / 1000)) * (Form.factor (Nat.log 2 n + 1) 1 + 1) *
    (Nat.log 2 n + 1)

end LargeTransversals.Upper.Search.CubeSeparate

end

end

section

noncomputable section

namespace LargeTransversals.Upper.Search.CubeSeparate
open Finset SimpleGraph Grow

variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
  {P : Finset V} {o : V} {q : ℕ} {t : Track G P 0} {d : G.Walk o o}

def params (n q : ℕ) : ArmParams where
  r := 0
  p := 0
  f := n
  q := q
  s := 1
  w := 0
  bad := 0
  scale := 100
  loss := 0
  rounds := 0

/-- A bookkeeping family for the initial geometry. Its only members are
the track and the complement of the cycle. -/
def family (P D : Finset V) : Set (Finset V) := {Y | Y = P ∨ Y = Dᶜ}

theorem pos_touch {D E : Finset V} {F : Set (Finset V)}
    (h₁ : ∃ A ∈ F, Disjoint A D ∧ ¬ Disjoint A E) :
    0 < h F D E := by
  obtain ⟨A,ha,hd,he⟩ := h₁
  rcases τ_spec (touching (avoiding F D) E) with eq | ⟨Z,hit,eq⟩
  · rw [h,eq]
    exact Nat.succ_pos _
  · rw [h,← eq]
    obtain ⟨x,_,hx⟩ := not_disjoint_iff.mp
      (hits_iff.mp hit A ⟨⟨ha,hd⟩,he⟩)
    exact card_pos.mpr ⟨x,hx⟩

namespace Input

variable (a : Input t d q)

theorem zero (a : Input t d q) :
    h (family P d.support.toFinset) ∅ d.support.toFinset = 0 := by
  apply Nat.eq_zero_of_le_zero
  refine (τ_le (X := ∅) (hits_iff.mpr ?_)).trans (card_empty.le)
  rintro A ⟨⟨(rfl | rfl),_⟩,ne⟩
  · exact (ne a.miss.symm).elim
  · exact (ne disjoint_compl_left).elim

theorem one (i : Fin q) : h (family P d.support.toFinset) d.support.toFinset
    (t.span (a.rootPos i+1) (a.last i)) = 1 := by
  let v := t.p.getVert (a.last i)
  have vP : v ∈ P := t.mem _
  have vD : v ∈ d.support.toFinsetᶜ := mem_compl.mpr
    (disjoint_left.mp a.miss.symm vP)
  have vI : v ∈ t.span (a.rootPos i+1) (a.last i) :=
    t.mem_span.mpr ⟨_,(a.bounds i).1,le_rfl,rfl⟩
  refine le_antisymm ?_ (pos_touch ⟨P,Or.inl rfl,a.miss.symm,
    not_disjoint_iff.mpr ⟨v,vP,vI⟩⟩)
  refine (τ_le (X := {v}) (hits_iff.mpr ?_)).trans (card_singleton v).le
  rintro A ⟨⟨ha,_⟩,_⟩
  exact not_disjoint_iff.mpr ⟨v,ha.elim (fun e => e.symm ▸ vP)
    (fun e => e.symm ▸ vD),mem_singleton_self _⟩

theorem stable (a : Input t d q) {y : V} {e : G.Walk y y}
    (hc : e.IsCycle) (large : 301*d.length ≤ 300*e.length)
    (cheap : h (family P d.support.toFinset) ∅ e.support.toFinset ≤ 0) : False := by
  have sub : e.support.toFinset ⊆ d.support.toFinset := by
    intro x hx
    by_contra out
    exact cheap.not_gt (pos_touch ⟨d.support.toFinsetᶜ,Or.inr rfl,disjoint_empty_right _,
      not_disjoint_iff.mpr ⟨x,mem_compl.mpr out,hx⟩⟩)
  have sz := card_le_card sub
  rw [cycle_card hc,cycle_card a.cycle] at sz
  have := a.cycle.three_le_length
  omega

def arms (a : Input t d q) :
    Arms G (family P d.support.toFinset) ∅ 0 (params (Fintype.card V) q) where
  base := o
  d := d
  cycle := a.cycle
  marks := ∅
  marks_sub := empty_subset _
  marks_lo := Nat.zero_le _
  marks_hi := by simp
  certificate := by intro S _; simp
  cheap := by rw [a.zero, Nat.mul_zero]; exact Nat.zero_le _
  stable := by
    intro y e he hl _ hc
    rw [a.zero] at hc
    exact a.stable he hl hc
  P := P
  mem := Or.inl rfl
  miss := a.miss
  t := t
  links := a.links
  linkCost i := (h_le_card _ _ _).trans (card_le_univ _)
  lo := a.lo
  hi := a.hi
  ordered := a.ordered
  inRange := a.inRange
  pieceWidth := a.pieceWidth
  pieceMarks := by simp
  locate := a.locate
  rootPos := a.rootPos
  last := a.last
  root_eq := a.root_eq
  left := a.left
  right := a.right
  spaced := a.spaced
  bounds := a.bounds
  costs := a.one

end Input

end LargeTransversals.Upper.Search.CubeSeparate

end

end

section

noncomputable section

namespace LargeTransversals.Upper.Search.CubeSeparate
open Finset SimpleGraph Grow Initial

variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
  {F : Set (Finset V)} {X : Finset V} {b : ArmParams}
  (z : Arms G F X 0 b) (T Z g : ℕ)

/-- Keep all the pins in the partition but include both ends of each
issuing interval among the sources. Only the original links stop a walk. -/
def cfg : Config z.t :=
  { (data z T Z g).cfg with stop := z.links.verts }

theorem ban_sub {i : ℕ} (hi : i ∈ labels z) :
    (cfg z T Z g).ban i ⊆ z.links.verts := by
  change (data z T Z g).ban i ⊆ _
  rw [ban_eq z T Z g hi]
  obtain ⟨a,rfl⟩ := (mem_labels z).mp hi
  change link z (z.rootPos a) ∪ (z.links.verts ∩ z.P) ⊆ _
  rw [link_root]
  exact union_subset (link_subset z a) inter_subset_left

theorem regular {i : ℕ} (h : (cfg z T Z g).Regular i) :
    (data z T Z g).cfg.Regular i := by
  refine ⟨h.1,?_,h.2.2⟩
  intro stop
  rcases Grid.Data.mem_stop.mp stop with link | keys | sing | pre
  · exact h.2.1 link
  · obtain ⟨_,_,hk⟩ := mem_biUnion.mp keys
    exact notMem_empty _ hk
  · obtain ⟨j,hj,eq⟩ := mem_image.mp sing
    obtain ⟨pins,le⟩ := mem_inter.mp hj
    have : j = i := z.t.hp.getVert_injOn (mem_Iic.mp le) h.1 eq
    subst j
    rw [stations] at pins
    obtain ⟨x,hx,m⟩ := Grid.mem_pins.mp pins
    rcases m with e | e | e
    · subst i
      exact h.2.1 (mem_inter.mp (root_set z hx)).1
    · refine h.2.2 (Config.mem_starts.mpr ⟨x,hx,?_⟩)
      exact z.t.mem_span.mpr ⟨i,e.ge,e.le.trans (bounds z hx).2.1,rfl⟩
    · refine h.2.2 (Config.mem_starts.mpr ⟨x,hx,?_⟩)
      exact z.t.mem_span.mpr ⟨i,(bounds z hx).2.1.trans e.ge,e.le,rfl⟩
  · obtain ⟨_,mem,_⟩ := mem_image.mp pre
    obtain ⟨_,empty,_⟩ := mem_biUnion.mp mem
    exact notMem_empty _ empty

theorem regular' {i : ℕ} (h : (data z T Z g).cfg.Regular i) :
    (cfg z T Z g).Regular i :=
  ⟨h.1,fun e => h.2.1 (Grid.Data.old_stop (A := data z T Z g) e),h.2.2⟩

theorem terrain (scale : 50 ≤ b.scale) (pos : 0 < g) :
    Terrain (cfg z T Z g) (data z T Z g).barriers (win z) g := by
  have a := (valid z T Z g scale pos).terrain
  refine ⟨⟨a.inside,a.unique,?free⟩,a.bounds,a.start_eq,a.short,a.convex,?slot,a.own,
    a.ban,?stop,fun _ h => a.outside _ (regular z T Z g h),
    fun _ _ h k => a.split _ _ (regular z T Z g h) (regular z T Z g k)⟩
  case free =>
    intro i hi v hv no
    exact ⟨disjoint_left.mp z.miss.symm (a.inside i hi hv),
      fun hit => no (ban_sub z T Z g hi hit)⟩
  case slot =>
    intro x y u hx hu same xy yu
    obtain ⟨hy,a',b'⟩ := a.slot x y u (regular z T Z g hx) (regular z T Z g hu) same xy yu
    exact ⟨regular' z T Z g hy,a',b'⟩
  case stop =>
    intro i hi x hx
    exact (notMem_empty _ (Grid.Data.mem_walls.mp hx).2).elim

theorem reservations (scale : 50 ≤ b.scale) (pos : 0 < g) :
    Reservations (cfg z T Z g) (data z T Z g).barriers (win z)
      ∅ (fun _ => ∅) z.links.verts (labels z) := by
  have p := (valid z T Z g scale pos).reservationsOf
    ((fixed_labels z T Z g).trans subset_union_left)
  refine ⟨z.miss.symm,fun _ h _ => h,?_,p.forbidden,p.wall,?_,p.single,?_,
    p.prefix_ban,p.prefix_block,p.prefix_unique⟩
  · exact fun _ _ _ h _ => False.elim (notMem_empty _ h)
  · exact fun _ h _ => (mem_inter.mp (root_set z h)).1
  · exact fun _ h => False.elim (notMem_empty _ h)

theorem stage {cap L : ℕ} (p : Prepared z T Z g cap L) (scale : 50 ≤ b.scale)
    (pos : 0 < g) :
    Count.Stage (cfg z T Z g) (data z T Z g).barriers (win z) g z.t
      (Inherit.Frame.initial z) (Count.Previous.empty V) true false z.d.length cap L := by
  have c : Count.Core (cfg z T Z g) (data z T Z g).barriers (win z) g := by
    refine ⟨terrain z T Z g scale pos,p.core.forward,p.core.separation,?_⟩
    intro i hi x lo top
    rw [win_lo] at top
    have : x = i := by omega
    subst x
    exact (mem_inter.mp (root_set z hi)).1
  have q := p.stage
  refine Count.initial_stage ⟨c,q.shortBlock,q.narrow,q.covered,q.single,q.length⟩
    (Subset.refl _) z.miss.symm rfl ?_
  intro i hi v hv _ _
  obtain ⟨j,rfl⟩ := (mem_labels z).mp hi
  rw [Inherit.Frame.initial_tail] at hv
  exact link_subset z j (mem_sdiff.mp hv).1

end LargeTransversals.Upper.Search.CubeSeparate

end

end

section

noncomputable section

namespace LargeTransversals.Upper.Search.CubeSeparate
open Finset SimpleGraph Grow Initial

variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
  {F : Set (Finset V)} {X : Finset V} {b : ArmParams}
  (z : Arms G F X 0 b) (T Z g : ℕ)

/-! The first and last vertices of a window need not be stopped. A
two-sided test already avoids both windows in its ordinary ranges. -/

theorem one_side (scale : 50 ≤ b.scale) (lim : 100*(T+g+1) ≤ z.d.length) :
    Forbid.Single z.t (labels z) (win z) (link z) z.d.support.toFinset z.links.verts
      (labels z) T := by
  intro a ha y hy ne v hv away _ h M good incident clear external free
  obtain ⟨i,rfl⟩ := (mem_labels z).mp ha
  obtain ⟨j,rfl⟩ := (mem_labels z).mp hy
  have diff : i ≠ j := fun e => ne (congrArg z.rootPos e)
  rw [link_root] at hv
  obtain ⟨p,op⟩ := Splice.single_opening z i j diff (link_subset z) hv away
  have skip : z.rootPos i ∉ M.incident :=
    fun e => disjoint_left.mp clear e (root_mem z i)
  have small := small_pair z T g scale lim i i
  have paid := Forbid.single_pay op (z.root_bound i) h good (by rw [win_root]) skip
    (fun x hx => (incident x hx).2) external free (by omega)
  omega

theorem original_links (scale : 50 ≤ b.scale) (lim : 100*(T+g+1) ≤ z.d.length) :
    Original (cfg z T Z g) (win z) z.links.verts (labels z) (link z) := by
  refine ⟨?_,?_,?_,one_side z T g scale lim⟩
  · intro x hx mem
    obtain ⟨i,hi,h⟩ := mem_biUnion.mp (cover z mem)
    have eq := on_rail z hi h (z.t.mem x)
    rw [z.t.idx_getVert hx] at eq
    exact eq.symm ▸ hi
  · exact fun _ mem _ _ => mem_biUnion.mp (cover z mem)
  · exact fun i _ _ h _ _ =>
      Grid.Data.extra_ban (A := data z T Z g) i (private_link z T Z g i h)

theorem two_sides (scale : 50 ≤ b.scale) (lim : 100*(T+g+1) ≤ z.d.length) :
    Forbid.Exclusion z.t (labels z) (win z) ∅ (fun _ => ∅)
      z.d.support.toFinset z.links.verts (labels z) (data z T Z g).block T g Z 0 := by
  intro x hx y hy ne M test allowed _ _ _
  obtain ⟨i,rfl⟩ := (mem_labels z).mp hx
  obtain ⟨j,rfl⟩ := (mem_labels z).mp hy
  have diff : i ≠ j := fun e => ne (congrArg z.rootPos e)
  have short := small_pair z T g scale lim i j
  obtain ⟨p,u,c,prov⟩ := Forbid.Initial.initial_provision z diff (by omega)
  apply Forbid.Initial.contradiction _ test prov
  refine ⟨test.valid,rfl,rfl,?_,?_,short⟩
  · intro k hk
    have avoid := disjoint_left.mp allowed.clear hk
    have blocked := test.valid.regular _ hk
    refine ⟨fun e => avoid (e.symm ▸ root_mem z i),?_,
      fun e => avoid (e.symm ▸ root_mem z j),?_⟩
    · intro e
      exact blocked.2.1 ⟨e.ge,e.le.trans test.valid.first.1⟩
    · intro e
      exact blocked.2.2 ⟨e.ge,e.le.trans test.valid.second.1⟩
  · intro v hv
    constructor
    · exact fun h => disjoint_left.mp allowed.miss
        (mem_union_left _ hv) (List.mem_toFinset.mpr h)
    · intro k h
      have hmem : v ∈ M.critical z.t.p ∩ z.links.verts :=
        mem_inter.mpr ⟨mem_union_left _ hv,link_subset z k h⟩
      exact (not_lt_of_ge allowed.old) (card_pos.mpr ⟨v,hmem⟩)

theorem safe (scale : 50 ≤ b.scale) (pos : 0 < g)
    (lim : 100*(T+g+1) ≤ z.d.length) :
    ∃ A : State (cfg z T Z g), A.Safe (data z T Z g).barriers.walls :=
  screened (terrain z T Z g scale pos) (reservations z T Z g scale pos)
    (Or.inr ⟨_,original_links z T Z g scale lim⟩) (two_sides z T Z g scale lim)

end LargeTransversals.Upper.Search.CubeSeparate

end

end

section

noncomputable section

namespace LargeTransversals.Upper.Search.CubeSeparate
open Finset SimpleGraph Grow Initial

variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
  {F : Set (Finset V)} {X : Finset V} {b : ArmParams}
  (z : Arms G F X 0 b) (T Z g : ℕ)

section

variable {P : Finset V} {t : Track G P 0} {C : Config t} {A : State C}
    {walls : ℕ → Finset ℕ} {d i j : ℕ} {u v : V}

omit [Fintype V] in
theorem next (h : A.Safe walls) (hi : i ∈ A.active) (late : d < C.T)
    (hu : u ∈ A.cell i d) (e : G.Adj u v) (ok : C.Open i v) (free : v ∉ C.stop)
    (clear : v ∉ Count.boundary A d) : v ∈ A.cell i d := by
  obtain ⟨own,owner,send⟩ := State.mem_cell.mp hu
  have offer : A.Offer i d u v := ⟨own,owner,send,e,ok⟩
  obtain ⟨got,time⟩ := h.toDone.arrived hi offer late free
  have sent : A.send v ≤ d :=
    le_of_not_gt (fun lt => clear (mem_filter.mpr ⟨got,time,lt⟩))
  refine State.mem_cell.mpr ⟨got,?_,sent⟩
  by_cases hp : v ∈ P
  · by_contra no
    have contact : (i,t.idx v) ∈ A.contacts d := by
      refine State.mem_contacts.mpr ⟨hi,?_⟩
      unfold State.Contact
      rw [t.getVert_idx hp]
      exact ⟨t.idx_le hp,⟨u,offer⟩,Or.inr ⟨got,no⟩⟩
    have ex := h.contact_out late contact (A.owner v)
    rw [t.getVert_idx hp] at ex
    exact ex (State.mem_cell.mpr ⟨got,rfl,sent⟩)
  · exact h.off_agree d late _ hi u v offer hp got

omit [Fintype V] in
theorem issued (h : A.Recorded) (hi : i ∈ C.labels) (hu : u ∈ C.I i)
    (free : u ∉ C.stop) (d : ℕ) :
    u ∈ A.cell i d ∧ u ∉ Count.boundary A d := by
  obtain ⟨owner,id,zero⟩ := h.start i hi u hu free
  have start : u ∈ C.starts := Config.mem_starts.mpr ⟨i,hi,hu⟩
  have le : A.send u ≤ d := by
    rw [A.send_eq_time (Or.inr start),zero]
    exact Nat.zero_le _
  exact ⟨State.mem_cell.mpr ⟨owner,id,le⟩,
    fun m => (mem_filter.mp m).2.2.not_ge le⟩

theorem all_active (A : State C) (enough : Fintype.card V ≤ C.Z)
    (hi : i ∈ C.labels) : i ∈ A.active := by
  have le : (A.coords i).card ≤ (Iic t.p.length).card := card_filter_le _ _
  have bd := card_le_univ P
  rw [t.card] at bd
  rw [Nat.card_Iic] at le
  exact State.mem_active.mpr ⟨hi,card_image_le.trans (le.trans (bd.trans enough))⟩

omit [Fintype V] in
theorem barrier (h : A.Safe walls) (hi : i ∈ A.active) (hj : j ∈ A.active)
    (ne : i ≠ j) (hu : u ∈ C.I i) (hv : v ∈ C.I j)
    (late : d < C.T) (p : G.Walk u v)
    (free : Disjoint p.support.toFinset (C.D ∪ C.stop))
    (ban : C.ban i ⊆ C.stop) : ¬ Disjoint p.support.toFinset (Count.boundary A d) := by
  intro avoids
  have first := issued h.toRecorded (State.mem_active.mp hi).1 hu
    (disjoint_left.mp (disjoint_union_right.mp free).2 (List.mem_toFinset.mpr p.start_mem_support)) d
  have last := issued h.toRecorded (State.mem_active.mp hj).1 hv
    (disjoint_left.mp (disjoint_union_right.mp free).2 (List.mem_toFinset.mpr p.end_mem_support)) d
  have step : ∀ x y, G.Adj x y → x ∈ A.cell i d →
      y ∉ (C.D ∪ C.stop) ∪ Count.boundary A d → y ∈ A.cell i d := by
    intro x y e cell clean
    have nd : y ∉ C.D := fun m => clean (mem_union_left _ (mem_union_left _ m))
    have ns : y ∉ C.stop := fun m => clean (mem_union_left _ (mem_union_right _ m))
    exact next h hi late cell e ⟨nd,fun m => ns (ban m)⟩ ns
      (fun m => clean (mem_union_right _ m))
  have final := walk_propagate p (P := fun y => y ∈ A.cell i d) step
    (disjoint_union_right.mpr ⟨free,avoids⟩) first.1
  exact ne ((State.mem_cell.mp final).2.1.symm.trans (State.mem_cell.mp last.1).2.1)

end

theorem last_issued (scale : 50 ≤ b.scale) (i : Fin b.q) :
    z.t.p.getVert (z.last i) ∈ (cfg z T Z g).I (z.rootPos i) ∧
    z.t.p.getVert (z.last i) ∉ (cfg z T Z g).stop := by
  constructor
  · change _ ∈ z.t.span _ _
    rw [show (data z T Z g).W = win z from rfl,win_root]
    exact z.t.mem_span.mpr ⟨_,(z.bounds i).1,le_rfl,rfl⟩
  · intro hit
    have mem : z.t.p.getVert (z.last i) ∈ z.links.verts ∩ z.P := mem_inter.mpr ⟨hit,z.t.mem _⟩
    rw [roots_on_rail] at mem
    obtain ⟨x,hx,eq⟩ := mem_image.mp mem
    have same := z.t.hp.getVert_injOn ((bounds z hx).1.le.trans
      ((bounds z hx).2.1.trans (bounds z hx).2.2)) (z.bounds i).2.1.le eq
    have less := separation z scale (root_mem z i) hx ((z.bounds i).1.trans_eq same.symm)
    rw [win_root] at less
    exact less.ne same.symm

end LargeTransversals.Upper.Search.CubeSeparate

end

end

section

noncomputable section

namespace LargeTransversals.Upper.Search.CubeSeparate
open Finset SimpleGraph Grow Initial

variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
  {F : Set (Finset V)} {X : Finset V} {b : ArmParams}
  (z : Arms G F X 0 b) (T Z g : ℕ)

def rates (n q f g : ℕ) : Count.Rates where
  n := n
  m := q
  T := g
  Z := n
  blocks := 2 * (n/g) + 1 + 6*q
  singles := 3*q
  prefixBlocks := 0
  factor := Form.factor (Nat.log 2 n + 1) 1
  obstacles := 0
  wall := n + 4*q
  banCost := q * (f+q) + q
  prefixCost := 1

theorem cost_calc {n m r k : ℕ} :
    let a := rates n m k (r/1000)
    0 < a.T → a.waiting ≤ a.T * limit n m r := by
  intro a high
  let B := m+1+n/(r/1000)
  let L := Nat.log 2 n + 1
  let F := Form.factor L 1
  have base : n ≤ a.T * B := by
    have alg := Nat.mod_add_div n a.T
    have lt := Nat.mod_lt n high
    have le : 1+n/a.T ≤ B := by
      change 1+n/(r/1000) ≤ m+1+n/(r/1000)
      omega
    apply le_trans _ (Nat.mul_le_mul_left a.T le)
    rw [Nat.mul_add,Nat.mul_one]
    omega
  have small : a.m + a.blocks ≤ 7 * B := by
    change m + (2*(n/(r/1000)) + 1 + 6*m) ≤ 7*(m+1+n/(r/1000))
    omega
  have occ : a.occupied ≤ 7*B*(F+1) :=
    Nat.mul_le_mul small (Nat.le_succ _)
  have slots : a.slots ≤ 9*(7*B*(F+1))*L := by
    have still : a.obstacles = 0 := rfl
    have lim := ClockBill.slots_le a
    rw [still, Nat.add_zero] at lim
    exact lim.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ occ))
  have adj : n ≤ a.T * B * (F+1) * L :=
    base.trans ((Nat.le_mul_of_pos_right _ (Nat.succ_pos F)).trans
      (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)))
  have adj' : L*(4*n) ≤ 4*(a.T * B * (F+1)*L) := by
    have prod : n ≤ a.T * B * (F+1) := base.trans
      (Nat.le_mul_of_pos_right _ (Nat.succ_pos F))
    exact (Nat.mul_le_mul_left L (Nat.mul_le_mul_left 4 prod)).trans_eq (by ring)
  change a.slots * (2*a.T) + L*(4*n) + n ≤ a.T * (256*B*(F+1)*L)
  linarith only [Nat.mul_le_mul_right (2*a.T) slots,adj,adj', Nat.zero_le (a.T*B*(F+1)*L)]

theorem length_bound : z.t.p.length+1 ≤ Fintype.card V :=
  z.t.card.ge.trans (card_le_univ _)

theorem budget (scale : 50 ≤ b.scale) (pos : 0 < g) :
    Count.Budget (cfg z g (Fintype.card V) g) F
      (data z g (Fintype.card V) g).barriers (rates (Fintype.card V) b.q b.f g) := by
  let r := rates (Fintype.card V) b.q b.f g
  let D := data z g (Fintype.card V) g
  have funds : Funds z g r :=
    ⟨le_rfl,rfl,Nat.add_le_add_right (Nat.add_le_add_right
      (Nat.mul_le_mul_left 2 (Nat.div_le_div_right (Nat.le_of_succ_le (length_bound z)))) 1) _,
      le_rfl,le_rfl,Nat.le_add_left _ _,by unfold r rates; simp⟩
  have u := (valid z g (Fintype.card V) g scale pos).budget (fits z g r funds)
  refine ⟨(terrain z g _ g scale pos).toSetup,u.size,u.labels,u.horizon,u.limit,
    u.convex,u.blocks,u.singles,u.prefixes,u.charged,u.forbidden,u.obstacles,?_,?_,u.exclusions⟩
  · refine (card_le_card ?_).trans u.walls
    intro x hx
    obtain ⟨a,l,k⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨a,Grid.Data.old_stop (A := D) l,k⟩
  · refine (card_le_card ?_).trans u.starts
    intro x hx
    obtain ⟨a,l⟩ := mem_inter.mp hx
    exact mem_inter.mpr ⟨a,Grid.Data.old_stop (A := D) l⟩

theorem tests {cap : ℕ} (scale : 50 ≤ b.scale) (pos : 0 < g)
    (prep : Prepared z g (Fintype.card V) g cap (Nat.log 2 (Fintype.card V)+1))
    (gain : 4*((z.hi-z.lo)+12*cap) < z.d.length)
    {A : State (cfg z g (Fintype.card V) g)}
    (sec : A.Safe (data z g (Fintype.card V) g).barriers.walls) :
    Count.Tests A (data z g (Fintype.card V) g).barriers (rates (Fintype.card V) b.q b.f g) := by
  have st := stage z g _ g prep scale pos
  have real := (prep.ground.stages 0 cap).realization le_rfl
  have bud := budget z g scale pos
  refine Count.tests_of_bound bud sec (st.toTerrain.cuts sec.toRecorded)
    (st.toTerrain.unoccupied sec.toRecorded) ?_ ?_
  · exact st.bound sec rfl bud.labels le_rfl real
      (by simpa only [Nat.mul_zero,Nat.zero_mul,Nat.add_zero] using gain)
  · exact fun _ _ => (card_le_univ _).trans (Nat.le_add_right _ _)

end LargeTransversals.Upper.Search.CubeSeparate

end

end

section

noncomputable section

namespace LargeTransversals.Upper.Search.CubeSeparate
open Finset SimpleGraph Grow

variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
  {P : Finset V} {o : V} {q : ℕ} {t : Track G P 0} {d : G.Walk o o}

section

variable {F : Set (Finset V)} {X : Finset V} {b : ArmParams}

theorem arms_separate (z : Arms G F X 0 b) (wide : 10000 ≤ z.d.length)
    (depth : b.scale = 100) :
    ∃ Z : Finset V, Z.card ≤ limit (Fintype.card V) b.q z.d.length ∧
      (∀ i, z.t.p.getVert (z.last i) ∉ Z) ∧
      ∀ i j, i ≠ j →
        ∀ p : G.Walk (z.t.p.getVert (z.last i)) (z.t.p.getVert (z.last j)),
        Disjoint p.support.toFinset (z.d.support.toFinset ∪ z.links.verts) →
        ¬ Disjoint p.support.toFinset Z := by
  let n := Fintype.card V
  let g := z.d.length / 1000
  let cap := g + z.d.length / b.scale + 2
  let L := Nat.log 2 n + 1
  have scale : 50 ≤ b.scale := by omega
  have pos : 0 < g := by unfold g; omega
  have lim : 100*(g+g+1) ≤ z.d.length := by unfold g; omega
  have len : z.t.p.length < 2^L :=
    (Nat.le_of_succ_le (length_bound z)).trans_lt (Nat.lt_pow_succ_log_self (by decide : 1 < 2) _)
  have gain : 4*((z.hi-z.lo)+12*cap) < z.d.length := by
    have bd := z.pieceWidth
    unfold cap g
    rw [depth] at bd ⊢
    omega
  have prep := Initial.prepare z g n g cap L scale pos lim le_rfl len
  obtain ⟨A,sec⟩ := safe z g n g scale pos lim
  have test := tests z g scale pos prep gain sec
  have bud := budget z g scale pos
  have total := Count.waiting_le bud test (Clear.slots_rate bud test) (range g)
  obtain ⟨s,hs,best⟩ := (range g).exists_min_image
    (fun i => (Count.boundary A i).card) (nonempty_range_iff.mpr pos.ne')
  have length : (Count.boundary A s).card ≤ limit n b.q z.d.length := by
    apply Nat.le_of_mul_le_mul_left _ pos
    calc
      _ = ∑ _ ∈ range g, (Count.boundary A s).card := by simp
      _ ≤ ∑ i ∈ range g, (Count.boundary A i).card := sum_le_sum best
      _ ≤ _ := total.trans (cost_calc (n := n) (m := b.q) (k := b.f) (r := z.d.length) pos)
  refine ⟨Count.boundary A s,length,?_,?_⟩
  · intro i
    obtain ⟨source,free⟩ := last_issued z g n g scale i
    exact (issued sec.toRecorded (Initial.root_mem z i) source free s).2
  · intro i j ne p free
    have hi := Initial.root_mem z i
    have hj := Initial.root_mem z j
    have diff := (Inherit.Frame.root_injective z).ne ne
    exact barrier sec (all_active A le_rfl hi) (all_active A le_rfl hj) diff
      (last_issued z g n g scale i).1 (last_issued z g n g scale j).1
      (mem_range.mp hs) p free (ban_sub z g n g hi)

end

/-- A single set, avoiding all the prescribed ends, meets every connecting
walk that misses the original cycle and its links. In particular no
restriction on its other visits to the track is needed. -/
theorem separate (a : Input t d q) (wide : 10000 ≤ d.length) :
    ∃ Z : Finset V, Z.card ≤ limit (Fintype.card V) q d.length ∧
      (∀ i, t.p.getVert (a.last i) ∉ Z) ∧
      ∀ i j, i ≠ j →
        ∀ p : G.Walk (t.p.getVert (a.last i)) (t.p.getVert (a.last j)),
        Disjoint p.support.toFinset (d.support.toFinset ∪ a.links.verts) →
        ¬ Disjoint p.support.toFinset Z :=
  arms_separate a.arms wide rfl

end LargeTransversals.Upper.Search.CubeSeparate

end

end

section

noncomputable section

/-! # Uniform power saving for the prescribed-cut separator -/

namespace LargeTransversals.Upper.Search.CubeSeparate
open Filter Real

private theorem total_blocks {k n q d : ℕ} {ξ : ℝ} (small : ξ ≤ 1/1000)
    (hk : 1000000000 ≤ k) (hn : (n:ℝ) ≤ (k:ℝ)^(3-ξ)) (hq : q ≤ k)
    (hd : k ≤ 1000000*d) :
    ((q + 1 + n / (d / 1000) : ℕ) : ℝ) ≤ 2000000002 * (k:ℝ)^(2-ξ) := by
  have one : (1:ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
  have hp := zero_lt_one.trans_le one
  have many : (k:ℝ) ≤ (k:ℝ)^(2-ξ) :=
    (rpow_one _).symm.le.trans (rpow_le_rpow_of_exponent_le one (by linarith))
  have ds : k ≤ 2000000000*(d/1000) := by omega
  have div : (n / (d/1000) : ℕ) * k ≤ 2000000000*n := by
    calc
      _ ≤ (n / (d/1000)) * (2000000000*(d/1000)) := Nat.mul_le_mul_left _ ds
      _ = 2000000000*((n / (d/1000)) * (d/1000)) := by rw [Nat.mul_left_comm]
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.div_mul_le_self _ _)
  have term : ((n / (d/1000) : ℕ) : ℝ) ≤ 2000000000*(k:ℝ)^(2-ξ) := by
    apply le_of_mul_le_mul_right _ hp
    calc
      _ ≤ 2000000000*(n:ℝ) := by exact_mod_cast div
      _ ≤ 2000000000*(k:ℝ)^(3-ξ) := mul_le_mul_of_nonneg_left hn (by norm_num)
      _ = _ := by
        rw [show 3-ξ=2-ξ+1 by ring,rpow_add hp,rpow_one,mul_assoc]
  rw [Nat.cast_add,Nat.cast_add,Nat.cast_one]
  linarith only [(Nat.cast_le.mpr hq : (q:ℝ) ≤ k), one,many,term]

theorem eventually_limit {ξ : ℝ} (pos : 0 < ξ) (small : ξ ≤ 1/1000) :
    ∀ᶠ k : ℕ in atTop, ∀ n q d : ℕ, (n:ℝ) ≤ (k:ℝ)^(3-ξ) → q ≤ k →
      k ≤ 1000000*d → (limit n q d : ℝ) ≤ (k:ℝ)^(2-ξ/2) := by
  filter_upwards [eventually_ge_atTop (1000000000:ℕ),Form.eventually 1,
    ClockBill.eventually_log_product (Form.exponent+1) (256*2000000002*2*3)
      (show 0 < ξ/2 by positivity)] with k hk scale cost n q d hn hq hd
  have one : (1:ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
  have cube : n ≤ k^3 := by
    have upper : (n:ℝ) ≤ (k:ℝ)^3 :=
      hn.trans ((rpow_le_rpow_of_exponent_le one
        (show 3-ξ ≤ (3:ℝ) by linarith)).trans_eq (by norm_num))
    exact_mod_cast upper
  have depth := PickScale.log_le cube
  have growth := (scale (Nat.log 2 n + 1) (by omega)).1
  have lg : ((Nat.log 2 n + 1 : ℕ):ℝ) ≤ 3 * (logK k:ℝ) := by exact_mod_cast depth
  have fac : ((Form.factor (Nat.log 2 n + 1) 1 + 1 : ℕ):ℝ) ≤
      2 * (logK k:ℝ)^Form.exponent := by
    have unit : 1 ≤ logK k ^ Form.exponent := Nat.pow_pos (Nat.succ_pos _)
    exact_mod_cast (show Form.factor (Nat.log 2 n + 1) 1 + 1 ≤ 2*logK k^Form.exponent by omega)
  apply cost (u := 2-ξ) (by linarith)
  unfold limit
  rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_mul,Nat.cast_ofNat]
  calc
    _ ≤ 256*(2000000002 * (k:ℝ)^(2-ξ)) * (2 * (logK k:ℝ)^Form.exponent) *
        (3 * (logK k:ℝ)) := by
      have b := total_blocks small hk hn hq hd
      gcongr
    _ = _ := by rw [pow_succ]; ring

end LargeTransversals.Upper.Search.CubeSeparate

end

end
