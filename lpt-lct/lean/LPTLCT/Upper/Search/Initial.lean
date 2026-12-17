module

public import LPTLCT.Upper.Search.Grid
public import LPTLCT.Upper.Search.SceneStartDefs
public import LPTLCT.Upper.Search.ForbidSaved

@[expose] public section

section

noncomputable section

/-!
# The data of the first forward search

The labels are the actual positions of the roots. The initial linkage
is a reservation including both ends of every link. The private ban of
a root contains its own entire link and every root, and the stationary
set contains both ends of every issuing window as well as each root.
-/

namespace LargeTransversals.Upper.Search.Initial

open SimpleGraph Finset

variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : Set (Finset V)} {X : Finset V} {b : ArmParams}

variable (z : Arms G F X 0 b)

def labels : Finset ℕ := univ.image z.rootPos

def win (i : ℕ) : Forbid.Window := ⟨i+1,Inherit.Frame.onLink z z.last i⟩

def link (i : ℕ) : Finset V :=
  if h : ∃ j, z.rootPos j = i then (z.links.link h.choose).verts else ∅

def data (T Z g : ℕ) : Grid.Data z.t where
  labels := labels z
  pool := ∅
  W := win z
  D := z.d.support.toFinset
  R := z.links.verts
  key := fun _ => ∅
  extraBan := fun i => link z i ∪ (z.links.verts ∩ z.P)
  fixed := Grid.pins (labels z) (win z)
  T := T
  Z := Z
  g := g

/-- The numerical input to the grid budget. There are no protected
prefix blocks or private obstacle sets to pay for in this generation. -/
structure Funds (g : ℕ) (r : Count.Rates) : Prop where
  size : Fintype.card V ≤ r.n
  labels : r.m = b.q
  blocks : 2*(z.t.p.length/g) + 1 + 6*b.q ≤ r.blocks
  singles : 3*b.q ≤ r.singles
  preCost : 1 ≤ r.prefixCost
  wall : 4*b.q ≤ r.wall
  exclusions : b.q*(b.f + b.q) + b.q*r.prefixCost ≤ r.banCost

variable (T Z g cap L : ℕ)

/-- All geometric and cost assertions required to begin the first search.
The remaining `Count.Rates` bounds concern only numerical parameters. -/
structure Prepared : Prop where
  valid : (data z T Z g).Valid
  reservations : Grow.Reservations (data z T Z g).cfg (data z T Z g).barriers
    (win z) ∅ (fun _ => ∅) z.links.verts (data z T Z g).fixed
  original : Grow.Original (data z T Z g).cfg (win z) z.links.verts
    (data z T Z g).fixed (link z)
  outer : ∀ r, (data z T Z g).Outer r
  exclusion : Forbid.Exclusion z.t (labels z) (win z) ∅ (fun _ => ∅)
    z.d.support.toFinset z.links.verts (data z T Z g).fixed (data z T Z g).block T g Z 0
  core : Count.Core (data z T Z g).cfg (data z T Z g).barriers (win z) g
  stage : Count.Stage (data z T Z g).cfg (data z T Z g).barriers (win z) g z.t
    (Inherit.Frame.initial z) (Count.Previous.empty V) true false z.d.length cap L
  ground : Inherit.Ground z (Inherit.Frame.initial z)
  issue : ∀ i ∈ (data z T Z g).labels,
    h F z.d.support.toFinset ((data z T Z g).cfg.I i) = b.s
  prefixCost : ∀ i ∈ (data z T Z g).bases,
    h F z.d.support.toFinset (((data z T Z g).pre i).image z.t.p.getVert) ≤ 1
  spanCost : ∀ i ∈ (data z T Z g).labels,
    h F z.d.support.toFinset (z.t.span i (win z i).hi) ≤ b.s + 1
  banCost : ∀ i ∈ (data z T Z g).labels,
    h F z.d.support.toFinset ((data z T Z g).ban i) ≤ b.f + b.q
  card : (data z T Z g).labels.card = b.q
  stations : (data z T Z g).stations.card ≤ 3*b.q
  reserve : ((data z T Z g).R ∩ z.P).card ≤ b.q

end LargeTransversals.Upper.Search.Initial

end

end

section

noncomputable section

/-! # Initial labels, their physical link endpoints and the receiver grid -/

namespace LargeTransversals.Upper.Search.Initial

open SimpleGraph Finset

variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : Set (Finset V)} {X : Finset V} {b : ArmParams}

variable (z : Arms G F X 0 b) {i j x : ℕ} {v : V} (T Z g : ℕ)

@[simp] theorem mem_labels : i ∈ labels z ↔ ∃ a, z.rootPos a = i := by
  simp only [labels,mem_image,mem_univ,true_and]

theorem root_mem (a : Fin b.q) : z.rootPos a ∈ labels z := (mem_labels z).mpr ⟨a,rfl⟩

@[simp] theorem labels_card : (labels z).card = b.q := by
  rw [labels,card_image_of_injective _ (Inherit.Frame.root_injective z),card_univ,Fintype.card_fin]

@[simp] theorem win_root (a : Fin b.q) : win z (z.rootPos a) = ⟨z.rootPos a+1,z.last a⟩ := by
  rw [win,Inherit.Frame.onLink_apply]

@[simp] theorem win_lo (i : ℕ) : (win z i).lo = i + 1 := rfl

@[simp] theorem link_root (a : Fin b.q) : link z (z.rootPos a) = (z.links.link a).verts := by
  have h : ∃ j, z.rootPos j = z.rootPos a := ⟨a,rfl⟩
  rw [link,dite_eq_left h,Inherit.Frame.root_injective z h.choose_spec]

theorem link_subset (a : Fin b.q) : (z.links.link a).verts ⊆ z.links.verts :=
  fun _ hx => Linkage.mem_verts.mpr ⟨a,hx⟩

theorem cover : z.links.verts ⊆ (labels z).biUnion (link z) := by
  intro v hv
  obtain ⟨a,ha⟩ := Linkage.mem_verts.mp hv
  exact mem_biUnion.mpr ⟨_,root_mem z a,by rwa [link_root]⟩

/-- A link meets this rail exactly at its root, even if the graph has
additional edges between the linkage and the rail. -/
theorem on_rail (hi : i ∈ labels z) (mem : v ∈ link z i) (hv : v ∈ z.P) :
    z.t.idx v = i := by
  obtain ⟨a,rfl⟩ := (mem_labels z).mp hi
  rw [link_root] at mem
  have endeq := (z.links.link a).right v hv (Link.mem_verts.mp mem)
  rw [endeq,← z.root_eq,z.t.idx_getVert (z.root_bound a).le]

theorem roots_on_rail : z.links.verts ∩ z.P = (labels z).image z.t.p.getVert := by
  ext v
  constructor
  · intro hv
    obtain ⟨mem,inP⟩ := mem_inter.mp hv
    obtain ⟨i,hi,h⟩ := mem_biUnion.mp (cover z mem)
    exact mem_image.mpr ⟨i,hi,by rw [← on_rail z hi h inP,z.t.getVert_idx inP]⟩
  · intro hv
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hv
    obtain ⟨a,rfl⟩ := (mem_labels z).mp hi
    exact mem_inter.mpr ⟨link_subset z a (by rw [z.root_eq]; exact Link.y_mem _),z.t.mem _⟩

theorem rail_card : (z.links.verts ∩ z.P).card ≤ b.q := by
  rw [roots_on_rail]
  exact card_image_le.trans (labels_card z).le

@[simp] theorem bases : (data z T Z g).bases = labels z := union_empty _

@[simp] theorem stations : (data z T Z g).stations = Grid.pins (labels z) (win z) := by
  rw [Grid.Data.stations,bases]
  exact union_idempotent _

theorem station_count : (data z T Z g).stations.card ≤ 3*b.q := by
  rw [stations]
  exact (Grid.pins_card _ _).trans (by rw [labels_card])

theorem fixed_labels : labels z ⊆ (data z T Z g).fixed :=
  fun i hi => Grid.mem_pins.mpr ⟨i,hi,Or.inl rfl⟩

theorem protect (a : Fin b.q) : z.rootPos a ∈ (data z T Z g).fixed ∧
    z.rootPos a + 1 ∈ (data z T Z g).fixed :=
  ⟨fixed_labels z T Z g (root_mem z a),Grid.mem_pins.mpr
    ⟨_,root_mem z a,Or.inr (Or.inl rfl)⟩⟩

theorem bounds (hi : i ∈ labels z) : i < (win z i).lo ∧ (win z i).lo ≤ (win z i).hi ∧
    (win z i).hi ≤ z.t.p.length := by
  obtain ⟨a,rfl⟩ := (mem_labels z).mp hi
  rw [win_root]
  exact ⟨Nat.lt_succ_self _,(z.bounds a).1,(z.bounds a).2.1.le⟩

theorem short (hi : i ∈ labels z) : b.scale * ((win z i).hi-i) ≤ z.d.length := by
  obtain ⟨a,rfl⟩ := (mem_labels z).mp hi
  rw [win_root]
  exact (z.bounds a).2.2

theorem narrow (scale : 50 ≤ b.scale) (hi : i ∈ labels z) :
    50 * ((win z i).hi-i) ≤ z.d.length :=
  (Nat.mul_le_mul_right _ scale).trans (short z hi)

theorem spaced (hi : i ∈ labels z) (hj : j ∈ labels z) (ne : i ≠ j) :
    z.d.length ≤ 2 * Nat.dist i j := by
  obtain ⟨a,rfl⟩ := (mem_labels z).mp hi
  obtain ⟨a',rfl⟩ := (mem_labels z).mp hj
  exact z.spaced a a' (fun e => ne (congrArg _ e))

theorem separation (scale : 50 ≤ b.scale) (hi : i ∈ labels z) (hj : j ∈ labels z)
    (lt : i < j) : (win z i).hi < j := by
  have d := spaced z hi hj lt.ne
  have s := narrow z scale hi
  unfold Nat.dist at d
  omega

theorem private_link (i : ℕ) : link z i ⊆ (data z T Z g).extraBan i :=
  subset_union_left

theorem valid (scale : 50 ≤ b.scale) (pos : 0 < g) : (data z T Z g).Valid where
  positive := pos
  miss := z.miss.symm
  bounds i hi := bounds z ((bases z T Z g) ▸ hi)
  disjoint := by
    intro i hi j hj x ix xi jx xj
    rw [bases] at hi hj
    change x ≤ (win z i).hi at xi
    change x ≤ (win z j).hi at xj
    rcases lt_trichotomy i j with lt | eq | gt
    · exact ((separation z scale hi hj lt).not_ge (jx.trans xi)).elim
    · exact eq
    · exact ((separation z scale hj hi gt).not_ge (ix.trans xj)).elim
  old := by
    apply Grid.Data.of_station_projection
    intro x hx mem
    obtain ⟨i,hi,h⟩ := mem_biUnion.mp (cover z mem)
    have eq := on_rail z hi h (z.t.mem x)
    rw [z.t.idx_getVert hx] at eq
    exact Grid.Data.station_base (Grid.Data.label_base (eq.symm ▸ hi))
  extra := by
    intro i hi
    obtain ⟨a,rfl⟩ := (mem_labels z).mp hi
    change link z (z.rootPos a) ∪ (z.links.verts ∩ z.P) ⊆ z.d.support.toFinset ∪ z.links.verts
    rw [link_root]
    exact (union_subset (link_subset z a) inter_subset_left).trans subset_union_right

theorem original (one : Forbid.Single z.t (labels z) (win z) (link z)
    z.d.support.toFinset z.links.verts (data z T Z g).fixed T) :
    Grow.Original (data z T Z g).cfg (win z) z.links.verts (data z T Z g).fixed (link z) :=
  Grid.Data.original (A := data z T Z g) (fixed_labels z T Z g) (cover z)
    (fun _ hi _ hv h => on_rail z hi hv h) (fun i _ => private_link z T Z g i) one

end LargeTransversals.Upper.Search.Initial

end

end

section

noncomputable section

/-!
# Exact issuing cost and finite accounting in the initial grid

No earlier generation has to be protected. A prefix consists of just
its root, already included among the banned link endpoints.
-/

namespace LargeTransversals.Upper.Search.Initial

open Finset

variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : Set (Finset V)} {X : Finset V} {b : ArmParams}

variable (z : Arms G F X 0 b) {i : ℕ} (T Z g : ℕ)

@[simp] theorem pre_eq (i : ℕ) : (data z T Z g).pre i = {i} := by
  change Ico i (i+1) = {i}
  ext x
  rw [mem_Ico,mem_singleton]
  omega

theorem pre_cost (i : ℕ) :
    h F z.d.support.toFinset (((data z T Z g).pre i).image z.t.p.getVert) ≤ 1 := by
  refine (h_le_card _ _ _).trans ?_
  rw [pre_eq,image_singleton,card_singleton]

theorem issue (hi : i ∈ labels z) :
    h F z.d.support.toFinset ((data z T Z g).cfg.I i) = b.s := by
  obtain ⟨a,rfl⟩ := (mem_labels z).mp hi
  change h F _ (z.t.span (win z (z.rootPos a)).lo (win z (z.rootPos a)).hi) = _
  rw [win_root]
  exact z.costs a

theorem span_cost (hi : i ∈ labels z) :
    h F z.d.support.toFinset (z.t.span i (win z i).hi) ≤ b.s + 1 := by
  obtain ⟨a,rfl⟩ := (mem_labels z).mp hi
  rw [win_root]
  change h F _ (walkSpan z.t.p (z.rootPos a) (z.last a)) ≤ _
  rw [walkSpan_split _ le_rfl (z.bounds a).1.le,walkSpan_singleton, singleton_union]
  exact (h_insert_le _ _ _ _).trans (Nat.add_le_add_right (z.interval_cost a).le 1)

theorem link_cost (hi : i ∈ labels z) :
    h F z.d.support.toFinset (link z i) ≤ b.f := by
  obtain ⟨a,rfl⟩ := (mem_labels z).mp hi
  rw [link_root]
  exact (h_anti F _ (empty_subset _)).trans (z.linkCost a)

theorem private_cost (hi : i ∈ labels z) :
    h F z.d.support.toFinset ((data z T Z g).extraBan i) ≤ b.f + b.q :=
  (h_union_le F _ _ _).trans (Nat.add_le_add (link_cost z hi)
    ((h_le_card _ _ _).trans (rail_card z)))

theorem root_set (hi : i ∈ labels z) : z.t.p.getVert i ∈ z.links.verts ∩ z.P := by
  rw [roots_on_rail]
  exact mem_image_of_mem _ hi

theorem ban_eq (hi : i ∈ labels z) :
    (data z T Z g).ban i = (data z T Z g).extraBan i := by
  rw [Grid.Data.ban,pre_eq,image_singleton]
  change (data z T Z g).extraBan i ∪ ∅ ∪ {z.t.p.getVert i} = _
  rw [union_empty,union_eq_left]
  exact singleton_subset_iff.mpr (mem_union_right _ (root_set z hi))

theorem ban_cost (hi : i ∈ labels z) :
    h F z.d.support.toFinset ((data z T Z g).ban i) ≤ b.f+b.q := by
  rw [ban_eq z T Z g hi]
  exact private_cost z T Z g hi

theorem total_private_cost :
    (∑ i ∈ (data z T Z g).labels, h F (data z T Z g).D ((data z T Z g).extraBan i)) ≤
      b.q * (b.f + b.q) := by
  have h := sum_le_sum (s := labels z) (fun i hi => private_cost z T Z g (i := i) hi)
  rw [sum_const_nat (f := fun _ : ℕ => b.f + b.q) (fun _ _ => rfl), labels_card] at h
  exact h

/-- Purely numerical funding suffices for all the grid's budget tests.
The pool and the private obstacle sets are empty. -/
theorem fits (r : Count.Rates) (funds : Funds z g r) :
    (data z r.T r.Z g).Fits F r 0 0 := by
  have stations := station_count z r.T r.Z g
  have rail := rail_card z
  have card : (data z r.T r.Z g).labels.card = b.q := labels_card z
  have keys : (∑ i ∈ (data z r.T r.Z g).labels, ((data z r.T r.Z g).key i).card) = 0 :=
    sum_eq_zero (fun _ _ => card_empty)
  refine ⟨funds.size,card.trans funds.labels.symm,rfl,rfl,?_,
    stations.trans funds.singles,?_,?_,?_,?_,?_,?_,?_⟩
  · change 2*(z.t.p.length/g) + 1 + 2*(data z r.T r.Z g).stations.card ≤ _
    exact le_trans (by omega) funds.blocks
  · exact fun _ hi => False.elim (notMem_empty _ hi)
  · exact fun _ hi => False.elim (notMem_empty _ hi)
  · rw [show (data z r.T r.Z g).pool = ∅ from rfl,card_empty,zero_mul]
    exact Nat.zero_le _
  · exact fun i _ => (pre_cost z r.T r.Z g i).trans funds.preCost
  · rw [keys]
    exact Nat.zero_le _
  · rw [keys]
    change (z.links.verts ∩ z.P).card + 0 + (data z r.T r.Z g).stations.card ≤ _
    exact le_trans (by omega) funds.wall
  · rw [keys,card,Nat.add_zero]
    exact (Nat.add_le_add_right (total_private_cost z r.T r.Z g) _).trans funds.exclusions

end LargeTransversals.Upper.Search.Initial

end

end

section

noncomputable section

/-!
# Geometry of the initial comparison and single-contact exclusion

All issuing windows are directed forwards. The rank in the initial
frame is the coordinate of the corresponding link on the open cycle.
-/

namespace LargeTransversals.Upper.Search.Initial

open Finset

variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : Set (Finset V)} {X : Finset V} {b : ArmParams}

variable (z : Arms G F X 0 b) {i : ℕ} (T Z g cap L : ℕ)

theorem width (scale : 50 ≤ b.scale) (hi : i ∈ labels z) :
    (win z i).width ≤ z.d.length / b.scale := by
  have sub : (win z i).width ≤ (win z i).hi - i :=
    Nat.sub_le_sub_left (bounds z hi).1.le _
  apply sub.trans
  rw [Nat.le_div_iff_mul_le (by omega : 0 < b.scale),Nat.mul_comm]
  exact short z hi

theorem width50 (scale : 50 ≤ b.scale) (hi : i ∈ labels z) :
    50 * (win z i).width ≤ z.d.length :=
  (Nat.mul_le_mul_left _ (Nat.sub_le_sub_left (bounds z hi).1.le _)).trans
    (narrow z scale hi)

theorem piece (scale : 50 ≤ b.scale) : 500 * (z.hi-z.lo) ≤ z.d.length :=
  (Nat.mul_le_mul_right _ (show 500 ≤ 10*b.scale by omega)).trans z.pieceWidth

theorem small_pair (scale : 50 ≤ b.scale) (limit : 100*(T+g+1) ≤ z.d.length)
    (i j : Fin b.q) :
    (win z (z.rootPos i)).width + (win z (z.rootPos j)).width + 2*T + g + 20 +
      (z.hi-z.lo) < z.d.length := by
  have left := width50 z scale (root_mem z i)
  have right := width50 z scale (root_mem z j)
  have arc := piece z scale
  omega

theorem single (scale : 50 ≤ b.scale) (limit : 100*(T+g+1) ≤ z.d.length) :
    Forbid.Single z.t (labels z) (win z) (link z) z.d.support.toFinset z.links.verts
      (data z T Z g).fixed T := by
  apply Forbid.initialSingle z _ _ _ _ _ _ (Subset.refl _) (win_root z) (link_root z)
    (link_subset z) (protect z T Z g)
  intro i
  have pay := small_pair z T g scale limit i i
  omega

theorem geometry (scale : 50 ≤ b.scale) (pos : 0 < g)
    (limit : 100*(T+g+1) ≤ z.d.length) (cover : T+z.d.length/b.scale+2 ≤ cap)
    (len : z.t.p.length < 2^L) :
    Count.Geometry (data z T Z g).cfg (data z T Z g).barriers (win z) g z.d.length cap L := by
  apply (valid z T Z g scale pos).geometry (fun _ _ => Or.inr rfl)
    (show 50*g ≤ z.d.length by omega) (fun _ hi => narrow z scale hi) _ len
  intro i hi
  exact (Nat.add_le_add_right (Nat.add_le_add_left (width z scale hi) T) 2).trans cover

theorem stage (scale : 50 ≤ b.scale) (pos : 0 < g)
    (limit : 100*(T+g+1) ≤ z.d.length) (cover : T+z.d.length/b.scale+2 ≤ cap)
    (len : z.t.p.length < 2^L) :
    Count.Stage (data z T Z g).cfg (data z T Z g).barriers (win z) g z.t
      (Inherit.Frame.initial z) (Count.Previous.empty V) true false z.d.length cap L := by
  refine Count.initial_stage (geometry z T Z g cap L scale pos limit cover len)
    (Subset.refl _) z.miss.symm rfl ?_
  intro i hi v hv _ _
  obtain ⟨j,rfl⟩ := (mem_labels z).mp hi
  rw [Inherit.Frame.initial_tail] at hv
  exact Grid.Data.old_stop (A := data z T Z g) (link_subset z j (mem_sdiff.mp hv).1)

end LargeTransversals.Upper.Search.Initial

end

end

section

/-!
# The initial two-root circuit

Both roots have the same ordered pair of incidences. The two first
incidences are paired through the long arc of D; the two second ones
are temporarily paired via marker 1. Ordering the two roots on D is
independent of how their cuts are ordered along the opened track.
-/

namespace LargeTransversals.Upper.Search.Forbid.Initial

open SimpleGraph Finset Splice

variable {x y k n : ℕ}

def cuts (x y : ℕ) : List Cut :=
  if x < y then [⟨x,x+1,1,0⟩,⟨y,y+1,1,0⟩] else [⟨y,y+1,1,0⟩,⟨x,x+1,1,0⟩]

theorem cut_ports (x y k a : ℕ) : port (cuts x y) a k ↔
    (a = 1 ∧ (k = x ∨ k = y)) ∨ (a = 0 ∧ (k = x+1 ∨ k = y+1)) := by
  unfold cuts
  split <;> simp only [port,List.mem_cons,List.not_mem_nil,or_false,exists_eq_or_imp,
    exists_eq_left] <;> tauto

theorem cut_keep (x y k : ℕ) (left : k ≠ x) (right : k ≠ y) : keep (cuts x y) k := by
  intro c hc
  unfold cuts at hc
  split at hc <;> simp only [List.mem_cons,List.not_mem_nil,or_false] at hc <;>
    rcases hc with rfl | rfl <;> dsimp <;> omega

theorem cut_loss (x y : ℕ) : loss (cuts x y) = 2 := by
  unfold cuts
  split <;> simp [loss]

theorem pair_word : Circuit ([(1,0),(1,0)] : Word ℕ) := by
  constructor
  · intro i hi
    change i ∈ [1,1,0,0] at hi
    simp at hi
    rcases hi with rfl | rfl <;> decide
  · change Splice.Connected ([(0,1),(0,1)] : Word ℕ)
    apply (Splice.connected_iff _).mpr
    intro f h a ha b hb
    have e : f 0 = f 1 := h (0,1) List.mem_cons_self
    change a ∈ [0,0,1,1] at ha
    change b ∈ [0,0,1,1] at hb
    simp at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp [e]

theorem cut_layout (hx : x < n) (hy : y < n) (gap : 1 < Nat.dist x y) :
    Splice.Layout n (cuts x y) := by
  unfold Nat.dist at gap
  refine ⟨?_,?_,?_,?_⟩
  · unfold cuts
    split <;> simp
  · intro c hc
    unfold cuts at hc
    split at hc <;> simp only [List.mem_cons,List.not_mem_nil,or_false] at hc <;>
      rcases hc with rfl | rfl <;> dsimp <;> omega
  · unfold cuts
    split <;> simp <;> omega
  · unfold cuts
    split <;> exact pair_word

variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : Set (Finset V)} {X : Finset V} {b : ArmParams}
    (z : Arms G F X 0 b) {i j : Fin b.q}

theorem ordered_pair (diff : i ≠ j) :
    ∃ p : Fin 2 → Fin b.q, StrictMono (fun a => dIdx z (p a)) ∧
       ∀ k, (∃ a, k = z.rootPos (p a)) ↔ k = z.rootPos i ∨ k = z.rootPos j := by
  have ord (i j : Fin b.q) (lt : dIdx z i < dIdx z j) :
      ∃ p : Fin 2 → Fin b.q, StrictMono (fun a => dIdx z (p a)) ∧
       ∀ k, (∃ a, k = z.rootPos (p a)) ↔ k = z.rootPos i ∨ k = z.rootPos j := by
    let p : Fin 2 → Fin b.q := fun a => if a = 0 then i else j
    refine ⟨p,?_,?_⟩
    · intro a a' h
      have low : a = 0 := by omega
      have high : a' = 1 := by omega
      subst a a'
      exact lt
    · intro k
      constructor
      · rintro ⟨a,rfl⟩
        rcases (show a = 0 ∨ a = 1 by omega) with rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr rfl
      · rintro (rfl | rfl)
        · exact ⟨0,rfl⟩
        · exact ⟨1,rfl⟩
  rcases lt_trichotomy (dIdx z i) (dIdx z j) with lt | eq | gt
  · exact ord _ _ lt
  · exact (diff (Inherit.Frame.arc_injective z eq)).elim
  · obtain ⟨p,hp,e⟩ := ord _ _ gt
    exact ⟨p,hp,fun k => (e k).trans or_comm⟩

theorem initial_provision (diff : i ≠ j) (long : 2 < z.d.length) :
    ∃ (p : Fin 2 → Fin b.q) (u : V ⊕ ℕ) (c : (Over G).Walk u u),
      Provisional z p (cuts (z.rootPos i) (z.rootPos j)) 1 c := by
  have space := z.spaced i j diff
  have lay := cut_layout (z.root_bound i) (z.root_bound j) (by omega)
  obtain ⟨p,sorted,cover⟩ := ordered_pair z diff
  have ex : Exposed (cuts (z.rootPos i) (z.rootPos j)) (z.rootPos ∘ p) 1 := by
    constructor
    · intro a b' h
      have eq : p a = p b' := Inherit.Frame.root_injective z h
      exact sorted.injective (congrArg (dIdx z) eq)
    · intro a k ha
      have a0 : a ≠ 0 := by omega
      have letter (j : Fin 2) : dLetter 1 j = 1 := by simp [dLetter]; omega
      rw [cut_ports]
      constructor
      · rintro (⟨h,e⟩ | ⟨h,_⟩)
        · obtain ⟨t,ht⟩ := (cover k).mpr e
          exact ⟨t,h.trans (letter t).symm,ht⟩
        · exact (a0 h).elim
      · rintro ⟨t,h,ht⟩
        exact Or.inl ⟨h.trans (letter t),(cover k).mp ⟨t,ht⟩⟩
  obtain ⟨u,c,ans⟩ := provision z p _ _ lay ex (Or.inl rfl) sorted
  exact ⟨p,u,c,ans⟩

end LargeTransversals.Upper.Search.Forbid.Initial

end

section

/-! # The physical opening of a test between two initial roots -/

namespace LargeTransversals.Upper.Search.Forbid.Initial

open SimpleGraph Finset Splice Restore Clock

variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : Set (Finset V)} {X : Finset V} {b : ArmParams}
    {z : Arms G F X 0 b} {x y T g : ℕ} {A B : Window} {M : Mask V}
    {p : Fin 2 → Fin b.q} {u : V ⊕ ℕ} {c : (Over G).Walk u u}

structure Setup (z : Arms G F X 0 b) (x y : ℕ) (A B : Window)
    (M : Mask V) (T g : ℕ) : Prop where
  valid : M.Valid z.t.p A B
  left : A.lo = x+1
  right : B.lo = y+1
  clear : ∀ j ∈ M.body, j ≠ x ∧ j ≠ x+1 ∧ j ≠ y ∧ j ≠ y+1
  outside : ∀ v ∈ M.outside, v ∉ z.d.support ∧ ∀ i, v ∉ (z.links.link i).verts
  small : A.width + B.width + 2*T + g + 20 + (z.hi-z.lo) < z.d.length

namespace Setup

variable (setup : Setup z x y A B M T g)

include setup in
theorem opening (prov : Provisional z p (cuts x y) 1 c) :
    ∃ q : (Over G).Walk ((z.t.p.map (embed G)).getVert A.lo)
      ((z.t.p.map (embed G)).getVert B.lo), ExactCut c (.inr 1) q := by
  have hr := z.t.hp.map (embed_injective G)
  have ha := setup.valid.over.first
  have hb := setup.valid.over.second
  have neq : A.lo ≠ B.lo := setup.valid.distinct (Or.inl rfl) (Or.inl rfl)
  apply cut_marker_exact prov.cycle
    (fun eq => neq (hr.getVert_injOn (ha.1.trans ha.2) (hb.1.trans hb.2) eq))
  · rw [Walk.getVert_map]
    exact prov.ordinary 0 (by decide) A.lo
      ((cut_ports _ _ _ _).mpr (Or.inr ⟨rfl,Or.inl setup.left⟩))
  · rw [Walk.getVert_map]
    exact prov.ordinary 0 (by decide) B.lo
      ((cut_ports _ _ _ _).mpr (Or.inr ⟨rfl,Or.inr setup.right⟩))

include setup in
theorem no_ports (j : ℕ) (hj : j ∈ M.body) (k : ℕ) : ¬ port (cuts x y) k j := by
  have off := setup.clear _ hj
  rw [cut_ports]
  tauto

include setup in
theorem rail_ok (prov : Provisional z p (cuts x y) 1 c)
    {i : ℕ} (use : (A.lo ≤ i ∧ i < A.hi) ∨ (B.lo ≤ i ∧ i < B.hi)) :
    edge (z.t.p.map (embed G)) i ∈ c.edges := by
  rw [rail_edge_eq]
  have low := setup.left
  have high := setup.right
  have a := setup.valid.first
  have b := setup.valid.second
  apply prov.rails i (by omega)
  apply cut_keep
  · intro eq
    apply setup.valid.separate (i+1)
    · unfold Window.contains
      omega
    · unfold Window.contains
      omega
  · intro eq
    apply setup.valid.separate (i+1)
    · unfold Window.contains
      omega
    · unfold Window.contains
      omega

include setup in
theorem no_outer (prov : Provisional z p (cuts x y) 1 c)
    {v : V ⊕ ℕ} (hv : v ∈ (M.over G).outside) : v ∉ c.support := by
  rw [Mask.over_outside,mem_image] at hv
  obtain ⟨v,hv,rfl⟩ := hv
  have off : v ∉ z.P := by
    rw [← z.t.verts,List.mem_toFinset]
    exact setup.valid.external _ hv
  intro mem
  rcases prov.outside v off mem with h | ⟨i,h⟩
  · exact (setup.outside _ hv).1 h
  · exact (setup.outside _ hv).2 _ h

include setup in
theorem ready (prov : Provisional z p (cuts x y) 1 c)
    {q : (Over G).Walk ((z.t.p.map (embed G)).getVert A.lo)
      ((z.t.p.map (embed G)).getVert B.lo)} (cut : ExactCut c (.inr 1) q) :
    Frames (z.t.p.map (embed G)) A B (M.over G) T g A.lo B.lo (.inr 1) q := by
  obtain ⟨simple,len,verts,edges⟩ := cut
  have off : Sum.inr 1 ∉ (z.t.p.map (embed G)).support := by
    rw [Walk.support_map,List.mem_map]
    rintro ⟨_,_,e⟩
    contradiction
  refine ⟨simple,?_,Or.inl rfl,Or.inl rfl,?_,?_,?_,?_,?_,?_,?_⟩
  · have small := setup.small
    have gain := prov.gain
    rw [cut_loss] at gain
    omega
  · intro i hi hi'
    exact (edges _).mpr ⟨setup.rail_ok prov (Or.inl ⟨hi,hi'⟩),edge_avoids off _⟩
  · intro i hi hi'
    exact (edges _).mpr ⟨setup.rail_ok prov (Or.inr ⟨hi,hi'⟩),edge_avoids off _⟩
  · intro i hi
    exact (prov.sound i (setup.valid.regular i hi).1
      (setup.no_ports _ hi)).cut_marker off verts edges
  · intro v hv mem
    have h := List.mem_toFinset.mpr mem
    rw [verts,mem_erase,List.mem_toFinset] at h
    exact setup.no_outer prov hv h.2
  · intro mem
    have h := List.mem_toFinset.mpr mem
    rw [verts,mem_erase] at h
    exact h.1 rfl
  · intro v hv
    rw [Walk.support_map,List.mem_map] at hv
    obtain ⟨_,_,rfl⟩ := hv
    exact real_marker
  · intro v hv
    rw [Mask.over_outside,mem_image] at hv
    obtain ⟨_,_,rfl⟩ := hv
    exact real_marker

end Setup

end LargeTransversals.Upper.Search.Forbid.Initial

end

section

/-!
# Exclusion of two-sided tests in the first search

Root contacts give two direct passages to D. The initial operation costs
two edges on the track. Opening the temporary marker costs two further
edges, after which the synchronized replay has no marker left to charge.
Removing the protected closure now contradicts optimality of the track.
-/

namespace LargeTransversals.Upper.Search.Forbid

open SimpleGraph Finset Splice Restore Clock

variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : Set (Finset V)} {X : Finset V} {b : ArmParams}
    {z : Arms G F X 0 b} {x y T g : ℕ} {A B : Window} {M : Mask V}
    {p : Fin 2 → Fin b.q} {u a : V ⊕ ℕ} {c : (Over G).Walk u u}

namespace Initial

variable {d : (Over G).Walk a a}
    {q : (Over G).Walk ((z.t.p.map (embed G)).getVert A.lo)
      ((z.t.p.map (embed G)).getVert B.lo)} {sites : Finset (V ⊕ ℕ)}

theorem protected_edge (cut : ExactCut c (.inr 1) q)
    (res : Result (z.t.p.map (embed G)) A B (M.over G) T g A.lo B.lo (.inr 1) q sites d)
    {v : V} (old : s(.inl v,.inr 0) ∈ c.edges) : s(.inl v,.inr 0) ∈ d.edges := by
  have edge' := (cut.2.2.2 _).mpr ⟨old,by simp⟩
  apply res.keep _ edge'
  rintro ⟨i,_,eq,_⟩
  have off : Sum.inr 0 ∉ (z.t.p.map (embed G)).support := by
    rw [Walk.support_map,List.mem_map]
    rintro ⟨_,_,e⟩
    contradiction
  exact edge_avoids off i (eq ▸ Sym2.mem_iff.mpr (Or.inr rfl))

theorem no_markers (prov : Provisional z p (cuts x y) 1 c)
    (cut : ExactCut c (.inr 1) q)
    (res : Result (z.t.p.map (embed G)) A B (M.over G) T g A.lo B.lo (.inr 1) q sites d) :
    ∀ i, .inr i ∈ d.support → i = 0 := by
  intro i hi
  rcases res.support _ hi with old | out | ⟨j,_,eq⟩
  · have h := List.mem_toFinset.mpr old
    rw [cut.2.2.1,mem_erase,List.mem_toFinset] at h
    rcases prov.markers i h.2 with e | ⟨k,hk,eq,_⟩
    · exact e
    · exact (h.1 (congrArg Sum.inr (by omega : i = 1))).elim
  · rw [Mask.over_outside,mem_image] at out
    obtain ⟨_,_,e⟩ := out
    contradiction
  · rw [Walk.getVert_map] at eq
    contradiction

theorem contradiction (setup : Setup z x y A B M T g)
    (test : Test z.t.p A B M T g) (prov : Provisional z p (cuts x y) 1 c) : False := by
  obtain ⟨q,cut⟩ := setup.opening prov
  obtain ⟨sites,a,d,res⟩ := test.over.resolve (z.t.hp.map (embed_injective G))
    (setup.ready prov cut)
  have distinct : z.t.x ≠ z.t.y := by
    intro e
    have zero := z.t.hp.getVert_injOn (Nat.zero_le z.t.p.length) (Nat.le_refl z.t.p.length)
      (by rw [Walk.getVert_zero,Walk.getVert_length]; exact e)
    have high := setup.valid.first
    have low := setup.left
    omega
  have bound := track_bound distinct res.cycle (protected_edge cut res prov.left)
    (protected_edge cut res prov.right) (no_markers prov cut res)
  have gain := prov.gain
  rw [cut_loss] at gain
  have short := setup.small
  have finalLength := res.length
  have openingLength := cut.2.1
  omega

end Initial

/-- Two different original labels rule out a connection test with the stated
avoidance properties. The extra pool, keys and block-count conditions of
`Exclusion` are not needed at this level. -/
theorem initialExclusion (z : Arms G F X 0 b) (labels : Finset ℕ) (win : ℕ → Window)
    (pool : Finset ℕ) (key : ℕ → Finset V) (R : Finset V) (fixed : Finset ℕ)
    (block : ℕ → ℕ) (T g Z : ℕ)
    (labels_sub : labels ⊆ univ.image z.rootPos)
    (windows : ∀ i, win (z.rootPos i) = ⟨z.rootPos i+1,z.last i⟩)
    (reserve : ∀ i, (z.links.link i).verts ⊆ R)
    (protect : ∀ i, z.rootPos i ∈ fixed ∧ z.rootPos i+1 ∈ fixed)
    (small : ∀ i j, i ≠ j → (win (z.rootPos i)).width + (win (z.rootPos j)).width +
      2*T + g + 20 + (z.hi-z.lo) < z.d.length) :
    Exclusion z.t labels win pool key z.d.support.toFinset R fixed block T g Z 0 := by
  intro x hx y hy ne M test allowed _ _ _
  obtain ⟨i,_,rfl⟩ := mem_image.mp (labels_sub hx)
  obtain ⟨j,_,rfl⟩ := mem_image.mp (labels_sub hy)
  have diff : i ≠ j := fun e => ne (congrArg z.rootPos e)
  have short := small i j diff
  obtain ⟨p,u,c,prov⟩ := Initial.initial_provision z diff (by omega)
  apply Initial.contradiction _ test prov
  refine ⟨test.valid,by rw [windows],by rw [windows],?_,?_,short⟩
  · intro k hk
    have avoid := Finset.disjoint_left.mp allowed.clear hk
    exact ⟨fun e => avoid (e.symm ▸ (protect i).1),
      fun e => avoid (e.symm ▸ (protect i).2),fun e => avoid (e.symm ▸ (protect j).1),
      fun e => avoid (e.symm ▸ (protect j).2)⟩
  · intro v hv
    constructor
    · exact fun h => Finset.disjoint_left.mp allowed.miss
        (mem_union_left _ hv) (List.mem_toFinset.mpr h)
    · intro k h
      have hmem : v ∈ M.critical z.t.p ∩ R :=
        mem_inter.mpr ⟨mem_union_left _ hv,reserve k h⟩
      exact (not_lt_of_ge allowed.old) (card_pos.mpr ⟨v,hmem⟩)

end LargeTransversals.Upper.Search.Forbid

end

section

noncomputable section

/-! # Starting the first search from the anchors on the missed cycle -/

namespace LargeTransversals.Upper.Search.Initial

open Finset

variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : Set (Finset V)} {X : Finset V} {b : ArmParams}

variable (z : Arms G F X 0 b) (T Z g cap L : ℕ)

theorem exclusion (scale : 50 ≤ b.scale) (limit : 100*(T+g+1) ≤ z.d.length) :
    Forbid.Exclusion z.t (labels z) (win z) ∅ (fun _ => ∅)
      z.d.support.toFinset z.links.verts (data z T Z g).fixed (data z T Z g).block T g Z 0 :=
  Forbid.initialExclusion z _ _ _ _ _ _ _ _ _ _ (Subset.refl _) (win_root z)
    (link_subset z) (protect z T Z g) (fun i j _ => small_pair z T g scale limit i j)

/-- This implication has no input concerning the actual search or any of
its provisional tests. The two exclusion theorems apply to the original
physical links and the records supplied by the forward search. -/
theorem prepare (scale : 50 ≤ b.scale) (pos : 0 < g)
    (limit : 100*(T+g+1) ≤ z.d.length) (cover : T+z.d.length/b.scale+2 ≤ cap)
    (len : z.t.p.length < 2^L) : Prepared z T Z g cap L := by
  have ok := valid z T Z g scale pos
  have orig := original z T Z g (single z T Z g scale limit)
  have st := stage z T Z g cap L scale pos limit cover len
  exact {
    valid := ok
    reservations := ok.fixed_reservations
    original := orig
    outer := fun _ => Or.inr ⟨_,subset_union_left,link z,orig⟩
    exclusion := exclusion z T Z g scale limit
    core := st.toGeometry.toCore
    stage := st
    ground := Inherit.Frame.initial_ground z
    issue := fun _ hi => issue z T Z g hi
    prefixCost := fun i _ => pre_cost z T Z g i
    spanCost := fun _ hi => span_cost z hi
    banCost := fun _ hi => ban_cost z T Z g hi
    card := labels_card z
    stations := station_count z T Z g
    reserve := rail_card z
  }

end LargeTransversals.Upper.Search.Initial

end

end
