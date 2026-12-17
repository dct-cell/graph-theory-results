module

public import LPTLCT.Upper.Sectors.Stage

@[expose] public section

section

noncomputable section

/-! # A retained row in the fresh search

The slice includes all open vertices of the issuing interval. The
adjacent base is a stationary stop and must be added to the private
cut before selecting the row's own exits. This uses one unit reserved
in the preceding pruning.
-/

namespace LargeTransversals.Upper.Cube.ReturnRow

open Finset SimpleGraph Search Search.Schedule
open scoped Classical

variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
  {F : Set (Finset V)} {P : Finset V} {σ s L y : ℕ}
  {t : Track G P σ} {q : Joint.Data t} {front : Finset V}

def root (t : Track G P σ) (y : ℕ) := t.p.getVert (t.p.length-y)

def J (q : Joint.Data t) (y : ℕ) :=
  t.span (t.p.length-y) (q.last (t.p.length-y))

def I (q : Joint.Data t) (y : ℕ) := q.I (t.p.length-y)

def costSet (r : Fresh.Run q front) (W : Finset ℕ) (y : ℕ) :=
  insert (root t y) (r.cut W y)

def pool (r : Fresh.Run q front) (W : Finset ℕ) :=
  (r.pool W).image t.p.getVert

def exits (r : Fresh.Run q front) (W : Finset ℕ) (y : ℕ) :=
  (pool r W).filter fun v =>
    v ∉ costSet r W y ∧ ∃ x ∈ r.pool W, r.A.Contact (t.p.length-y) r.d x ∧ t.p.getVert x = v

variable (r : Fresh.Run q front) (W : Finset ℕ)

omit [Fintype V] in
theorem inside (q : Joint.Data t) (y : ℕ) : I q y ⊆ J q y :=
  walkSpan_mono t.p (Nat.le_succ _) le_rfl

omit [Fintype V] in
theorem start_in (q : Joint.Data t) (y : ℕ) {x : V} (hx : x ∈ J q y)
    (ne : x ≠ root t y) : x ∈ I q y := by
  obtain ⟨l,lo,up,e⟩ := t.mem_span.mp hx
  have diff : t.p.length-y ≠ l := by
    intro eq
    exact ne (e.symm.trans (congrArg t.p.getVert eq.symm))
  exact t.mem_span.mpr ⟨l,by omega,up,e⟩

theorem pool_sub : pool r W ⊆ P := by
  intro x hx
  obtain ⟨i,_,rfl⟩ := mem_image.mp hx
  exact t.mem i

theorem pool_off (y : ℕ) : Disjoint (pool r W) (r.cell y) := by
  refine Finset.disjoint_left.mpr ?_
  intro v hv hc
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hv
  obtain ⟨⟨i,x⟩,h,rfl⟩ := mem_image.mp (mem_inter.mp hx).1
  exact r.unsent (Grow.State.mem_contacts.mp h).2 _ _ hc

theorem base_out (hy : y ∈ Fresh.labels q) : root t y ∉ r.cell y := by
  have rootFixed := (r.valid.pin (Land.member r.valid hy)).1
  have stop : root t y ∈ Fresh.stop q front :=
    mem_union_left _ (Joint.Data.pin_stop rootFixed)
  exact fun h => Finset.disjoint_left.mp (r.stop_free _ _) h (mem_union_left _ stop)

theorem own (hy : y ∈ Fresh.labels q) : r.cell y ∩ J q y ⊆ I q y := by
  intro v hv
  obtain ⟨hc,hj⟩ := mem_inter.mp hv
  exact start_in q y hj (fun e => base_out r hy (e ▸ hc))

theorem issue (hy : y ∈ Fresh.labels q) : I q y \ costSet r W y ⊆ r.cell y := by
  have live : t.p.length-y ∈ r.A.active := by
    rw [r.active]
    exact Land.member r.valid hy
  intro v hv
  obtain ⟨hi,no⟩ := mem_sdiff.mp hv
  exact Count.issued (d := r.d) (pool := r.pool W) r.done.toRecorded live
    (mem_sdiff.mpr ⟨hi,fun m => no (mem_insert_of_mem m)⟩)

theorem open_cell (hy : y ∈ Fresh.labels q) :
    Disjoint (r.cell y) (q.D ∪ costSet r W y) := by
  refine Finset.disjoint_left.mpr ?_
  intro v hv cut
  have avoid := Finset.disjoint_left.mp (r.free W _) hv
  rcases mem_union.mp cut with d | h
  · exact avoid (mem_union_left _ d)
  rcases mem_insert.mp h with eq | old
  · exact base_out r hy (eq ▸ hv)
  · exact avoid (mem_union_right _ old)

theorem border (hy : y ∈ Fresh.labels q) :
    ∀ u ∈ r.cell y, ∀ v, G.Adj u v →
      v ∈ r.cell y ∪ q.D ∪ costSet r W y ∪ exits r W y := by
  intro u hu v adj
  rcases r.border W (Land.member r.valid hy) hu adj with h | ⟨x,hx,contact,e⟩
  · exact mem_union_left _ ((union_subset_union_right (subset_insert _ _)) h)
  by_cases paid : v ∈ costSet r W y
  · exact mem_union_left _ (mem_union_right _ paid)
  exact mem_union_right _ (mem_filter.mpr
    ⟨mem_image.mpr ⟨x,hx,e⟩,paid,x,hx,contact,e⟩)

theorem exits_off (hy : y ∈ Fresh.labels q) :
    Disjoint (exits r W y) (J q y ∪ costSet r W y) := by
  refine Finset.disjoint_left.mpr ?_
  intro v hv hu
  obtain ⟨hp,hc,_⟩ := mem_filter.mp hv
  have band := (mem_union.mp hu).resolve_right hc
  have ne : v ≠ root t y := fun eq => hc (mem_insert.mpr (Or.inl eq))
  exact Finset.disjoint_left.mp (pool_off r W y) hp
    (issue r W hy (mem_sdiff.mpr ⟨start_in q y band ne,hc⟩))

theorem contact {v : V} (hv : v ∈ exits r W y) :
    ∃ x, r.A.Contact (t.p.length-y) r.d x ∧ t.p.getVert x = v := by
  obtain ⟨i,_,h,e⟩ := (mem_filter.mp hv).2.2
  exact ⟨i,h,e⟩

theorem cell_in (y : ℕ) : r.cell y ⊆ r.area y := r.cell_area _

theorem span_in (y : ℕ) : J q y ⊆ r.area y := fun _ h => Count.area_of_start h

theorem low (budget : (r.cut W y).card + 1 ≤ s/10) :
    h F q.D (costSet r W y) ≤ s/10 :=
  (h_le_card F _ _).trans ((card_insert_le _ _).trans budget)

/-- Keep all and only the uncharged contacts of this label in the
chosen pool. A contact may be a stationary site of a different label. -/
def row (hy : y ∈ Fresh.labels q) (budget : (r.cut W y).card + 1 ≤ s/10)
    (cost : h F q.D (I q y) = s) (short : L^5*h F q.D (J q y) ≤ τ F)
    (small : L*s ≤ τ F)
    (conn : ∀ U ∈ F, ConnectedOn G U) (leave : ∀ U ∈ F, ¬ U ⊆ r.cell y) :
    Row G F q.D s L := by
  have bound := r.valid.window _ (Land.member r.valid hy)
  have span : (walkSlice t.p bound.1.le).support.toFinset = J q y :=
    walkSlice_verts _ _ bound.2
  have price : h F q.D (costSet r W y) ≤ s/10 := low r W budget
  have tiny : 10*h F q.D (costSet r W y) ≤ s := by omega
  refine {
    base := t.p.getVert (t.p.length-y)
    last := t.p.getVert (q.last (t.p.length-y))
    path := walkSlice t.p bound.1.le
    simple := walkSlice_path t.hp _
    I := I q y
    C := r.cell y
    cut := costSet r W y
    exits := exits r W y
    inside := (inside q y).trans span.ge
    own := by rw [span]; exact own r hy
    issue := issue r W hy
    cost := cost
    short := by rw [span]; exact short
    small := (Nat.mul_le_mul_left L (price.trans (Nat.div_le_self _ _))).trans small
    tiny := tiny
    contact := ?_
    away := by rw [span]; exact Disjoint.mono_left (t.span_subset _ _) r.valid.miss
    free := open_cell r W hy
    off := by rw [span]; exact exits_off r W hy
    border := border r W hy
    leave := fun U h _ => leave U h
    paths := cell_paths conn cost tiny (issue r W hy) (border r W hy) leave }
  intro v hv
  obtain ⟨x,hx,rfl⟩ := contact r W hv
  exact Count.contact_edge hx

theorem row_span (hy : y ∈ Fresh.labels q) (budget : (r.cut W y).card + 1 ≤ s/10)
    (cost : h F q.D (I q y) = s) (short : L^5*h F q.D (J q y) ≤ τ F)
    (small : L*s ≤ τ F)
    (conn : ∀ U ∈ F, ConnectedOn G U) (leave : ∀ U ∈ F, ¬ U ⊆ r.cell y) :
    (row r W hy budget cost short small conn leave).J = J q y :=
  walkSlice_verts t.p (r.valid.window _ (Land.member r.valid hy)).1.le
    (r.valid.window _ (Land.member r.valid hy)).2

end LargeTransversals.Upper.Cube.ReturnRow

end

end

section

noncomputable section

/-! # The physical field selected in a positive generation -/

namespace LargeTransversals.Upper.Cube.Screen.Pick

open Finset SimpleGraph Search Search.Schedule
open scoped Classical

variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : Set (Finset V)} {X : Finset V} {b : ArmParams} {z : Arms G F X 0 b}
    {ξ : ℝ} {k M j y : ℕ} {u : Generation z ξ k M j} {v : Slot.Ready u}
    {a : Screen v} (p : a.Pick) (c : First.Context z ξ k M)

/-- Keep exactly the requested fraction and order them by physical position. -/
def index := (p.K.orderEmbOfCardLe p.many).toEmbedding

theorem index_mem (i : Fin (v.m/10)) : p.index i ∈ p.K :=
  p.K.orderEmbOfCardLe_mem p.many i

theorem active (i : Fin (v.m/10)) : p.index i ∈ Fresh.labels a.q :=
  p.sub (p.index_mem i)

theorem roots (i : Fin (v.m/10)) : p.index i ∈ v.fr.roots := by
  have h := a.roots _ (Land.member a.r.valid (p.active i))
  rw [← Land.reverse_length z,Nat.sub_sub_self ((Fresh.mem_labels a.r.valid).mp (p.active i)).1]
    at h
  exact h

theorem val (i : Fin (v.m/10)) :
    z.t.reverse.p.length - p.index i ∈ v.labels :=
  a.sub (Land.member a.r.valid (p.active i))

include c in
theorem budget (hy : y ∈ p.K) : (a.r.cut p.W y).card + 1 ≤ b.s / 10 := by
  have u0 := c.thresholds.clock.large
  have h : (10 : ℝ) ≤ b.s := by
    refine le_trans (le_trans (by norm_num : (10:ℝ) ≤ 1000000) u0.fixed) ?_
    exact (u0.mono (by unfold ClockBill.margin η; linarith only [u0.small])).trans c.supply
  have big : 10 ≤ b.s := by exact_mod_cast h
  have le := p.cost y hy
  omega

theorem price (i : Fin (v.m/10)) :
    h F z.d.support.toFinset (ReturnRow.J a.q (p.index i)) ≤ unitCost k :=
  v.windows.budget _ (p.val i)

theorem issue (i : Fin (v.m/10)) :
    h F z.d.support.toFinset (ReturnRow.I a.q (p.index i)) = b.s :=
  v.windows.cost _ (p.val i)

include c in
theorem weighted (i : Fin (v.m/10)) :
    logK k ^ 5 * h F z.d.support.toFinset (ReturnRow.J a.q (p.index i)) ≤ τ F :=
  (Nat.mul_le_mul_left _ (p.price i)).trans
    (c.thresholds.ret.large.unit_le.trans_eq c.global.tau.symm)

def row (i : Fin (v.m/10)) : Row G F z.d.support.toFinset b.s (logK k) :=
  ReturnRow.row a.r p.W (p.active i) (p.budget c (p.index_mem i)) (p.issue i)
    (p.weighted c i) (c.small.trans_eq c.global.tau.symm)
    (fun _ hx => (c.global.best _ hx).connectedOn) (p.leave _ (p.index_mem i))

theorem row_span (i : Fin (v.m/10)) :
    (p.row c i).J = ReturnRow.J a.q (p.index i) :=
  ReturnRow.row_span a.r p.W (p.active i) (p.budget c (p.index_mem i)) (p.issue i)
    (p.weighted c i) (c.small.trans_eq c.global.tau.symm)
    (fun _ hx => (c.global.best _ hx).connectedOn) (p.leave _ (p.index_mem i))

theorem base_eq (i : Fin (v.m/10)) :
    (p.row c i).base = z.t.p.getVert (p.index i) :=
  (Land.point_rev ((Fresh.mem_labels a.r.valid).mp (p.active i)).1).symm

theorem extended (i : Fin (v.m/10)) :
    h F z.d.support.toFinset (p.row c i).J ≤ unitCost k := by
  rw [p.row_span]
  exact p.price i

theorem contained (i : Fin (v.m/10)) :
    (p.row c i).C ∪ (p.row c i).J ⊆ a.r.area (p.index i) := by
  rw [p.row_span]
  exact union_subset (a.r.cell_area _) (ReturnRow.span_in _ _)

theorem apart (i l : Fin (v.m/10)) (ne : i ≠ l) :
    Disjoint (a.r.area (p.index i)) (a.r.area (p.index l)) :=
  a.r.apart (p.active i) (p.active l) (p.index.injective.ne ne)

theorem starts : Pairwise fun i l => Disjoint (p.row c i).J (p.row c l).J :=
  fun i l ne => (p.apart _ _ ne).mono (subset_union_right.trans (p.contained c i))
    (subset_union_right.trans (p.contained c l))

theorem cells : Pairwise fun i l =>
    Disjoint (p.row c i).C ((p.row c l).C ∪ (p.row c l).J) :=
  fun i l ne => (p.apart _ _ ne).mono (subset_union_left.trans (p.contained c i))
    (p.contained c l)

theorem free (i : Fin (v.m/10)) :
    Disjoint v.fr.reserve ((p.row c i).C ∪ (p.row c i).J) :=
  (disjoint_union_right.mp ((a.input c).safe a.r (p.active i))).1.symm.mono_right
    (p.contained c i)

theorem tails (i l : Fin (v.m/10)) :
    Disjoint (v.fr.tail (p.index l)) ((p.row c i).C ∪ (p.row c i).J) := by
  rw [v.tails]
  exact disjoint_empty_left _

def field (d : j+1 ≤ M) :
    Field G F z.d.support.toFinset (v.m/10) b.s (logK k) where
  row := p.row c
  pool := ReturnRow.pool a.r p.W
  miss := Disjoint.mono_left (ReturnRow.pool_sub _ _) z.miss.symm
  external := fun _ => ReturnRow.pool_off _ _ _
  sites := fun _ => filter_subset _ _
  starts := p.starts c
  cells := p.cells c
  returns := v.routes.back c.global c.thresholds.ret d (p.row c) p.index p.index.injective
    p.roots (p.base_eq c) (p.starts c) (p.free c) (p.tails c)
    (fun _ => by rw [v.tails]; exact disjoint_empty_left _) (ReturnRow.pool_sub _ _)

theorem level (d : j+1 ≤ M) :
    Cube.Level ξ k (v.m/10) b.s (p.field c d) where
  mlo := v.tenth.mlo
  mhi := (Nat.cast_le.mpr (Nat.div_le_self v.m 10)).trans v.mhi
  supply := c.supply
  small := c.small
  volume := fun i => (Nat.cast_le.mpr
    ((card_le_card (a.r.cell_area (p.index i))).trans
      (p.volume _ (p.index_mem i)))).trans (Nat.floor_le (by positivity))
  terminals := (p.pool c (p.field c d) rfl).2

end LargeTransversals.Upper.Cube.Screen.Pick

end

end

section

noncomputable section

/-! # The fresh surviving rows form the next generation

The position embedding, the physical paths, and the registrations all
come from a single choice of one tenth of the starting labels. Reversal
is confined to reading the track. The next parent signatures keep the
original physical coordinates.
-/

namespace LargeTransversals.Upper.Cube.Screen.Pick

open Finset SimpleGraph Search Search.Schedule

variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : Set (Finset V)} {X : Finset V} {b : ArmParams} {z : Arms G F X 0 b}
    {ξ : ℝ} {k M j : ℕ} {u : Generation z ξ k M j} {v : Slot.Ready u}
    {a : Screen v} (p : a.Pick) (c : First.Context z ξ k M)

theorem spaced (i l : Fin (v.m/10)) (ne : i ≠ l) :
    z.d.length ≤ 2 * Nat.dist (p.index i) (p.index l) := by
  have h := v.room.spaced _ (p.roots i) _ (p.roots l) (p.index.injective.ne ne)
  omega

include c in
theorem occupied (i : Fin (v.m/10)) :
    let g := z.d.length/(100*b.scale)
    (Reserve.blocks z.t g (a.r.area (p.index i))).card ≤
      Number.cap ξ k g + 1 + (2*((z.d.length/b.scale)/g)+3) := by
  have bound := (v.windows.bounds _ (p.val i)).2.2
  have short : a.q.last (z.t.reverse.p.length-p.index i) -
      (z.t.reverse.p.length-p.index i) ≤ z.d.length/b.scale := by
    exact Nat.sub_le_iff_le_add'.mpr bound
  have h := a.r.blocks (p.active i) short (p.cap _ (p.index_mem i))
  rw [Reserve.blocks_reverse_card] at h
  dsimp only
  rw [← c.mesh_eq]
  exact h

theorem recorded (i : Fin (v.m/10)) (x : ℕ) (hx : x ≤ z.t.p.length)
    (exit : z.t.p.getVert x ∈ (p.row c i).exits)
    (outside : z.t.p.getVert x ∉ a.r.area (p.index i)) :
    ∃ W, Inherit.Registered z.t (Land.band a.q (p.index i))
      (a.r.area (p.index i) \ v.fr.tail (p.index i))
      x (allowance M z.d.length) W :=
  (a.input c).actual_at a.r v.ladder (Nat.succ_pos _) (p.active i) hx
    (ReturnRow.contact a.r p.W exit) outside

/-- Keep the actual common ladder and reservation, including the part
not used by this particular selected set of rows. -/
def next (d : j+1 ≤ M) : Cube.Generation z ξ k M (j+1) where
  fr := v.fr
  group := v.group
  ladder := v.ladder
  m := v.m/10
  rows := p.field c d
  pos := p.index
  band := Land.band a.q
  territory := a.r.area
  roots := p.roots
  base_eq := p.base_eq c
  cost := p.extended c
  within := p.contained c
  tail := p.tails c
  apart := p.spaced
  root := fun _ => rfl
  aligned := fun i => Land.band_direction a.r.valid (p.active i)
  length := fun i => Land.band_length a.r.valid (p.active i)
  narrow := fun i => (a.input c).width_le a.r.valid (p.active i)
  short := fun i => (a.input c).short a.r.valid (p.active i)
  held := fun i => Land.band_held a.r (p.active i)
  links := fun i => by rw [v.tails]; exact empty_subset _
  away := fun i => (a.input c).safe a.r (p.active i)
  separate := p.apart
  actual := p.recorded c
  level := p.level c d
  sparse := (p.pool c (p.field c d) rfl).1
  routes := v.routes
  closed := v.closed
  pinned := v.pinned
  miss := v.miss
  budget := v.tenth.budget
  few := v.group_count le_rfl p.index p.roots
  blocks := p.occupied c
  anchors := v.tenth.anchors

include p c in
theorem generation (d : j+1 ≤ M) :
    ∃ w : Cube.Generation z ξ k M (j+1), w.m = v.m/10 :=
  ⟨p.next c d,rfl⟩

include p c in
theorem grow (d : j+1 ≤ M) :
    ∃ w : Cube.Generation z ξ k M (j+1),
      (u.m : ℝ) * (k:ℝ)^(gain ξ/3) ≤ w.m :=
  ⟨p.next c d,v.growth_third⟩

end LargeTransversals.Upper.Cube.Screen.Pick

end

end
