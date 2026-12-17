module

public import LPTLCT.Upper.Sectors.LandingPart2
public import LPTLCT.Upper.Sectors.ReturnPart2

@[expose] public section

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
