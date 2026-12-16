module

public import LPTLCT.Upper.Search.Initial
public import LPTLCT.Upper.Search.Fields

@[expose] public section

section

noncomputable section

/-! # The scene from the initial links -/

namespace LargeTransversals.Upper.Search.Initial

open Finset SimpleGraph Grow Inherit

variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : Set (Finset V)} {X : Finset V} {b : ArmParams} {z : Arms G F X 0 b}
    {T Z g cap w L : ℕ}

theorem Prepared.start (p : Prepared z T Z g cap L) (scale : 0 < b.scale)
    (width : z.d.length / b.scale ≤ w) (hw : w ≤ cap) :
    Reserve.Start z.t (Frame.initial z) (data z T Z g) false z.d.length cap w L where
  valid := p.valid
  pre _ _ := Or.inr rfl
  geometry := p.stage.toGeometry
  reading := rfl
  spaced _ hi _ hj ne := spaced z hi hj ne
  width _ hi := ((Nat.le_div_iff_mul_le scale).mpr (by
    rw [Nat.mul_comm]
    exact short z hi)).trans width
  short := hw
  old := empty_subset _
  free _ _ := disjoint_empty_right _
  locked := by
    intro x hx v hv
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    rw [Frame.initial_tail] at hv
    exact Grid.Data.old_stop (A := data z T Z g) (link_subset z i (mem_sdiff.mp hv).1)
  exterior := by
    intro x hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    rw [Frame.initial_tail]
    apply Finset.disjoint_left.mpr
    intro v hv hu
    apply (mem_sdiff.mp hv).2
    change v ∈ ∅ ∪ z.d.support.toFinset ∪ z.P at hu
    rw [empty_union,union_comm] at hu
    exact hu
  separate := by
    intro x hx y hy ne
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    obtain ⟨j,_,rfl⟩ := mem_image.mp hy
    rw [Frame.initial_tail,Frame.initial_tail]
    exact (z.links.disjoint (show i ≠ j from fun e => ne (congrArg _ e))).mono
      sdiff_subset sdiff_subset

theorem scene_roots {U : State (data z T Z g).cfg} {r : Count.Rates} {q loss volume m : ℕ}
    (S : Count.Solution U F r q loss volume) (pos : Fin m ↪ ℕ)
    (kept : ∀ i, pos i ∈ S.keep) :
    ∀ i, Pattern.flip false z.t.p.length (pos i) ∈ (Frame.initial z).roots :=
  fun i => Reserve.Start.selected S (kept i)

end LargeTransversals.Upper.Search.Initial

end

end

section

noncomputable section

/-!
# From issuing intervals to retained physical rows

Take the actual slice of the marked track beginning at the base and
ending at the far end of its window. The part before the window is both
privately forbidden and globally stopped. These path choices retain the
given injection of row indices into base coordinates definitionally.
-/

namespace LargeTransversals.Upper.Search.Grid.Data.Valid

open SimpleGraph Finset Grow

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} {P : Finset V}
    {σ : ℕ} {t : Track G P σ} {A : Data t} {i j : ℕ}

theorem span_before (v : A.Valid) (hi : i ∈ A.labels) :
    t.span i (A.W i).hi \ A.cfg.I i = (A.pre i).image t.p.getVert := by
  ext w
  constructor
  · intro hw
    obtain ⟨inJ,outI⟩ := mem_sdiff.mp hw
    obtain ⟨x,ix,xh,rfl⟩ := t.mem_span.mp inJ
    have lo : x < (A.W i).lo :=
      lt_of_not_ge fun le => outI (t.mem_span.mpr ⟨x,le,xh,rfl⟩)
    exact mem_image_of_mem _ (mem_Ico.mpr ⟨ix,lo⟩)
  · intro hw
    refine mem_sdiff.mpr ⟨?_,fun h => v.no_prefix hi h (label_base hi) hw⟩
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hw
    obtain ⟨ix,_,xh,_⟩ := v.in_pre (label_base hi) hx
    exact t.mem_span.mpr ⟨x,ix,xh,rfl⟩

theorem span_apart (v : A.Valid) (hi : i ∈ A.labels) (hj : j ∈ A.labels) (ne : i ≠ j) :
    Disjoint (t.span i (A.W i).hi) (t.span j (A.W j).hi) := by
  apply Finset.disjoint_left.mpr
  intro w a b
  have ii := label_base hi
  have jj := label_base hj
  obtain ⟨_,lo,up⟩ := (t.mem_span_iff (v.bounds _ ii).2.2).mp a
  obtain ⟨_,lo',up'⟩ := (t.mem_span_iff (v.bounds _ jj).2.2).mp b
  exact ne (v.disjoint _ ii _ jj _ lo up lo' up')

variable [Fintype V] {F : Set (Finset V)} {s L budget : ℕ}

def issuer (v : A.Valid) (pre : ∀ i ∈ A.labels, i ∈ A.pool ∨ (A.W i).lo = i+1)
    (hi : i ∈ A.labels) (pay : h F A.D (A.cfg.I i) = s)
    (start : h F A.D (t.span i (A.W i).hi) ≤ budget) (cap : L^5*budget ≤ τ F) :
    Issuer A.cfg F s L i := by
  obtain ⟨a,b,c⟩ := v.bounds i (label_base hi)
  let le := a.le.trans b
  have eq : (walkSlice t.p le).support.toFinset = t.span i (A.W i).hi :=
    walkSlice_verts _ _ c
  refine ⟨t.p.getVert (A.W i).hi,walkSlice t.p le,walkSlice_path t.hp le,?_,?_,?_,pay,?_,?_⟩
  · rw [eq]
    exact walkSpan_mono t.p a.le le_rfl
  · rw [eq,v.span_before hi]
    exact subset_union_right
  · rw [eq,v.span_before hi]
    intro w hw
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hw
    obtain ⟨ix,xl⟩ := mem_Ico.mp hx
    exact (v.core pre).prefixStop i hi x ix xl
  · rw [eq]
    exact (Nat.mul_le_mul_left _ start).trans cap
  · rw [eq]
    exact v.miss.mono_left (t.span_subset _ _)

theorem issuer_J (v : A.Valid) (pre : ∀ i ∈ A.labels, i ∈ A.pool ∨ (A.W i).lo = i+1)
    (hi : i ∈ A.labels) (pay : h F A.D (A.cfg.I i) = s)
    (start : h F A.D (t.span i (A.W i).hi) ≤ budget) (cap : L^5*budget ≤ τ F) :
    (v.issuer pre hi pay start cap).path.support.toFinset = t.span i (A.W i).hi := by
  have bounds := v.bounds i (label_base hi)
  exact walkSlice_verts t.p (bounds.1.le.trans bounds.2.1) bounds.2.2

variable {U : State A.cfg} {r : Count.Rates} {q m loss volume : ℕ}

theorem kept_label (S : Count.Solution U F r q loss volume) (hi : i ∈ S.keep) :
    i ∈ A.labels := (State.mem_active.mp (S.active hi)).1

def pick (v : A.Valid) (pre : ∀ i ∈ A.labels, i ∈ A.pool ∨ (A.W i).lo = i+1)
    (safe : U.Safe A.barriers.walls) (S : Count.Solution U F r q loss volume)
    (pos : Fin m ↪ ℕ) (kept : ∀ i, pos i ∈ S.keep) (tiny : 10*loss ≤ s)
    (small : L*loss ≤ τ F) (conn : ∀ Y ∈ F, ConnectedOn G Y)
    (pay : ∀ i ∈ A.labels, h F A.D (A.cfg.I i) = s)
    (start : ∀ i ∈ A.labels, h F A.D (t.span i (A.W i).hi) ≤ budget)
    (cap : L^5*budget ≤ τ F) : Slice.Pick S s L m := by
  have label : ∀ i, pos i ∈ A.labels := fun i => kept_label S (kept i)
  let issue (i : Fin m) := v.issuer pre (label i) (pay _ (label i)) (start _ (label i)) cap
  refine ⟨pos,kept,safe.toRecorded,conn,tiny,small,v.miss,issue,?_⟩
  intro i j ne
  unfold issue
  rw [issuer_J,issuer_J]
  exact v.span_apart (label i) (label j) (fun e => ne (pos.injective e))

section

variable (v : A.Valid) (pre : ∀ i ∈ A.labels, i ∈ A.pool ∨ (A.W i).lo = i+1)
    (safe : U.Safe A.barriers.walls) (S : Count.Solution U F r q loss volume)
    (pos : Fin m ↪ ℕ) (kept : ∀ i, pos i ∈ S.keep) (tiny : 10*loss ≤ s)
    (small : L*loss ≤ τ F) (conn : ∀ Y ∈ F, ConnectedOn G Y)
    (pay : ∀ i ∈ A.labels, h F A.D (A.cfg.I i) = s)
    (start : ∀ i ∈ A.labels, h F A.D (t.span i (A.W i).hi) ≤ budget)
    (cap : L^5*budget ≤ τ F)

theorem pick_pos : (v.pick pre safe S pos kept tiny small conn pay start cap).pos = pos := rfl

theorem pick_base (i : Fin m) :
    ((v.pick pre safe S pos kept tiny small conn pay start cap).rows i).base =
      t.p.getVert (pos i) := rfl

theorem pick_J (i : Fin m) :
    ((v.pick pre safe S pos kept tiny small conn pay start cap).rows i).J =
      t.span (pos i) (A.W (pos i)).hi :=
  v.issuer_J pre (kept_label S (kept i)) (pay _ (kept_label S (kept i)))
    (start _ (kept_label S (kept i))) cap

theorem pick_cost (i : Fin m) :
    h F A.D ((v.pick pre safe S pos kept tiny small conn pay start cap).rows i).J ≤ budget := by
  rw [v.pick_J pre safe S pos kept tiny small conn pay start cap i]
  exact start _ (kept_label S (kept i))

theorem pick_path (i : Fin m) :
    ((v.pick pre safe S pos kept tiny small conn pay start cap).rows i).path.length =
      (A.W (pos i)).hi - pos i := by
  have bounds := v.bounds _ (label_base (kept_label S (kept i)))
  exact walkSlice_length _ (bounds.1.le.trans bounds.2.1) bounds.2.2

end
end LargeTransversals.Upper.Search.Grid.Data.Valid

end

end

section

noncomputable section

/-!
# Reading the physical rows back on the original track

The contact is recovered at precisely the common time selected by
`Count.Solution`. In particular it does not have to follow the physical
spoke that was selected later.
-/

namespace LargeTransversals.Upper.Search.Reserve

open SimpleGraph Finset Grow

variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : Set (Finset V)} {P D : Finset V} {σ : ℕ} {t base : Track G P σ}
    {fr : Inherit.Frame base} {m g d cap w s L time budget : ℕ}

structure Attached (sc : Scene base fr m g d cap w)
    (rows : Fin m → Row G F D s L) (time budget : ℕ) : Prop where
  base_eq : ∀ i, (rows i).base = base.p.getVert (sc.pos i)
  span : ∀ i, (rows i).J = sc.t.span (sc.label i) (sc.W (sc.label i)).hi
  kept : ∀ i, (rows i).C ∪ (rows i).J ⊆ Count.area sc.A sc.W (sc.label i)
  cost : ∀ i, h F D (rows i).J ≤ budget
  early : time < sc.C.T
  contact : ∀ i, ∀ v ∈ (rows i).exits, v ∈ P ∧
    sc.A.Contact (sc.label i) time (sc.flip (base.idx v))

namespace Attached
variable {sc : Scene base fr m g d cap w} {rows : Fin m → Row G F D s L}
    (h : Attached sc rows time budget)

include h

theorem reaches : ∀ i, ∀ v ∈ (rows i).exits, sc.reaches i (base.idx v) :=
  fun i v hv => ⟨time,h.early,(h.contact i v hv).2⟩

theorem at_index (i : Fin m) (y : ℕ) (hy : y ≤ base.p.length)
    (exit : base.p.getVert y ∈ (rows i).exits) : sc.reaches i y := by
  have tag := h.reaches _ _ exit
  rwa [base.idx_getVert hy] at tag

theorem within (i : Fin m) : (rows i).C ∪ (rows i).J ⊆ sc.area i :=
  (h.kept i).trans (sc.current i)

theorem free (i : Fin m) : Disjoint fr.reserve ((rows i).C ∪ (rows i).J) :=
  ((disjoint_union_right.mp (sc.away i)).1.symm).mono_right (h.within i)

theorem free_sample (sample : Finset (Fin m)) (i : Fin m) :
    Disjoint (fr.reserve ∪ sample.biUnion (fun j => fr.tail (sc.pos j)))
      ((rows i).C ∪ (rows i).J) := by
  refine disjoint_union_left.mpr ⟨h.free i,Finset.disjoint_left.mpr ?_⟩
  intro v hv hi
  obtain ⟨j,_,mem⟩ := mem_biUnion.mp hv
  exact Finset.disjoint_left.mp (sc.current_tail i j) (h.kept i hi) mem

omit h in
theorem bucket {R : Field G F D m s L} (h : Attached sc R.row time budget)
    {Δ T : ℕ} (B : Bucket R Δ T) (y : ℕ) (hy : y ≤ base.p.length)
    (gate : base.p.getVert y ∈ B.gates) (i : Fin m) (hi : i ∈ B.parents (base.p.getVert y)) :
    sc.reaches i y := by
  apply h.at_index i y hy
  rw [← B.endpoint _ gate i hi]
  exact (B.path _ gate i hi).hy

end Attached

namespace Start

variable {A : Grid.Data t} {rev : Bool} {bits : ℕ}
    (st : Start base fr A rev d cap w bits)
    {U : State A.cfg} {r : Count.Rates} {q loss volume : ℕ}
    (safe : U.Safe A.barriers.walls) (S : Count.Solution U F r q loss volume)
    (pos : Fin m ↪ ℕ) (kept : ∀ i, pos i ∈ S.keep)
    (roots : ∀ i, Pattern.flip rev base.p.length (pos i) ∈ fr.roots)

theorem pos_eq (i : Fin m) :
    (st.scene safe S pos kept roots).pos i = Pattern.flip rev base.p.length (pos i) := rfl

include st safe in
theorem cell (i : Fin m) :
    U.cell (pos i) S.time ⊆ Count.area U A.W (pos i) :=
  st.geometry.toCore.cell_subset safe.toRecorded _ _

theorem band (i : Fin m) :
    ((st.scene safe S pos kept roots).band
      ((st.scene safe S pos kept roots).pos i)).span base = t.span (pos i) (A.W (pos i)).hi :=
  (st.scene safe S pos kept roots).band_span i

theorem reaches {i : Fin m} {x : ℕ} (contact : U.Contact (pos i) S.time x) :
    (st.scene safe S pos kept roots).reaches i (Pattern.flip rev base.p.length x) := by
  refine ⟨S.time,S.upper,?_⟩
  change U.Contact (pos i) S.time (Pattern.flip rev base.p.length
    (Pattern.flip rev base.p.length x))
  rwa [Pattern.flip_flip rev (contact.1.trans_eq st.length)]

theorem attach_pick (p : Slice.Pick S s L m)
    (roots' : ∀ i, Pattern.flip rev base.p.length (p.pos i) ∈ fr.roots)
    (span : ∀ i, (p.rows i).J = t.span (p.pos i) (A.W (p.pos i)).hi)
    (cost : ∀ i, h F A.D (p.rows i).J ≤ budget) :
    Attached (st.scene safe S p.pos p.kept roots') p.rows S.time budget where
  base_eq i := st.get _
  span := span
  kept i := union_subset (st.geometry.toCore.cell_subset safe.toRecorded (p.pos i) S.time)
    (by rw [span]; exact fun _ hv => Count.area_of_start hv)
  cost := cost
  early := S.upper
  contact := by
    intro i v hv
    obtain ⟨x,_,hit,rfl⟩ := Slice.record S (p.kept i) hv
    refine ⟨t.mem x,?_⟩
    change U.Contact (p.pos i) S.time
      (Pattern.flip rev base.p.length (base.idx (t.p.getVert x)))
    have hx := hit.1.trans_eq st.length
    rw [st.get,base.idx_getVert (Pattern.flip_le rev hx),Pattern.flip_flip rev hx]
    exact hit

theorem attach (tiny : 10*loss ≤ s) (small : L*loss ≤ τ F)
    (conn : ∀ Y ∈ F, ConnectedOn G Y)
    (pay : ∀ i ∈ A.labels, h F A.D (A.cfg.I i) = s)
    (start : ∀ i ∈ A.labels, h F A.D (t.span i (A.W i).hi) ≤ budget)
    (lim : L^5*budget ≤ τ F) :
    Attached (st.scene safe S pos kept roots)
      (st.valid.pick st.pre safe S pos kept tiny small conn pay start lim).rows S.time budget :=
  st.attach_pick safe S (st.valid.pick st.pre safe S pos kept tiny small conn pay start lim) roots
    (st.valid.pick_J st.pre safe S pos kept tiny small conn pay start lim)
    (st.valid.pick_cost st.pre safe S pos kept tiny small conn pay start lim)

end Start

end LargeTransversals.Upper.Search.Reserve

end

end

section

/-!
# Starting the next reservation

`Initial.Prepared.start` and `Next.Setup.start` both give a
`Reserve.Start`. Its `scene` constructor selects the retained rows and its
`attach` theorem puts the physical rows and their terminals on that scene.
-/

end
