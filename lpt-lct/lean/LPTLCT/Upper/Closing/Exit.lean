module

public import LPTLCT.Upper.Closing.RedirectPart1
public import Mathlib.Data.Nat.Dist

@[expose] public section

section

noncomputable section

/-! # Disjoint initial portions of touched donor lines -/

namespace LargeTransversals.Upper.Cube
open SimpleGraph Finset Physical Search
open scoped Classical

variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : Set (Finset V)} {D P : Finset V} {m s L b T : ℕ}
    {R : Field G F D m s L} {A : LineFamily R b T} {C : Class A}
    {o y z : V} {d : Donor C} {t : Track G P 0} {c : G.Walk o o}

/-- Follow the original line up to a visit to the member, then trim to
first contact. The omitted final vertex is the old terminal, so this
entire initial portion belongs to the row. -/
theorem first_exists (d : Donor C) (hp : Avoids d P) (t : Track G P 0) (c : G.Walk o o)
    (sub : d.ear.I ⊆ c.support.toFinset) (inside : c.support.toFinset ⊆ d.H)
    (y : V) (hy : y ∈ touched d P) : Nonempty (First d t c y) := by
  obtain ⟨yw,out⟩ := mem_sdiff.mp hy
  have meet : ¬ Disjoint P (d.spoke y) := fun h => out (mem_filter.mpr ⟨yw,h⟩)
  obtain ⟨v,vp,vs⟩ := not_disjoint_iff.mp meet
  let l := d.line y yw
  have ly : l.y = y := C.endpoint _ _ _
  have vm : v ∈ l.p.support := Link.mem_verts.mp ((d.spoke_eq yw).le vs)
  have diff : l.y ≠ v := fun e => disjoint_left.mp hp.terminals vp ((ly.symm.trans e) ▸ yw)
  let p := l.p.takeUntil v vm
  have part : p.support.toFinset ⊆ d.spoke y := by
    intro u hu
    rw [d.spoke_eq yw]
    exact Link.mem_verts.mpr (l.p.support_takeUntil_subset_support vm (List.mem_toFinset.mp hu))
  have cell : p.support.toFinset ⊆ (R.row d.i).C := by
    intro u hu
    rcases mem_union.mp (d.spoke_sub yw (part hu)) with a | a
    · exact a
    · have e : u = l.y := (mem_singleton.mp a).trans ly.symm
      have hm : u ∈ p.support := List.mem_toFinset.mp hu
      have hm' : l.y ∈ p.support := e ▸ hm
      exact (Walk.endpoint_notMem_support_takeUntil l.isPath vm diff hm').elim
  obtain ⟨stem,sp⟩ := inner_link (sub (d.line_mark _ yw)) vp p (Subset.refl _)
  have eq : stem.x = l.x := d.spoke_traces yw (part (sp stem.x_mem)) (inside stem.hx)
  exact ⟨⟨hy,stem,sp.trans part,sp.trans cell,eq.symm ▸ l.hx,eq.symm ▸ d.line_mark _ yw⟩⟩

namespace First

variable (l : First d t c y) (l' : First d t c z)

include l in
theorem old_mem : y ∈ d.W := (mem_sdiff.mp l.old).1

theorem index_le : l.index ≤ t.p.length := t.idx_le l.stem.hy

theorem contact : t.p.getVert l.index = l.stem.y := t.getVert_idx l.stem.hy

theorem apart (ne : y ≠ z) : Disjoint l.stem.verts l'.stem.verts :=
  Disjoint.mono l.part l'.part (d.spoke_disjoint l.old_mem l'.old_mem ne)

theorem index_ne (ne : y ≠ z) : l.index ≠ l'.index := fun eq =>
  Link.y_ne (l.apart l' ne) (t.idx_inj l.stem.hy l'.stem.hy eq)

theorem source_eq : l.stem.x = (d.line y l.old_mem).x :=
  d.spoke_traces l.old_mem (l.part l.stem.x_mem)
    (mem_union_right _ (d.ear.I_sub l.onRow))

theorem own_start {v : V} (hv : v ∈ l.stem.verts) (ha : v ∈ (R.row d.i).A) :
    v = l.stem.x := by
  have j := (R.row d.i).inside (mem_inter.mp ha).1
  have line := (d.spoke_eq l.old_mem).le (l.part hv)
  exact (C.only_mark (d.entry y l.old_mem) line j).trans l.source_eq.symm

/-- The intervening segment on the track must pay for the two stems
and a longer arc on the protected cycle. -/
theorem spacing_lt (hp : Avoids d P) (hc : c.IsCycle) (inside : c.support.toFinset ⊆ d.H)
    (ne : y ≠ z) (lt : l.index < l'.index) :
    c.length ≤ 2 * (l'.index - l.index) := by
  have dp : Disjoint P c.support.toFinset := hp.clear.mono_right inside
  have apart := l.apart l' ne
  obtain ⟨a,ha,sub,len⟩ := cycle_longArc hc l.stem.hx l'.stem.hx (Link.x_ne apart)
  have dr : Disjoint l.stem.reverse.verts l'.stem.reverse.verts := by
    rwa [Link.verts_reverse,Link.verts_reverse]
  have ext := Link.across_exterior dr dp ha sub
  have long := Link.across_long (l := l.stem.reverse) (r := l'.stem.reverse) dp a
  obtain ⟨p,hp',eq⟩ := t.line.segment_of_lt lt l'.index_le l.contact l'.contact
  have tight := hp'.2.2 _ ext long
  have bound := (Link.length_across l.stem.reverse l'.stem.reverse a).symm.le.trans tight
  change l.stem.p.reverse.length + a.length + l'.stem.p.reverse.length ≤ p.length + 0 at bound
  rw [eq] at bound
  omega

theorem spacing (hp : Avoids d P) (hc : c.IsCycle) (inside : c.support.toFinset ⊆ d.H)
    (ne : y ≠ z) : c.length ≤ 2 * Nat.dist l.index l'.index := by
  rcases lt_or_gt_of_ne (l.index_ne l' ne) with lt | gt
  · rw [Nat.dist_eq_sub_of_le lt.le]
    exact l.spacing_lt l' hp hc inside ne lt
  · rw [Nat.dist_comm,Nat.dist_eq_sub_of_le gt.le]
    exact l'.spacing_lt l hp hc inside ne.symm gt

end First

end LargeTransversals.Upper.Cube

end

end

section

noncomputable section

/-! # The first exit reached along the avoided member -/

namespace LargeTransversals.Upper.Cube
open SimpleGraph Finset Physical Search
open scoped Classical

variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : Set (Finset V)} {D P : Finset V} {m s L b T : ℕ}
    {R : Field G F D m s L} {A : LineFamily R b T} {C : Class A}
    {o y z : V} {d : Donor C} {t : Track G P 0} {c : G.Walk o o}

namespace First

variable (l : First d t c y)

theorem contact_cell : t.p.getVert l.index ∈ (R.row d.i).C := by
  rw [l.contact]
  exact l.inside l.stem.y_mem

/-- A short initial segment not contained in this cell has a first
outside vertex. The two forbidden parts of the boundary are disjoint
from the avoided member, so this vertex is a genuine exit. -/
theorem first_exit (hp : Avoids d P)
    (room : c.length ≤ 2*(t.p.length-l.index))
    (out : ¬ t.span l.index (l.index + c.length/100) ⊆ (R.row d.i).C) :
    ∃ j, l.index < j ∧ 100*(j-l.index) ≤ c.length ∧ j < t.p.length ∧
      t.p.getVert j ∈ (R.row d.i).exits ∧
      t.span l.index j ⊆ (R.row d.i).C ∪ {t.p.getVert j} := by
  have witness : ∃ j, l.index ≤ j ∧ j ≤ l.index + c.length/100 ∧
      t.p.getVert j ∉ (R.row d.i).C := by
    obtain ⟨v,hv,bad⟩ := Finset.not_subset.mp out
    obtain ⟨j,lo,up,rfl⟩ := t.mem_span.mp hv
    exact ⟨j,lo,up,bad⟩
  let j := Nat.find witness
  obtain ⟨lo,up,away⟩ : l.index ≤ j ∧ j ≤ l.index + c.length/100 ∧
      t.p.getVert j ∉ (R.row d.i).C := Nat.find_spec witness
  have after : l.index < j := lt_of_le_of_ne lo (fun eq => away (eq ▸ l.contact_cell))
  have valid : j < t.p.length := by omega
  have prev : ∀ u, l.index ≤ u → u < j → t.p.getVert u ∈ (R.row d.i).C := by
    intro u low lt
    by_contra outside
    exact Nat.find_min witness lt ⟨low,lt.le.trans up,outside⟩
  have edge : G.Adj (t.p.getVert (j-1)) (t.p.getVert j) := by
    have adj := t.p.adj_getVert_succ (show j-1 < t.p.length by omega)
    rwa [Nat.sub_add_cancel (by omega : 1 ≤ j)] at adj
  have border := (R.row d.i).border _ (prev (j-1) (by omega) (by omega)) _ edge
  have exit : t.p.getVert j ∈ (R.row d.i).exits := by
    rcases mem_union.mp border with rest | ex
    · rcases mem_union.mp rest with rest | cut
      · rcases mem_union.mp rest with cell | old
        · exact (away cell).elim
        · exact (Finset.disjoint_left.mp hp.clear (t.mem _) (mem_union_left _ old)).elim
      · exact (Finset.disjoint_left.mp hp.privateCut (t.mem _) cut).elim
    · exact ex
  refine ⟨j,after,by omega,valid,exit,?_⟩
  intro v hv
  obtain ⟨u,low,high,rfl⟩ := t.mem_span.mp hv
  rcases high.eq_or_lt with eq | lt
  · exact mem_union_right _ (mem_singleton.mpr (congrArg t.p.getVert eq))
  · exact mem_union_left _ (prev _ low lt)

/-- Follow the entire old stem, then the track up to its first exit.
The stem and the added part meet exactly at the first contact. -/
theorem turn (hp : Avoids d P)
    (room : c.length ≤ 2*(t.p.length-l.index))
    (out : ¬ t.span l.index (l.index + c.length/100) ⊆ (R.row d.i).C) :
    Nonempty (Turn l) := by
  obtain ⟨j,after,small,valid,exit,via⟩ := l.first_exit hp room out
  obtain ⟨q,hq,verts,_⟩ := t.slice after.le valid.le l.contact rfl
  have sub : q.support.toFinset ⊆ P := verts.le.trans (t.span_subset _ _)
  have simple : (l.stem.p.append q).IsPath := by
    apply join_path l.stem.isPath hq
    exact fun v h h' => l.stem.right _ (sub (List.mem_toFinset.mpr h')) h
  have part : (l.stem.p.append q).support.toFinset ⊆ l.stem.verts ∪ t.span l.index j := by
    rw [vertices_append,verts]
    exact Subset.refl _
  have cell : (l.stem.p.append q).support.toFinset ⊆
      (R.row d.i).C ∪ {t.p.getVert j} :=
    part.trans (union_subset (l.inside.trans subset_union_left) via)
  have left : ∀ v ∈ (R.row d.i).A, v ∈ (l.stem.p.append q).support → v = l.stem.x := by
    intro v va hv
    rcases (Walk.mem_support_append_iff _ _).mp hv with a | a
    · exact l.own_start (Link.mem_verts.mpr a) va
    · exact (Finset.disjoint_left.mp hp.starts (sub (List.mem_toFinset.mpr a))
        ((R.row d.i).inside (mem_inter.mp va).1)).elim
  have right : ∀ v ∈ (R.row d.i).exits, v ∈ (l.stem.p.append q).support → v = t.p.getVert j := by
    intro v ve hv
    exact mem_singleton.mp ((mem_union.mp (cell (List.mem_toFinset.mpr hv))).resolve_left
      (Finset.disjoint_left.mp (R.external d.i) (R.sites d.i ve)))
  let a : Link G (R.row d.i).A (R.row d.i).exits :=
    ⟨_,_,l.source,exit,l.stem.p.append q,simple,left,right⟩
  exact ⟨⟨j,after,small,valid,a,rfl,cell,part⟩⟩

end First
end LargeTransversals.Upper.Cube

end

end

section

noncomputable section

/-! # Disjoint redirected paths in a donor row -/

namespace LargeTransversals.Upper.Cube
open SimpleGraph Finset Physical Search
open scoped Classical

variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : Set (Finset V)} {D P : Finset V} {m s L b T : ℕ}
    {R : Field G F D m s L} {A : LineFamily R b T} {C : Class A}
    {o y z : V} {d : Donor C} {t : Track G P 0} {c : G.Walk o o}

namespace Turn

variable {l : First d t c y} {l' : First d t c z}
    (a : Turn l) (a' : Turn l')

theorem start (hp : Avoids d P) : a.ray.x = l.stem.x := by
  rcases mem_union.mp (a.part a.ray.x_mem) with stem | track
  · exact l.own_start stem a.ray.hx
  · exact (Finset.disjoint_left.mp hp.starts (t.span_subset _ _ track)
      ((R.row d.i).inside (mem_inter.mp a.ray.hx).1)).elim

theorem on_track : a.ray.y ∈ P := a.terminal.symm ▸ t.mem a.last

theorem index_last : t.idx a.ray.y = a.last := by
  rw [a.terminal,t.idx_getVert a.valid.le]

theorem index_mem : t.p.getVert l.index ∈ t.span l.index a.last :=
  t.mem_span.mpr ⟨_,le_rfl,a.after.le,rfl⟩

theorem last_mem : a.ray.y ∈ t.span l.index a.last :=
  t.mem_span.mpr ⟨_,a.after.le,le_rfl,a.terminal.symm⟩

theorem span_apart (gap : c.length ≤ 2 * Nat.dist l.index l'.index) :
    Disjoint (t.span l.index a.last) (t.span l'.index a'.last) := by
  have sa := a.small
  have sb := a'.small
  have aa := a.after
  have ab := a'.after
  unfold Nat.dist at gap
  rcases le_total l.index l'.index with le | le
  · exact t.span_disjoint _ (by omega) a'.valid.le
  · exact (t.span_disjoint _ (by omega) a.valid.le).symm

theorem stem_apart (dis : Disjoint (t.span l.index a.last) (t.span l'.index a'.last)) :
    Disjoint l.stem.verts (t.span l'.index a'.last) := by
  apply Finset.disjoint_left.mpr
  intro v hv hv'
  have e := l.stem.right v (t.span_subset _ _ hv') (Link.mem_verts.mp hv)
  have mem : v ∈ t.span l.index a.last :=
    t.mem_span.mpr ⟨_,le_rfl,a.after.le,l.contact.trans e.symm⟩
  exact Finset.disjoint_left.mp dis mem hv'

/-- A separation estimate for the old contacts already suffices for
vertex-disjointness of the new paths, including the new terminals. -/
theorem disjoint_of_gap (ne : y ≠ z) (gap : c.length ≤ 2 * Nat.dist l.index l'.index) :
    Disjoint a.ray.verts a'.ray.verts := by
  have dis := a.span_apart a' gap
  refine Disjoint.mono a.part a'.part (disjoint_union_left.mpr ⟨?_,?_⟩)
  · exact disjoint_union_right.mpr ⟨l.apart l' ne,a.stem_apart a' dis⟩
  · exact disjoint_union_right.mpr ⟨(a'.stem_apart a dis.symm).symm,dis⟩

theorem disjoint (hp : Avoids d P) (hc : c.IsCycle) (inside : c.support.toFinset ⊆ d.H)
    (ne : y ≠ z) : Disjoint a.ray.verts a'.ray.verts :=
  a.disjoint_of_gap a' ne (l.spacing l' hp hc inside ne)

end Turn

end LargeTransversals.Upper.Cube

end

end

section

noncomputable section

/-! # Charging lost contacts to the row

A contact too close to either end is exceptional by spacing. If there
is no exit in the first short stretch, charge all its vertices to the
row. For an overlong redirected path, charge its vertices other than its
last one. These charges are disjoint within each of the two estimates. -/

namespace LargeTransversals.Upper.Cube

open SimpleGraph Finset Physical Search
open scoped Classical

variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : Set (Finset V)} {D P : Finset V} {m s L b T : ℕ}
    {R : Field G F D m s L} {A : LineFamily R b T} {C : Class A}
    {o : V} {d : Donor C} {t : Track G P 0} {c : G.Walk o o}

namespace TurnCount

omit [Fintype V] in
/-- Charging pairwise disjoint sets to a finite supply. -/
theorem packing {Z S : Finset V} {u : ℕ}
    (charge : ↥S → Finset V) (pos : 0 < u)
    (inside : ∀ y, charge y ⊆ Z)
    (cost : ∀ y, u ≤ (charge y).card)
    (apart : Pairwise fun y z => Disjoint (charge y) (charge z)) :
    S.card ≤ Z.card / u := by
  have sub : univ.biUnion charge ⊆ Z := biUnion_subset.mpr fun y _ => inside y
  apply (Nat.le_div_iff_mul_le pos).mpr
  calc
    S.card * u = ∑ _ : S, u := by rw [sum_const,smul_eq_mul,card_univ,Fintype.card_coe]
    _ ≤ ∑ y, (charge y).card := sum_le_sum fun y _ => cost y
    _ = (univ.biUnion charge).card := (card_biUnion fun _ _ _ _ ne => apart ne).symm
    _ ≤ Z.card := card_le_card sub

/-- The two marginal intervals account for at most one label apiece. -/
theorem edge_count (S : Finset V)
    (witness : ∀ y ∈ S, ∃ l : First d t c y,
      2 * l.index < c.length ∨ 2 * (t.p.length - l.index) < c.length)
    (spacing : ∀ {y z} (l : First d t c y) (r : First d t c z), y ≠ z →
      c.length ≤ 2 * Nat.dist l.index r.index) :
    S.card ≤ 2 := by
  choose point close using fun y : S => witness y.val y.property
  let side (y : ↥S) := 2 * (point y).index < c.length
  have one : (univ.filter side).card ≤ 1 := by
    apply card_le_one.mpr
    intro y hy z hz
    by_contra ne
    have gap := spacing (point y) (point z) (fun e => ne (Subtype.ext e))
    have a : 2 * (point y).index < c.length := (mem_filter.mp hy).2
    have b : 2 * (point z).index < c.length := (mem_filter.mp hz).2
    rw [Nat.dist_eq_max_sub_min] at gap
    omega
  have two : (univ.filter fun y => ¬side y).card ≤ 1 := by
    apply card_le_one.mpr
    intro y hy z hz
    by_contra ne
    have gap := spacing (point y) (point z) (fun e => ne (Subtype.ext e))
    have a := (close y).resolve_left (mem_filter.mp hy).2
    have b := (close z).resolve_left (mem_filter.mp hz).2
    have ya : (point y).index ≤ t.p.length := t.idx_le (point y).stem.hy
    have za : (point z).index ≤ t.p.length := t.idx_le (point z).stem.hy
    rw [Nat.dist_eq_max_sub_min] at gap
    omega
  have count := card_filter_add_card_filter_not (s := univ) side
  rw [card_univ,Fintype.card_coe] at count
  omega

/-- All but the two end intervals have room for a full forward stretch. -/
theorem stay_count (S : Finset V)
    (witness : ∀ y ∈ S, ∃ l : First d t c y,
      c.length ≤ 2 * (t.p.length - l.index) ∧
      t.span l.index (l.index + c.length / 100) ⊆ (R.row d.i).C)
    (spacing : ∀ {y z} (l : First d t c y) (r : First d t c z), y ≠ z →
      c.length ≤ 2 * Nat.dist l.index r.index)
    (long : 10000 ≤ c.length) :
    S.card ≤ (R.row d.i).C.card / (c.length / 100) := by
  choose point room inside using fun y : S => witness y.val y.property
  let span (y : ↥S) := t.span (point y).index ((point y).index + c.length / 100)
  have bound (y : S) : (point y).index + c.length / 100 ≤ t.p.length := by
    have := room y
    omega
  refine packing span (by omega) inside ?_ ?_
  · intro y
    unfold span
    rw [t.span_card _ (bound y)]
    omega
  intro y z ne
  have gap := spacing (point y) (point z) (fun e => ne (Subtype.ext e))
  rw [Nat.dist_eq_max_sub_min] at gap
  rcases le_total (point y).index (point z).index with h | h
  · exact t.span_disjoint _ (by omega) (bound z)
  exact (t.span_disjoint _ (by omega) (bound y)).symm

/-- An overlong ray still consumes at least `T` vertices after its
terminal is removed, all within the private part of the donor row. -/
theorem excess_count (S : Finset V)
    (witness : ∀ y ∈ S, ∃ l : First d t c y, ∃ r : Turn l, T < r.ray.verts.card)
    (separate : ∀ {y z} {l : First d t c y} {l' : First d t c z}
      (r : Turn l) (r' : Turn l'), y ≠ z → Disjoint r.ray.verts r'.ray.verts) :
    S.card ≤ (R.row d.i).C.card / T := by
  choose point ray huge using fun y : S => witness y.val y.property
  have pos : 0 < T := (card_pos.mpr ⟨_,(C.path d.i d.z d.hi).x_mem⟩).trans_le
    (C.short d.i d.z d.hi)
  let charge (y : ↥S) := (ray y).ray.verts.erase (ray y).ray.y
  refine packing charge pos ?_ ?_ ?_
  · intro y v hv
    obtain ⟨ne,hv⟩ := mem_erase.mp hv
    exact (mem_union.mp ((ray y).via hv)).resolve_right (fun h => ne (mem_singleton.mp h))
  · intro y
    unfold charge
    rw [card_erase_of_mem (ray y).ray.y_mem]
    exact Nat.le_sub_one_of_lt (huge y)
  intro y z ne
  exact Disjoint.mono (erase_subset _ _) (erase_subset _ _)
    (separate (ray y) (ray z) (fun e => ne (Subtype.ext e)))

end TurnCount
end LargeTransversals.Upper.Cube

end

end

section

noncomputable section

/-! # Classifying touched labels

The three ways of losing a contact need not form disjoint classes. We
take their upper bounds separately and retain every label admitting a
short redirected path at a sufficiently interior contact. -/

namespace LargeTransversals.Upper.Cube

open SimpleGraph Finset Physical Search
open scoped Classical

variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : Set (Finset V)} {D P : Finset V} {m s L b T : ℕ}
    {R : Field G F D m s L} {A : LineFamily R b T} {C : Class A}
    {o : V} {d : Donor C} {t : Track G P 0} {c : G.Walk o o}

namespace TurnCount

theorem select
    (first : ∀ y ∈ touched d P, Nonempty (First d t c y))
    (spacing : ∀ {y z} (l : First d t c y) (r : First d t c z), y ≠ z →
      c.length ≤ 2 * Nat.dist l.index r.index)
    (advance : ∀ {y} (l : First d t c y),
      c.length ≤ 2 * (t.p.length - l.index) →
      ¬ t.span l.index (l.index + c.length / 100) ⊆ (R.row d.i).C → Nonempty (Turn l))
    (separate : ∀ {y z} {l : First d t c y} {l' : First d t c z}
      (r : Turn l) (r' : Turn l'), y ≠ z → Disjoint r.ray.verts r'.ray.verts)
    (long : 10000 ≤ c.length) :
    ∃ U ⊆ touched d P,
      (∀ y ∈ U, ∃ l : First d t c y, ∃ r : Turn l,
        c.length ≤ 2 * l.index ∧ c.length ≤ 2 * (t.p.length - l.index) ∧
          r.ray.verts.card ≤ T) ∧
      (touched d P).card ≤ U.card + 2 + (R.row d.i).C.card / (c.length / 100)
        + (R.row d.i).C.card / T := by
  let W := touched d P
  let U := W.filter fun y => ∃ l : First d t c y, ∃ r : Turn l,
    c.length ≤ 2 * l.index ∧ c.length ≤ 2 * (t.p.length - l.index) ∧ r.ray.verts.card ≤ T
  let boundary := W.filter fun y => ∃ l : First d t c y,
    2 * l.index < c.length ∨ 2 * (t.p.length - l.index) < c.length
  let stuck := W.filter fun y => ∃ l : First d t c y,
    c.length ≤ 2 * (t.p.length - l.index) ∧
      t.span l.index (l.index + c.length / 100) ⊆ (R.row d.i).C
  let excess := W.filter fun y => ∃ l : First d t c y, ∃ r : Turn l, T < r.ray.verts.card
  have sub : W ⊆ U ∪ boundary ∪ stuck ∪ excess := by
    intro y hy
    obtain ⟨l⟩ := first y hy
    rw [mem_union,mem_union,mem_union]
    by_cases left : c.length ≤ 2 * l.index
    · by_cases right : c.length ≤ 2 * (t.p.length - l.index)
      · by_cases stay : t.span l.index (l.index + c.length / 100) ⊆ (R.row d.i).C
        · exact .inl (.inr (mem_filter.mpr ⟨hy,l,right,stay⟩))
        obtain ⟨r⟩ := advance l right stay
        rcases le_or_gt r.ray.verts.card T with cheap | expensive
        · exact .inl (.inl (.inl (mem_filter.mpr ⟨hy,l,r,left,right,cheap⟩)))
        exact .inr (mem_filter.mpr ⟨hy,l,r,expensive⟩)
      exact .inl (.inl (.inr (mem_filter.mpr ⟨hy,l,.inr (lt_of_not_ge right)⟩)))
    exact .inl (.inl (.inr (mem_filter.mpr ⟨hy,l,.inl (lt_of_not_ge left)⟩)))
  have a := edge_count boundary (fun _ hy => (mem_filter.mp hy).2) spacing
  have b := stay_count stuck (fun _ hy => (mem_filter.mp hy).2) spacing long
  have e := excess_count excess (fun _ hy => (mem_filter.mp hy).2) separate
  refine ⟨U,filter_subset _ _,fun _ hy => (mem_filter.mp hy).2,?_⟩
  exact (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add
    ((card_union_le _ _).trans (Nat.add_le_add
      ((card_union_le _ _).trans (Nat.add_le_add_left a _)) b)) e))

end TurnCount
end LargeTransversals.Upper.Cube

end

end

section

noncomputable section

/-! # Selecting short redirected lines

From every touched donor line use its first contact and try to turn along
the avoided member to a new terminal. Two end contacts, the cost of full
stretches inside the row, and the cost of long rays are the only losses. -/

namespace LargeTransversals.Upper.Cube

open SimpleGraph Finset Physical Search
open scoped Classical

variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : Set (Finset V)} {D P : Finset V} {m s L b T : ℕ}
    {R : Field G F D m s L} {A : LineFamily R b T} {C : Class A}
    {o : V} {d : Donor C} {t : Track G P 0} {c : G.Walk o o}

/-- Retain a short redirection at every selected old terminal. The
remaining bound depends only on the volume of the donor's own region. -/
theorem turn_count (d : Donor C) (hp : Avoids d P) (t : Track G P 0)
    (c : G.Walk o o) (hc : c.IsCycle) (cover : c.support.toFinset ⊆ d.H)
    (through : d.ear.I ⊆ c.support.toFinset) (long : 10000 ≤ c.length) :
    ∃ U ⊆ touched d P,
      (∀ y ∈ U, ∃ l : First d t c y, ∃ r : Turn l,
        c.length ≤ 2 * l.index ∧ c.length ≤ 2 * (t.p.length - l.index) ∧
          r.ray.verts.card ≤ T) ∧
      (touched d P).card ≤ U.card + 2 + (R.row d.i).C.card / (c.length / 100)
        + (R.row d.i).C.card / T :=
  TurnCount.select (first_exists d hp t c through cover)
    (fun l l' ne => l.spacing l' hp hc cover ne)
    (fun l room leave => l.turn hp room leave)
    (fun r r' ne => r.disjoint r' hp hc cover ne) long
end LargeTransversals.Upper.Cube

end

end

section

/-! # Size of a redirected fan

The two volume losses are smaller than the retained contact count by a
fixed exponent margin. A constant loss for restricting the departure
sites to one sector is absorbed before passing to the next search.
-/

namespace LargeTransversals.Upper.Cube

open Physical.Rate Search

variable {a n e c k : ℕ} {ξ : ℝ}

private theorem volume_quotient {u v : ℝ} (large : Large ξ k)
    (num : UB k n u) (den : LB k c v) : UB k (n / c) (u - v) := by
  rw [UB, Real.rpow_sub large.kpos, le_div_iff₀ (Real.rpow_pos_of_pos large.kpos v)]
  exact (mul_le_mul_of_nonneg_left den.val (Nat.cast_nonneg _)).trans
    ((show ((n / c : ℕ) : ℝ) * c ≤ n by exact_mod_cast Nat.div_mul_le_self n c).trans num.val)

private theorem stretch_lower (large : Large ξ k) (long : k ≤ 1000000 * c) :
    LB k (c / 100) (1 - 4 * sl ξ) := by
  have cap : k / 1000000 ≤ c := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < 1000000 by decide)
    exact (Nat.mul_div_le _ _).trans long
  have room : 0 ≤ 1 - 4 * sl ξ := by
    unfold sl η
    linarith only [large.small]
  have span : LB k c (1 - 2 * sl ξ) := by
    refine LB.enlarge ?_ cap
    exact large.own.2.remove large (large.constant 1000000 (by decide)) (by decide)
      (by linarith) (by linarith only [room])
  exact span.remove large (large.constant 100 (by decide)) (by decide) (by linarith) room

private theorem lost_upper (large : Large ξ k) (vol : UB k n (2 - ξ + gain ξ))
    (long : k ≤ 1000000 * c) :
    UB k (2 + n / (c / 100) + n / width ξ k) (1 - gain ξ + 2 * sl ξ) := by
  have span := volume_quotient large vol (stretch_lower large long)
  have width_lb : LB k (width ξ k) (1 - ξ + 2 * gain ξ) := up_lo _ _
  have ray := volume_quotient large vol width_lb
  have first : UB k (2 + n / (c / 100)) (1 - gain ξ + sl ξ) := by
    apply (large.constant 2 (by decide)).add span large
    · unfold gain sl η
      linarith only [large.small]
    unfold gain sl η
    linarith only [large.pos]
  exact first.add ray large (by linarith) (by linarith only [large.slpos])

/-- Even after discarding the two end contacts, the private stretches,
the overlong rays and a factor of 2000, enough terminals survive. -/
theorem fan_lower (large : Large ξ k) (vol : UB k n (2 - ξ + gain ξ))
    (long : k ≤ 1000000 * c) (hits : LB k a (1 - η ξ / 12))
    (bill : a ≤ 2000 * e + 2 + n / (c / 100) + n / width ξ k) :
    LB k e (1 - η ξ / 8) := by
  by_contra short
  have small : UB k e (1 - η ξ / 8) := le_of_not_ge short
  have fan := (large.constant 2000 (by decide)).mul small large
  have total : UB k (2000 * e + (2 + n / (c / 100) + n / width ξ k))
      (1 - η ξ / 8 + 2 * sl ξ) := by
    apply fan.add (lost_upper large vol long) large
    · linarith
    unfold sl gain η
    linarith only [large.pos]
  have lt := total.lt hits large (by unfold sl; linarith only [large.ηpos])
  omega

end LargeTransversals.Upper.Cube

end
