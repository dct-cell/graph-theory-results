module

public import LPTLCT.Upper.Search.FormPorts
public import LPTLCT.Upper.Search.IntactStitch

@[expose] public section

section

noncomputable section

/-!
# The current histories of a first-arrival test

One history is played per marker. The only required exclusion at a terminal
is from the issuing or ordinary portions of the histories actually used.
In particular, other tags of the sender may occupy its receiving block.
-/

namespace LargeTransversals.Upper.Search.Form

open Finset SimpleGraph Splice Inherit Restore

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} {P : Finset V} {σ r : ℕ}

structure Bundle (t : Track G P σ) (A : Frame t) (D : Finset V) (cap : ℕ)
    (pos : Fin r → ℕ) (cs : List Cut) (I : Type) where
  letter : I → ℕ
  band : I → Band
  area : I → Finset V
  work : I → Work (t.p.map (embed G))
  unique : Function.Injective letter
  small : ∀ i, letter i < 12
  registered : ∀ i, Registered t (band i) (area i) (work i).stop cap (work i)
  directed : ∀ i, ∃ fw, (band i).Directed fw
  held : ∀ i, (band i).span t ⊆ area i
  separate : ∀ i j, i ≠ j → Disjoint (area i) (area j)
  safe : ∀ i, Disjoint (area i) (D ∪ A.reserve)
  links : ∀ i j, ∀ x ∈ A.tail (pos j), Sum.inl x ∉ (work i).exterior
  stops : ∀ i j, ¬ (work j).file.OnRail (work j).port (work i).stop
  incident : ∀ i, port cs (letter i) (work i).port ∧ port cs (letter i) (work i).stop
  gaps : ∀ i, ∃ c ∈ cs,
    (c.lo = (band i).root ∧ c.hi = (band i).port) ∨
    (c.lo = (band i).port ∧ c.hi = (band i).root)
  complete : ∀ a < 12, ∀ x, port cs a x → ∃ i, a = letter i
  ends : ∀ a x, port cs a x →
    ∃ i, x = (band i).root ∨ x = (band i).port ∨ x = (work i).stop

namespace Bundle

variable {t : Track G P σ} {A : Frame t} {D : Finset V} {cap : ℕ}
    {pos : Fin r → ℕ} {cs : List Cut} {I : Type}
    (B : Bundle t A D cap pos cs I)

def job (i : I) : Batch.Job t := (B.letter i + 1,B.work i)

theorem gap_point (i : I) (x : ℕ) (hx : x ∈ (B.band i).points) :
    t.p.getVert x ∈ B.area i :=
  B.held i (t.mem_span.mpr ⟨x,(mem_Icc.mp hx).1,(mem_Icc.mp hx).2,rfl⟩)

theorem root_mem (i : I) : t.p.getVert (B.band i).root ∈ B.area i :=
  B.gap_point i _ (mem_Icc.mpr (B.band i).bounds)

theorem port_mem (i : I) : (B.band i).port ∈ (B.band i).points := by
  obtain ⟨_,hd⟩ := B.directed i
  exact hd.cuts (by simp [Band.cuts])

theorem at_root (i j : I) :
    ¬ (B.work i).file.OnRail (B.work i).port (B.band j).root := by
  intro h
  obtain ⟨ne,mem⟩ := (B.registered i).rail _ h
  by_cases e : i = j
  · exact ne (by rw [e])
  exact Finset.disjoint_left.mp (B.separate i j e) mem (B.root_mem j)

theorem only_port (i : I) {a x : ℕ} (hx : port cs a x)
    (active : (B.work i).file.OnRail (B.work i).port x) : x = (B.work i).port := by
  obtain ⟨j,hj⟩ := B.ends a x hx
  rcases hj with rfl | rfl | rfl
  · exact (B.at_root i j active).elim
  · have same : i = j := by
      by_contra h
      exact Finset.disjoint_left.mp (B.separate i j h) ((B.registered i).rail _ active).2
        (B.gap_point j _ (B.port_mem j))
    rw [← same,(B.registered i).port]
  · exact (B.stops j i active).elim

theorem no_slot_end (i : I) {a x : ℕ} (hx : port cs a x)
    {j} (slot : Clock.InRange ((B.work i).file.book.tags j) x) : False := by
  have eq := B.only_port i hx (.inr ⟨j,slot⟩)
  rw [(B.registered i).port] at eq
  exact (B.registered i).slots j x slot (eq.symm ▸ B.port_mem i)

theorem apart (i j : I) (ne : i ≠ j) : Batch.Apart t (B.job i) (B.job j) := by
  have dis := Finset.disjoint_left.mp (B.separate i j ne)
  refine ⟨fun he => ne (B.unique (Nat.add_right_cancel he)),?_,?_⟩
  · apply Finset.disjoint_left.mpr
    intro z hi hj
    obtain ⟨x,hx,_,ex⟩ := (B.registered i).exterior z hi
    obtain ⟨y,hy,_,ey⟩ := (B.registered j).exterior z hj
    exact dis hx ((Sum.inl.inj (ex.symm.trans ey)).symm ▸ hy)
  · intro x h h'
    rcases h with h | rfl
    · exact dis ((B.registered i).rail x h).2 ((B.registered j).rail x h').2
    · exact B.stops i j h'

theorem trim_keep (L : Splice.Layout t.p.length cs) (i : I)
    {x : ℕ} (hx : x ∈ (B.work i).file.start) {k : ℕ}
    (cross : Cross (B.work i).port x k) : keep cs k := by
  obtain ⟨g,hg,ends⟩ := B.gaps i
  obtain ⟨_,hd⟩ := B.directed i
  have hp := (B.registered i).port
  have hstart := (B.registered i).start x hx
  have other : ¬ Cross (B.band i).root (B.band i).port k :=
    hd.no_trim hstart (by rwa [← hp])
  have clear (a y : ℕ) (port_at : port cs a y) (bt : Between (B.work i).port x y) :
      y = (B.work i).port :=
    B.only_port i port_at (.inl ⟨x,hx,bt⟩)
  intro c hc
  have left := clear c.fst c.lo ⟨_,hc,Or.inl ⟨rfl,rfl⟩⟩
  have right := clear c.snd c.hi ⟨_,hc,Or.inr ⟨rfl,rfl⟩⟩
  have relation : g = c ∨ g.hi < c.lo ∨ c.hi < g.lo := by
    obtain ⟨a,ha⟩ := List.mem_iff_get.mp hg
    obtain ⟨b,hb⟩ := List.mem_iff_get.mp hc
    have ord := List.pairwise_iff_get.mp L.ordered
    rcases lt_trichotomy a b with e | e | e
    · exact .inr (.inl (by simpa only [ha,hb] using ord a b e))
    · subst b
      exact .inl (ha.symm.trans hb)
    · exact .inr (.inr (by simpa only [ha,hb] using ord b a e))
  have gvalid := (L.valid g hg).1
  have cvalid := (L.valid c hc).1
  unfold Between at left right
  unfold Cross at cross other
  rcases relation with rfl | _ | _ <;> omega

end Bundle
end LargeTransversals.Upper.Search.Form

end

end

section

noncomputable section

/-!
# Choosing actual histories for the selected contacts

Earlier histories have distinct parents. The last vertex of an issuing
history may be a final tag of its own sender. Its active slots are from
the strictly earlier record, which avoids that vertex.
-/

namespace LargeTransversals.Upper.Search.Form

open Finset Pattern Inherit Restore Splice

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} {P D : Finset V} {σ cap : ℕ}
    {t : Track G P σ} {A : Frame t}
    {initial rev : Bool} {p : Plan} {z : Scene} {M : Edges} {d μ g : ℕ}
    {X : Finset ℕ} {current older : ℕ → Band} {area past : ℕ → Finset V}
    {w : Witness z M initial (2^d)}

namespace Pin

/-- Conditions on the history selected for one provisional marker. -/
structure Traced (t : Track G P σ) (A : Frame t) (cap : ℕ) (X : Finset ℕ)
    (rev : Bool) (current older : ℕ → Band) (area past : ℕ → Finset V)
    (w : Witness z M initial (2^d)) (i : Pin initial p) (W : Work (t.p.map (embed G))) : Prop where
  reg : Registered t (i.band w current older rev t.p.length) (i.zone w area past)
    (Pattern.flip rev t.p.length (i.endAt w)) cap W
  slots : i.1.1 = false → ∀ j x, Clock.InRange (W.file.book.tags j) x → x ≠ W.stop
  outside : OffTails t A rev (pool z X initial) W

variable (w) (h : Distinct z X M d μ)
    (ge : Shape.Geometry z X M initial t.p.length g current older)
    (live : Live t A D cap z X M initial rev current older area past)

include h live in
theorem held (i : Pin initial p) :
    (i.band w current older rev t.p.length).span t ⊆ i.zone w area past := by
  apply Pin.cases i
  · intro e _
    exact live.active.held _ (w.label_mem h e)
  · intro e _ old
    exact (live.previous old).held _ (w.parent_mem h old e)

include h live in
theorem safe (i : Pin initial p) :
    Disjoint (i.zone w area past) (D ∪ A.reserve) := by
  apply Pin.cases i
  · intro e _
    exact live.active.safe _ (w.label_mem h e)
  · intro e _ old
    exact (live.previous old).safe _ (w.parent_mem h old e)

include h live in
theorem separate (v : p.Valid) (i j : Pin initial p) :
    i ≠ j → Disjoint (i.zone w area past) (j.zone w area past) := by
  apply Pin.cases i
  · intro e he
    apply Pin.cases j
    · intro f hf ne
      have diff : e ≠ f := fun eq => ne (by subst f; rfl)
      exact live.active.apart _ (w.label_mem h e) _ (w.label_mem h f)
        (w.labels_ne v he hf diff)
    · intro f _ old _
      exact live.separate old _ (w.label_mem h e) _ (w.parent_mem h old f)
  · intro e _ old
    apply Pin.cases j
    · intro f _ _
      exact (live.separate old _ (w.label_mem h f) _ (w.parent_mem h old e)).symm
    · intro f _ _ ne
      have diff : e ≠ f := fun eq => ne (by subst f; rfl)
      exact (live.previous old).apart _ (w.parent_mem h old e) _ (w.parent_mem h old f)
        ((w.distinct old).ne diff)

include h ge live in
theorem trace (i : Pin initial p) :
    ∃ W, Traced t A cap X rev current older area past w i W := by
  apply Pin.cases i
  · intro e _
    obtain ⟨W,registered,slots,off⟩ := live.issue _ (w.hit e.1 e.2) (w.outside h ge e)
    exact ⟨W,registered,fun _ => slots,off⟩
  · intro e _ old
    obtain ⟨W,registered,off⟩ :=
      live.gate old _ (w.label_mem h e) _ (w.eligible old e.1 e.2)
    exact ⟨W,registered,fun eq => False.elim (Bool.false_ne_true eq.symm),off⟩

theorem Traced.avoid_own (h : Distinct z X M d μ)
    (ge : Shape.Geometry z X M initial t.p.length g current older)
    {e : Entry} {he : e ∈ p.chosen} {W : Work (t.p.map (embed G))}
    (u : Traced t A cap X rev current older area past w (now initial e he) W) :
    ¬ W.file.OnRail W.port (Pattern.flip rev t.p.length (atEntry w.t e)) := by
  let b := reflectBand rev t.p.length (current (atEntry w.y e))
  obtain ⟨fw,dir⟩ := Pin.directed w h ge rev (now initial e he)
  change b.Directed fw at dir
  have away : Pattern.flip rev t.p.length (atEntry w.t e) ∉ b.points :=
    reflect_outside _ rev (ge.active.within _ (w.label_mem h e))
      (ge.contacts _ (w.hit e.1 e.2)) (w.outside h ge e)
  rintro (⟨x,hx,bt⟩ | ⟨j,hj⟩)
  · have start : Between b.port b.last x := u.reg.start x hx
    have hp : W.port = b.port := u.reg.port
    apply away
    rw [Band.points,mem_Icc,Band.lo,Band.hi]
    unfold Between at bt start
    cases fw <;> simp only [Band.Directed,ite_true,Bool.false_eq_true,ite_false] at dir <;> omega
  · exact u.slots rfl j _ hj u.reg.stop.symm

variable {W : Pin initial p → Work (t.p.map (embed G))}
    (tr : ∀ i, Traced t A cap X rev current older area past w i (W i))

include h ge live tr in
theorem stop_contact (v : p.Valid) (e : Entry) (he : e ∈ p.chosen) (j : Pin initial p) :
    ¬ (W j).file.OnRail (W j).port (Pattern.flip rev t.p.length (atEntry w.t e)) := by
  apply Pin.cases j
  · intro f hf active
    by_cases eq : e = f
    · subst f
      exact (tr (now initial e he)).avoid_own w h ge active
    have mem := ((tr (now initial f hf)).reg.rail _ active).2
    have nr : e.1 ≠ f.1 := fun heq => eq (v.row_inj he hf heq)
    exact w.clean e.1 f.1 nr e.2 f.2
      (live.owner _ (w.hit e.1 e.2) _ (w.label_mem h f) mem)
  · intro f hf old active
    have mem := ((tr (prev f hf old)).reg.rail _ active).2
    exact w.free old f.1 f.2 e.1 e.2
      (live.prior old _ (w.hit e.1 e.2) _ (w.parent_mem h old f) mem)

include h ge live tr in
theorem stop_gate (v : p.Valid) (e : Entry) (he : e ∈ p.chosen) (j : Pin initial p) :
    ¬ (W j).file.OnRail (W j).port (Pattern.flip rev t.p.length (atEntry w.y e)) := by
  let i := now initial e he
  have root : (i.band w current older rev t.p.length).root =
      Pattern.flip rev t.p.length (atEntry w.y e) := Pin.root_eq w h ge i
  rw [← root]
  intro active
  obtain ⟨ne,mem⟩ := (tr j).reg.rail _ active
  by_cases eq : i = j
  · exact ne (by rw [eq])
  have bd := (i.band w current older rev t.p.length).bounds
  exact Finset.disjoint_left.mp (Pin.separate w h live v i j eq)
    (Pin.held w h live i (t.mem_span.mpr ⟨_,bd.1,bd.2,rfl⟩)) mem

include h ge live tr in
theorem stops (v : p.Valid) (i j : Pin initial p) :
    ¬ (W j).file.OnRail (W j).port (W i).stop := by
  rw [(tr i).reg.stop]
  apply Pin.cases i
  · exact fun e he => stop_contact w h ge live tr v e he j
  · exact fun e he _ => stop_gate w h ge live tr v e he j

end Pin
end LargeTransversals.Upper.Search.Form

end

end

section

noncomputable section

/-!
# Resolving all contacts of one matrix

The same readiness argument handles gate-to-receiver and parent-to-gate
histories. The start remains intact; an ordinary recorded range needs only
the soundness of its points, so a cut can delete the entire range.
-/

namespace LargeTransversals.Upper.Search.Form

open Finset SimpleGraph Splice Inherit Restore

private theorem sum_bound {α : Type*} (S : List α) (f : α → ℕ) (scale bound : ℕ)
    (h : ∀ i ∈ S, scale * f i ≤ bound) :
    scale * (S.map f).sum ≤ S.length * bound := by
  induction S with
  | nil => simp
  | cons x xs ih =>
    rw [List.map_cons,List.sum_cons,Nat.mul_add,List.length_cons,Nat.succ_mul]
    exact (Nat.add_le_add (h x List.mem_cons_self)
      (ih (fun i hi => h i (List.mem_cons_of_mem x hi)))).trans_eq (Nat.add_comm _ _)

namespace Bundle

variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : Set (Finset V)} {X E : Finset V} {σ r M cap : ℕ} {a : ArmParams}
    {z : Arms G F X σ a} {A : Frame z.t} {pos : Fin r → ℕ} {cs : List Cut}
    {I : Type} (B : Bundle z.t A z.d.support.toFinset cap pos cs I)
    {coords : Finset ℕ} {sel : Finset Band}
    {u : V ⊕ ℕ} {p : (Over G).Walk u u}

theorem stop_covered (test : Test z.t z.d.length A pos cs E) (i : I) :
    z.t.p.getVert (B.work i).stop ∈ E := by
  obtain ⟨c,hc,h⟩ := (B.incident i).2
  rcases h with ⟨_,h⟩ | ⟨_,h⟩
  · rw [h]
    exact (test.cover c hc).1
  · rw [h]
    exact (test.cover c hc).2

theorem off (i : I) {x : ℕ} (hx : (B.work i).file.OnRail (B.work i).port x)
    (inRegion : z.t.p.getVert x ∈ region A E) : False :=
  Finset.disjoint_left.mp (B.safe i) ((B.registered i).rail x hx).2
    (mem_union_right _ (mem_sdiff.mp inRegion).1)

theorem exterior_off (i : I) {x : V} (hx : x ∈ region A E)
    (he : Sum.inl x ∈ (B.work i).exterior) : False := by
  obtain ⟨v,hv,_,eq⟩ := (B.registered i).exterior _ he
  have ex := Sum.inl.inj eq
  exact Finset.disjoint_left.mp (B.safe i) hv
    (mem_union_right _ (ex ▸ (mem_sdiff.mp hx).1))

theorem intact (test : Test z.t z.d.length A pos cs E)
    (trial : Trial z M cap A pos cs E coords sel p)
    (i : I) (x) (hx : x ∈ (B.work i).file.start) :
    Restore.Intact (z.t.p.map (embed G)) p (min (B.work i).port x) (max (B.work i).port x) := by
  intro k lk ku
  have rail : (B.work i).file.OnRail (B.work i).port k := .inl ⟨x,hx,lk,ku.le⟩
  have ub := ku.trans_le (max_le (B.work i).fits.port_le ((B.work i).file.start_le x hx))
  rw [Walk.length_map] at ub
  rw [rail_edge_eq]
  apply trial.rails k ub (B.trim_keep test.layout i hx ⟨lk,ku⟩)
  intro b hb cross
  exact B.off i rail (trial.sites.covers hb ⟨cross.1,cross.2.le⟩)

theorem sound (trial : Trial z M cap A pos cs E coords sel p)
    (i : I) (j) (x) (hx : Clock.InRange ((B.work i).file.book.tags j) x) :
    Sound (z.t.p.map (embed G)) p x := by
  have rail : (B.work i).file.OnRail (B.work i).port x := .inr ⟨j,hx⟩
  apply trial.sound x (by simpa only [Walk.length_map] using (B.work i).fits.rail_bound rail)
  · intro c hc
    exact ⟨fun h => B.no_slot_end i (a := c.fst) ⟨_,hc,.inl ⟨rfl,h⟩⟩ hx,
      fun h => B.no_slot_end i (a := c.snd) ⟨_,hc,.inr ⟨rfl,h⟩⟩ hx⟩
  · intro b hb
    exact ⟨fun h => B.off i rail (trial.sites.covers hb (by unfold Between; omega)),
      fun h => B.off i rail (trial.sites.covers hb (by unfold Between; omega))⟩

theorem ready (test : Test z.t z.d.length A pos cs E)
    (trial : Trial z M cap A pos cs E coords sel p)
    (i : I) : Batch.Ready z.t p (B.job i) := by
  have reg := B.registered i
  refine ⟨Nat.succ_pos _,?_,?_,?_,?_,B.intact test trial i,B.sound trial i,?_⟩
  · intro y hy
    obtain ⟨x,_,_,e⟩ := reg.exterior _ hy
    exact ⟨x,e⟩
  · intro y hy hm
    obtain ⟨x,_,hx,eq⟩ := reg.exterior _ hy
    rw [eq,Walk.support_map,List.mem_map] at hm
    obtain ⟨v,hv,ev⟩ := hm
    have he : v = x := Sum.inl.inj ev
    exact hx (he ▸ z.t.verts ▸ List.mem_toFinset.mpr hv)
  · rw [Walk.getVert_map]
    exact trial.current _ (B.small i) _ (B.incident i).1
  · rw [Walk.getVert_map]
    exact trial.current _ (B.small i) _ (B.incident i).2
  · apply Finset.disjoint_left.mpr
    intro y hy hm
    obtain ⟨x,hx,off,eq⟩ := reg.exterior _ hy
    rw [eq] at hy hm
    rcases trial.outside x off (List.mem_toFinset.mp hm) with hd | ⟨j,hj⟩ | hr
    · exact Finset.disjoint_left.mp (B.safe i) hx (mem_union_left _ (List.mem_toFinset.mpr hd))
    · exact B.links i j x hj hy
    · exact B.exterior_off i hr hy

variable [Fintype I]

def jobs : Batch z.t := (univ : Finset I).toList.map B.job

theorem job_mem (i : I) : B.job i ∈ B.jobs :=
  List.mem_map.mpr ⟨_,mem_toList.mpr (mem_univ i),rfl⟩

theorem jobs_le : B.jobs.length ≤ 12 := by
  let f : I → Fin 12 := fun i => ⟨B.letter i,B.small i⟩
  have inj : Function.Injective f := fun _ _ e => B.unique (congrArg Fin.val e)
  have le := Fintype.card_le_of_injective f inj
  simpa only [jobs,List.length_map,length_toList,card_univ,Fintype.card_fin] using le

theorem cost_le : (B.jobs.map (Batch.cost z.t)).sum ≤ 12*cap := by
  have each : ∀ j ∈ B.jobs, 1 * Batch.cost z.t j ≤ cap := by
    intro j h
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
    rw [Nat.one_mul]
    exact (B.registered i).short
  have bound := sum_bound B.jobs _ 1 cap each
  rw [Nat.one_mul] at bound
  exact bound.trans (Nat.mul_le_mul_right _ B.jobs_le)

theorem current (test : Test z.t z.d.length A pos cs E)
    (trial : Trial z M cap A pos cs E coords sel p) :
    Batch.Current z.t A E B.jobs p := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · apply List.pairwise_map.mpr
    exact (univ : Finset I).nodup_toList.imp (fun h => B.apart _ _ h)
  · intro j hj
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hj
    exact B.ready test trial i
  · intro j hj
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hj
    exact B.small i
  · intro m hm hi h
    cases m with
    | zero => omega
    | succ m =>
      obtain ⟨x,hx⟩ := trial.markers m hi h
      obtain ⟨i,rfl⟩ := B.complete m hi x hx
      exact ⟨_,B.job_mem i,rfl⟩
  · intro j hj x _ hx
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hj
    refine ⟨fun rail => B.off i rail hx,?_⟩
    intro eq
    exact (mem_sdiff.mp hx).2 (eq.symm ▸ B.stop_covered test i)
  · intro j hj x hx _ he
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hj
    exact B.exterior_off i hx he

include B in
theorem impossible (test : Test z.t z.d.length A pos cs E)
    (trial : Trial z M cap A pos cs E coords sel p)
    (gain : 4*((z.hi-z.lo) + 12*M*cap + 12*cap + σ) < z.d.length) : False := by
  have h := sum_bound cs (fun c => c.hi-c.lo) 50 z.d.length test.narrow
  have h' : 50*loss cs ≤ 20*z.d.length := h.trans (Nat.mul_le_mul_right _ test.small)
  have hcost := B.cost_le
  exact trial.exclude_batch (B.current test trial) (by omega)

end Bundle
end LargeTransversals.Upper.Search.Form

end

end

section

noncomputable section

/-!
# First arrivals in a search

Every sufficiently dense incidence set produces a single-circuit test.
The earlier-generation realization gives a circuit with those temporary
markers. Replaying the actual current histories excludes this circuit.
-/

namespace LargeTransversals.Upper.Search.Form

open Finset Pattern Inherit Splice

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} {P D : Finset V} {σ cap : ℕ}
    {t : Track G P σ} {initial rev : Bool} {p : Plan} {scene : Scene}
    {M : Edges} {d μ g : ℕ} {X : Finset ℕ}
    {current older : ℕ → Band} {area past : ℕ → Finset V}

theorem assemble {A : Frame t} (w : Witness scene M initial (2^d))
    (h : Distinct scene X M d μ)
    (ge : Shape.Geometry scene X M initial t.p.length g current older)
    (live : Live t A D cap scene X M initial rev current older area past)
    (s : Shape.Cuts w p t.p.length g (Shape.ports current w.y) (Shape.ports older w.p)) :
    Nonempty (Bundle t A D cap
      (fun i => Pattern.flip rev t.p.length (p.pos w.l w.y w.p i))
      (flipSites rev t.p.length s.cs) (Pin initial p)) := by
  choose W tr using (Pin.trace (p := p) w h ge live)
  have v := Plan.Good.toValid s.good
  refine ⟨{
    letter := Pin.letter
    band := Pin.band w current older rev t.p.length
    area := Pin.zone w area past
    work := W
    unique := Pin.letter_unique v
    small := Pin.letter_small
    registered := ?_
    directed := Pin.directed w h ge rev
    held := Pin.held w h live
    separate := Pin.separate w h live v
    safe := Pin.safe w h live
    links := fun i j => (tr i).outside _ (w.pool_mem h (s.roots j))
    stops := Pin.stops w h ge live tr v
    incident := ?_
    gaps := Pin.gaps s h ge
    complete := fun _ ha _ hp => Pin.complete s ha hp
    ends := ?_
  }⟩
  · intro i
    rw [(tr i).reg.stop]
    exact (tr i).reg
  · intro i
    rw [(tr i).reg.port,(tr i).reg.stop]
    exact Pin.incident s i
  · intro a x hx
    obtain ⟨i,he⟩ := Pin.ends s h ge hx
    exact ⟨i,by rw [(tr i).reg.stop]; exact he⟩

variable [Fintype V] {F : Set (Finset V)} {W : Finset V} {a : ArmParams}
    {z : Arms G F W σ a} {A : Frame z.t} {K j : ℕ}

theorem exclude (h : Distinct scene X M d μ) (ready : Ready scene X d μ initial)
    (ge : Shape.Geometry scene X M initial z.t.p.length z.d.length current older)
    (live : Live z.t A z.d.support.toFinset cap scene X M initial rev current older area past)
    (hn : z.t.p.length ≤ 2^d) (real : Realization z K cap j A)
    (gain : 4*((z.hi-z.lo)+12*K*cap+12*cap+σ) < z.d.length)
    (w : Witness scene M initial (2^d)) : False := by
  classical
  obtain ⟨p,good⟩ := w.good_of_table Pattern.table
  obtain ⟨s⟩ := ge.cuts h ready hn good
  have test := s.test (A := A) rev (fun x hx => live.roots x (w.pool_mem h hx))
    (fun x hx => live.rank x (w.pool_mem h hx))
  obtain ⟨_,_,realize⟩ := real
  obtain ⟨_,_,_,trial⟩ := realize test
  obtain ⟨B⟩ := assemble w h ge live s
  exact B.impossible test trial gain

/-- The number of chosen first arrivals, with the physical exclusion built in.
The block count only includes the receivers that were actually selected. -/
theorem bound (h : Distinct scene X M d μ) (ready : Ready scene X d μ initial)
    (ge : Shape.Geometry scene X M initial z.t.p.length z.d.length current older)
    (live : Live z.t A z.d.support.toFinset cap scene X M initial rev current older area past)
    (hn : z.t.p.length ≤ 2^d) (real : Realization z K cap j A)
    (gain : 4*((z.hi-z.lo)+12*K*cap+12*cap+σ) < z.d.length) :
    M.card ≤ (X.card + (M.image fun e => scene.block e.2).card) * factor d μ :=
  estimate scene X M d μ initial h ready (exclude h ready ge live hn real gain)

end LargeTransversals.Upper.Search.Form

end

end
