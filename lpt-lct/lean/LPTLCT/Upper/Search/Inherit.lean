module

public import LPTLCT.Upper.Search.InheritReplay

@[expose] public section

section

noncomputable section

/-!
# A bundle of immediate-parent histories is available for replay

The current mask only has to preserve the incidences in the selected
territory. All other start-to-gate transmissions were discarded at the
time of selecting the parents.
-/

namespace LargeTransversals.Upper.Search.Inherit

open SimpleGraph Splice Finset Restore

variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : Set (Finset V)} {X : Finset V} {σ : ℕ} {a : ArmParams}
    {z : Arms G F X σ a} {M cap r : ℕ}
    {A : Frame z.t} {S : Supply z.t A z.d.support.toFinset cap}
    {cs : List Cut} {uses : List Gate} {g : Gate} {pos : Fin r → ℕ}
    {E : Finset V} {coords : Finset ℕ} {selected : Finset Band}
    {u v : V ⊕ ℕ} {p : (Over G).Walk u u} {q : (Over G).Walk v v}
    {W : Work (z.t.p.map (embed G))} {spent : ℕ}

theorem GateUse.ready (h : GateUse S cs g) (hg : g ∈ uses)
    (trial : Trial z M cap A pos cs E coords selected p)
    (layout : Splice.Layout z.t.p.length cs)
    (gates : GateList S pos cs uses)
    (cp : Checkpoint S E selected uses p q spent)
    (reg : Registered z.t (S.band g.parent) (S.area g.parent) g.gate cap W)
    (free : ∀ l ∈ S.pool, ∀ v ∈ A.tail l, Sum.inl v ∉ W.exterior) :
    Batch.Ready z.t q (g.letter+1,W) := by
  have marker (i : ℕ) (hi : port cs g.letter i) :
      s((z.t.p.map (embed G)).getVert i,.inr (g.letter+1)) ∈ q.edges := by
    rw [Walk.getVert_map,embed_apply]
    exact cp.retained _ (Nat.lt_succ_of_le h.large) _ (trial.current _ h.small _ hi)
      (by simp)
  refine ⟨Nat.succ_pos _,?_,?_,marker _ (reg.port.symm ▸ h.start),
    marker _ (reg.stop.symm ▸ h.stop),?_,?_,?_⟩
  · intro x hx
    obtain ⟨v,_,_,e⟩ := reg.exterior x hx
    exact ⟨v,e⟩
  · intro x hx
    obtain ⟨v,_,hv,e⟩ := reg.exterior x hx
    exact outside_of_real ⟨v,hv,e⟩
  · intro x hx i li ui
    have here : Cross (S.band g.parent).port x i := by
      rw [← reg.port]
      exact ⟨li,ui⟩
    obtain ⟨_,dir⟩ := S.aligned g.parent h.pool
    have loc := dir.trim_range (reg.start _ hx) here
    rw [rail_edge_eq]
    apply cp.held _ hg _ loc.1 loc.2
    apply trial.rails _ (loc.2.trans_le (S.length _ h.pool))
      (h.no_cut layout (reg.start _ hx) here)
    intro b hb hc
    have mem := (reg.rail i (Or.inl ⟨_,hx,li,ui.le⟩)).2
    exact h.outside_older trial.sites mem b hb ⟨hc.1,hc.2.le⟩
  · intro j i range
    have hi := in_range_le range
    have mem := (reg.rail _ (Or.inr ⟨j,range⟩)).2
    apply cp.sound _ hi (GateUse.shielded hg mem)
    apply trial.sound _ hi (h.clear_ends mem (reg.slots j i range))
    intro b hb
    have no := h.outside_older trial.sites mem b hb
    unfold Between at no
    omega
  · apply Finset.disjoint_left.mpr
    intro x hx hx'
    obtain ⟨v,hv,hv',rfl⟩ := reg.exterior _ hx
    have before := cp.clear _ (GateUse.shielded hg hv) hv' (List.mem_toFinset.mp hx')
    have dis := Finset.disjoint_left.mp (S.away g.parent h.pool) hv
    rcases trial.outside _ hv' before with hd | ⟨i,hi⟩ | hr
    · exact dis (mem_union_left _ (List.mem_toFinset.mpr hd))
    · exact free _ (gates.prior i) _ hi hx
    · exact dis (mem_union_right _ (mem_sdiff.mp hr).1)

theorem GateList.jobs (trial : Trial z M cap A pos cs E coords selected p)
    (layout : Splice.Layout z.t.p.length cs)
    (gates : GateList S pos cs uses)
    (cp : Checkpoint S E selected uses p q spent) :
    ∃ jobs, Batch.Current z.t A E jobs q ∧
      (jobs.map (Batch.cost z.t)).sum ≤ uses.length*cap := by
  let I := {g // g ∈ uses}
  choose W reg off using fun x : I => S.offTails (gates.each _ x.property).valid
  let job (x : I) : Batch.Job z.t := (x.val.letter+1,W x)
  let jobs : Batch z.t := uses.attach.map job
  have mem (j : Batch.Job z.t) (hj : j ∈ jobs) : ∃ x : I, job x = j := by
    obtain ⟨x,_,hx⟩ := List.mem_map.mp hj
    exact ⟨x,hx⟩
  refine ⟨jobs,⟨?_,?_,?_,?_,?_,?_⟩,?_⟩
  · have ps : uses.attach.Pairwise (fun g f =>
        g.val.letter ≠ f.val.letter ∧ g.val.parent ≠ f.val.parent) := by
      simpa only [List.pairwise_map,List.attach_map_val] using
        (show (uses.attach.map Subtype.val).Pairwise
          (fun g f => g.letter ≠ f.letter ∧ g.parent ≠ f.parent) from by
            simpa using gates.pairs)
    unfold jobs
    rw [List.pairwise_map]
    exact ps.imp fun {x y} ne => (gates.each _ x.property).supply_apart
      (gates.each _ y.property) (reg x) (reg y) ne
  · intro j hj
    obtain ⟨x,rfl⟩ := mem j hj
    exact (gates.each _ x.property).ready x.property trial layout gates cp (reg x) (off x)
  · intro j hj
    obtain ⟨x,rfl⟩ := mem j hj
    exact (gates.each _ x.property).small
  · intro m hm h12 hm'
    obtain _ | ⟨h6,hp⟩ := cp.markers _ hm'
    · omega
    cases m with
    | zero => omega
    | succ m =>
      obtain ⟨i,hi⟩ := trial.markers m h12 hp
      obtain ⟨g,hg,he⟩ := gates.complete m (by omega) h12 i hi
      exact ⟨_,List.mem_map.mpr ⟨⟨g,hg⟩,List.mem_attach _ _,rfl⟩,congrArg Nat.succ he⟩
  · intro j hj i _ hi
    obtain ⟨x,rfl⟩ := mem j hj
    have chosen := gates.each _ x.property
    have old := (mem_sdiff.mp hi).1
    constructor
    · exact fun on => Finset.disjoint_left.mp (S.away _ chosen.pool) ((reg x).rail _ on).2
        (mem_union_right _ old)
    · intro e
      have eq := e.trans (reg x).stop
      exact (S.free _ _ chosen.valid).1 (eq ▸ old)
  · intro j hj x hx _ h
    obtain ⟨y,rfl⟩ := mem j hj
    obtain ⟨v,hv,_,e⟩ := (reg y).exterior _ h
    obtain rfl := Sum.inl.inj e
    exact Finset.disjoint_left.mp (S.away _ (gates.each _ y.property).pool) hv
      (mem_union_right _ (mem_sdiff.mp hx).1)
  · have len : jobs.length = uses.length := by
      unfold jobs
      rw [List.length_map,List.length_attach]
    rw [← len]
    apply GateUse.loss_le
    intro j hj
    obtain ⟨x,rfl⟩ := mem j hj
    exact (reg x).short

/-- After at most two new crossings have been resolved, run the selected
immediate parent jobs and continue all the way back to the original links. -/
theorem Trial.exclude_gates (trial : Trial z M cap A pos cs E coords selected p)
    (layout : Splice.Layout z.t.p.length cs)
    (gates : GateList S pos cs uses)
    (cp : Checkpoint S E selected uses p q spent)
    (budget : (z.hi-z.lo) + loss cs + 12*M*cap + spent + uses.length*cap + σ < z.d.length) :
    False := by
  obtain ⟨jobs,cur,small⟩ := gates.jobs trial layout cp
  have gain := trial.gain
  have first := cp.cost
  have le : 6*M*cap ≤ 12*M*cap :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide))
  obtain ⟨w,b,step⟩ := cur.replay (Work.restore _) trial.sites cp.cycle cp.left cp.right
    (by omega)
  exact trial.exclude (by omega) (cp.finish step)

theorem immediate (z : Arms G F X σ a) : Immediate z := by
  intro M cap r A pos cs E coords selected u v p q S uses spent trial layout gates cp
  exact trial.exclude_gates layout gates cp

end LargeTransversals.Upper.Search.Inherit

end

end

section

noncomputable section

/-!
# Recursive order tests on the original track

`Ancestors.realization` first fixes, for each possible exposed root, a
finite set of coordinates containing all possible earlier cut ends. A
test may then choose its own exceptions. The circuit uses actual arcs
and links at the ground level. Resolving the newest jobs first, the
induction discharges one set of at most six markers at a time, allowing
entire earlier recorded ranges to have vanished.

`immediate` also handles a pair of immediate parents chosen outside the
common-slot procedure.
-/

namespace LargeTransversals.Upper.Search.Inherit

open SimpleGraph Splice Finset Restore

variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : Set (Finset V)} {X : Finset V} {σ : ℕ} {a : ArmParams}
    {z : Arms G F X σ a} {M cap j r base : ℕ}
    {A B : Frame z.t} {pos : Fin r → ℕ} {cs ds : List Cut}
    {S : Step z.t z.d.support.toFinset M z.d.length cap A B}
    {E : Finset V} {U : Parents S pos E}
    {T : ℕ → Finset ℕ} {older : Finset Band}
    {u v : V ⊕ ℕ} {p : (Over G).Walk u u} {q : (Over G).Walk v v}
    {spent : ℕ}

/-- The newest resolution preserves every point needed by older levels. -/
theorem AfterAt.previous
    (h : AfterAt base z.t B E (U.bands ∪ older) p q spent) :
    AfterAt base z.t A E older p q spent := by
  refine ⟨h.cycle,h.left,h.right,h.markers,h.retained,?_,?_,?_,h.cost⟩
  · exact fun i hi mem => h.sound i hi (S.region_sub _ mem)
  · exact fun b hb => h.keep b (mem_union_right _ hb)
  · exact fun x mem => h.clear x (S.region_sub _ mem)

/-- Supply all facts visible to the newer layer, including a continuation
that replays precisely the selected histories before calling the older one. -/
theorem Parents.LaysOut.advance (L : U.LaysOut base cs ds)
    (req : Request z.t M z.d.length (j+1) B pos cs E base)
    (stage : Stage z j cap (base+r) A U.parent ds E (sitesFor T U.parent) older p) :
    Stage z (j+1) cap base B pos cs E (sitesFor (S.allSites T) pos) (U.bands ∪ older) p := by
  have six : r ≤ 6 := by have := req.arity; omega
  have add : 6*(j+1)*cap = 6*j*cap + 6*cap := by rw [Nat.mul_succ,Nat.add_mul]
  have charged := L.loss req.roots
  have extra := Nat.mul_le_mul_right cap six
  have gain := stage.gain
  refine ⟨U.select req.roots stage.sites,?_,stage.cycle,stage.left,stage.right,?_,?_,?_,?_,?_,?_,?_⟩
  · exact (card_union_le _ _).trans (by
      have b := U.bands_le
      have c := stage.few
      omega)
  · intro d hd y hy
    exact stage.current d (hd.trans_le (Nat.le_add_right _ _)) y
      ((L.original req.roots req.exposed hd y).mpr hy)
  · intro d hd mem
    obtain ⟨x,hx⟩ := stage.markers _ (hd.trans_le (Nat.le_add_right _ _)) mem
    exact ⟨x,(L.original req.roots req.exposed hd x).mp hx⟩
  · intro x nx hx
    rcases stage.outside _ nx hx with on | ⟨i,hi⟩ | old
    · exact Or.inl on
    · exact Or.inr (Or.inr (U.bounded req.roots i (S.links _ (U.mem req.roots i) hi)))
    · exact Or.inr (Or.inr (S.region_sub _ old))
  · intro i hi old avoid
    exact stage.rails i hi
      (L.keep_of old (fun k => avoid _ (mem_union_left _ (U.mem_bands.mpr ⟨k,rfl⟩))))
      (fun b hb => avoid _ (mem_union_right _ hb))
  · intro i hi ends avoid
    exact stage.sound i hi
      (L.keep_ends ends (fun k => avoid _ (mem_union_left _ (U.mem_bands.mpr ⟨k,rfl⟩))))
      (fun b hb => avoid _ (mem_union_right _ hb))
  · omega
  · intro v q spent bill after
    obtain ⟨jobs,cur,small⟩ := L.pending req stage after
    have twice : 12*(j+1)*cap = 12*j*cap + 12*cap := by rw [Nat.mul_succ,Nat.add_mul]
    have half : 6*j*cap ≤ 12*j*cap := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide))
    have cost := after.cost
    obtain ⟨w,c,replayed⟩ := cur.replay stage.sites after.cycle after.left after.right (by omega)
    exact stage.exclude (by omega) (after.previous.compose replayed (Nat.le_add_right _ _))

/-- Depth induction. The same finite footprint supports all later requests. -/
theorem Tower.stages (h : Tower z M cap j A) : Stages z M cap j A := by
  induction h with
  | ground g => exact g.stages M cap
  | @step j A B pre S ih =>
    obtain ⟨T,bounds,provide⟩ := ih
    refine ⟨S.allSites T,S.allSites_bound bounds,?_⟩
    intro r base pos cs E req
    have hd : 0 < z.d.length := (by decide : 0 < 3).trans_le z.cycle.three_le_length
    obtain ⟨U,ds,L⟩ := S.lift hd req.arity req.roots req.layout req.exposed req.few
      ((Nat.le_add_right _ _).trans req.small) req.narrow
    obtain ⟨older,u,p,stage⟩ := provide (L.earlier req)
    exact ⟨_,_,p,L.advance req stage⟩

theorem Tower.realization (h : Tower z M cap j A) (depth : j ≤ M) :
    Realization z M cap j A :=
  h.stages.realization depth

theorem Ancestors.realization (C : Ancestors z M cap j) :
    Realization z M cap j C.frame :=
  C.tower.realization C.depth

end LargeTransversals.Upper.Search.Inherit

end

end
