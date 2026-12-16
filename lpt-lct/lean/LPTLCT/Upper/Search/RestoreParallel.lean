module

public import LPTLCT.Upper.Search.RestoreCables

@[expose] public section

section

/-! # Opening the surviving marker and checking the second history -/

namespace LargeTransversals.Upper.Search.Forbid.Duo

open SimpleGraph Finset Restore Clock

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} {s t v m z a : V}
    {r : G.Walk s t} {T g α β : ℕ} {A B : Window} {M : Mask V}
    {p : G.Walk (r.getVert α) (r.getVert β)}
    (D : Duo r A B M T g α β m v)
    {sites sites' : Finset V} {q : G.Walk z z} {d : G.Walk (r.getVert β) v}
    {q' : G.Walk a a}

theorem second_open (hr : r.IsPath) (fr : Frames r A B M T g α β m p)
    (ans : D.F.Result α A.width D.budget D.cable p sites q)
    (cut : ExactCut q m d) : D.head.F.Open β B.width D.head.budget D.head.c d := by
  obtain ⟨hd,len,sub,edges⟩ := cut
  have off (y : V) (hy : D.head.Off y) : y ∉ d.support := by
    intro mem
    have h := List.mem_toFinset.mpr mem
    rw [sub,mem_erase,List.mem_toFinset] at h
    exact D.head_clear fr ans hy h.2
  refine ⟨hd,?_,?_,Finset.disjoint_left.mpr (fun _ h mem =>
    off _ (Or.inl h) (List.mem_toFinset.mp mem))⟩
  · have b := D.right.length
    have l := ans.length
    have m := D.limit
    have L := fr.long
    omega
  apply D.right.toBounds.free_of D.valid.swap fr.east
  · intro i li ih
    have lt := ih.trans_le D.valid.second.2
    apply (edges _).mpr
    refine ⟨ans.keep _ (fr.second i li ih) ?_,edge_avoids fr.marker_off _⟩
    rintro ⟨j,hj,eq,a,_⟩
    obtain rfl := edge_injective hr lt hj eq
    exact D.left.other D.valid fr.west a ⟨li,ih.le⟩
  · intro i hi
    have body := D.valid.inside (D.right.ordinary _ hi)
    exact (ans.sound i (D.valid.regular _ body).1 (D.ordinary_free hr fr ans i hi)
      (fr.sound _ body)).cut_marker fr.marker_off sub edges
  · exact fun y hy => off y (Or.inr hy)

theorem last_site : D.FirstSite v := by
  by_cases eq : v = r.getVert D.cable.pivot
  · exact Or.inr (Or.inr (Or.inl ⟨_,D.pivot,eq.symm⟩))
  · exact Or.inr (Or.inl ((D.cable.mem_inside _).mpr
      ⟨D.cable.path.fst_mem_support_of_mem_edges D.wire,eq,D.ne.symm⟩))

theorem second_pivot : D.head.F.OnRail β D.head.c.pivot := by
  rcases D.head.ready.source with ⟨hx,_⟩ | ⟨i,ticket⟩
  · exact Or.inl ⟨_,hx,min_le_right _ _,le_max_right _ _⟩
  · exact Or.inr ⟨i,ticket.ready.inRange⟩

theorem second_adjusted (fr : Frames r A B M T g α β m p)
    (ans' : D.head.F.Result β B.width D.head.budget D.head.c d sites' q')
    {y : V} (mem : y ∈ sites') :
    y = m ∨ y ∈ M.critical r ∨ ∃ i, (A.contains i ∨ B.contains i) ∧ r.getVert i = y := by
  have pos (j : ℕ) (h : D.head.F.OnRail β j) :
      r.getVert j ∈ M.critical r ∨
        ∃ i, (A.contains i ∨ B.contains i) ∧ r.getVert i = r.getVert j := by
    rcases D.right.toBounds.onRail D.valid.swap fr.east h with a | b
    · exact Or.inr ⟨j,Or.inr a,rfl⟩
    · exact Or.inl (mem_union_right _ (mem_image_of_mem _ b))
  rcases ans'.touched _ mem with h | ⟨j,hj,rfl⟩ | exterior
  · by_cases terminal : y = v
    · exact terminal.symm ▸ D.first_adjusted fr D.last_site
    by_cases pivot : y = r.getVert D.head.c.pivot
    · exact Or.inr (pivot.symm ▸ pos _ D.second_pivot)
    have inside := (D.head.c.mem_inside _).mpr ⟨h,pivot,terminal⟩
    exact Or.inr (Or.inl (mem_union_left _ (D.right.last inside)))
  · exact Or.inr (pos j hj)
  · exact Or.inr (Or.inl (mem_union_left _ (D.right.exterior _ exterior)))

theorem retained_vertex (fr : Frames r A B M T g α β m p)
    (ans : D.F.Result α A.width D.budget D.cable p sites q)
    (cut : ExactCut q m d)
    (ans' : D.head.F.Result β B.width D.head.budget D.head.c d sites' q')
    {y : V} (mem : y ∈ q'.support) :
    y ∈ p.support ∨ y ∈ M.outside ∨ ∃ i ∈ M.track A B, r.getVert i = y := by
  have rail (i : ℕ) (hi : D.head.F.OnRail β i) : i ∈ M.track A B := by
    rw [Mask.track_swap M A B]
    exact D.right.toBounds.track D.valid.swap fr.east hi
  rcases ans'.support _ mem with old | used | ⟨j,hj,rfl⟩
  · have h := List.mem_toFinset.mpr old
    rw [cut.2.2.1,mem_erase,List.mem_toFinset] at h
    rcases D.first_vertices ans h.2 with h | e | h' | ⟨j,hj,rfl⟩ | h'
    · exact Or.inl h
    · exact Or.inl (e.symm ▸ p.end_mem_support)
    · exact Or.inr (Or.inl ((D.body y h').resolve_left h.1))
    · exact Or.inr (Or.inr ⟨j,D.left.track D.valid fr.west hj,rfl⟩)
    · exact Or.inr (Or.inl (D.left.exterior _ h'))
  · rcases ans'.touched _ used with h | ⟨j,hj,rfl⟩ | exterior
    · by_cases terminal : y = v
      · exact Or.inr (terminal.symm ▸ D.place)
      by_cases pivot : y = r.getVert D.head.c.pivot
      · exact Or.inr (Or.inr ⟨_,rail _ D.second_pivot,pivot.symm⟩)
      have inside := (D.head.c.mem_inside _).mpr ⟨h,pivot,terminal⟩
      exact Or.inr (Or.inl (D.right.last inside))
    · exact Or.inr (Or.inr ⟨_,rail _ hj,rfl⟩)
    · exact Or.inr (Or.inl (D.right.exterior _ exterior))
  · exact Or.inr (Or.inr ⟨_,rail _ hj,rfl⟩)

end LargeTransversals.Upper.Search.Forbid.Duo

end

section

/-! # Simultaneous resolution of both sides of a connection -/

namespace LargeTransversals.Upper.Search.Forbid.Duo

open SimpleGraph Finset Restore Clock

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} {s t v m z a : V}
    {r : G.Walk s t} {T g α β : ℕ} {A B : Window} {M : Mask V}
    {p : G.Walk (r.getVert α) (r.getVert β)}
    (D : Duo r A B M T g α β m v)
    {sites sites' : Finset V} {q : G.Walk z z} {d : G.Walk (r.getVert β) v}
    {q' : G.Walk a a}

theorem combined (fr : Frames r A B M T g α β m p)
    (ans : D.F.Result α A.width D.budget D.cable p sites q)
    (cut : ExactCut q m d)
    (ans' : D.head.F.Result β B.width D.head.budget D.head.c d sites' q') :
    Result r A B M T g α β m p (sites ∪ sites') q' := by
  have sub {y : V} (hy : y ∈ q'.support) := D.retained_vertex fr ans cut ans' hy
  refine ⟨ans'.cycle,?_,?_,?_,?_,?_,?_,fun y hy => sub hy,?_⟩
  · have a := ans.length
    have b := ans'.length
    have l := cut.2.1
    have left := D.limit
    have right := D.right.length
    omega
  · have h := card_union_le sites sites'
    have x := ans.small
    have y := ans'.small
    have left := D.left.early
    have short := D.short
    have right := D.right.early
    have limit := D.right.length
    have last : D.head.c.path.length ≤ D.head.budget := by
      rcases D.head.ready.source with h | ⟨_,h⟩
      · exact h.2
      · exact (Nat.le_add_left _ _).trans h.arrive
    omega
  · intro y hy
    rcases mem_union.mp hy with h | h
    · exact D.first_adjusted fr (D.locate ans h)
    · exact D.second_adjusted fr ans' h
  · intro e he no
    have one := ans.keep e he (fun h => no (D.left.used D.valid fr.west h))
    have clear : m ∉ e := fun h => fr.fresh (Walk.mem_support_of_mem_edges he h)
    exact ans'.keep e ((cut.2.2.2 e).mpr ⟨one,clear⟩)
      (fun h => no (Mask.cuts_swap.mpr (D.right.toBounds.used D.valid.swap fr.east h)))
  · intro hm
    rcases sub hm with h | h | ⟨i,_,eq⟩
    · exact fr.fresh h
    · exact fr.marker_clear h
    · exact fr.marker_off (eq ▸ r.getVert_mem_support i)
  · intro i hi h snd
    rw [mem_union] at h
    exact ans'.sound i hi (fun hs => h (Or.inr hs))
      ((ans.sound i hi (fun hs => h (Or.inl hs)) snd).cut_marker
        fr.marker_off cut.2.2.1 cut.2.2.2)

  · intro y hy off
    rcases ans'.support _ hy with old | seen | ⟨i,_,rfl⟩
    · have mem := List.mem_toFinset.mpr old
      rw [cut.2.2.1,mem_erase,List.mem_toFinset] at mem
      rcases ans.support _ mem.2 with orig | seen | ⟨i,_,rfl⟩
      · exact Or.inl orig
      · exact Or.inr (mem_union_left _ seen)
      · exact (off (r.getVert_mem_support _)).elim
    · exact Or.inr (mem_union_right _ seen)
    · exact (off (r.getVert_mem_support _)).elim

include D in
theorem mark_agrees (fr : Frames r A B M T g α β m p) {keep : V → Bool}
    (land : ∀ i ∈ M.track A B, keep (r.getVert i) = true) :
    p.support.filter (mark (mark keep m) v) = p.support.filter keep := by
  have vm : v ∈ p.support → mark keep m v = true := by
    intro hv
    rcases D.place with h | ⟨i,hi,rfl⟩
    · exact (fr.free _ h hv).elim
    · exact mark_keep (land _ hi) _
  rw [mark_filter _ vm,mark_filter _ (fun h => (fr.fresh h).elim)]

include D in
theorem replay (hr : r.IsPath) (fr : Frames r A B M T g α β m p) {keep : V → Bool}
    (land : ∀ i ∈ M.track A B, keep (r.getVert i) = true) :
    ∃ sites : Finset V, ∀ p' : G.Walk (r.getVert α) (r.getVert β),
      Frames r A B M T g α β m p' → p'.support.filter keep = p.support.filter keep →
      ∃ (z : V) (q : G.Walk z z), Result r A B M T g α β m p' sites q := by
  let read := mark (mark keep m) v
  have visible (i : ℕ) (hi : i ∈ M.track A B) : read (r.getVert i) = true :=
    mark_keep (mark_keep (land i hi) _) _
  have βkeep := visible β (Mask.mem_track.mpr (Or.inr (Or.inl (D.valid.right fr.east))))
  have mkeep : read m = true := mark_keep (mark_self _ _) _
  have vkeep : read v = true := mark_self _ _
  obtain ⟨one,z,word,first⟩ := Restore.File.synchronize r ℕ D.F D.cable p read hr
    (D.left.fits D.valid fr.west) D.entry (D.first_open fr)
    (fun _ h => visible _ (D.left.track D.valid fr.west h))
  obtain ⟨q,ans,eq⟩ := first p (D.first_open fr) rfl
  obtain ⟨a,b⟩ := D.markers fr ans
  obtain ⟨d,cut⟩ : ∃ d : G.Walk (r.getVert β) v, ExactCut q m d :=
    cut_marker_exact ans.cycle D.ne a b
  have op := D.second_open hr fr ans cut
  obtain ⟨two,_,_,second⟩ := Restore.File.synchronize r ℕ D.head.F D.head.c d read hr
    (D.right.toBounds.fits D.valid.swap fr.east) D.head.ready op
    (fun _ h => visible _ (by
      rw [Mask.track_swap M A B]
      exact D.right.toBounds.track D.valid.swap fr.east h))
  refine ⟨one ∪ two,?_⟩
  intro p' fr' same
  have common : p'.support.filter read = p.support.filter read :=
    (D.mark_agrees fr' land).trans (same.trans (D.mark_agrees fr land).symm)
  obtain ⟨q',ans',eq'⟩ := first p' (D.first_open fr') common
  obtain ⟨a',b'⟩ := D.markers fr' ans'
  obtain ⟨d',cut'⟩ : ∃ d' : G.Walk (r.getVert β) v, ExactCut q' m d' :=
    cut_marker_exact ans'.cycle D.ne a' b'
  have eqd := filter_marker_full ans'.cycle ans.cycle (eq'.trans eq.symm) D.ne
    a' b' a b mkeep βkeep vkeep cut' cut
  obtain ⟨q'',answer,_⟩ := second d' (D.second_open hr fr' ans' cut') eqd
  exact ⟨_,q'',D.combined fr' ans' cut' answer⟩

end LargeTransversals.Upper.Search.Forbid.Duo

end

section

/-!
# Simultaneous replay for ordinary two-ended conflicts

For a meeting off the rail we keep the first branch and postpone the
second branch. For a direct delivery there is no first branch: the
temporary connection goes straight to the other history's port.
-/

namespace LargeTransversals.Upper.Search.Forbid

open SimpleGraph Finset Restore Clock

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} {s t : V}
    {r : G.Walk s t} {T g : ℕ} {A B : Window} {M : Mask V}

theorem meet_parallel (hr : r.IsPath) (valid : M.Valid r A B)
    {v : V} (a b : Head r v)
    (left : a.Bounded M A T) (right : b.Bounded M B T)
    (point : v ∈ M.outside) (first : ¬ a.Off v) (second : ¬ b.Off v)
    (apart : Apart a.F b.F a.Off b.Off) : Parallel r A B M T g := by
  intro α β m p keep fr land
  have on : a.F.OnRail α a.c.pivot := by
    rcases a.ready.source with ⟨hx,_⟩ | ⟨i,h⟩
    · exact Or.inl ⟨_,hx,min_le_right _ _,le_max_right _ _⟩
    · exact Or.inr ⟨i,h.ready.inRange⟩
  have diff : r.getVert a.c.pivot ≠ r.getVert β := by
    intro e
    have eq := hr.getVert_injOn a.c.bound ((valid.right fr.east).2.trans valid.second.2) e
    exact left.toBounds.other valid fr.west on (eq.symm ▸ valid.right fr.east)
  have unused : m ∉ a.c.path.support := by
    intro h
    have ne : m ≠ r.getVert a.c.pivot := fun e =>
      fr.marker_off (e.symm ▸ r.getVert_mem_support _)
    have nev : m ≠ v := fun e => fr.marker_clear (e.symm ▸ point)
    exact fr.marker_clear (left.last ((a.c.mem_inside _).mpr ⟨h,ne,nev⟩))
  obtain ⟨d,piv,len,base,wire,inside⟩ :=
    joined_cable a.c (fr.outside _ point) (fr.rail _ (r.getVert_mem_support β))
      fr.marker_off (valid.external _ point) unused diff
  have ready : a.F.Entry d (a.budget + 2) := by
    constructor
    · rcases a.ready.source with ⟨hx,h⟩ | ⟨i,h⟩
      · exact Or.inl ⟨piv.symm ▸ hx,by omega⟩
      · refine Or.inr ⟨i,?_⟩
        rw [len,piv]
        have pay := h.arrive
        exact ⟨by omega,by omega,h.tagged,h.ready⟩
    · intro i y hy ne
      rw [piv] at ne
      apply Finset.disjoint_left.mpr
      intro z hz hs
      rcases inside _ hz with rfl | rfl | h
      · exact fr.marker_clear (left.exterior _ ⟨i,y,hy,hs⟩)
      · exact first (Or.inr ⟨i,y,hy,hs⟩)
      · exact Finset.disjoint_left.mp (a.ready.separate i y hy ne) h hs
  have short : a.c.path.length ≤ a.budget := by
    rcases a.ready.source with ⟨_,h⟩ | ⟨_,h⟩
    · exact h
    · exact (Nat.le_add_left _ _).trans h.arrive
  have bound := left.length
  have off (y : V) (hy : b.Off y) : ¬ Interior a.F y ∧ y ∉ d.inside := by
    refine ⟨fun h => apart.2 _ (Or.inr h) hy,?_⟩
    intro h
    rcases inside _ h with rfl | rfl | j
    · exact fr.marker_clear (hy.elim (fun h => right.last h) (right.exterior _))
    · exact second hy
    · exact apart.2 _ (Or.inl j) hy
  let D : Duo r A B M T g α β m v :=
    { F := a.F
      head := b
      cable := d
      budget := a.budget + 2
      valid := valid
      left := left.toBounds
      right := right
      entry := ready
      short := by omega
      limit := by omega
      base := base
      wire := wire
      ne := fun e => valid.external _ point (e ▸ r.getVert_mem_support _)
      place := Or.inl point
      body := fun y h => (inside _ h).imp_right (fun k =>
        k.elim (fun e => e.symm ▸ point) (fun z => left.last z))
      apart := left.toBounds.independent valid fr.west fr.east right.toBounds apart
      off := off }
  exact D.replay hr fr land

/-- The bare pivot is resolved first, so the result reads the two
intervals in the opposite order to the direct delivery. -/
theorem direct_parallel (hr : r.IsPath) (valid : M.Valid r A B)
    {x : ℕ} (a : Head r (r.getVert x)) (b : Pivot r x)
    (left : a.Bounded M A T) (right : b.Bounded M B T g)
    (apart : Apart a.F b.F a.Off (Interior b.F)) : Parallel r B A M T g := by
  intro α β m p keep fr land
  have on : b.F.OnRail α x := by
    rcases b.source with hx | ⟨i,h⟩
    · exact Or.inl ⟨_,hx,min_le_right _ _,le_max_right _ _⟩
    · exact Or.inr ⟨i,h.ready.inRange⟩
  have diff : r.getVert x ≠ r.getVert β := by
    intro e
    have eq := hr.getVert_injOn b.bound ((valid.left fr.east).2.trans valid.first.2) e
    exact right.toBounds.other valid.swap fr.west on (eq.symm ▸ valid.left fr.east)
  obtain ⟨d,piv,len,base,wire,inside⟩ :=
    bare_cable b.bound (fr.rail _ (r.getVert_mem_support x))
      (fr.rail _ (r.getVert_mem_support β)) fr.marker_off diff
  have cost : ∃ t ≤ T + g + 3, b.F.Entry d t := by
    have sep : ∀ i y hy, d.pivot ≠ (b.F.link i y hy).pivot →
        Disjoint d.inside (b.F.link i y hy).inside := by
      intro i y hy _
      apply Finset.disjoint_left.mpr
      intro z hz hs
      obtain rfl := inside _ hz
      exact fr.marker_clear (right.exterior _ ⟨i,y,hy,hs⟩)
    by_cases start : x ∈ b.F.start
    · exact ⟨2,by omega,Or.inl ⟨piv.symm ▸ start,len.le⟩,sep⟩
    obtain ⟨i,h⟩ := b.source.resolve_left start
    have cap := right.length start
    refine ⟨b.F.book.send x + 2,by omega,Or.inr ⟨i,?_⟩,sep⟩
    rw [len,piv]
    exact ⟨by omega,le_rfl,h.tagged,h.ready⟩
  obtain ⟨charge,le,ready⟩ := cost
  have off (y : V) (hy : a.Off y) : ¬ Interior b.F y ∧ y ∉ d.inside := by
    refine ⟨apart.2 _ hy,?_⟩
    intro h
    obtain rfl := inside _ h
    exact fr.marker_clear (hy.elim (fun h => left.last h) (left.exterior _))
  let D : Duo r B A M T g α β m (r.getVert x) :=
    { F := b.F
      head := a
      cable := d
      budget := charge
      valid := valid.swap
      left := right.toBounds
      right := left
      entry := ready
      short := by omega
      limit := le
      base := base
      wire := wire
      ne := diff.symm
      place := Or.inr ⟨_,right.toBounds.track valid.swap fr.west on,rfl⟩
      body := fun y h => Or.inl (inside y h)
      apart := fun i hi hj => left.toBounds.independent valid fr.east fr.west
        right.toBounds apart i hj hi
      off := off }
  exact D.replay hr fr land

end LargeTransversals.Upper.Search.Forbid

end
