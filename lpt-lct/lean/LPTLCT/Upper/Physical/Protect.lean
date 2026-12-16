module

public import LPTLCT.Upper.Physical.Project

@[expose] public section

section

noncomputable section

namespace LargeTransversals.Upper.Physical

open SimpleGraph Finset

/-!
# Protecting a sample by its full donor lines

The terminal labels are vertices of G. Their private paths are the
original lines, still disjoint after trimming at their first visit to
the missed block. The protection cost is measured off D.
-/

variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : Set (Finset V)} {D : Finset V} {m s L b T : ℕ}
    {R : Search.Field G F D m s L} {A : LineFamily R b T} {C : Class A}

namespace Donor

variable (d : Donor C) {q loss σ : ℕ} {U P J : Finset V} {y : V}

/-- Physical support of one eligible donor line. -/
def spoke (y : V) : Finset V := if hy : y ∈ d.W then (d.line y hy).verts else ∅

theorem spoke_eq (hy : y ∈ d.W) : d.spoke y = (d.line y hy).verts := by
  simp [spoke,hy]

theorem spoke_end (hy : y ∈ d.W) : y ∈ d.spoke y := by
  rw [d.spoke_eq hy]
  have last := (C.path _ _ (d.entry _ hy)).y_mem
  rwa [C.endpoint] at last

theorem spoke_conn (hy : y ∈ d.W) : ConnectedOn G (d.spoke y) := by
  rw [d.spoke_eq hy]
  exact walk_connectedOn _

theorem spoke_sub (hy : y ∈ d.W) : d.spoke y ⊆ (R.row d.i).C ∪ {y} := by
  rw [d.spoke_eq hy]
  exact C.via _ _ _

theorem spoke_traces (hy : y ∈ d.W) {v : V} (hv : v ∈ d.spoke y) (inH : v ∈ d.H) :
    v = (d.line y hy).x :=
  d.line_meets y hy ((d.spoke_eq hy).le hv) inH

theorem spoke_disjoint {x y : V} (hx : x ∈ d.W) (hy : y ∈ d.W) (ne : x ≠ y) :
    Disjoint (d.spoke x) (d.spoke y) := by
  rw [d.spoke_eq hx,d.spoke_eq hy]
  exact C.line_disjoint _ _ ne

theorem spoke_gate (hy : y ∈ d.W) {v : V} (hv : v ∈ C.gates) (onLine : v ∈ d.spoke y) :
    v = y := by
  rcases mem_union.mp (d.spoke_sub hy onLine) with h | h
  · exact (disjoint_left.mp (R.external _) (C.sub hv) h).elim
  · exact mem_singleton.mp h

theorem spoke_row (hy : y ∈ d.W) {r : Fin m} (hr : r ∈ d.rows) :
    Disjoint (d.spoke y) ((R.row r).C ∪ (R.row r).J) := by
  apply Finset.disjoint_left.mpr
  intro v hv hb
  rcases mem_union.mp (d.spoke_sub hy hv) with h | h
  · exact disjoint_left.mp (R.cells (d.rows_ne _ hr).1.symm) h hb
  have gate : v ∈ C.gates := (mem_singleton.mp h).symm ▸ d.W_sub hy
  rcases mem_union.mp hb with c | j
  · exact disjoint_left.mp (R.external _) (C.sub gate) c
  · exact disjoint_left.mp (d.clear _ (d.rows_sub hr)) gate j

theorem spoke_meets (hy : y ∈ d.W) : ¬ Disjoint (d.spoke y) d.ear.I := by
  rw [d.spoke_eq hy]
  exact not_disjoint_iff.mpr ⟨_,(d.line y hy).x_mem,d.line_mark y hy⟩

/-- The baseline protected set including D and the reference ear. -/
def Z (U : Finset V) : Finset V := d.H ∪ U.biUnion d.spoke

theorem H_sub_Z (U : Finset V) : d.H ⊆ d.Z U := subset_union_left

theorem spoke_sub_Z (hy : y ∈ U) : d.spoke y ⊆ d.Z U :=
  fun _ hv => mem_union_right _ (mem_biUnion.mpr ⟨y,hy,hv⟩)

theorem sample_sub_Z (sub : U ⊆ d.W) : U ⊆ d.Z U :=
  fun _ hy => d.spoke_sub_Z hy (d.spoke_end (sub hy))

theorem Z_conn (c : ConnectedOn G D) (sub : U ⊆ d.W) : ConnectedOn G (d.Z U) := by
  have base := d.ear.conn c
  have one : d.ear.u ∈ d.H := mem_union_left _ d.ear.hu
  apply ConnectedOn.of_root d.ear.u
  intro v hv
  rcases mem_union.mp hv with h | h
  · obtain ⟨p,hp⟩ := base _ one v h
    exact ⟨p,hp.trans (d.H_sub_Z U)⟩
  obtain ⟨y,hy,vy⟩ := mem_biUnion.mp h
  have ys := sub hy
  have met : ¬ Disjoint d.H (d.spoke y) :=
    fun hd => d.spoke_meets ys (hd.symm.mono_right (d.ear.I_sub.trans subset_union_right))
  obtain ⟨p,hp⟩ := (base.union (d.spoke_conn ys) met)
    _ (mem_union_left _ one) v (mem_union_right _ vy)
  exact ⟨p,hp.trans (union_subset (d.H_sub_Z U) (d.spoke_sub_Z hy))⟩

theorem Z_rows (sub : U ⊆ d.W) {i : Fin m} (hi : i ∈ d.rows) :
    Disjoint ((R.row i).C ∪ (R.row i).J) (d.Z U) := by
  apply disjoint_union_right.mpr
  refine ⟨d.rows_off _ hi,Finset.disjoint_left.mpr ?_⟩
  intro v hb hv
  obtain ⟨y,hy,vy⟩ := mem_biUnion.mp hv
  exact disjoint_left.mp (d.spoke_row (sub hy) hi) vy hb

theorem Z_gates (sub : U ⊆ d.W) : Disjoint (d.gates \ U) (d.Z U) := by
  apply disjoint_union_right.mpr
  refine ⟨d.gates_off.mono_left sdiff_subset,Finset.disjoint_left.mpr ?_⟩
  intro v ht hv
  obtain ⟨h,n⟩ := mem_sdiff.mp ht
  obtain ⟨y,hy,vy⟩ := mem_biUnion.mp hv
  exact n ((d.spoke_gate (sub hy) (d.gates_sub h) vy).symm ▸ hy)

theorem Z_cost (sub : U ⊆ d.W) :
    h F D (d.Z U ∪ d.W) ≤ h F D d.ear.verts + U.card*T + b := by
  have volume : (U.biUnion d.spoke).card ≤ U.card*T := by
    apply card_biUnion_le_card_mul
    intro y hy
    rw [d.spoke_eq (sub hy)]
    exact C.short _ _ _
  have cost : h F D d.H ≤ h F D d.ear.verts := by
    apply τ_mono
    intro Q hq
    exact ⟨hq.1,fun hd => hq.2 (disjoint_union_right.mpr ⟨hq.1.2,hd⟩)⟩
  exact (h_union_le F D _ _).trans (Nat.add_le_add
    ((h_union_le F D _ _).trans (Nat.add_le_add cost ((h_le_card _ _ _).trans volume)))
    ((h_le_card _ _ _).trans d.candidate_bound))

/-- An eligible donor line, oriented from the terminal to I. -/
def intoI (hy : y ∈ d.W) : Link G {y} d.ear.I where
  x := y
  y := (d.line y hy).x
  hx := mem_singleton_self _
  hy := d.line_mark y hy
  p := (d.line y hy).p.reverse.copy (C.endpoint _ _ _) rfl
  isPath := by
    rw [Walk.isPath_def, Walk.support_copy]
    exact (d.line y hy).isPath.reverse.support_nodup
  left _ hx _ := mem_singleton.mp hx
  right := by
    intro v hv m
    rw [Walk.support_copy,Walk.support_reverse,List.mem_reverse] at m
    exact d.line_meets _ hy (Link.mem_verts.mpr m) (mem_union_right _ (d.ear.I_sub hv))

theorem intoI_verts (hy : y ∈ d.W) : (d.intoI hy).verts = d.spoke y := by
  rw [d.spoke_eq hy,Link.verts]
  simp only [intoI,Walk.support_copy,vertices_reverse]
  rfl

/-- Trim private donor lines to the first points of the missed block. -/
def cover (hp : C.Pruned q loss) (conn : ConnectedOn G D)
    (sub : U ⊆ d.W) (member : Deficit G P σ) (block : BlockOff G J P) (dj : D ⊆ J)
    (long : 100*(σ+1) ≤ circumference G J) (safe : Disjoint P d.W)
    (away : Disjoint P (d.Z U)) : (d.receivers hp).Cover d.W U (d.Z U) P J σ := by
  have here := d.ear.interval_in_block block dj
    (away.mono_right (subset_union_right.trans (d.H_sub_Z U)))
  have proj : ∀ y : ↥U, ∃ l : Link G {y.val} J, l.verts ⊆ d.spoke y.val := by
    intro y
    have hy := sub y.property
    exact project_link (d.spoke_conn hy) (d.spoke_end hy)
      (fun h => d.spoke_meets hy (h.mono_right here))
  choose tail ht using proj
  refine ⟨member,block,long,sub,d.sample_sub_Z sub,safe,away,d.Z_conn conn sub,
    fun i hi => d.Z_rows sub (d.receiving_rows hi),?_,tail,
    fun y => (ht y).trans (d.spoke_sub_Z y.property),?_⟩
  · exact (d.Z_gates sub).mono_left (fun _ h => mem_sdiff.mpr
      ⟨d.receiving_gates (mem_sdiff.mp h).1,(mem_sdiff.mp h).2⟩)
  · intro x y ne
    exact (d.spoke_disjoint (sub x.property) (sub y.property)
      (fun eq => ne (Subtype.ext eq))).mono (ht x) (ht y)

end Donor

end LargeTransversals.Upper.Physical

end

end

section

noncomputable section

namespace LargeTransversals.Upper.Physical

open SimpleGraph Finset

/-!
# The cost of the preliminary protection

In the refined estimate charge the short length class rather than
the common upper bound T. This preserves the saving available from
a smaller dyadic scale.
-/

variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : Set (Finset V)} {D : Finset V} {m s L b T : ℕ}
    {R : Search.Field G F D m s L} {A : LineFamily R b T} {C : Class A}

namespace Donor

variable (d : Donor C) {U : Finset V}

theorem spoke_bound {y : V} (hy : y ∈ d.W) :
    (d.spoke y).card ≤ min T (2*C.low-1) := by
  rw [d.spoke_eq hy]
  exact le_min (C.short _ _ _) (Nat.le_sub_one_of_lt (C.band _ _ _).2)

theorem ear_cost : h F D d.H ≤ h F D d.ear.verts := by
  apply τ_mono
  intro Q hq
  exact ⟨hq.1,fun hd => hq.2 (disjoint_union_right.mpr ⟨hq.1.2,hd⟩)⟩

theorem Z_small (sub : U ⊆ d.W) :
    h F D (d.Z U ∪ d.W) ≤ h F D d.ear.verts + U.card * min T (2*C.low-1) + b := by
  have volume : (U.biUnion d.spoke).card ≤ U.card * min T (2*C.low-1) :=
    card_biUnion_le_card_mul _ _ _ fun _ hy => d.spoke_bound (sub hy)
  exact (h_union_le F D _ _).trans (Nat.add_le_add
    ((h_union_le F D _ _).trans (Nat.add_le_add d.ear_cost ((h_le_card _ _ _).trans volume)))
    ((h_le_card _ _ _).trans d.candidate_bound))

theorem protected_cost (sub : U ⊆ d.W) :
    L^5 * h F D (d.Z U ∪ d.W) ≤
      4 * τ F + L^5 * (2*T + U.card * min T (2*C.low-1) + b) := by
  have le := Nat.mul_le_mul_left (L^5) (d.Z_small sub)
  rw [Nat.mul_add,Nat.mul_add] at le ⊢
  exact le.trans ((Nat.add_le_add_right (Nat.add_le_add_right d.cheap _) _).trans_eq (by ring))

end Donor

end LargeTransversals.Upper.Physical

end

end

section

noncomputable section

namespace LargeTransversals.Upper.Physical

open SimpleGraph Finset

/-!
# Transversal costs of the two protected sets

The ordinary protected set contains D, the reference ear, the donor
labels, and all chosen donor lines. The grouped application needs only
one extra set, the union of the group bodies. Every possible terminal
of a group is already among the protected donor labels.
-/

namespace Protect

open Search Rate

variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {ℱ : Set (Finset V)} {D X U : Finset V} {m s k : ℕ} {ξ x p F : ℝ}
    {R : Search.Field G ℱ D m s (logK k)}
    {A : LineFamily R (s/10) (maxLine ξ p k)} {C : Class A}
    {K M N r₀ Δ : ℕ} {plan : Network.Plan}

theorem tenth_small (g : Large ξ k) (lev : Level ξ x p k m s R) :
    10000 * (s/10) ≤ k :=
  (Nat.mul_le_mul (log_large g) (Nat.div_le_self _ _)).trans lev.small

theorem ordinary_cost (gl : Global G ℱ D X ξ x k) (lev : Level ξ x p k m s R)
    (con : Concentrated ξ p k C) (d : Donor C)
    (data : Data ξ p F k K M N r₀ Δ C.low)
    (sample : (d.receivers con.pruned).Sampled d.W U k
      ((k:ℝ)^(-(F+12*η ξ))) (η ξ)) :
    10000 * h ℱ D (d.Z U ∪ d.W) ≤ 8*k := by
  have g := data.large
  have line := maxLine_small g data.lines
  have b := tenth_small g lev
  have total : d.W.card ≤ k := d.candidate_bound.trans (by omega)
  have n : UB k U.card (1 - (F+12*η ξ) + η ξ) :=
    sample.size_power (g.own.1.shrink total).val
  have use := sample_small (T := maxLine ξ p k) data n
  have ear := d.cheap
  rw [gl.tau] at ear
  have cost := remove_weight (log_power g) line ear
  have sum := d.Z_small sample.sub
  omega

theorem group_cost (gl : Global G ℱ D X ξ x k) (lev : Level ξ x p k m s R)
    (d : Donor C) (data : Data ξ p F k K M N r₀ Δ C.low)
    (pack : Network.Package A d.i d.candidate d.S₀ plan)
    (stock : UB k plan.K (1 - f ξ p + δ ξ p - 24*η ξ))
    (cost : UB k plan.M (f ξ p - δ ξ p + 20*η ξ))
    (limit : UB k plan.limit (δ ξ p - (f ξ p - F) + 5*η ξ)) :
    10000 * h ℱ D pack.core ≤ 8*k := by
  have g := data.large
  have line := maxLine_small g data.lines
  have b := tenth_small g lev
  have bill := group_small g data.lines plan stock cost limit
  have cut := (Nat.mul_le_mul_right _ (log_large g)).trans (R.row d.i).small
  have row : 10000 * h ℱ D (R.row d.i).J ≤ τ ℱ :=
    (Nat.mul_le_mul_right _ (log_power g)).trans (R.row d.i).short
  rw [gl.tau] at cut row
  have sum := d.pack_core_cost pack
  rw [Nat.mul_assoc 4] at sum
  omega

theorem missed (gl : Global G ℱ D X ξ x k) {Y : Finset V}
    (small : 2 * h ℱ D Y ≤ k) : ∃ P ∈ ℱ, Disjoint P Y := by
  have together := h_split ℱ ∅ D Y
  rw [empty_union] at together
  have low := gl.cheap
  have big := gl.big
  obtain ⟨P,hp,avoid⟩ := exists_missed_of_h_lt
    (show h ℱ ∅ (D ∪ Y) < τ ℱ by rw [gl.tau]; omega)
  exact ⟨P,hp,(disjoint_union_right.mp avoid).2⟩

end Protect

end LargeTransversals.Upper.Physical

end

end

section

noncomputable section

namespace LargeTransversals.Upper.Physical

open SimpleGraph Finset

/-!
# Simultaneous attachments in a direct sample

Every sampled label has its own donor line. Thus every injective
designation can be realized, with no need to limit multiplicities
within groups.
-/

variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : Set (Finset V)} {D : Finset V} {m s L b T : ℕ}
    {R : Search.Field G F D m s L} {A : LineFamily R b T} {C : Class A}

namespace Donor

variable (d : Donor C) {U : Finset V} {n : ℕ}

theorem spoke_off {y : V} (hy : y ∈ d.W) : Disjoint (d.spoke y) D := by
  apply Finset.disjoint_left.mpr
  intro v hv hd
  have eq := d.spoke_traces hy hv (mem_union_left _ hd)
  exact disjoint_left.mp d.ear.clear (d.line_mark y hy) (eq ▸ hd)

theorem spoke_contact {y : V} (hy : y ∈ d.W) :
    d.spoke y ∩ d.ear.verts ⊆ d.ear.I := by
  intro v hv
  obtain ⟨s,e⟩ := mem_inter.mp hv
  exact (d.spoke_traces hy s (mem_union_right _ e)).symm ▸ d.line_mark y hy

def anchors (sub : U ⊆ d.W) (gate : Fin n → Fin 3 → V)
    (inj : Function.Injective (fun z : Fin n × Fin 3 => gate z.1 z.2))
    (chosen : ∀ i a, gate i a ∈ U) : Anchors d.ear (d.Z U) gate where
  back i a := d.intoI (sub (chosen i a))
  apart := by
    intro x y ne
    rw [d.intoI_verts,d.intoI_verts]
    exact d.spoke_disjoint (sub (chosen _ _)) (sub (chosen _ _)) (inj.ne ne)
  inside := by
    intro i a
    rw [d.intoI_verts]
    exact d.spoke_sub_Z (chosen i a)
  off := by
    intro i a
    rw [d.intoI_verts]
    exact d.spoke_off (sub (chosen i a))
  touch := by
    intro i a
    rw [d.intoI_verts]
    exact d.spoke_contact (sub (chosen i a))

theorem attached (sub : U ⊆ d.W) (n : ℕ) :
    Attached d.ear (d.Z U) U (fun y => {y}) n :=
  fun gate inj chosen _ => ⟨d.anchors sub gate inj chosen⟩

end Donor

end LargeTransversals.Upper.Physical

end

end

section

noncomputable section

namespace LargeTransversals.Upper.Physical

open SimpleGraph Finset

/-!
# The two halves of a reference ear

Each half starts on D, follows a return route in reverse, takes a prefix
of an extended start, and then takes a physical spoke. A pair of halves
for distinct rows and the same terminal meet just at this terminal.
-/

variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : Set (Finset V)} {D : Finset V} {m s L b T : ℕ}
    {R : Search.Field G F D m s L} {A : LineFamily R b T} {C : Class A}

namespace ReturnChoice

variable {i j : Fin m} {u z : V}

abbrev body (R : Search.Field G F D m s L) (i : Fin m) :=
  (R.row i).C ∪ (R.row i).J

theorem base_J (R : Search.Field G F D m s L) (i : Fin m) :
    (R.row i).base ∈ (R.row i).J := List.mem_toFinset.mpr (R.row i).path.start_mem_support

theorem body_disjoint (R : Search.Field G F D m s L) (ne : i ≠ j) :
    Disjoint (body R i) (body R j) := by
  exact disjoint_union_left.mpr ⟨R.cells ne,disjoint_union_right.mpr
    ⟨((disjoint_union_right.mp (R.cells ne.symm)).2).symm,R.starts ne⟩⟩

theorem body_off (R : Search.Field G F D m s L) (i : Fin m) :
    Disjoint (body R i) D :=
  disjoint_union_left.mpr ⟨(disjoint_union_right.mp (R.row i).free).1,(R.row i).away⟩

theorem body_clear (clean : C.ClearStarts) (hi : i ∈ C.rows) :
    Disjoint C.gates (body R i) :=
  disjoint_union_right.mpr ⟨(R.external i).mono_left C.sub,clean i hi⟩

abbrev Back (R : Search.Field G F D m s L) (i : Fin m) := Search.Back R.row i

theorem back_contact (r : Back R i) (hu : u ∈ r.path.verts) (hb : u ∈ body R j) :
    u = (R.row i).base := by
  by_contra ne
  exact disjoint_left.mp (r.clean j) (mem_erase.mpr ⟨ne,hu⟩) hb

theorem back_off (r : Back R i) (ne : i ≠ j) : Disjoint r.path.verts (body R j) := by
  apply Finset.disjoint_left.mpr
  intro v hv hb
  have eq := back_contact r hv hb
  exact disjoint_left.mp (body_disjoint R ne) (mem_union_right _ (base_J R i)) (eq ▸ hb)

theorem on_row (hi : (i,z) ∈ C.entries) :
    (C.path i z hi).x ∈ (R.row i).path.support :=
  List.mem_toFinset.mp ((R.row i).inside (mem_inter.mp (C.path i z hi).hx).1)

def crop (hi : (i,z) ∈ C.entries) :
    G.Walk (R.row i).base (C.path i z hi).x :=
  (R.row i).path.takeUntil _ (on_row hi)

theorem crop_sub (hi : (i,z) ∈ C.entries) :
    (crop hi).support.toFinset ⊆ (R.row i).J :=
  fun _ hv => List.mem_toFinset.mpr
    ((R.row i).path.support_takeUntil_subset_support (on_row hi) (List.mem_toFinset.mp hv))

theorem crop_mem (hi : (i,z) ∈ C.entries) {y : V} (hy : (i,y) ∈ C.entries)
    (le : (R.row i).path.support.idxOf (C.path i y hy).x ≤
      (R.row i).path.support.idxOf (C.path i z hi).x) :
    (C.path i y hy).x ∈ (crop hi).support.toFinset := by
  rw [List.mem_toFinset,crop,Walk.takeUntil_eq_take,Walk.support_copy]
  have h := ((R.row i).path.take ((R.row i).path.support.idxOf (C.path i z hi).x)).getVert_mem_support
    ((R.row i).path.support.idxOf (C.path i y hy).x)
  rwa [Walk.take_getVert,min_eq_right le,Walk.getVert_support_idxOf _ (on_row hy)] at h

theorem last_mark (C : Class A) (h : i ∈ C.rows) :
    ∃ z : V, ∃ hi : (i,z) ∈ C.entries, ∀ y : V, ∀ hy : (i,y) ∈ C.entries,
      (C.path i y hy).x ∈ (crop hi).support.toFinset := by
  let idx : V → ℕ := fun y =>
    if hy : (i,y) ∈ C.entries then (R.row i).path.support.idxOf (C.path i y hy).x else 0
  obtain ⟨w,hw⟩ := Table.mem_rows.mp h
  obtain ⟨z,hz,best⟩ := exists_max_image (C.terms i) idx ⟨w,Table.mem_terms.mpr hw⟩
  have hi := Table.mem_terms.mp hz
  refine ⟨z,hi,fun y hy => crop_mem hi hy ?_⟩
  have le := best y (Table.mem_terms.mpr hy)
  simpa [idx,hi,hy] using le

/-- Exact support, including the two junction vertices of the half. -/
def arm (hi : (i,z) ∈ C.entries) (r : Back R i) : Finset V :=
  r.path.verts ∪ ((crop hi).support.toFinset ∪ (C.path i z hi).verts)

theorem arm_case (hi : (i,z) ∈ C.entries) (r : Back R i) (hu : u ∈ arm hi r) :
    u ∈ r.path.verts ∨ u ∈ body R i ∨ u = z := by
  rcases mem_union.mp hu with h | h
  · exact Or.inl h
  rcases mem_union.mp h with h | h
  · exact Or.inr (Or.inl (mem_union_right _ (crop_sub hi h)))
  rcases mem_union.mp (C.via _ _ hi h) with h | h
  · exact Or.inr (Or.inl (mem_union_left _ h))
  · exact Or.inr (Or.inr (mem_singleton.mp h))

theorem arm_clean (hi : (i,z) ∈ C.entries) (r : Back R i) (clean : C.ClearStarts)
    (member : j ∈ C.rows) (ne : i ≠ j) :
    Disjoint (arm hi r) (body R j) := by
  apply Finset.disjoint_left.mpr
  intro v hv h
  rcases arm_case hi r hv with b | c | eq
  · exact disjoint_left.mp (back_off r ne) b h
  · exact disjoint_left.mp (body_disjoint R ne) c h
  · exact disjoint_left.mp (body_clear clean member) (C.gate_mem hi) (eq ▸ h)

theorem arm_joint (hi : (i,z) ∈ C.entries) (hj : (j,z) ∈ C.entries)
    {r : Back R i} {s' : Back R j} (ne : i ≠ j)
    (dis : Disjoint r.path.verts s'.path.verts)
    (h₁ : u ∈ arm hi r) (h₂ : u ∈ arm hj s') : u = z := by
  rcases arm_case hi r h₁ with b | c | e
  · rcases arm_case hj s' h₂ with b' | c' | e'
    · exact (disjoint_left.mp dis b b').elim
    · exact (disjoint_left.mp (back_off r ne) b c').elim
    · exact e'
  · rcases arm_case hj s' h₂ with b' | c' | e'
    · exact (disjoint_left.mp (back_off s' ne.symm) b' c).elim
    · exact (disjoint_left.mp (body_disjoint R ne) c c').elim
    · exact e'
  · exact e

theorem arm_end (hi : (i,z) ∈ C.entries) (r : Back R i)
    (hu : u ∈ arm hi r) (hd : u ∈ D) : u = r.path.y := by
  rcases arm_case hi r hu with h | h | e
  · exact r.path.right u hd (Link.mem_verts.mp h)
  · exact (disjoint_left.mp (body_off R i) h hd).elim
  · exact (disjoint_left.mp R.miss (C.sub (C.gate_mem hi)) (e ▸ hd)).elim

theorem arm_cost (hi : (i,z) ∈ C.entries) (r : Back R i) :
    L^5 * h F D (arm hi r) ≤ 2*τ F + L^5*T := by
  have b := r.cheap
  have c := (Nat.mul_le_mul_left (L^5) (h_mono F D (crop_sub hi))).trans (R.row i).short
  have d := (h_le_card F D _).trans (C.short _ _ hi)
  have e := (h_union_le F D _ _).trans (Nat.add_le_add_left d
    (h F D (crop hi).support.toFinset))
  have all : h F D (arm hi r) ≤
      h F D r.path.verts + (h F D (crop hi).support.toFinset + T) :=
    (h_union_le F D _ _).trans (Nat.add_le_add_left e _)
  have le := Nat.mul_le_mul_left (L^5) all
  rw [Nat.mul_add,Nat.mul_add] at le
  omega

/-- Realize the half as a path with its two internal joints specified. -/
theorem realize (hi : (i,z) ∈ C.entries) (r : Back R i) (avoids : z ∉ r.path.verts) :
    ∃ (a : G.Walk r.path.y (R.row i).base) (b : G.Walk (C.path i z hi).x z),
      (a.append ((crop hi).append b)).IsPath ∧
      (a.append ((crop hi).append b)).support.toFinset = arm hi r := by
  let a := r.path.p.reverse.copy rfl (mem_singleton.mp r.path.hx)
  let b := (C.path i z hi).p.copy rfl (C.endpoint i z hi)
  have av : a.support.toFinset = r.path.verts := by
    rw [show a = _ from rfl, Walk.support_copy,vertices_reverse]
    rfl
  have bv : b.support.toFinset = (C.path i z hi).verts := by
    rw [show b = _ from rfl, Walk.support_copy]
    rfl
  have pa : a.IsPath := by
    rw [Walk.isPath_def, ← List.nodup_reverse]
    simp only [a,Walk.support_copy,Walk.support_reverse,List.reverse_reverse]
    exact r.path.isPath.support_nodup
  have pb : b.IsPath := by
    simp only [b,Walk.isPath_def,Walk.support_copy]
    exact (C.path i z hi).isPath.support_nodup
  have inner : ((crop hi).append b).IsPath := by
    apply join_path ((R.row i).simple.takeUntil (on_row hi)) pb
    intro v hv hv'
    exact C.only_mark hi (bv ▸ List.mem_toFinset.mpr hv') (crop_sub hi (List.mem_toFinset.mpr hv))
  refine ⟨a,b,join_path pa inner ?_,?_⟩
  · intro v hv hv'
    have h : v ∈ r.path.verts := av ▸ List.mem_toFinset.mpr hv
    apply back_contact (j := i) r h
    rcases (Walk.mem_support_append_iff _ _).mp hv' with hv' | hv'
    · exact mem_union_right _ (crop_sub hi (List.mem_toFinset.mpr hv'))
    · have hvb : v ∈ (C.path i z hi).verts := bv ▸ List.mem_toFinset.mpr hv'
      exact mem_union_left _ (C.in_cell hi hvb (fun eq => avoids (eq ▸ h)))
  · rw [vertices_append,vertices_append,av,bv]
    rfl

end ReturnChoice

end LargeTransversals.Upper.Physical

end

end

section

noncomputable section

namespace LargeTransversals.Upper.Physical

open SimpleGraph Finset

/-!
# Selecting the two return paths

Use the same reservation index on the two sides. Each gate lies on at
most two resulting pairs of paths. Discard the rows that would lose
more than half their surviving gates, then the gates which would lose
more than half their surviving rows. Double counting at each step
bounds how often any fixed gate can be discarded. This keeps enough
full rows even outside the final donor list.
-/

namespace ReturnChoice

variable {α β : Type*} [DecidableEq α] [Fintype β] {L d c : ℕ}

def seen (X : Fin L → Finset α) (y : α) := univ.filter fun a => y ∈ X a

def bad (X : Fin L → Finset α) (S : Finset α) (d : ℕ) :=
  univ.filter fun a => S.card < d * (S ∩ X a).card

def reject (X : Fin L → Finset α) (P : β → Finset α) (a : Fin L) :=
  univ.filter fun y => a ∈ bad X (P y) 2

variable {X Y : Fin L → Finset α} {S : Finset α}

theorem union_bound (y : α) :
    (seen (fun a => X a ∪ Y a) y).card ≤ (seen X y).card + (seen Y y).card := by
  apply le_trans _ (card_union_le _ _)
  apply card_le_card
  intro i hi
  simp only [seen,mem_filter,mem_univ,true_and,mem_union] at hi ⊢
  exact hi

theorem few (dc : 0 < d*c) (bound : ∀ y ∈ S, (seen X y).card ≤ c) :
    (bad X S d).card < d*c := by
  by_contra! many
  let B := bad X S d
  obtain ⟨a,ha⟩ := card_pos.mp (dc.trans_le many)
  have large : B.card * S.card < d * ∑ i ∈ B, (S ∩ X i).card := by
    have same : B.card * S.card = ∑ _i ∈ B, S.card := by simp
    rw [same,mul_sum]
    apply sum_lt_sum
    · exact fun i hi => (mem_filter.mp hi).2.le
    · exact ⟨a,ha,(mem_filter.mp ha).2⟩
  have small : (∑ i ∈ B, (S ∩ X i).card) ≤ S.card * c := by
    calc
      _ ≤ ∑ i, (S ∩ X i).card := sum_le_sum_of_subset (subset_univ _)
      _ = ∑ i, ∑ y ∈ S, if y ∈ X i then 1 else 0 := by
        apply sum_congr rfl
        intro i _
        rw [← sum_filter,filter_mem_eq_inter]
        simp
      _ = ∑ y ∈ S, (seen X y).card := by
        rw [sum_comm]
        apply sum_congr rfl
        intro y _
        rw [← sum_filter]
        simp [seen]
      _ ≤ ∑ _y ∈ S, c := sum_le_sum bound
      _ = _ := by simp
  have up := large.trans_le (Nat.mul_le_mul_left d small)
  rw [Nat.mul_comm S.card,← Nat.mul_assoc] at up
  exact up.not_ge (Nat.mul_le_mul_right _ many)

theorem reject_bound [DecidableEq β] {P : β → Finset α} (y : β)
    (pos : 0 < c) (bound : ∀ z ∈ P y, (seen X z).card ≤ c) :
    (seen (reject X P) y).card ≤ 2*c := by
  have eq : seen (reject X P) y = bad X (P y) 2 := by
    ext i
    simp only [seen,reject,mem_filter,mem_univ,true_and]
  rw [eq]
  exact (few (by omega) bound).le

theorem enough {P : β → Finset α} {a : Fin L} {y : β} (good : y ∉ reject X P a) :
    (P y).card ≤ 2 * (P y \ X a).card := by
  have low : ¬ (P y).card < 2 * (P y ∩ X a).card :=
    fun h => good (mem_filter.mpr ⟨mem_univ _,mem_filter.mpr ⟨mem_univ _,h⟩⟩)
  have eq := card_sdiff_add_card_inter (P y) (X a)
  omega

end ReturnChoice

variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : Set (Finset V)} {D : Finset V} {m s L b T : ℕ}
    {R : Search.Field G F D m s L} {A : LineFamily R b T} {C : Class A}

namespace ReturnChoice

/-- Remaining rows and gates for one index of the two return bundles. -/
structure Plan (C : Class A) (i j : Fin m) (z : V) (X : Finset V) where
  rows : Finset (Fin m)
  gates : Finset V
  W : Finset V
  rows_sub : rows ⊆ C.rows
  rows_ne : ∀ r ∈ rows, r ≠ i ∧ r ≠ j
  gates_sub : gates ⊆ C.gates
  clean : ∀ y ∈ gates, y ≠ z ∧ y ∉ X
  dense : ∀ r ∈ rows, (C.terms r).card ≤ 4 * (C.terms r ∩ gates).card
  degree : ∀ y ∈ W, (C.parents y).card ≤ 4 * (C.parents y ∩ rows).card
  eligible : W ⊆ C.terms i
  available : W ⊆ gates
  many : (C.terms i).card ≤ 2 * W.card

theorem sub_gates (C : Class A) (i : Fin m) : C.terms i ⊆ C.gates :=
  fun _ h => Table.mem_gates.mpr ⟨i,Table.mem_terms.mp h⟩

theorem sub_rows (C : Class A) (y : V) : C.parents y ⊆ C.rows :=
  fun _ h => Table.mem_rows.mpr ⟨y,Table.mem_parents.mp h⟩

theorem clean_choice (C : Class A) {i j : Fin m} {z : V}
    (hi : (i,z) ∈ C.entries) (big : 32 ≤ L)
    (dense : ∀ r ∈ C.rows, 4 ≤ (C.terms r).card)
    (degree : ∀ y ∈ C.gates, 4 ≤ (C.parents y).card)
    (X : Fin L → Finset V) (rare : ∀ y ∈ C.gates, (seen X y).card ≤ 2) :
    ∃ a, z ∉ X a ∧ Nonempty (Plan C i j z (X a)) := by
  let T₁ := fun r => (C.terms r).erase z
  let P₁ := fun y => C.parents y \ {i,j}
  let badRows := reject X T₁
  let badGates := reject badRows P₁
  let lost := fun a => X a ∪ badGates a
  have rz := rare z (Table.mem_gates.mpr ⟨i,hi⟩)
  have rb : ∀ r, (seen badRows r).card ≤ 4 := by
    intro r
    exact reject_bound (c := 2) r (by decide)
      (fun y hy => rare y (sub_gates C r (mem_erase.mp hy).2))
  have rg : ∀ y, (seen badGates y).card ≤ 8 :=
    fun y => reject_bound (c := 4) y (by decide) (fun r _ => rb r)
  have rl : ∀ y ∈ T₁ i, (seen lost y).card ≤ 10 := by
    intro y hy
    exact (union_bound y).trans (Nat.add_le_add
      (rare y (sub_gates C i (mem_erase.mp hy).2)) (rg y))
  have count := few (X := lost) (d := 3) (c := 10) (by decide) rl
  have small : (seen X z ∪ bad lost (T₁ i) 3).card < (univ : Finset (Fin L)).card := by
    have := card_union_le (seen X z) (bad lost (T₁ i) 3)
    rw [card_univ,Fintype.card_fin]
    omega
  obtain ⟨a,_,good⟩ := exists_mem_notMem_of_card_lt_card small
  let rows := (C.rows \ {i,j}) \ badRows a
  let gates := (C.gates.erase z) \ X a
  let W := T₁ i \ lost a
  have rowSub : rows ⊆ C.rows := sdiff_subset.trans sdiff_subset
  have avail : W ⊆ gates := by
    intro y hy
    obtain ⟨ht,hl⟩ := mem_sdiff.mp hy
    obtain ⟨ne,h⟩ := mem_erase.mp ht
    exact mem_sdiff.mpr ⟨mem_erase.mpr ⟨ne,sub_gates C i h⟩,fun hx => hl (mem_union_left _ hx)⟩
  refine ⟨a,fun h => good (mem_union_left _ (mem_filter.mpr ⟨mem_univ _,h⟩)),
    ⟨⟨rows,gates,W,rowSub,?_,sdiff_subset.trans (erase_subset _ _),?_,?_,?_,
      sdiff_subset.trans (erase_subset _ _),avail,?_⟩⟩⟩
  · intro r hr
    have h := (mem_sdiff.mp (mem_sdiff.mp hr).1).2
    simpa only [mem_insert,mem_singleton,not_or] using h
  · intro y hy
    obtain ⟨h,hx⟩ := mem_sdiff.mp hy
    exact ⟨(mem_erase.mp h).1,hx⟩
  · intro r hr
    have hd := dense r (rowSub hr)
    have rem : T₁ r \ X a ⊆ C.terms r ∩ gates := by
      intro y hy
      obtain ⟨ht,hx⟩ := mem_sdiff.mp hy
      obtain ⟨ne,h⟩ := mem_erase.mp ht
      exact mem_inter.mpr ⟨h,mem_sdiff.mpr ⟨mem_erase.mpr ⟨ne,sub_gates C r h⟩,hx⟩⟩
    have low := (enough (X := X) (P := T₁) (mem_sdiff.mp hr).2).trans
      (Nat.mul_le_mul_left 2 (card_le_card rem))
    have er : (C.terms r).card ≤ (T₁ r).card + 1 := by
      by_cases hz : z ∈ C.terms r
      · exact (card_erase_add_one hz).ge
      · rw [show T₁ r = C.terms r from erase_eq_of_notMem hz]
        omega
    omega
  · intro y hy
    have hd := degree y (mem_erase.mp (mem_sdiff.mp (avail hy)).1).2
    have ok : y ∉ badGates a := fun h => (mem_sdiff.mp hy).2 (mem_union_right _ h)
    have rem : P₁ y \ badRows a ⊆ C.parents y ∩ rows := by
      intro r hr
      obtain ⟨ht,hx⟩ := mem_sdiff.mp hr
      obtain ⟨h,ne⟩ := mem_sdiff.mp ht
      exact mem_inter.mpr ⟨h,mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨sub_rows C y h,ne⟩,hx⟩⟩
    have low := (enough ok).trans (Nat.mul_le_mul_left 2 (card_le_card rem))
    have er : (C.parents y).card ≤ (P₁ y).card + ({i,j} : Finset (Fin m)).card :=
      card_le_card_sdiff_add_card
    have pair := card_insert_le i ({j} : Finset (Fin m))
    rw [card_singleton] at pair
    omega
  · have low := dense i (Table.mem_rows.mpr ⟨z,hi⟩)
    have lim : ¬ (T₁ i).card < 3 * (T₁ i ∩ lost a).card :=
      fun h => good (mem_union_right _ (mem_filter.mpr ⟨mem_univ _,h⟩))
    have er : (T₁ i).card + 1 = (C.terms i).card :=
      card_erase_add_one (Table.mem_terms.mpr hi)
    have eq : W.card + (T₁ i ∩ lost a).card = (T₁ i).card := card_sdiff_add_card_inter _ _
    omega

end ReturnChoice

end LargeTransversals.Upper.Physical

end

end

section

noncomputable section

namespace LargeTransversals.Upper.Physical

open SimpleGraph Finset

/-!
# Joining the two halves and certifying the protected regions

All intersections in the resulting ear are checked in the ambient graph,
including the endpoints of return paths.
-/

variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : Set (Finset V)} {D : Finset V} {m s L b T : ℕ}
    {R : Search.Field G F D m s L} {A : LineFamily R b T} {C : Class A}

namespace ReturnChoice

variable {i j : Fin m} {z : V} {r : Back R i} {s' : Back R j}

theorem close (hi : (i,z) ∈ C.entries) (hj : (j,z) ∈ C.entries)
    (ne : i ≠ j) (dis : Disjoint r.path.verts s'.path.verts)
    (avoid : z ∉ r.path.verts ∪ s'.path.verts) :
    ∃ e : Ear G D, e.verts = arm hi r ∪ arm hj s' ∧ e.I = (crop hi).support.toFinset := by
  obtain ⟨a,b,hp,ep⟩ := realize hi r (fun h => avoid (mem_union_left _ h))
  obtain ⟨c,d,hq,eq⟩ := realize hj s' (fun h => avoid (mem_union_right _ h))
  let q := c.append ((crop hj).append d)
  let tail := b.append q.reverse
  have cells : (a.append ((crop hi).append tail)).support.toFinset = arm hi r ∪ arm hj s' := by
    rw [show tail = b.append q.reverse from rfl,Walk.append_assoc (crop hi) b q.reverse,
      Walk.append_assoc a ((crop hi).append b) q.reverse,
      vertices_append,vertices_reverse,ep]
    exact congrArg _ eq
  have out : Exterior D (a.append ((crop hi).append tail)) := by
    constructor
    · rw [show tail = b.append q.reverse from rfl,Walk.append_assoc (crop hi) b q.reverse,
      Walk.append_assoc a ((crop hi).append b) q.reverse]
      apply join_path hp hq.reverse
      intro v hv hv'
      rw [Walk.support_reverse,List.mem_reverse] at hv'
      exact arm_joint hi hj ne dis (ep ▸ List.mem_toFinset.mpr hv)
        (eq ▸ List.mem_toFinset.mpr hv')
    · intro v hv vd
      have mem : v ∈ arm hi r ∪ arm hj s' := cells ▸ List.mem_toFinset.mpr hv
      exact (mem_union.mp mem).imp (fun h => arm_end hi r h vd) (fun h => arm_end hj s' h vd)
  have diff : r.path.y ≠ s'.path.y :=
    fun eq => disjoint_left.mp dis r.path.y_mem (eq.symm ▸ s'.path.y_mem)
  exact ⟨⟨_,_,_,_,r.path.hy,s'.path.hy,diff,a,crop hi,tail,out,
    (R.row i).away.mono_left (crop_sub hi)⟩,cells,rfl⟩

theorem gate_off_arm (clean : C.ClearStarts) (hi : (i,z) ∈ C.entries)
    {y : V} (gate : y ∈ C.gates) (diff : y ≠ z) (away : y ∉ r.path.verts) :
    y ∉ arm hi r := by
  intro h
  rcases arm_case hi r h with b | c | eq
  · exact away b
  · exact disjoint_left.mp (body_clear clean (C.row_mem hi)) gate c
  · exact diff eq

theorem make_donor (clean : C.ClearStarts) (hi : (i,z) ∈ C.entries) (hj : (j,z) ∈ C.entries)
    (ne : i ≠ j) (dis : Disjoint r.path.verts s'.path.verts)
    (avoid : z ∉ r.path.verts ∪ s'.path.verts)
    (plan : Plan C i j z (r.path.verts ∪ s'.path.verts))
    (last : ∀ y : V, ∀ hy : (i,y) ∈ C.entries, (C.path i y hy).x ∈ (crop hi).support.toFinset) :
    ∃ d : Donor C, d.i = i := by
  obtain ⟨e,ear,interval⟩ := close hi hj ne dis avoid
  refine ⟨⟨clean,i,j,z,hi,hj,ne,e,plan.rows,plan.gates,plan.W,plan.rows_sub,plan.rows_ne,
    ?_,plan.gates_sub,?_,plan.dense,plan.degree,plan.eligible,plan.available,plan.many,
    interval.le.trans (crop_sub hi),?_,?_,?_,?_⟩,rfl⟩
  · intro u hu
    obtain ⟨ui,uj⟩ := plan.rows_ne u hu
    have member := plan.rows_sub hu
    rw [ear]
    exact disjoint_union_right.mpr ⟨body_off R u,disjoint_union_right.mpr
      ⟨(arm_clean hi r clean member ui.symm).symm,
        (arm_clean hj s' clean member uj.symm).symm⟩⟩
  · rw [ear]
    apply Finset.disjoint_left.mpr
    intro y hy hm
    obtain ⟨diff,away⟩ := plan.clean y hy
    have gate := plan.gates_sub hy
    rcases mem_union.mp hm with hd | h
    · exact disjoint_left.mp R.miss (C.sub gate) hd
    rcases mem_union.mp h with h | h
    · exact gate_off_arm clean hi gate diff (fun hv => away (mem_union_left _ hv)) h
    · exact gate_off_arm clean hj gate diff (fun hv => away (mem_union_right _ hv)) h
  · intro y _ hy
    exact interval.ge (last y hy)
  · rw [ear]
    exact (subset_union_right.trans subset_union_right).trans subset_union_left
  · rw [ear,interval]
    intro u hu
    obtain ⟨uc,h⟩ := mem_inter.mp hu
    have ub : u ∈ body R i := mem_union_left _ uc
    rcases mem_union.mp h with hd | h
    · exact (disjoint_left.mp (body_off R i) ub hd).elim
    rcases mem_union.mp h with h | h
    · rcases mem_union.mp h with h | h
      · have eq := back_contact r h ub
        exact mem_union_left _ (eq.symm ▸ List.mem_toFinset.mpr (crop hi).start_mem_support)
      · exact h
    · exact (disjoint_left.mp (arm_clean hj s' clean (C.row_mem hi) ne.symm) h ub).elim
  · rw [ear]
    have sum := Nat.mul_le_mul_left (L^5) (h_union_le F D (arm hi r) (arm hj s'))
    rw [Nat.mul_add] at sum
    exact sum.trans ((Nat.add_le_add (arm_cost hi r) (arm_cost hj s')).trans_eq (by ring))

end ReturnChoice

end LargeTransversals.Upper.Physical

end

end

section

noncomputable section

namespace LargeTransversals.Upper.Physical

open SimpleGraph Finset

/-!
# Producing the donor and reference ear

One may prescribe any surviving row as the donor. The last mark of
this row determines the return gate, and the other supplying row is
chosen before the pair of routes back to D.
-/

variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : Set (Finset V)} {D : Finset V} {m s L b T : ℕ}
    {R : Search.Field G F D m s L} {A : LineFamily R b T} {C : Class A}

namespace ReturnChoice

theorem once {i : Fin m} (clean : C.ClearStarts) (mem : i ∈ C.rows)
    (u : Fin L → Back R i)
    (unique : ∀ y ∈ R.pool, y ≠ (R.row i).base →
      ∀ a b, y ∈ (u a).path.verts → y ∈ (u b).path.verts → a = b)
    {y : V} (hy : y ∈ C.gates) :
    (seen (fun a => (u a).path.verts) y).card ≤ 1 := by
  have ne : y ≠ (R.row i).base :=
    fun eq => disjoint_left.mp (clean i mem) hy (eq.symm ▸ base_J R i)
  apply card_le_one.mpr
  intro a ha b hb
  exact unique y (C.sub hy) ne a b (mem_filter.mp ha).2 (mem_filter.mp hb).2

end ReturnChoice

namespace Class

open ReturnChoice

theorem donor_at (C : Class A) (clean : C.ClearStarts) (big : 32 ≤ L)
    (dense : ∀ r ∈ C.rows, 4 ≤ (C.terms r).card)
    (degree : ∀ y ∈ C.gates, 4 ≤ (C.parents y).card)
    (i : Fin m) (mem : i ∈ C.rows) : ∃ d : Donor C, d.i = i := by
  obtain ⟨z,hi,last⟩ := last_mark C mem
  obtain ⟨j,hj,diff⟩ := exists_mem_ne
    ((show 1 < 4 by decide).trans_le (degree z (C.gate_mem hi))) i
  have h' := Table.mem_parents.mp hj
  obtain ⟨u,v,dis,uu,vv⟩ := R.returns i j diff.symm
  let X := fun a => (u a).path.verts ∪ (v a).path.verts
  have rare : ∀ y ∈ C.gates, (seen X y).card ≤ 2 := by
    intro y hy
    exact (union_bound y).trans
      (Nat.add_le_add (once clean mem u uu hy) (once clean (C.row_mem h') v vv hy))
  obtain ⟨a,ok,⟨plan⟩⟩ := clean_choice C (j := j) hi big dense degree X rare
  exact make_donor clean hi h' diff.symm (dis a a) ok plan last

theorem donor (C : Class A) (clean : C.ClearStarts) (big : 32 ≤ L)
    (dense : ∀ r ∈ C.rows, 4 ≤ (C.terms r).card)
    (degree : ∀ y ∈ C.gates, 4 ≤ (C.parents y).card) :
    Nonempty (Donor C) := by
  obtain ⟨⟨i,y⟩,h⟩ := C.nonempty
  obtain ⟨d,_⟩ := C.donor_at clean big dense degree i (C.row_mem h)
  exact ⟨d⟩

theorem donor_of_pruned (C : Class A) {q loss : ℕ} (clean : C.ClearStarts)
    (hp : C.Pruned q loss) (big : 32 ≤ L)
    (dense : 12*loss < b) (degree : 12 < C.degree) : Nonempty (Donor C) := by
  apply C.donor clean big
  · intro r hr
    by_contra! few
    have h := (hp.dense _ hr).trans (Nat.mul_le_mul_left _ (Nat.le_of_lt_succ few))
    omega
  · intro y hy
    have := (hp.columns y hy).1
    omega

end Class

end LargeTransversals.Upper.Physical

end

end

section

noncomputable section

namespace LargeTransversals.Upper.Physical

open SimpleGraph Finset

/-!
# Choosing the missed member after protection

For the grouped construction the same member misses the preliminary
sample and the entire selection of groups. In particular the member
works for every subsequent choice of leaves in those groups.
-/

namespace Protect

open Search Rate

variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {ℱ : Set (Finset V)} {D X U : Finset V} {m s k : ℕ} {ξ x p F : ℝ}
    {R : Search.Field G ℱ D m s (logK k)}
    {A : LineFamily R (s/10) (maxLine ξ p k)} {C : Class A}
    {K M N r₀ Δ : ℕ} {plan : Network.Plan}

theorem ordinary (gl : Global G ℱ D X ξ x k) (lev : Level ξ x p k m s R)
    (con : Concentrated ξ p k C) (d : Donor C)
    (data : Data ξ p F k K M N r₀ Δ C.low)
    (sample : (d.receivers con.pruned).Sampled d.W U k
      ((k:ℝ)^(-(F+12*η ξ))) (η ξ)) :
    ∃ P ∈ ℱ, Disjoint P (d.Z U ∪ d.W) := by
  have cost := ordinary_cost gl lev con d data sample
  exact missed gl (by omega)

/-- A version with spare powers to absorb floors, ceilings and fixed factors. -/
theorem grouped_slack (gl : Global G ℱ D X ξ x k) (lev : Level ξ x p k m s R)
    (con : Concentrated ξ p k C) (d : Donor C)
    (data : Data ξ p F k K M N r₀ Δ C.low)
    (sample : (d.receivers con.pruned).Sampled d.W U k
      ((k:ℝ)^(-(F+12*η ξ))) (η ξ))
    (pack : Network.Package A d.i d.candidate d.S₀ plan)
    (stock : UB k plan.K (1 - f ξ p + δ ξ p - 24*η ξ))
    (cost : UB k plan.M (f ξ p - δ ξ p + 20*η ξ))
    (limit : UB k plan.limit (δ ξ p - (f ξ p - F) + 5*η ξ)) :
    ∃ P ∈ ℱ, Disjoint P (d.Z U ∪ d.W) ∧
      ∀ U' ⊆ pack.leaves, Disjoint P (d.packZ pack U' ∪ pack.leaves) := by
  have base := ordinary_cost gl lev con d data sample
  have extra := group_cost gl lev d data pack stock cost limit
  have unionCost := h_union_le ℱ D (d.Z U ∪ d.W) pack.core
  obtain ⟨P,hp,free⟩ := missed gl (Y := (d.Z U ∪ d.W) ∪ pack.core) (by omega)
  obtain ⟨main,core⟩ := disjoint_union_right.mp free
  refine ⟨P,hp,main,fun U' sub => ?_⟩
  rw [d.packZ_protect pack sub]
  obtain ⟨z,w⟩ := disjoint_union_right.mp main
  exact disjoint_union_right.mpr ⟨disjoint_union_right.mpr
    ⟨z.mono_right (d.H_sub_Z U),core⟩,w.mono_right (d.leaves_sub pack)⟩

theorem grouped (gl : Global G ℱ D X ξ x k) (lev : Level ξ x p k m s R)
    (con : Concentrated ξ p k C) (d : Donor C)
    (data : Data ξ p F k K M N r₀ Δ C.low)
    (sample : (d.receivers con.pruned).Sampled d.W U k
      ((k:ℝ)^(-(F+12*η ξ))) (η ξ))
    (pack : Network.Package A d.i d.candidate d.S₀ plan)
    (stock : UB k plan.K (1 - f ξ p + δ ξ p - 30*η ξ))
    (cost : UB k plan.M (f ξ p - δ ξ p + 15*η ξ))
    (limit : UB k plan.limit (δ ξ p - (f ξ p - F))) :
    ∃ P ∈ ℱ, Disjoint P (d.Z U ∪ d.W) ∧
      ∀ U' ⊆ pack.leaves, Disjoint P (d.packZ pack U' ∪ pack.leaves) := by
  have g := data.large
  exact grouped_slack gl lev con d data sample pack
    (stock.mono g (by linarith only [g.ηpos]))
    (cost.mono g (by linarith only [g.ηpos]))
    (limit.mono g (by linarith only [g.ηpos]))

end Protect

end LargeTransversals.Upper.Physical

end

end
