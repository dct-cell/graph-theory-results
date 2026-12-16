module

public import LPTLCT.Upper.Physical.DonorReceivers

@[expose] public section

section

noncomputable section

/-!
# From the row's line indices to actual terminal vertices

The body of each group already omits all terminal vertices. Only the
sample U of the selected terminals is inserted in the protected set.
-/

namespace LargeTransversals.Upper.Physical

open SimpleGraph Finset

variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : Set (Finset V)} {D : Finset V} {m s L b T : ℕ}
    {R : Search.Field G F D m s L} {A : LineFamily R b T} {C : Class A}
    {p : Network.Plan} {B B' : Finset (Fin b)} {y : V}

namespace Network.Package

variable {i : Fin m} {eligible : Finset (Fin b)} {S₀ : Finset V}
  (pack : Package A i eligible S₀ p)

def core : Finset V := pack.groups.biUnion pack.body
def leaves : Finset V := pack.W.image (A.terminal i)
def groupLeaves (_pack : Package A i eligible S₀ p) (B : Finset (Fin b)) : Finset V :=
  B.image (A.terminal i)
def grp (y : V) : Finset V :=
  (pack.groups.filter fun B => y ∈ pack.groupLeaves B).biUnion pack.groupLeaves

theorem leaves_card : pack.leaves.card = p.K := by
  rw [leaves,card_image_of_injective _ (A.terminal_inj i),pack.count]

theorem body_sub (hB : B ∈ pack.groups) : pack.body B ⊆ pack.core :=
  fun _ hv => mem_biUnion.mpr ⟨B,hB,hv⟩

theorem core_sub : pack.core ⊆ (R.row i).C \ S₀ :=
  biUnion_subset.mpr pack.inside

theorem indices_sub (hB : B ∈ pack.groups) : B ⊆ pack.W := by
  rw [← pack.cover]
  exact fun _ hv => mem_biUnion.mpr ⟨B,hB,hv⟩

theorem groupLeaves_sub (hB : B ∈ pack.groups) : pack.groupLeaves B ⊆ pack.leaves :=
  image_mono (A.terminal i) (pack.indices_sub hB)

theorem groupLeaves_card (B : Finset (Fin b)) : (pack.groupLeaves B).card = B.card :=
  card_image_of_injective _ (A.terminal_inj i)

theorem group_of_leaf (hy : y ∈ pack.leaves) :
    ∃ B ∈ pack.groups, y ∈ pack.groupLeaves B := by
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
  rw [← pack.cover] at hj
  obtain ⟨B,hB,hj⟩ := mem_biUnion.mp hj
  exact ⟨B,hB,mem_image.mpr ⟨j,hj,rfl⟩⟩

theorem group_unique (hB : B ∈ pack.groups) (hB' : B' ∈ pack.groups)
    (hy : y ∈ pack.groupLeaves B) (hy' : y ∈ pack.groupLeaves B') : B = B' := by
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
  obtain ⟨k,hk,e⟩ := mem_image.mp hy'
  have eq : k = j := A.terminal_inj i e
  by_contra ne
  exact Finset.disjoint_left.mp (pack.separate hB hB' ne) hj (eq ▸ hk)

theorem grp_eq (hB : B ∈ pack.groups) (hy : y ∈ pack.groupLeaves B) :
    pack.grp y = pack.groupLeaves B := by
  apply Subset.antisymm
  · intro z hz
    obtain ⟨B',hB',hz⟩ := mem_biUnion.mp hz
    obtain ⟨mem,hy'⟩ := mem_filter.mp hB'
    exact pack.group_unique mem hB hy' hy ▸ hz
  · exact fun _ hz => mem_biUnion.mpr ⟨B,mem_filter.mpr ⟨hB,hy⟩,hz⟩

theorem grp_bound (hy : y ∈ pack.leaves) : (pack.grp y).card ≤ p.limit := by
  obtain ⟨B,hB,hy⟩ := pack.group_of_leaf hy
  rw [pack.grp_eq hB hy,pack.groupLeaves_card]
  exact pack.small _ hB

end Network.Package

namespace Donor

variable (d : Donor C) (pack : Network.Package A d.i d.candidate d.S₀ p)

/-- The protected graph includes the cycle, the ear, the terminal-free
bodies of all groups, and exactly the selected terminal leaves. -/
def packZ (U : Finset V) : Finset V := d.H ∪ pack.core ∪ U

theorem body_marks (hB : B ∈ pack.groups) :
    pack.body B ∩ (R.row d.i).A ⊆ d.ear.I :=
  (pack.starts B hB).trans d.marks_sub

theorem core_meets : pack.core ∩ d.H ⊆ d.ear.I := d.region_off pack.core_sub

theorem leaves_sub : pack.leaves ⊆ d.W := by
  intro y hy
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
  exact d.mem_candidate.mp (pack.sub hj)

end Donor

end LargeTransversals.Upper.Physical

end

end

section

noncomputable section

/-!
# Paying for the protected set before choosing the missed member

The bodies are charged after the cut and issuing interval have been
excluded. Unselected terminals are protected as well, so the bound
holds uniformly in the choice of the later sample.
-/

namespace LargeTransversals.Upper.Physical.Donor

open SimpleGraph Finset

variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : Set (Finset V)} {D U : Finset V} {m s L b T : ℕ}
    {R : Search.Field G F D m s L} {A : LineFamily R b T} {C : Class A}
    {p : Network.Plan} (d : Donor C) (pack : Network.Package A d.i d.candidate d.S₀ p)

theorem pack_core_cost :
    h F D pack.core ≤ h F D (R.row d.i).cut + h F D (R.row d.i).J +
      T + b + 4*p.M*(p.K + p.limit) := by
  have split := h_delete F D ((R.row d.i).cut ∪ (R.row d.i).J) pack.core
  rw [← union_assoc] at split
  have localCost : h F (D ∪ (R.row d.i).cut ∪ (R.row d.i).J) pack.core ≤
      d.S₀.card + b + 4*p.M*(p.K + p.limit) := pack.cost
  have := h_union_le F D (R.row d.i).cut (R.row d.i).J
  have := d.return_short
  omega

theorem packZ_protect (sample : U ⊆ pack.leaves) :
    d.packZ pack U ∪ pack.leaves = d.H ∪ pack.core ∪ pack.leaves := by
  rw [packZ,union_assoc (d.H ∪ pack.core),union_eq_right.mpr sample]

theorem packZ_cost (sample : U ⊆ pack.leaves) :
    h F D (d.packZ pack U ∪ pack.leaves) ≤ h F D d.ear.verts +
      h F D (R.row d.i).cut + h F D (R.row d.i).J +
      T + b + 4*p.M*(p.K + p.limit) + p.K := by
  have self : h F D D = 0 := by
    apply Nat.eq_zero_of_not_pos
    intro pos
    obtain ⟨_,_,dis,hit⟩ := exists_touching_of_pos pos
    exact hit dis
  have first : h F D d.H ≤ h F D d.ear.verts := by
    simpa only [self,zero_add] using h_union_le F D D d.ear.verts
  have middle := d.pack_core_cost pack
  have last := h_le_card F D pack.leaves
  rw [pack.leaves_card] at last
  rw [d.packZ_protect pack sample]
  have := h_union_le F D d.H pack.core
  have := h_union_le F D (d.H ∪ pack.core) pack.leaves
  omega

end LargeTransversals.Upper.Physical.Donor

end

end

section

/-!
# First contact with a maximal missed block

A connected private segment which has two disjoint paths to the block
in the missed graph must meet the block. Trimming a path on the segment
at first contact then gives one private projection.
-/

namespace LargeTransversals.Upper.Physical

open SimpleGraph Finset

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V}
  {Y J P Q H A : Finset V} {x : V}

theorem project_link (conn : ConnectedOn G Y) (hx : x ∈ Y)
    (meet : ¬Disjoint Y J) : ∃ l : Link G {x} J, l.verts ⊆ Y := by
  obtain ⟨z,hz,hj⟩ := not_disjoint_iff.mp meet
  obtain ⟨p,hp⟩ := conn _ hx _ hz
  exact inner_link (mem_singleton_self x) hj p hp

/-- Join two disjoint connections by a path in the set of their starts.
The resulting path between their ends stays inside the named support. -/
theorem project_bridge (conn : ConnectedOn G Q) (left right : Link G Q A)
    (sep : Disjoint left.verts right.verts) (sub : Q ⊆ H)
    (lsub : left.verts ⊆ H) (rsub : right.verts ⊆ H) :
    ∃ p : G.Walk left.y right.y, p.IsPath ∧ p.support.toFinset ⊆ H ∧
      left.x ∈ p.support.toFinset := by
  obtain ⟨q,hq,inside⟩ := conn.path left.hx right.hx
  have h₁ : (left.p.reverse.append q).IsPath := by
    apply join_path left.isPath.reverse hq
    intro v h₁ h₂
    rw [Walk.support_reverse,List.mem_reverse] at h₁
    exact left.left _ (inside (List.mem_toFinset.mpr h₂)) h₁
  have h₂ : ((left.p.reverse.append q).append right.p).IsPath := by
    apply join_path h₁ right.isPath
    intro v ha hb
    rcases (Walk.mem_support_append_iff _ _).mp ha with ha | ha
    · rw [Walk.support_reverse,List.mem_reverse] at ha
      exact (Finset.disjoint_left.mp sep (Link.mem_verts.mpr ha) (Link.mem_verts.mpr hb)).elim
    · exact right.left _ (inside (List.mem_toFinset.mpr ha)) hb
  refine ⟨_,h₂,?_⟩
  rw [vertices_append,vertices_append,vertices_reverse]
  exact ⟨union_subset (union_subset lsub (inside.trans sub)) rsub,
    mem_union_left _ (mem_union_left _ left.x_mem)⟩

/-- Only two of the three channels supplied by a nonsingleton service
are needed for projection. -/
theorem project_meets {r : ℕ} (block : BlockOff G J P)
    (conn : ConnectedOn G Q) (sub : Q ⊆ H) (free : Disjoint P H) (endpoints : A ⊆ J)
    (within : Network.Within G Q A H r) (size : 2 ≤ r) : ¬Disjoint Q J := by
  obtain ⟨M,good⟩ := within
  have subM (i : Fin r) : (M.link i).verts ⊆ H :=
    fun _ h => good (Linkage.mem_verts.mpr ⟨i,h⟩)
  let i : Fin r := ⟨0,by omega⟩
  let j : Fin r := ⟨1,by omega⟩
  have ne : i ≠ j := by intro h; have := congrArg Fin.val h; simp [i,j] at this
  obtain ⟨p,hp,hv,hit⟩ := project_bridge conn _ _ (M.disjoint ne) sub (subM i) (subM j)
  have all := block.contains_path (endpoints (M.link i).hy) (endpoints (M.link j).hy)
    hp (free.symm.mono_left hv)
  exact not_disjoint_iff.mpr ⟨_,(M.link i).hx,all hit⟩

end LargeTransversals.Upper.Physical

end

section

noncomputable section

/-!
# Private projections from the selected leaves

Projection uses just one private piece of each original donor line.
Although the internal connections in a service may overlap across
different choices of labels, the projections are disjoint all at once.
-/

namespace LargeTransversals.Upper.Physical

open SimpleGraph Finset

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V}
  {A E H P J : Finset V} {b : ℕ}

namespace Network

theorem Channel.project {l : Link G A E} (ch : Channel l H) (block : BlockOff G J P)
    (safe : Disjoint P H) (starts : A ∩ H ⊆ J) :
    ∃ t : Link G {l.y} J, t.verts ⊆ insert l.y H ∧ t.verts ⊆ l.verts := by
  obtain ⟨a,b,_,hab,hb,inside,within⟩ := ch
  have last : b ≤ l.p.length-1 := by omega
  have meet := project_meets block (walkSpan_conn l.p hab hb.le)
    ((walkSpan_mono l.p le_rfl last).trans inside) safe starts within (by decide)
  have ay := hab.trans last
  have eq : walkSpan l.p a l.p.length =
      insert l.y (walkSpan l.p a (l.p.length-1)) := by
    have e := walkSpan_step l.p ay
    rw [Nat.sub_add_cancel (by omega : 1 ≤ l.p.length), l.p.getVert_length] at e
    exact e
  have conn := walkSpan_conn l.p (hab.trans hb.le) le_rfl
  have hy : l.y ∈ walkSpan l.p a l.p.length := by rw [eq]; exact mem_insert_self _ _
  obtain ⟨t,ht⟩ := project_link conn hy
    (show ¬Disjoint (walkSpan l.p a l.p.length) J from
      fun dis => meet (dis.mono_left (walkSpan_mono l.p le_rfl hb.le)))
  refine ⟨t,ht.trans ?_,ht.trans (walkSpan_subset _ _ _)⟩
  rw [eq]
  exact insert_subset_insert _ inside

theorem Service.project {lines : Linkage G A E b} {labels : Finset (Fin b)}
    (serve : Service lines labels H) (block : BlockOff G J P)
    (safe : Disjoint P H) (starts : A ∩ H ⊆ J) (j : Fin b) (hj : j ∈ labels)
    (at_start : (lines.link j).x ∈ J) :
    ∃ t : Link G {(lines.link j).y} J,
      t.verts ⊆ insert (lines.link j).y H ∧ t.verts ⊆ (lines.link j).verts := by
  rcases serve.kind with ⟨_,direct⟩ | channels
  · let l := lines.link j
    have meet : ¬Disjoint l.verts J := not_disjoint_iff.mpr ⟨_,l.x_mem,at_start⟩
    obtain ⟨t,ht⟩ := project_link (walk_connectedOn l.p) l.y_mem meet
    refine ⟨t,ht.trans ?_,ht⟩
    exact fun v hv => mem_insert.mpr (or_iff_not_imp_left.mpr
      fun hne => direct j hj (mem_erase.mpr ⟨hne,hv⟩))
  · exact (channels j hj).project block safe starts

end Network

variable [Fintype V] {F : Set (Finset V)} {D U : Finset V} {m s L T : ℕ}
    {R : Search.Field G F D m s L} {A₀ : LineFamily R b T} {C : Class A₀}
    {p : Network.Plan}

namespace Donor

variable (d : Donor C) (pack : Network.Package A₀ d.i d.candidate d.S₀ p)

/-- A projection can be chosen inside the corresponding indexed line. -/
theorem project_leaf (block : BlockOff G J P) (inJ : d.ear.I ⊆ J)
    (safe : Disjoint P pack.core) {y : V} (hy : y ∈ pack.leaves) :
    ∃ t : Link G {y} J, t.verts ⊆ insert y pack.core ∧
      ∃ j : Fin b, A₀.terminal d.i j = y ∧ t.verts ⊆ (A₀.path d.i j).verts := by
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
  have start := inJ (d.candidate_mark j (pack.sub hj))
  rw [← pack.cover] at hj
  obtain ⟨B,hB,hj⟩ := mem_biUnion.mp hj
  have starts : (R.row d.i).A ∩ pack.body B ⊆ J := by
    rw [inter_comm]
    exact (d.body_marks pack hB).trans inJ
  obtain ⟨t,inside,line⟩ := (pack.serves B hB).project block
    (safe.mono_right (pack.body_sub hB)) starts j hj start
  exact ⟨t,inside.trans (insert_subset_insert _ (pack.body_sub hB)),j,rfl,line⟩

/-- The projections from distinct selected leaves use distinct original
lines and hence have disjoint supports, even at their block endpoints. -/
theorem project_tails (sample : U ⊆ pack.leaves) (block : BlockOff G J P)
    (dj : D ⊆ J) (safe : Disjoint P (d.packZ pack U)) :
    ∃ tail : ∀ y : ↥U, Link G {y.val} J,
      (∀ y, (tail y).verts ⊆ d.packZ pack U) ∧
      Pairwise fun y z => Disjoint (tail y).verts (tail z).verts := by
  obtain ⟨base,core⟩ := disjoint_union_right.mp (disjoint_union_right.mp safe).1
  have inJ := d.ear.interval_in_block block dj (disjoint_union_right.mp base).2
  choose tail via lines using fun y : ↥U => d.project_leaf pack block inJ core (sample y.property)
  refine ⟨tail,?_,?_⟩
  · intro y
    exact (via y).trans (insert_subset (mem_union_right _ y.property)
      (subset_union_right.trans subset_union_left))
  · intro y z ne
    obtain ⟨j,hj,subj⟩ := lines y
    obtain ⟨k,hk,subk⟩ := lines z
    have diff : j ≠ k := fun e => ne (Subtype.ext
      (hj.symm.trans ((congrArg (A₀.terminal d.i) e).trans hk)))
    exact Disjoint.mono subj subk ((A₀.lines d.i).disjoint diff)

end Donor

end LargeTransversals.Upper.Physical

end

end

section

noncomputable section

/-!
# Placement of the protected network

Every terminal-free body is connected to the donor interval, including
the bodies from which no leaves were sampled. The protected set uses
only those bodies, the sampled leaves, the original cycle and its ear.
-/

namespace LargeTransversals.Upper.Physical

open SimpleGraph Finset

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} {b : ℕ}

/-- A singleton call to the service cannot use other leaves. -/
theorem Network.Service.one_link {A E H : Finset V} {lines : Linkage G A E b}
    {labels : Finset (Fin b)} (serve : Network.Service lines labels H)
    (j : Fin b) (hj : j ∈ labels) :
    ∃ l : Link G {(lines.link j).y} (A ∩ H), l.verts ⊆ insert (lines.link j).y H := by
  have one := serve.three {j} (singleton_subset_iff.mpr hj) (by simp)
  simp only [image_singleton,union_singleton,card_singleton] at one
  obtain ⟨M,sub⟩ := one
  exact ⟨M.link 0,fun _ hv => sub (Linkage.mem_verts.mpr ⟨0,hv⟩)⟩

variable [Fintype V] {F : Set (Finset V)} {D U : Finset V} {m s L T : ℕ}
    {R : Search.Field G F D m s L} {A : LineFamily R b T} {C : Class A}
    {p : Network.Plan} {B : Finset (Fin b)} {q loss : ℕ}

namespace Donor

variable (d : Donor C) (pack : Network.Package A d.i d.candidate d.S₀ p)

theorem starts_in_H (hB : B ∈ pack.groups) :
    (R.row d.i).A ∩ pack.body B ⊆ d.H := by
  rw [inter_comm]
  exact (d.body_marks pack hB).trans (d.ear.I_sub.trans subset_union_right)

theorem body_touches (hB : B ∈ pack.groups) : ¬Disjoint d.H (pack.body B) := by
  obtain ⟨j,hj⟩ := (pack.serves B hB).live
  obtain ⟨l,_⟩ := (pack.serves B hB).one_link j hj
  exact not_disjoint_iff.mpr ⟨_,d.starts_in_H pack hB l.hy,(mem_inter.mp l.hy).2⟩

theorem packZ_connected (conn : ConnectedOn G D) (sample : U ⊆ pack.leaves) :
    ConnectedOn G (d.packZ pack U) := by
  have base := d.ear.conn conn
  have root : d.ear.u ∈ d.H := mem_union_left _ d.ear.hu
  have sub : d.H ⊆ d.packZ pack U := subset_union_left.trans subset_union_left
  have core : pack.core ⊆ d.packZ pack U := subset_union_right.trans subset_union_left
  have attached {Y : Finset V} {v : V} (inside : Y ⊆ d.packZ pack U)
      (c : ConnectedOn G Y) (touch : ¬Disjoint d.H Y) (hv : v ∈ Y) :
      ∃ w : G.Walk d.ear.u v, w.support.toFinset ⊆ d.packZ pack U := by
    obtain ⟨w,hw⟩ := base.union c touch _ (mem_union_left _ root) _ (mem_union_right _ hv)
    exact ⟨w,hw.trans (union_subset sub inside)⟩
  apply ConnectedOn.of_root d.ear.u
  intro v hv
  rcases mem_union.mp hv with e | hu
  · rcases mem_union.mp e with hh | hc
    · obtain ⟨w,hw⟩ := base _ root _ hh
      exact ⟨w,hw.trans sub⟩
    · obtain ⟨B,hB,hv⟩ := mem_biUnion.mp hc
      exact attached ((pack.body_sub hB).trans core) (pack.serves B hB).connected
        (d.body_touches pack hB) hv
  · obtain ⟨j,hj,rfl⟩ := mem_image.mp (sample hu)
    rw [← pack.cover] at hj
    obtain ⟨B,hB,hj⟩ := mem_biUnion.mp hj
    obtain ⟨l,hl⟩ := (pack.serves B hB).one_link j hj
    have inside := hl.trans (insert_subset (mem_union_right (d.H ∪ pack.core) hu)
      ((pack.body_sub hB).trans core))
    have touch : ¬Disjoint d.H l.verts :=
      not_disjoint_iff.mpr ⟨_,d.starts_in_H pack hB l.hy,l.y_mem⟩
    have eq : l.x = A.terminal d.i j := mem_singleton.mp l.hx
    have sees : A.terminal d.i j ∈ l.verts := by rw [← eq]; exact l.x_mem
    exact attached inside (walk_connectedOn l.p) touch sees

theorem packZ_rows (hp : C.Pruned q loss) (sample : U ⊆ pack.leaves) :
    ∀ i ∈ Table.rows (d.receivers hp).E,
      Disjoint ((R.row i).C ∪ (R.row i).J) (d.packZ pack U) := by
  intro i hi
  have ne := (d.rec_row_ne hp hi).1
  have ok := d.rows_sub (d.receiving_rows hi)
  have col := sample.trans ((d.leaves_sub pack).trans d.W_sub)
  have inC := pack.core_sub.trans sdiff_subset
  exact disjoint_union_right.mpr ⟨disjoint_union_right.mpr
    ⟨(d.receivers hp).rows i hi, (R.cells ne.symm).symm.mono_right inC⟩,
    (disjoint_union_right.mpr ⟨(R.external i).mono_left (col.trans C.sub),
      (d.clear i ok).mono_left col⟩).symm⟩

theorem packZ_gates (hp : C.Pruned q loss) (U : Finset V) :
    Disjoint (Table.gates (d.receivers hp).E \ U) (d.packZ pack U) := by
  have inside := pack.core_sub.trans sdiff_subset
  have external := (R.external d.i).mono_left ((d.rec_gate_sub hp).trans C.sub)
  exact disjoint_union_right.mpr ⟨disjoint_union_right.mpr
    ⟨(d.receivers hp).gates.mono_left sdiff_subset,
      (external.mono_right inside).mono_left sdiff_subset⟩,
    Finset.disjoint_left.mpr fun _ hv => (mem_sdiff.mp hv).2⟩

end Donor

end LargeTransversals.Upper.Physical

end

end

section

noncomputable section

/-!
# Grouped terminal cover for the collector

The sample and its protected set are chosen before the missed member.
A maximal missed block containing the seed then supplies the target for
all projections, including the trivial ones from leaves already inside it.
-/

namespace LargeTransversals.Upper.Physical.Donor

open SimpleGraph Finset

variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : Set (Finset V)} {D U P J : Finset V} {m s L b T σ q loss : ℕ}
    {R : Search.Field G F D m s L} {A : LineFamily R b T} {C : Class A}
    {p : Network.Plan} (d : Donor C) (pack : Network.Package A d.i d.candidate d.S₀ p)

def packCover (hp : C.Pruned q loss) (conn : ConnectedOn G D) (sample : U ⊆ pack.leaves)
    (member : Deficit G P σ) (block : BlockOff G J P)
    (long : 100*(σ+1) ≤ circumference G J) (dj : D ⊆ J)
    (safe : Disjoint P pack.leaves) (away : Disjoint P (d.packZ pack U)) :
    (d.receivers hp).Cover pack.leaves U (d.packZ pack U) P J σ :=
  let paths := d.project_tails pack sample block dj away
  { member := member
    block := block
    long := long
    sample := sample
    inside_sample := subset_union_right
    safe := safe
    away := away
    connected := d.packZ_connected pack conn sample
    rows := d.packZ_rows pack hp sample
    gates := d.packZ_gates pack hp U
    tail := Classical.choose paths
    inside := (Classical.choose_spec paths).1
    separate := (Classical.choose_spec paths).2 }

theorem packMany (hp : C.Pruned q loss) : (d.receivers hp).Many pack.leaves :=
  d.many_subset hp (d.leaves_sub pack)

end LargeTransversals.Upper.Physical.Donor

namespace LargeTransversals.Upper.Physical.Network.Package

open SimpleGraph Finset

variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : Set (Finset V)} {D U S₀ : Finset V} {m s L b T : ℕ}
    {R : Search.Field G F D m s L} {A : LineFamily R b T}
    {p : Plan} {i : Fin m} {eligible : Finset (Fin b)}
    (pack : Package A i eligible S₀ p)

theorem grp_self (sample : U ⊆ pack.leaves) : ∀ y ∈ U, y ∈ pack.grp y := by
  intro y hy
  obtain ⟨B,hB,h⟩ := pack.group_of_leaf (sample hy)
  rwa [pack.grp_eq hB h]

theorem grp_classify (sample : U ⊆ pack.leaves) :
    ∀ y ∈ U, ∀ z ∈ U, z ∈ pack.grp y → pack.grp y = pack.grp z := by
  intro y hy z _ hz
  obtain ⟨B,hB,h⟩ := pack.group_of_leaf (sample hy)
  rw [pack.grp_eq hB h] at hz ⊢
  exact (pack.grp_eq hB hz).symm

theorem grp_sizes (sample : U ⊆ pack.leaves) :
    ∀ y ∈ U, (pack.grp y).card ≤ p.limit := fun _ hy => pack.grp_bound (sample hy)

end LargeTransversals.Upper.Physical.Network.Package

end

end
