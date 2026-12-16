module

public import LPTLCT.Upper.Search.BackVolume
public import LPTLCT.Upper.Search.RamseyScene
public import Mathlib.Combinatorics.Hall.Finite

@[expose] public section

section

/-! # Stability at the next generation of gates -/

namespace LargeTransversals.Upper.Search

open SimpleGraph Finset

variable {V ι : Type*} [DecidableEq V] [Fintype V]
    {G : SimpleGraph V} {F : Set (Finset V)} {X : Finset V}
    {σ L c r : ℕ} {a : ArmParams}
    {z : Arms G F X σ a} {wall : Finset V} {b : ι → V}

private theorem erased_span (t : Track G z.P σ) {i j : ℕ}
    (ord : i < j) (bound : j ≤ t.p.length) :
    (t.span i j).erase (t.p.getVert i) = t.span (i+1) j := by
  ext v
  rw [mem_erase,t.mem_span_iff bound,t.mem_span_iff bound]
  constructor
  · rintro ⟨ne,hv,lo,hi⟩
    have diff : i ≠ t.idx v := by
      intro e
      rw [e,t.getVert_idx hv] at ne
      exact ne rfl
    exact ⟨hv,by omega,hi⟩
  · rintro ⟨hv,lo,hi⟩
    refine ⟨?_,hv,by omega,hi⟩
    intro eq
    rw [eq,t.idx_getVert (ord.le.trans bound)] at lo
    omega

/-- One short arm with a clear interval up to the preceding gate. -/
private theorem make_low_arm (fit : a.Fits (τ F) (Fintype.card V) σ)
    (int : Intersecting F) (conn : ∀ A ∈ F, ConnectedOn G A)
    (t : Track G z.P σ) (net : FanNet z wall L c b) (pos : 1 ≤ L)
    (cost : 2*c + r ≤ a.w) {i j : ι} (hi : b i ∈ z.P) (hj : b j ∈ z.P)
    (before : t.idx (b j) + 4*z.d.length ≤ t.idx (b i))
    (openGap : Disjoint (t.span (t.idx (b j)) (t.idx (b i))) wall)
    (low : h F z.d.support.toFinset
      (t.span (t.idx (b i)-z.d.length/a.scale) (t.idx (b i)-1)) < r) :
    ∃ A : LowArm z wall c,
      A.p.support.toFinset = t.span (t.idx (b i)-z.d.length/a.scale-1) (t.idx (b i)) ∧
      a.w.choose 2 ≤ (A.ball a.w).card := by
  obtain ⟨u⟩ := net.fork pos i
  obtain ⟨v⟩ := net.fork pos j
  let w := z.d.length/a.scale
  let g := t.idx (b i)-w-1
  have hi' := t.idx_le hi
  have cap : w ≤ z.d.length := Nat.div_le_self _ _
  have size := z.cycle.three_le_length
  have steps : 40 ≤ w := by
    have := fit.scale
    exact (Nat.le_div_iff_mul_le (by omega : 0 < a.scale)).mpr (fit.large.trans z.toAnchored.length)
  have lo : t.idx (b j) < g := by unfold g; omega
  have up : g < t.idx (b i) := by unfold g; omega
  have eq : g+1 = t.idx (b i)-w := by unfold g; omega
  obtain ⟨p,hp,span,len⟩ := t.slice up.le hi' rfl (t.getVert_idx hi)
  have clear : Disjoint p.reverse.support.toFinset wall := by
    rw [vertices_reverse,span]
    exact Disjoint.mono_left (walkSpan_mono _ lo.le le_rfl) openGap
  have away : Disjoint p.reverse.support.toFinset z.d.support.toFinset := by
    rw [vertices_reverse,span]
    exact Disjoint.mono_left (t.span_subset _ _) z.miss.symm
  have drop : p.reverse.support.toFinset.erase (t.p.getVert g) = t.span (g+1) (t.idx (b i)) := by
    rw [vertices_reverse,span,erased_span t up hi']
  have short : 2*c + h F z.d.support.toFinset
      (p.reverse.support.toFinset.erase (t.p.getVert g)) ≤ a.w := by
    rw [drop,eq]
    have add : t.span (t.idx (b i)-w) (t.idx (b i)) =
        insert (t.p.getVert (t.idx (b i))) (t.span (t.idx (b i)-w) (t.idx (b i)-1)) := by
      have extend := walkSpan_step t.p (show t.idx (b i)-w ≤ t.idx (b i)-1 by omega)
      rw [Nat.sub_add_cancel (show 1 ≤ t.idx (b i) by omega)] at extend
      exact extend
    rw [add]
    exact (Nat.add_le_add_left (h_insert_le _ _ _ _) _).trans
      ((Nat.add_le_add_left low _).trans cost)
  have diff : b i ≠ t.p.getVert g := by
    intro e
    exact up.ne ((t.idx_getVert (up.le.trans hi')).symm.trans (congrArg t.idx e).symm)
  have long : w ≤ p.reverse.length := by
    rw [Walk.length_reverse,len]
    unfold g
    omega
  let A : LowArm z wall c :=
    ⟨_,_,u,p.reverse,hp.reverse,diff,long,away,clear,short⟩
  have support : A.p.support.toFinset = t.span g (t.idx (b i)) :=
    (vertices_reverse p).trans span
  refine ⟨A,support,A.volume fit int conn v.l ?_ ?_⟩
  · change b j ∉ p.reverse.support.toFinset.erase (t.p.getVert g)
    rw [drop,t.mem_span_iff hi']
    rintro ⟨_,bad,_⟩
    omega
  · obtain ⟨q,_,sq,_⟩ := t.slice lo.le (up.le.trans hi') (t.getVert_idx hj) rfl
    refine not_separator_iff.mpr ⟨_,mem_singleton_self _,_,mem_singleton_self _,q.reverse,?_⟩
    change Disjoint q.reverse.support.toFinset
      (z.d.support.toFinset ∪ (u.core ∪ p.reverse.support.toFinset.erase (t.p.getVert g)))
    rw [vertices_reverse,sq,drop]
    have dg : Disjoint (t.span (t.idx (b j)) g) z.d.support.toFinset :=
      Disjoint.mono_left (t.span_subset _ _) z.miss.symm
    have wg : Disjoint (t.span (t.idx (b j)) g) wall :=
      Disjoint.mono_left (walkSpan_mono _ le_rfl up.le) openGap
    refine disjoint_union_right.mpr ⟨dg,disjoint_union_right.mpr ⟨?_,
      t.span_disjoint _ (Nat.lt_succ_self _) hi'⟩⟩
    refine Finset.disjoint_left.mpr ?_
    intro x hx hc
    have e := u.off wg dg hc hx
    subst x
    exact up.not_ge ((t.mem_span_iff (up.le.trans hi')).mp hx).2.2

/-- Apart from fewer than `a.bad` exceptions, every candidate has cost
at least r on the short interval immediately to its left, excluding
the gate itself.  The preceding reference may be outside U. -/
theorem FanNet.few_low (fit : a.Fits (τ F) (Fintype.card V) σ)
    (int : Intersecting F) (conn : ∀ A ∈ F, ConnectedOn G A)
    (t : Track G z.P σ) (net : FanNet z wall L c b) (pos : 1 ≤ L)
    (cost : 2*c + r ≤ a.w) (onP : ∀ i, b i ∈ z.P) (U : Finset ι)
    (spaced : ∀ i ∈ U, ∀ j ∈ U, i ≠ j → 4*z.d.length ≤ Nat.dist (t.idx (b i)) (t.idx (b j)))
    (prev : ∀ i ∈ U, ∃ j, t.idx (b j)+4*z.d.length ≤ t.idx (b i) ∧
      Disjoint (t.span (t.idx (b j)) (t.idx (b i))) wall) :
    (U.filter fun i => h F z.d.support.toFinset
      (t.span (t.idx (b i)-z.d.length/a.scale) (t.idx (b i)-1)) < r).card < a.bad := by
  classical
  let B := U.filter fun i => h F z.d.support.toFinset
    (t.span (t.idx (b i)-z.d.length/a.scale) (t.idx (b i)-1)) < r
  have mem (i : ↥B) : i.val ∈ U := (mem_filter.mp i.property).1
  choose j before free using fun i : ↥B => prev _ (mem i)
  choose A support big using fun i : ↥B =>
    make_low_arm fit int conn t net pos cost (onP i.val) (onP (j i))
      (before i) (free i) (mem_filter.mp i.property).2
  change B.card < a.bad
  rw [← Fintype.card_coe]
  refine LowArm.count fit A ?_ big
  intro i k ne
  have sep := spaced _ (mem i) _ (mem k) (fun e => ne (Subtype.ext e))
  have size := z.cycle.three_le_length
  have width := Nat.div_le_self z.d.length a.scale
  rw [support,support]
  rcases le_total (t.idx (b i.val)) (t.idx (b k.val)) with h | h
  · rw [Nat.dist_eq_sub_of_le h] at sep
    exact t.span_disjoint _ (by omega) (t.idx_le (onP _))
  · rw [Nat.dist_comm,Nat.dist_eq_sub_of_le h] at sep
    exact (t.span_disjoint _ (by omega) (t.idx_le (onP _))).symm

end LargeTransversals.Upper.Search

end

section

/-! # Building physical routes one generation later

Only a single path is needed from each sampled parent.  A simultaneous
request of at most 2L return paths, with repetition at the new gates,
reduces to a request without repetition among the former parents.
-/

namespace LargeTransversals.Upper.Search

open SimpleGraph Finset

variable {V ι : Type*} [DecidableEq V] [Fintype V]
    {G : SimpleGraph V} {F : Set (Finset V)} {X D : Finset V}
    {σ L c T m s Δ budget : ℕ} {a : ArmParams}
    {z : Arms G F X σ a} {wall wall' : Finset V}

/-- Hall's condition here follows by looking at a single member of any
nonempty collection of requests. -/
theorem distinct_parents {n : ℕ} (sets : Fin n → Finset (Fin m))
    (size : ∀ i, n ≤ (sets i).card) :
    ∃ f : Fin n → Fin m, Function.Injective f ∧ ∀ i, f i ∈ sets i := by
  apply (all_card_le_biUnion_card_iff_existsInjective' sets).mp
  intro S
  rcases S.eq_empty_or_nonempty with e | ⟨i,hi⟩
  · rw [e,card_empty]
    exact Nat.zero_le _
  have le := card_le_univ S
  rw [Fintype.card_fin] at le
  exact le.trans ((size i).trans (card_le_card (subset_biUnion_of_mem sets hi)))

private theorem disjoint_regions (R : Field G F D m s L) {i j : Fin m} (ne : i ≠ j) :
    Disjoint ((R.row i).C ∪ (R.row i).J) ((R.row j).C ∪ (R.row j).J) :=
  disjoint_union_left.mpr ⟨R.cells ne, disjoint_union_right.mpr
    ⟨(disjoint_union_right.mp (R.cells ne.symm)).2.symm,R.starts ne⟩⟩

/-- A route of an earlier generation cannot meet the wrong new region. -/
private theorem off_foreign (R : Field G F z.d.support.toFinset m s L)
    {i j : Fin m} (ne : i ≠ j)
    (r : BackRoute z wall c (R.row i).base)
    (free : Disjoint wall ((R.row j).C ∪ (R.row j).J)) :
    Disjoint r.path.verts ((R.row j).C ∪ (R.row j).J) := by
  refine Finset.disjoint_left.mpr ?_
  intro v hv hj
  rcases r.disposition v hv with h | h | h
  · subst v
    exact disjoint_left.mp (disjoint_regions R ne) (mem_union_right _ (R.row i).base_mem) hj
  · exact disjoint_left.mp free h hj
  · exact disjoint_left.mp (R.row j).disjoint_D hj h

private theorem one_step (R : Field G F z.d.support.toFinset m s L)
    (B : Bucket R Δ T) {i : Fin m} {y : V}
    (gate : y ∈ B.gates) (par : i ∈ B.parents y)
    (r : BackRoute z wall c (R.row i).base)
    (extend : wall ⊆ wall')
    (cover : (R.row i).C ∪ (R.row i).J ⊆ wall')
    (start : h F z.d.support.toFinset (R.row i).J ≤ budget) :
    ∃ u : BackRoute z wall' (c + budget + T) y,
      u.path.verts ⊆ insert y (((R.row i).C ∪ (R.row i).J) ∪ r.path.verts) := by
  let l := B.path y gate i par
  let H := r.path.verts ∪ (R.row i).J ∪ l.verts
  have hbase : (R.row i).base ∈ (R.row i).J := (R.row i).base_mem
  have hstart : l.x ∈ (R.row i).J := (R.row i).inside (mem_inter.mp l.hx).1
  have connect : ConnectedOn G H :=
    ((walk_connectedOn r.path.p).union (walk_connectedOn (R.row i).path)
      (not_disjoint_iff.mpr ⟨_,r.mem,hbase⟩)).union (walk_connectedOn l.p)
        (not_disjoint_iff.mpr ⟨_,mem_union_right _ hstart,l.x_mem⟩)
  have hy : y ∈ l.verts := by
    have eq : l.y = y := B.endpoint y gate i par
    exact eq ▸ l.y_mem
  obtain ⟨p,hp⟩ := connect y (mem_union_right _ hy) r.path.y
    (mem_union_left _ (mem_union_left _ r.path.y_mem))
  obtain ⟨q,hq⟩ := inner_link (mem_singleton_self _) r.path.hy p hp
  have sub : H ⊆ insert y (((R.row i).C ∪ (R.row i).J) ∪ r.path.verts) := by
    intro v hv
    rcases mem_union.mp hv with h | h
    · rcases mem_union.mp h with h | h
      · exact mem_insert_of_mem (mem_union_right _ h)
      · exact mem_insert_of_mem (mem_union_left _ (mem_union_right _ h))
    rcases mem_union.mp (B.via y gate i par h) with h | h
    · exact mem_insert_of_mem (mem_union_left _ (mem_union_left _ h))
    · exact mem_insert.mpr (Or.inl (mem_singleton.mp h))
  have use : q.verts ⊆ insert y (((R.row i).C ∪ (R.row i).J) ∪ r.path.verts) := hq.trans sub
  refine ⟨⟨q,?_,?_,?_⟩,use⟩
  · rcases mem_insert.mp (use q.y_mem) with e | h
    · exact (disjoint_left.mp R.miss (B.sub gate) (e ▸ q.hy)).elim
    rcases mem_union.mp h with h | h
    · exact (disjoint_left.mp (R.row i).disjoint_D h q.hy).elim
    exact r.meet_D h q.hy
  · refine (h_mono F _ hq).trans ((h_union_le F _ _ _).trans (Nat.add_le_add ?_ ?_))
    · exact (h_union_le F _ _ _).trans (Nat.add_le_add r.price start)
    · exact (h_le_card F _ l.verts).trans (B.short y gate i par)
  · intro v hv ne hd
    rcases mem_union.mp ((mem_insert.mp (use hv)).resolve_left ne) with h | h
    · exact cover h
    rcases r.disposition v h with e | h | h
    · exact cover (mem_union_right _ (e.symm ▸ hbase))
    · exact extend h
    · exact (hd h).elim

/-- The iteration step for the return-path invariant.  The previous
wall may already have been reduced to the initial sampled links. -/
theorem BackNet.advance (R : Field G F z.d.support.toFinset m s L)
    (B : Bucket R Δ T) (sample : Finset (Fin m)) (b : ι → V)
    (net : BackNet z wall L c (fun i : ↥sample => (R.row i.val).base))
    (extend : wall ⊆ wall')
    (free : ∀ i ∈ sample, Disjoint wall ((R.row i).C ∪ (R.row i).J))
    (cover : ∀ i ∈ sample, (R.row i).C ∪ (R.row i).J ⊆ wall')
    (start : ∀ i ∈ sample, h F z.d.support.toFinset (R.row i).J ≤ budget)
    (gate : ∀ i, b i ∈ B.gates)
    (outside : ∀ i, b i ∉ wall')
    (many : ∀ i, 2*L ≤ (B.parents (b i) ∩ sample).card) :
    FanNet z wall' L (c + budget + T) b := by
  intro n hn f
  obtain ⟨p,inj,hp⟩ := distinct_parents (fun j => B.parents (b (f j)) ∩ sample)
    (fun j => hn.trans (many (f j)))
  have par (j : Fin n) : p j ∈ B.parents (b (f j)) := (mem_inter.mp (hp j)).1
  have chosen (j : Fin n) : p j ∈ sample := (mem_inter.mp (hp j)).2
  let g (j : Fin n) : ↥sample := ⟨p j,chosen j⟩
  have ig : Function.Injective g := fun _ _ h => inj (congrArg Subtype.val h)
  obtain ⟨r,sep⟩ := net n hn g ig
  choose u use using fun j => one_step R B (gate (f j)) (par j) (r j) extend
    (cover _ (chosen j)) (start _ (chosen j))
  let A (j : Fin n) := (R.row (p j)).C ∪ (R.row (p j)).J
  have apart : Pairwise (fun i j => Disjoint (A i ∪ (r i).path.verts)
      (A j ∪ (r j).path.verts)) := by
    intro i j ne
    have diff : p i ≠ p j := fun h => ne (inj h)
    exact disjoint_union_left.mpr
      ⟨disjoint_union_right.mpr ⟨disjoint_regions R diff,
        (off_foreign R diff.symm (r j) (free _ (chosen i))).symm⟩,
        disjoint_union_right.mpr ⟨off_foreign R diff (r i) (free _ (chosen j)),sep ne⟩⟩
  have excluded (i j : Fin n) : b (f i) ∉ A j ∪ (r j).path.verts := by
    intro hv
    rcases mem_union.mp hv with h | h
    · exact outside _ (cover _ (chosen j) h)
    rcases (r j).disposition _ h with e | h | h
    · change b (f i) = (R.row (p j)).base at e
      exact outside _ (cover _ (chosen j) (mem_union_right _
        (e.symm ▸ (R.row (p j)).base_mem)))
    · exact outside _ (extend h)
    · exact disjoint_left.mp R.miss (B.sub (gate _)) h
  refine ⟨u,fun i j ne v hi hj => ?_⟩
  rcases mem_insert.mp (use i hi) with ei | mi <;>
    rcases mem_insert.mp (use j hj) with ej | mj
  · exact ⟨ei,ej⟩
  · exact (excluded i j (ei ▸ mj)).elim
  · exact (excluded j i (ej ▸ mi)).elim
  · exact (disjoint_left.mp (apart ne) mi mj).elim

end LargeTransversals.Upper.Search

end

section

/-! # Applying the physical iteration step at track coordinates -/

namespace LargeTransversals.Upper.Search

open SimpleGraph Finset

variable {V : Type*} [DecidableEq V] [Fintype V]
    {G : SimpleGraph V} {F : Set (Finset V)} {X : Finset V}
    {σ L c r T m s Δ budget : ℕ} {a : ArmParams}
    {z : Arms G F X σ a} {wall wall' : Finset V}

/-- Return paths at a set of track coordinates. -/
abbrev GateFans (z : Arms G F X σ a) (wall : Finset V) (L c : ℕ)
    (t : Track G z.P σ) (Y : Finset ℕ) : Prop :=
  FanNet z wall L c (fun i : ↥Y => t.p.getVert i.val)

variable {t : Track G z.P σ} {Y U : Finset ℕ}

theorem GateFans.restrict (net : GateFans z wall L c t Y) (sub : U ⊆ Y) :
    GateFans z wall L c t U :=
  FanNet.reindex net (fun i : ↥U => ⟨i.val,sub i.property⟩)

/-- Only candidates U are tested, but reference gates may be drawn from
the whole separated set Y.  The resulting set is in ordinary track
coordinates, with exact additive control of the loss. -/
theorem GateFans.select (fit : a.Fits (τ F) (Fintype.card V) σ)
    (int : Intersecting F) (conn : ∀ A ∈ F, ConnectedOn G A)
    (net : GateFans z wall L c t Y) (pos : 1 ≤ L)
    (cost : 2*c + r ≤ a.w) (range : ∀ i ∈ Y, i ≤ t.p.length) (sub : U ⊆ Y)
    (spaced : ∀ i ∈ U, ∀ j ∈ U, i ≠ j → 4*z.d.length ≤ Nat.dist i j)
    (prev : ∀ i ∈ U, ∃ j ∈ Y, j+4*z.d.length ≤ i ∧ Disjoint (t.span j i) wall) :
    ∃ good ⊆ U, U.card < good.card + a.bad ∧ GateFans z wall L c t good ∧
      ∀ i ∈ good, r ≤ h F z.d.support.toFinset
        (t.span (i-z.d.length/a.scale) (i-1)) := by
  let S := univ.filter fun j : ↥Y => j.val ∈ U
  let b := fun i : ↥Y => t.p.getVert i.val
  have idx (i : ↥Y) : t.idx (b i) = i.val := t.idx_getVert (range _ i.property)
  have sep : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → 4*z.d.length ≤ Nat.dist (t.idx (b i)) (t.idx (b j)) := by
    intro i hi j hj ne
    rw [idx,idx]
    exact spaced _ (mem_filter.mp hi).2 _ (mem_filter.mp hj).2 (fun h => ne (Subtype.ext h))
  have ref : ∀ i ∈ S, ∃ j : ↥Y, t.idx (b j)+4*z.d.length ≤ t.idx (b i) ∧
      Disjoint (t.span (t.idx (b j)) (t.idx (b i))) wall := by
    intro i hi
    obtain ⟨j,hj,room,free⟩ := prev _ (mem_filter.mp hi).2
    refine ⟨⟨j,hj⟩,?_⟩
    rw [idx,idx]
    exact ⟨room,free⟩
  let low := S.filter fun i => h F z.d.support.toFinset
    (t.span (t.idx (b i)-z.d.length/a.scale) (t.idx (b i)-1)) < r
  have count : low.card < a.bad :=
    FanNet.few_low fit int conn t net pos cost (fun i => t.mem i.val) S sep ref
  let bad := low.image Subtype.val
  have inside : bad ⊆ U := by
    intro i hi
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
    exact (mem_filter.mp (mem_filter.mp hj).1).2
  refine ⟨U \ bad,sdiff_subset,?_,net.restrict (sdiff_subset.trans sub),?_⟩
  · rw [card_sdiff_of_subset inside]
    have bound : bad.card < a.bad := card_image_le.trans_lt count
    omega
  · intro i hi
    obtain ⟨hi,keep⟩ := mem_sdiff.mp hi
    by_contra! small
    let j : ↥Y := ⟨i,sub hi⟩
    apply keep
    refine mem_image.mpr ⟨j,mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,hi⟩,?_⟩,rfl⟩
    rw [idx]
    exact small

/-- The complete physical step from a dispersed bucket to costly gates.
The prior wall may have been thinned to the initially sampled links. -/
theorem BackNet.next_gates (fit : a.Fits (τ F) (Fintype.card V) σ)
    (int : Intersecting F) (conn : ∀ A ∈ F, ConnectedOn G A)
    (R : Field G F z.d.support.toFinset m s L) (B : Bucket R Δ T)
    (sample : Finset (Fin m)) (t : Track G z.P σ) (Y U : Finset ℕ)
    (net : BackNet z wall L c (fun i : ↥sample => (R.row i.val).base))
    (extend : wall ⊆ wall')
    (free : ∀ i ∈ sample, Disjoint wall ((R.row i).C ∪ (R.row i).J))
    (cover : ∀ i ∈ sample, (R.row i).C ∪ (R.row i).J ⊆ wall')
    (start : ∀ i ∈ sample, h F z.d.support.toFinset (R.row i).J ≤ budget)
    (pos : 1 ≤ L) (cost : 2*(c + budget + T) + r ≤ a.w)
    (range : ∀ i ∈ Y, i ≤ t.p.length)
    (gate : ∀ i ∈ Y, t.p.getVert i ∈ B.gates)
    (outside : ∀ i ∈ Y, t.p.getVert i ∉ wall')
    (many : ∀ i ∈ Y, 2*L ≤ (B.parents (t.p.getVert i) ∩ sample).card)
    (sub : U ⊆ Y)
    (spaced : ∀ i ∈ U, ∀ j ∈ U, i ≠ j → 4*z.d.length ≤ Nat.dist i j)
    (prev : ∀ i ∈ U, ∃ j ∈ Y, j+4*z.d.length ≤ i ∧ Disjoint (t.span j i) wall') :
    ∃ good ⊆ U, U.card < good.card + a.bad ∧ GateFans z wall' L (c + budget + T) t good ∧
      ∀ i ∈ good, r ≤ h F z.d.support.toFinset
        (t.span (i-z.d.length/a.scale) (i-1)) := by
  have fans : GateFans z wall' L (c + budget + T) t Y :=
    BackNet.advance R B sample _ net extend free cover start
      (fun i => gate _ i.property) (fun i => outside _ i.property) (fun i => many _ i.property)
  exact GateFans.select fit int conn fans pos cost range sub spaced prev

end LargeTransversals.Upper.Search

end

section

/-! # Completing the physical induction on the new gates -/

namespace LargeTransversals.Upper.Search

open SimpleGraph Finset

variable {V ι : Type*} [DecidableEq V] [Fintype V]
    {G : SimpleGraph V} {F : Set (Finset V)} {X : Finset V}
    {σ L c r T m s Δ budget g : ℕ} {a : ArmParams}
    {z : Arms G F X σ a} {wall wall' : Finset V}
    {t : Track G z.P σ} {keep Y U : Finset ℕ}

/-- The geometric and physical data supplied to a new left search.
Costs are taken on the short interval excluding the gate. -/
structure NewGates (z : Arms G F X σ a) (wall : Finset V)
    (L c r : ℕ) (t : Track G z.P σ) (Y : Finset ℕ) : Prop where
  room : GateSet.Room t.p.length z.d.length Y
  clear : GateSet.Clear t wall z.d.length Y
  fans : GateFans z wall L c t Y
  cost : ∀ i ∈ Y, r ≤ h F z.d.support.toFinset
    (t.span (i-z.d.length/a.scale) (i-1))

theorem NewGates.subset (N : NewGates z wall L c r t Y) (sub : U ⊆ Y) :
    NewGates z wall L c r t U :=
  ⟨N.room.subset sub,N.clear.subset sub,N.fans.restrict sub,fun i hi => N.cost i (sub hi)⟩

/-- Reindex to surviving row names, also when the track is reversed. -/
theorem NewGates.routes (N : NewGates z wall L c r t Y)
    (base : ι → V) (f : ι → ℕ) (ok : ∀ i, f i ∈ Y)
    (eq : ∀ i, t.p.getVert (f i) = base i) : FanNet z wall L c base := by
  have e : (fun i => t.p.getVert (f i)) = base := funext eq
  rw [← e]
  exact FanNet.reindex N.fans (fun i => ⟨f i,ok i⟩)

/-- The deterministic loss bound uses one pin per reserved basic block
and one low-arm ball per remaining bad candidate. -/
theorem BackNet.next_clean (fit : a.Fits (τ F) (Fintype.card V) σ)
    (int : Intersecting F) (conn : ∀ A ∈ F, ConnectedOn G A)
    (R : Field G F z.d.support.toFinset m s L) (B : Bucket R Δ T)
    (sample : Finset (Fin m)) (t : Track G z.P σ) (keep dirty : Finset ℕ)
    (net : BackNet z wall L c (fun i : ↥sample => (R.row i.val).base))
    (extend : wall ⊆ wall')
    (free : ∀ i ∈ sample, Disjoint wall ((R.row i).C ∪ (R.row i).J))
    (cover : ∀ i ∈ sample, (R.row i).C ∪ (R.row i).J ⊆ wall')
    (start : ∀ i ∈ sample, h F z.d.support.toFinset (R.row i).J ≤ budget)
    (pos : 1 ≤ L) (cost : 2*(c + budget + T) + r ≤ a.w)
    (gp : 0 < g) (small : g ≤ z.d.length)
    (marked : ∀ i ≤ t.p.length, t.p.getVert i ∈ wall' → Grid.basic t.p.length g i ∈ dirty)
    (room : GateSet.Room t.p.length z.d.length keep)
    (gate : ∀ i ∈ keep, t.p.getVert i ∈ B.gates)
    (many : ∀ i ∈ keep, 2*L ≤ (B.parents (t.p.getVert i) ∩ sample).card) :
    ∃ good ⊆ keep, NewGates z wall' L (c + budget + T) r t good ∧
      keep.card ≤ good.card + 3*dirty.card + 1 + a.bad := by
  obtain ⟨pins,pin_count,pinned⟩ := GateSet.pins gp small dirty marked
  obtain ⟨A,sa,U,su,count,clear,ref⟩ :=
    GateSet.clean room.spaced (gp.trans_le small) room.range pinned
  have rA := room.subset sa
  obtain ⟨good,sub,loss,fans,high⟩ :=
    BackNet.next_gates fit int conn R B sample t A U net extend free cover start pos cost
      rA.range (fun i h => gate i (sa h)) (clear.outside rA.range)
      (fun i h => many i (sa h)) su (rA.spaced.subset su) ref
  have incl := sub.trans su
  exact ⟨good,incl.trans sa,⟨rA.subset incl,clear.subset incl,fans,high⟩,by omega⟩

/-- The exponent estimate is independent of the parent selection and
all geometric constants, once the dirty-block count is known. -/
theorem BackNet.next_many (fit : a.Fits (τ F) (Fintype.card V) σ)
    (int : Intersecting F) (conn : ∀ A ∈ F, ConnectedOn G A)
    (R : Field G F z.d.support.toFinset m s L) (B : Bucket R Δ T)
    (sample : Finset (Fin m)) (t : Track G z.P σ) (keep dirty : Finset ℕ)
    (net : BackNet z wall L c (fun i : ↥sample => (R.row i.val).base))
    (extend : wall ⊆ wall')
    (free : ∀ i ∈ sample, Disjoint wall ((R.row i).C ∪ (R.row i).J))
    (cover : ∀ i ∈ sample, (R.row i).C ∪ (R.row i).J ⊆ wall')
    (start : ∀ i ∈ sample, h F z.d.support.toFinset (R.row i).J ≤ budget)
    (pos : 1 ≤ L) (cost : 2*(c + budget + T) + r ≤ a.w)
    (gp : 0 < g) (small : g ≤ z.d.length)
    (marked : ∀ i ≤ t.p.length, t.p.getVert i ∈ wall' → Grid.basic t.p.length g i ∈ dirty)
    (room : GateSet.Room t.p.length z.d.length keep)
    (gate : ∀ i ∈ keep, t.p.getVert i ∈ B.gates)
    (many : ∀ i ∈ keep, 2*L ≤ (B.parents (t.p.getVert i) ∩ sample).card)
    {ξ β : ℝ} {k : ℕ} (scale : GateScale ξ k) (lower : α₀ ξ ≤ β)
    (mass : (k : ℝ)^(1+β-η ξ/4) ≤ keep.card)
    (volume : (dirty.card : ℝ) ≤ (k : ℝ)^(β+0.9)) (bad : a.bad ≤ k) :
    ∃ good ⊆ keep, NewGates z wall' L (c + budget + T) r t good ∧
      (k : ℝ)^(1+β-η ξ/3) ≤ good.card ∧ keep.card ≤ 2*good.card := by
  obtain ⟨good,sub,data,loss⟩ :=
    BackNet.next_clean fit int conn R B sample t keep dirty net extend free cover start
      pos cost gp small marked room gate many
  exact ⟨good,sub,data,scale.good lower mass volume bad loss⟩

end LargeTransversals.Upper.Search

end

section

/-! # Reversing the gate frame

Parent groups are always indexed by coordinates of the original track.
A gate in a current orientation is acted on from its left. Its left
interval is the forward interval in the next orientation.
-/

namespace LargeTransversals.Upper.Search

open SimpleGraph Finset

namespace GateSet

variable {N d g i j : ℕ} {Y U : Finset ℕ}

theorem flip_dist (rev : Bool) (hi : i ≤ N) (hj : j ≤ N) :
    Nat.dist (Pattern.flip rev N i) (Pattern.flip rev N j) = Nat.dist i j := by
  cases rev
  · rfl
  · change Nat.dist (N-i) (N-j) = _
    unfold Nat.dist
    omega

theorem flip_inj (rev : Bool) (range : ∀ i ∈ Y, i ≤ N) :
    Set.InjOn (Pattern.flip rev N) ↑Y := by
  intro i hi j hj eq
  exact (Pattern.flip_flip rev (range i hi)).symm.trans
    ((congrArg (Pattern.flip rev N) eq).trans (Pattern.flip_flip rev (range j hj)))

theorem flip_card (rev : Bool) (range : ∀ i ∈ Y, i ≤ N) :
    (Y.image (Pattern.flip rev N)).card = Y.card :=
  card_image_of_injOn (flip_inj rev range)

theorem flip_back (rev : Bool) (range : ∀ i ∈ Y, i ≤ N) :
    (Y.image (Pattern.flip rev N)).image (Pattern.flip rev N) = Y := by
  rw [image_image]
  exact (image_congr (g := id) (fun i h => Pattern.flip_flip rev (range i h))).trans
    image_id

theorem opposite (rev : Bool) (N i : ℕ) :
    Pattern.flip (!rev) N (Pattern.flip rev N i) = N-i := by
  cases rev <;> rfl

theorem Room.turn (room : Room N d Y) (rev : Bool) :
    Room N d (Y.image (Pattern.flip rev N)) := by
  refine ⟨?_,?_,?_⟩
  · intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    cases rev
    · exact room.left _ hi
    · change 2*d ≤ N-i
      have := room.right _ hi
      omega
  · intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    cases rev
    · exact room.right _ hi
    · change N-i+2*d ≤ N
      have := room.left _ hi
      have := room.range _ hi
      omega
  · intro x hx y hy ne
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
    rw [flip_dist rev (room.range _ hi) (room.range _ hj)]
    exact room.spaced _ hi _ hj (fun e => ne (congrArg _ e))

theorem flip_block (rev : Bool) (g : ℕ) (hi : i ≤ N) :
    Grid.basic N g (Pattern.flip rev N i) =
      Pattern.flip rev (2*(N/g)) (Grid.basic N g i) := by
  cases rev
  · rfl
  · exact Grid.basic_reverse g hi

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} {P wall : Finset V}
    {σ : ℕ} {t : Track G P σ}

theorem turn_dirty (rev : Bool) {dirty : Finset ℕ}
    (marked : ∀ i ≤ t.p.length, t.p.getVert i ∈ wall → Grid.basic t.p.length g i ∈ dirty) :
    ∀ i ≤ (Pattern.oriented t rev).p.length,
      (Pattern.oriented t rev).p.getVert i ∈ wall →
        Grid.basic (Pattern.oriented t rev).p.length g i ∈
          dirty.image (Pattern.flip rev (2*(t.p.length/g))) := by
  rw [Pattern.oriented_length]
  intro i hi hw
  rw [Pattern.oriented_get] at hw
  have m := marked _ (Pattern.flip_le rev hi) hw
  rw [flip_block rev g hi] at m
  exact mem_image.mpr ⟨_,m,Pattern.flip_flip rev (Grid.basic_bound g hi)⟩

theorem Clear.turn (clear : Clear t wall d Y)
    (range : ∀ i ∈ Y, i ≤ t.p.length) (rev : Bool) :
    Clear (Pattern.oriented t rev) wall d (Y.image (Pattern.flip rev t.p.length)) := by
  intro x hx i hi close hw
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
  rw [Pattern.oriented_length] at hi
  rw [Pattern.oriented_get] at hw
  refine clear j hj _ (Pattern.flip_le rev hi) ?_ hw
  have eq := flip_dist rev (Pattern.flip_le rev (range j hj)) hi
  rw [Pattern.flip_flip rev (range _ hj)] at eq
  exact eq.le.trans close

theorem Clear.unturn (rev : Bool) (clear : Clear (Pattern.oriented t rev) wall d Y)
    (range : ∀ i ∈ Y, i ≤ t.p.length) :
    Clear t wall d (Y.image (Pattern.flip rev t.p.length)) := by
  intro x hx i hi close hw
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
  have cap : Pattern.flip rev t.p.length i ≤ (Pattern.oriented t rev).p.length := by
    rw [Pattern.oriented_length]
    exact Pattern.flip_le rev hi
  refine clear j hj _ cap ?_ ?_
  · have eq := flip_dist rev (Pattern.flip_le rev (range j hj)) hi
    rw [Pattern.flip_flip rev (range _ hj)] at eq
    exact eq.le.trans close
  · rw [Pattern.flip_get t rev hi]
    exact hw

/-- The span immediately behind a current gate is the span immediately
following that gate in the opposite orientation. -/
theorem next_span (t : Track G P σ) (rev : Bool)
    (pos : 1 ≤ i) (hi : i ≤ t.p.length) (wide : j ≤ i) :
    (Pattern.oriented t (!rev)).span (t.p.length-i+1) (t.p.length-i+j) =
      (Pattern.oriented t rev).span (i-j) (i-1) := by
  have swap (x : ℕ) (ok : x ≤ t.p.length) :
      (Pattern.oriented t (!rev)).p.getVert x =
        (Pattern.oriented t rev).p.getVert (t.p.length-x) := by
    rw [Pattern.oriented_get,Pattern.oriented_get]
    cases rev
    · rfl
    · change t.p.getVert x = t.p.getVert (t.p.length-(t.p.length-x))
      rw [Nat.sub_sub_self ok]
  ext v
  rw [Track.mem_span,Track.mem_span]
  constructor
  · rintro ⟨x,lo,up,eq⟩
    rw [swap x (by omega)] at eq
    exact ⟨_,by show i-j ≤ t.p.length-x; omega,by omega,eq⟩
  · rintro ⟨x,lo,up,eq⟩
    refine ⟨t.p.length-x,by omega,by omega,?_⟩
    rw [swap _ (Nat.sub_le _ _),Nat.sub_sub_self (by omega : x ≤ t.p.length)]
    exact eq

end GateSet

variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : Set (Finset V)} {X : Finset V} {σ L c r : ℕ} {a : ArmParams}
    {z : Arms G F X σ a} {wall : Finset V} {Y U : Finset ℕ}
    {t q : Track G z.P σ}

/-- A statement about the same physical vertices can be reindexed by
any coordinate change. -/
theorem GateFans.move (net : GateFans z wall L c t Y)
    (map : ∀ i ∈ U, ∃ j ∈ Y, t.p.getVert j = q.p.getVert i) :
    GateFans z wall L c q U := by
  choose f hf eq using fun i : ↥U => map i.val i.property
  have e : (fun i : ↥U => t.p.getVert (f i)) = (fun i : ↥U => q.p.getVert i.val) := funext eq
  unfold GateFans
  rw [← e]
  exact FanNet.reindex net (fun i => ⟨f i,hf i⟩)

/-- Input costs and return paths in the direction used for the next search. -/
structure ForwardGates (z : Arms G F X σ a) (wall : Finset V)
    (L c r : ℕ) (t : Track G z.P σ) (Y : Finset ℕ) : Prop where
  room : GateSet.Room t.p.length z.d.length Y
  clear : GateSet.Clear t wall z.d.length Y
  fans : GateFans z wall L c t Y
  cost : ∀ i ∈ Y, r ≤ h F z.d.support.toFinset
    (t.span (i+1) (i+z.d.length/a.scale))

theorem ForwardGates.subset (N : ForwardGates z wall L c r t Y) (sub : U ⊆ Y) :
    ForwardGates z wall L c r t U :=
  ⟨N.room.subset sub,N.clear.subset sub,N.fans.restrict sub,fun i hi => N.cost i (sub hi)⟩

/-- Read the current left intervals as the forward intervals of the next
generation. The intermediate set `good` is still in original coordinates. -/
theorem NewGates.forward (rev : Bool)
    (N : NewGates z wall L c r (Pattern.oriented z.t rev) Y) :
    let good := Y.image (Pattern.flip rev z.t.p.length)
    GateSet.Room z.t.p.length z.d.length good ∧ GateSet.Clear z.t wall z.d.length good ∧
      GateFans z wall L c z.t good ∧
      ForwardGates z wall L c r (Pattern.oriented z.t (!rev))
        (good.image (Pattern.flip (!rev) z.t.p.length)) := by
  intro good
  have orig : GateSet.Room z.t.p.length z.d.length Y := by
    rw [← Pattern.oriented_length z.t rev]
    exact N.room
  have room := orig.turn rev
  have clear := GateSet.Clear.unturn rev N.clear orig.range
  have fans : GateFans z wall L c z.t good := by
    refine N.fans.move ?_
    intro i hi
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
    exact ⟨j,hj,Pattern.oriented_get _ _ _⟩
  refine ⟨room,clear,fans,?_,clear.turn room.range _,?_,?_⟩
  · rw [Pattern.oriented_length]
    exact room.turn _
  · refine fans.move ?_
    intro i hi
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
    exact ⟨j,hj,(Pattern.flip_get _ _ (room.range j hj)).symm⟩
  · intro i hi
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hj
    have lo := orig.left _ hx
    have dc := z.cycle.three_le_length
    have len := Nat.div_le_self z.d.length a.scale
    rw [GateSet.opposite,GateSet.next_span z.t rev (by omega : 1 ≤ x) (orig.range x hx)
      (show z.d.length/a.scale ≤ x by omega)]
    exact N.cost _ hx

end LargeTransversals.Upper.Search

end

section

noncomputable section

/-! # The data before and after reserving the sampled parents

All parent coordinates and `good` are in the original orientation of
the track.  The following search uses the opposite of the current
orientation.  Only the initial links corresponding to the actual sample
are part of the earlier wall in this step.
-/

namespace LargeTransversals.Upper.Search

open Finset SimpleGraph

variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : Set (Finset V)} {X : Finset V} {σ : ℕ} {prm : ArmParams}
    {k m g cap w s T slots choices : ℕ} {ξ β : ℝ}

structure Proposal (z : Arms G F X σ prm) {S : Inherit.Frame z.t}
    (sc : Reserve.Scene z.t S m g z.d.length cap w)
    {R : Field G F z.d.support.toFinset m s (logK k)}
    (B : Bucket R (Delta ξ β k) T) (slots choices : ℕ) where
  raw : Finset ℕ
  room : GateSet.Room z.t.p.length z.d.length raw
  gate : ∀ y ∈ raw, z.t.p.getVert y ∈ B.gates
  away : ∀ y ∈ raw, ∀ i, y ≠ sc.pos i
  initial : (k : ℝ)^(1+β-η ξ/8) ≤ raw.card
  upper : (raw.card : ℝ) ≤ (k : ℝ)^(1+β+η ξ/16)
  alloc : Parents.Allocation ξ β k (Fintype.card V) slots choices raw sc.pos
    (fun y => B.parents (z.t.p.getVert y)) sc.weight

namespace Proposal

variable {z : Arms G F X σ prm} {S : Inherit.Frame z.t}
    {sc : Reserve.Scene z.t S m g z.d.length cap w}
    {R : Field G F z.d.support.toFinset m s (logK k)}
    {B : Bucket R (Delta ξ β k) T} (H : Proposal z sc B slots choices)

abbrev sample := H.alloc.u.sample

abbrev keep := H.alloc.t.keep

def earlier : Finset V := S.reserve ∪ H.sample.biUnion (fun i => S.tail (sc.pos i))

abbrev wall := sc.wall H.sample

abbrev dirty := Reserve.blocks z.t g H.wall

/-- A restriction of the preceding return invariant to the actual
sampled rows.  The tails beyond the previous wall are empty after
the first step. -/
def Routes (c : ℕ) : Prop :=
  BackNet z H.earlier (logK k) c (fun i : ↥H.sample => (R.row i.val).base)

theorem keep_room : GateSet.Room z.t.p.length z.d.length H.keep :=
  H.room.subset H.alloc.t.choice.sub

theorem keep_gate (i : ℕ) (hi : i ∈ H.keep) : z.t.p.getVert i ∈ B.gates :=
  H.gate i (H.alloc.t.choice.sub hi)

theorem enough {scale : ℕ} (pars : Parents.Bundle ξ k scale slots choices)
    (i : ℕ) (hi : i ∈ H.keep) :
    2*logK k ≤ (B.parents (z.t.p.getVert i) ∩ H.sample).card :=
  H.alloc.u.two_fans pars.arity pars.depth i hi

theorem extend : H.earlier ⊆ H.wall := by
  intro v hv
  rcases mem_union.mp hv with h | h
  · exact sc.extend _ h
  obtain ⟨i,hi,h⟩ := mem_biUnion.mp h
  exact sc.cover hi (sc.links i h)

theorem free (i : Fin m) :
    Disjoint H.earlier (Count.area sc.A sc.W (sc.label i)) := by
  refine disjoint_union_left.mpr ⟨?_,Finset.disjoint_left.mpr ?_⟩
  · exact Disjoint.mono_right (sc.current i) (disjoint_union_right.mp (sc.away i)).1.symm
  · intro v hv hm
    obtain ⟨j,_,h⟩ := mem_biUnion.mp hv
    exact disjoint_left.mp (sc.current_tail i j) hm h

theorem cover {i : Fin m} (hi : i ∈ H.sample) :
    Count.area sc.A sc.W (sc.label i) ⊆ H.wall :=
  (sc.current i).trans (sc.cover hi)

/-- All the physical data used by the generation after the sample. -/
structure Delivery (cost target : ℕ) where
  good : Finset ℕ
  sub : good ⊆ H.keep
  room : GateSet.Room z.t.p.length z.d.length good
  clear : GateSet.Clear z.t H.wall z.d.length good
  fans : GateFans z H.wall (logK k) cost z.t good
  mass : (k : ℝ)^(1+β-η ξ/3) ≤ good.card
  half : H.keep.card ≤ 2*good.card
  forward : ForwardGates z H.wall (logK k) cost target (Pattern.oriented z.t (!sc.rev))
    (good.image (Pattern.flip (!sc.rev) z.t.p.length))

namespace Delivery

variable {H} {cost target : ℕ} (D : Delivery H cost target)

theorem outside : ∀ y ∈ D.good, z.t.p.getVert y ∉ H.wall :=
  D.clear.outside D.room.range

/-- The actual new frame, including the reserved wall. -/
def frame := sc.next H.sample D.good D.room.range D.outside

@[simp] theorem frame_roots : D.frame.roots = D.good := rfl

@[simp] theorem frame_reserve : D.frame.reserve = H.wall := rfl

@[simp] theorem frame_tail (i : ℕ) : D.frame.tail i = ∅ := rfl

end Delivery
end Proposal

end LargeTransversals.Upper.Search

end

end

section

noncomputable section

/-! # Committing the sampled reservation and reversing the gate intervals -/

namespace LargeTransversals.Upper.Search

open Finset SimpleGraph

variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : Set (Finset V)} {X : Finset V} {σ : ℕ} {prm : ArmParams}
    {k m g cap w s T slots choices scale c budget target : ℕ} {ξ β x : ℝ}

theorem GateScale.of_quant (q : Parents.Quant ξ k) (lo : 0 < ξ) (hi : ξ ≤ 1/1000) :
    GateScale ξ k :=
  ⟨lo,hi,q.large.le,le_trans (by norm_num : (10 : ℝ) ≤ 512)
    (q.constants.trans (Real.rpow_le_rpow_of_exponent_le q.large.le (by linarith [q.small])))⟩

namespace Proposal

variable {z : Arms G F X σ prm} {S : Inherit.Frame z.t}
    {sc : Reserve.Scene z.t S m g z.d.length cap w}
    {R : Field G F z.d.support.toFinset m s (logK k)}
    {B : Bucket R (Delta ξ β k) T} (H : Proposal z sc B slots choices)

/-- Check the left intervals in the current orientation and transfer
them into the following orientation. The only earlier routes needed are
from the actual sampled rows. -/
theorem commit (pars : Parents.Bundle ξ k scale slots choices)
    (gl : Global G F z.d.support.toFinset X ξ x k)
    (fit : prm.Fits k (Fintype.card V) σ)
    (net : H.Routes c)
    (kept : ∀ i, (R.row i).C ∪ (R.row i).J ⊆ Count.area sc.A sc.W (sc.label i))
    (start : ∀ i, h F z.d.support.toFinset (R.row i).J ≤ budget)
    (cost : 2*(c+budget+T)+target ≤ prm.w)
    (gp : 0 < g) (small : g ≤ z.d.length)
    (lower : α₀ ξ ≤ β) (volume : (H.dirty.card : ℝ) ≤ (k : ℝ)^(β+0.9))
    (bad : prm.bad ≤ k) : Nonempty (H.Delivery (c+budget+T) target) := by
  let rev := sc.rev
  let t := Pattern.oriented z.t rev
  let turn := Pattern.flip rev z.t.p.length
  let Y := H.keep.image turn
  let dirty := H.dirty.image (Pattern.flip rev (2*(z.t.p.length/g)))
  have time : t.p.length = z.t.p.length := Pattern.oriented_length _ _
  have room : GateSet.Room t.p.length z.d.length Y := by
    rw [time]
    exact H.keep_room.turn rev
  have same : Y.card = H.keep.card :=
    GateSet.flip_card rev H.keep_room.range
  have mass : (k : ℝ)^(1+β-η ξ/4) ≤ Y.card := by
    rw [same]
    exact H.alloc.lower
  have bill : (dirty.card : ℝ) ≤ (k : ℝ)^(β+0.9) :=
    (Nat.cast_le.mpr card_image_le).trans volume
  have gate : ∀ i ∈ Y, t.p.getVert i ∈ B.gates := by
    intro i hi
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
    change (Pattern.oriented z.t rev).p.getVert (Pattern.flip rev z.t.p.length j) ∈ B.gates
    rw [Pattern.flip_get _ _ (H.keep_room.range _ hj)]
    exact H.keep_gate _ hj
  have many : ∀ i ∈ Y, 2*logK k ≤ (B.parents (t.p.getVert i) ∩ H.sample).card := by
    intro i hi
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
    have eq : t.p.getVert (turn j) = z.t.p.getVert j :=
      Pattern.flip_get _ _ (H.keep_room.range _ hj)
    rw [eq]
    exact H.enough pars _ hj
  have marked : ∀ i ≤ t.p.length, t.p.getVert i ∈ H.wall → Grid.basic t.p.length g i ∈ dirty :=
    GateSet.turn_dirty rev (fun _ hi h => sc.marked H.sample hi h)
  have fit' : prm.Fits (τ F) (Fintype.card V) σ := by rw [gl.tau]; exact fit
  obtain ⟨A,sub,N,high,half⟩ :=
    BackNet.next_many fit' gl.intersect (fun _ h => (gl.best _ h).connectedOn)
      R B H.sample t Y dirty net H.extend
      (fun i _ => Disjoint.mono_right (kept i) (H.free i))
      (fun i hi => (kept i).trans (H.cover hi)) (fun i _ => start i)
      (le_trans (by decide : 1 ≤ 2) pars.depth) cost gp small marked room gate many
      (GateScale.of_quant pars.toQuant gl.pos gl.small) lower mass bill bad
  obtain ⟨orig,clear,fans,forward⟩ := N.forward rev
  let good := A.image turn
  have inside : good ⊆ H.keep :=
    (image_mono turn sub).trans (GateSet.flip_back rev H.keep_room.range).le
  have eq : good.card = A.card :=
    GateSet.flip_card rev (fun i hi => (room.range i (sub hi)).trans_eq time)
  refine ⟨⟨good,inside,orig,clear,fans,?_,?_,forward⟩⟩
  · rw [eq]
    exact high
  · rw [eq,← same]
    exact half

end Proposal
end LargeTransversals.Upper.Search

end

end

section

noncomputable section

/-! # From the endgame bucket to a sampled proposal -/

namespace LargeTransversals.Upper.Search

open Finset SimpleGraph

variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : Set (Finset V)} {X D : Finset V} {σ : ℕ} {prm : ArmParams}
    {k m g cap w s T slots choices scale : ℕ} {ξ β x p : ℝ}

/-- The logarithmic parameters of all parent choices can use the graph
order itself, independently of the chosen track. -/
theorem Global.order_cube (gl : Global G F D X ξ x k) : Fintype.card V ≤ k^3 := by
  have hk : (1 : ℝ) ≤ k := by exact_mod_cast (le_trans (by decide : 1 ≤ 2) gl.big)
  have hi : 2 + a ξ ≤ (3 : ℝ) := by unfold a; linarith [gl.pos]
  have h := gl.order.trans (Real.rpow_le_rpow_of_exponent_le hk hi)
  norm_num at h
  exact_mod_cast h

/-- An actual row family, the local sparsity estimate on its terminal
pool, and the bucket from the endgame suffice for a proposal.  Parent
coordinates, even when selected by a reversed search, are those of
the original oriented track. -/
theorem Bucket.prepare (z : Arms G F X σ prm) {S : Inherit.Frame z.t}
    (sc : Reserve.Scene z.t S m g z.d.length cap w)
    {R : Field G F z.d.support.toFinset m s (logK k)}
    (B : Bucket R (Delta ξ β k) T)
    (pars : Parents.Bundle ξ k scale slots choices)
    (gl : Global G F z.d.support.toFinset X ξ x k)
    (lv : Level ξ x p k m s R) (low : p < a ξ / 2)
    (gain : p + jump ξ p - 6*η ξ ≤ β) (hi : β ≤ a ξ - x)
    (source : (k : ℝ)^(1 + β - η ξ/16) ≤ B.gates.card)
    (top : (B.gates.card : ℝ) ≤ (k : ℝ)^(1 + β + η ξ/16))
    (base : ∀ i, (R.row i).base = z.t.p.getVert (sc.pos i))
    {pool : Finset ℕ} {labels singles factor extra : ℕ}
    (via : B.gates ⊆ pool.image sc.t.p.getVert) (bound : ∀ i ∈ pool, i ≤ sc.t.p.length)
    (sparse : ∀ Y ⊆ pool, Y.card ≤ singles + (labels + (Y.image sc.C.block).card)*factor)
    (refined : ∀ Y ⊆ pool, (Y.image sc.C.block).card ≤
      (Y.image (Grid.basic sc.t.p.length g)).card + extra)
    (rows : (labels : ℝ) ≤ (k : ℝ)^(1+p+η ξ/8))
    (bnd : (singles : ℝ) ≤ (k : ℝ)^(1+p+η ξ/4))
    (stat : (extra : ℝ) ≤ (k : ℝ)^(1+p+η ξ/4))
    (coef : (factor : ℝ) ≤ (k : ℝ)^(η ξ/1000))
    (width : (GateSet.width z.d.length g : ℝ) ≤ (k : ℝ)^(η ξ/1000)) :
    Nonempty (Proposal z sc B slots choices) := by
  have move := Parents.Move.before gl lv gain
  have q := GateScale.of_quant pars.toQuant gl.pos gl.small
  have hq := lv.rowsSmall low
  obtain ⟨A,room,gates,diff,count⟩ := B.raw sc.t via bound sparse g z.d.length refined
    q move.plo move.gain source (hq.le.trans q.Q_le) rows bnd stat coef width
  let Y := A.image sc.flip
  have full : GateSet.Room z.t.p.length z.d.length A := sc.length_eq ▸ room
  have size : Y.card = A.card := GateSet.flip_card sc.rev full.range
  have space : GateSet.Room z.t.p.length z.d.length Y := full.turn sc.rev
  have gate (i : ℕ) (hi : i ∈ Y) : z.t.p.getVert i ∈ B.gates := by
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
    rw [← sc.get]
    exact gates _ hj
  have distinct (i : ℕ) (hi : i ∈ Y) (l : Fin m) : i ≠ sc.pos l := by
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
    intro e
    exact diff _ hj l ((sc.get j).trans ((congrArg z.t.p.getVert e).trans (base l).symm))
  have many : (k : ℝ)^(1+β-η ξ/8) ≤ Y.card := by rw [size]; exact count
  have actual : Y.card ≤ B.gates.card :=
    card_le_card_of_injOn z.t.p.getVert gate fun i hi j hj eq =>
      z.t.hp.getVert_injOn (space.range _ hi) (space.range _ hj) eq
  have capTrack : z.t.p.length ≤ Fintype.card V := by
    have le := card_le_univ z.P
    rw [z.t.card] at le
    omega
  have beta : β ≤ 4/7 := by
    unfold a at hi
    linarith [gl.pos,gl.xlo]
  obtain ⟨alloc⟩ := pars.allocate gl.order_cube beta Y sc.pos
    (fun y => B.parents (z.t.p.getVert y)) sc.weight sc.pos_injective
    (fun i h => (space.range _ h).trans capTrack)
    (fun i => (sc.pos_bound i).trans capTrack) (fun i h j _ => distinct i h j)
    (fun i h => B.degree _ (gate i h)) hq.le (sc.total_real gl.order) many
  exact ⟨⟨Y,space,gate,distinct,many,(Nat.cast_le.mpr actual).trans top,alloc⟩⟩

end LargeTransversals.Upper.Search

end

end

section

noncomputable section

/-! # Integrating the gate step with the stationary and reservation budgets -/

namespace LargeTransversals.Upper.Search

open Finset SimpleGraph Filter

variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : Set (Finset V)} {X : Finset V} {σ : ℕ} {prm : ArmParams}
    {k m g cap w s T slots choices scale c budget target J : ℕ} {ξ β x p : ℝ}

/-- Uniformity in all cycle lengths and all admissible coarse widths. -/
theorem GateSet.eventually_width (pos : 0 < ξ) (hs : 0 < scale) :
    ∀ᶠ k : ℕ in atTop, ∀ d g : ℕ, 100*scale ≤ d → g = d/(100*scale) →
      (GateSet.width d g : ℝ) ≤ (k : ℝ)^(η ξ/1000) := by
  have exp : 0 < η ξ / 1000 := by unfold η; positivity
  filter_upwards [Parents.eventually_power exp (((400*8*scale+3 : ℕ)) : ℝ)]
    with k hk d g big eq
  exact (Nat.cast_le.mpr (Density.covering_width hs big eq 8)).trans hk

/-- A specialization when the search records the concrete set of
stationary sites, with the basic width fixed by the scale. -/
theorem Bucket.prepare_density (z : Arms G F X σ prm) {S : Inherit.Frame z.t}
    (sc : Reserve.Scene z.t S m g z.d.length cap w)
    {R : Field G F z.d.support.toFinset m s (logK k)}
    (B : Bucket R (Delta ξ β k) T)
    (pars : Parents.Bundle ξ k scale slots choices)
    (gl : Global G F z.d.support.toFinset X ξ x k)
    (lv : Level ξ x p k m s R) (low : p < a ξ / 2)
    (gain : p + jump ξ p - 6*η ξ ≤ β) (hi : β ≤ a ξ - x)
    (source : (k : ℝ)^(1 + β - η ξ/16) ≤ B.gates.card)
    (top : (B.gates.card : ℝ) ≤ (k : ℝ)^(1 + β + η ξ/16))
    (base : ∀ i, (R.row i).base = z.t.p.getVert (sc.pos i))
    {pool Y fixed : Finset ℕ} {labels singles factor : ℕ}
    (via : B.gates ⊆ pool.image sc.t.p.getVert) (bound : ∀ i ∈ pool, i ≤ sc.t.p.length)
    (sparse : ∀ U ⊆ pool, U.card ≤ singles + (labels + (U.image sc.C.block).card)*factor)
    (grid : sc.C.block = Grid.refined sc.t.p.length g fixed)
    (rates : Density.Rates ξ k scale J)
    (density : Density.Data ξ x p k scale J sc.t.p.length z.d.length Y fixed)
    (rows : labels ≤ Y.card) (bnd : singles ≤ 2*fixed.card)
    (coef : (factor : ℝ) ≤ (k : ℝ)^(η ξ/1000))
    (hg : g = z.d.length/(100*scale))
    (width : ∀ d g : ℕ, 100*scale ≤ d → g = d/(100*scale) →
      (GateSet.width d g : ℝ) ≤ (k : ℝ)^(η ξ/1000)) :
    Nonempty (Proposal z sc B slots choices) := by
  have h := rates density
  refine B.prepare z sc pars gl lv low gain hi source top base via bound sparse ?_
    ((Nat.cast_le.mpr rows).trans density.size) ((Nat.cast_le.mpr bnd).trans h.sparse)
    h.sparse coef (width _ _ h.wide hg)
  rw [grid]
  exact Bucket.refinement _ _ _ _

namespace Proposal

variable {z : Arms G F X σ prm} {S : Inherit.Frame z.t}
    {sc : Reserve.Scene z.t S m g z.d.length cap w}
    {R : Field G F z.d.support.toFinset m s (logK k)}
    {B : Bucket R (Delta ξ β k) T} (H : Proposal z sc B slots choices)

/-- Pay the reservation and obtain both the geometric and numerical
invariants for the actual new frame, in a single step. -/
theorem commit_paid (pars : Parents.Bundle ξ k scale slots choices)
    (gl : Global G F z.d.support.toFinset X ξ x k)
    (fit : prm.Fits k (Fintype.card V) σ)
    (move : Parents.Move ξ x p β) (old : Parents.FrameStock ξ p k g S)
    (net : H.Routes c)
    (kept : ∀ i, (R.row i).C ∪ (R.row i).J ⊆ Count.area sc.A sc.W (sc.label i))
    (start : ∀ i, h F z.d.support.toFinset (R.row i).J ≤ budget)
    (cost : 2*(c+budget+T)+target ≤ prm.w)
    (gp : 0 < g) (hg : g = z.d.length/(100*scale)) (hw : w ≤ z.d.length)
    (hZ : sc.C.Z ≤ ⌈(k : ℝ)^(a ξ - x - p + 4*η ξ)⌉₊) (bad : prm.bad ≤ k) :
    ∃ D : H.Delivery (c+budget+T) target, Parents.FrameStock ξ β k g D.frame ∧
      ∀ rev, ((Reserve.fixed D.frame rev).card : ℝ) ≤ (k : ℝ)^(β+1/10) := by
  have hd := gl.high
  rw [cycle_card z.cycle] at hd
  have paid := pars.pay move sc old hd gp hg hw hZ H.alloc
  have lower : α₀ ξ ≤ β := by linarith only [move.gain,move.plo]
  obtain ⟨D⟩ := H.commit pars gl fit net kept start cost gp
    (hg.trans_le (Nat.div_le_self _ _)) lower paid.dirty bad
  exact ⟨D,paid.stock,paid.fixed _ D.room.range D.outside⟩

end Proposal
end LargeTransversals.Upper.Search

end

end
