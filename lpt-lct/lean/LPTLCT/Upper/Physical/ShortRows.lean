module

public import LPTLCT.Upper.Physical.Tile
public import LPTLCT.Upper.Physical.PruneTable

@[expose] public section

section

noncomputable section

namespace LargeTransversals.Upper.Physical
open SimpleGraph Finset

variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : Set (Finset V)} {D H W U Z P J : Finset V} {m s L b T r0 Δ σ : ℕ}
    {R : Search.Field G F D m s L} {A : LineFamily R b T} {C : Class A}

/-! ## Short rows in the ordinary sample

Here K terminals have at least Δ incidences each. The full table has
at most M rows and N columns, and each full row contains at least r0
marks. A column has at most 32Δ incidences. The integer B bounds the
number of disjoint contacts with a missed member. -/

structure HighBudget (K M N r0 Δ B c r t len gap : ℕ) : Prop where
  pos : 0 < K*Δ
  width : 0 < r
  tiny : 4*M*t ≤ K*Δ
  dirty : 100*B*r ≤ K*Δ
  columns : 2048*Δ*(K+B)*r ≤ K*Δ*r0
  prune : 128*(len+2)*N*r ≤ K*Δ*r0
  fit : 64*gap ≤ r0
  room : len+2 ≤ gap
  gain : c < len*gap

namespace Receivers
variable (X : Receivers C H r0 Δ)

/-- A sampled mark of a line avoiding P. -/
def Free (P : Finset V) (i : Fin m) (y : V) : Prop :=
  ∃ e : (i,y) ∈ X.E, Disjoint (X.spoke e).verts P

/-- The two marks are retained as options at the end rows of the
eventual chain. -/
def Ports (U P : Finset V) (i : Fin m) : Prop :=
  ∃ y ∈ U, ∃ z ∈ U, y ≠ z ∧ X.Free P i y ∧ X.Free P i z

/-- Full rows with all remaining spokes clean, outside the ordinary
sample's entire donor list W. -/
structure CleanRows (W U P : Finset V) (S : Finset (Fin m)) (T : Table V m) : Prop where
  sub : T ⊆ X.E
  rows : Table.rows T ⊆ S
  away : ∀ i ∈ Table.rows T, Disjoint (R.row i).J P
  ports : ∀ i ∈ Table.rows T, X.Ports U P i
  off : Disjoint (Table.gates T) W
  free : ∀ i y, (i,y) ∈ T → X.Free P i y

/-- Row body without its terminal vertices. -/
abbrev body (R : Search.Field G F D m s L) (i : Fin m) :=
  (R.row i).C ∪ (R.row i).J

theorem body_disjoint {i j : Fin m} (hi : i ≠ j) :
    Disjoint (body R i) (body R j) := by
  refine disjoint_union_left.mpr ⟨R.cells hi,disjoint_union_right.mpr ⟨?_,R.starts hi⟩⟩
  exact (R.cells hi.symm).symm.mono_left subset_union_right

theorem gates_off_body {i : Fin m} (hi : i ∈ Table.rows X.E) :
    Disjoint (Table.gates X.E) (body R i) := by
  have sub : Table.gates X.E ⊆ C.gates := by
    intro v hv
    obtain ⟨j,hj⟩ := Table.mem_gates.mp hv
    exact C.gate_mem (X.sub hj)
  have hrow : i ∈ C.rows := by
    obtain ⟨y,hy⟩ := Table.mem_rows.mp hi
    exact C.row_mem (X.sub hy)
  exact disjoint_union_right.mpr ⟨(R.external i).mono_left (sub.trans C.sub),
    (X.clear _ hrow).mono_left sub⟩

theorem spoke_sub {i : Fin m} {y : V} (e : (i,y) ∈ X.E) :
    (X.spoke e).verts ⊆ body R i ∪ {y} :=
  (C.via _ _ (X.sub e)).trans (union_subset_union subset_union_left (Subset.refl _))

theorem Free.clean {X : Receivers C H r0 Δ} {i : Fin m} {y : V} (h : X.Free P i y)
    (e : (i,y) ∈ X.E) : Disjoint (X.spoke e).verts P := by
  obtain ⟨_,h⟩ := h
  exact h

theorem Free.mem {X : Receivers C H r0 Δ} {i : Fin m} {y : V} (h : X.Free P i y) :
    (i,y) ∈ X.E := h.choose

theorem Ports.get {X : Receivers C H r0 Δ} {i : Fin m} (a : X.Ports U P i) (v : V) :
    ∃ y ∈ U, y ≠ v ∧ X.Free P i y := by
  obtain ⟨y,hy,z,hz,ne,fy,fz⟩ := a
  by_cases e : y=v
  · exact ⟨z,hz,e ▸ ne.symm,fz⟩
  exact ⟨y,hy,e,fy⟩

end Receivers

end LargeTransversals.Upper.Physical

end

end

section

noncomputable section

namespace LargeTransversals.Upper.Physical
open SimpleGraph Finset

variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : Set (Finset V)} {D H W U Z P J : Finset V} {m s L b T r0 Δ σ : ℕ}
    {R : Search.Field G F D m s L} {A : LineFamily R b T} {C : Class A}

/-! ## Covering the dirty spokes by a few rows and columns -/

namespace Table

omit [Fintype V] in
private lemma more {α : Type*} {M : Table V m} {e : Fin m × V} [DecidableEq α] (f : Fin m × V → α)
      (hf : Set.InjOn f (↑M : Set (Fin m × V))) (fresh : f e ∉ M.image f) :
      Set.InjOn f (↑(insert e M) : Set (Fin m × V)) := by
    intro i hi j hj h
    rcases mem_insert.mp hi with rfl | a <;> rcases mem_insert.mp hj with rfl | b
    · rfl
    · exact (fresh (mem_image.mpr ⟨_,b,h.symm⟩)).elim
    · exact (fresh (mem_image.mpr ⟨_,a,h⟩)).elim
    · exact hf a b h

omit [Fintype V] in
theorem matching_cover (E : Table V m) :
    ∃ M ⊆ E, Set.InjOn Prod.fst (↑M : Set (Fin m × V)) ∧
      Set.InjOn Prod.snd (↑M : Set (Fin m × V)) ∧
      ∀ e ∈ E, e.1 ∈ rows M ∨ e.2 ∈ gates M := by
  classical
  let ok (M : Table V m) := Set.InjOn Prod.fst (↑M : Set (Fin m × V)) ∧
    Set.InjOn Prod.snd (↑M : Set (Fin m × V))
  let pool := E.powerset.filter ok
  have em : (∅ : Table V m) ∈ pool := by simp [pool,ok]
  obtain ⟨M,mM,best⟩ := exists_max_image pool Finset.card ⟨∅,em⟩
  obtain ⟨sub,first,last⟩ := mem_filter.mp mM
  have me := mem_powerset.mp sub
  refine ⟨M,me,first,last,?_⟩
  intro e he
  by_contra! no
  have hm : e ∉ M := fun h => no.1 (mem_image_of_mem Prod.fst h)
  have q := best (insert e M) (mem_filter.mpr
    ⟨mem_powerset.mpr (insert_subset he me),more _ first no.1,more _ last no.2⟩)
  rw [card_insert_of_notMem hm] at q
  omega

end Table

namespace Receivers

variable (X : Receivers C H r0 Δ)

theorem rowOf {i : Fin m} {y : V} (e : (i,y) ∈ X.E) : i ∈ Table.rows X.E :=
  Table.mem_rows.mpr ⟨y,e⟩

theorem gateOf {i : Fin m} {y : V} (e : (i,y) ∈ X.E) : y ∈ Table.gates X.E :=
  Table.mem_gates.mpr ⟨i,e⟩

def launch {i : Fin m} {y : V} (e : (i,y) ∈ X.E) :=
  (R.row i).J ∪ (X.spoke e).verts

theorem launch_conn {i : Fin m} {y : V} (e : (i,y) ∈ X.E) :
    ConnectedOn G (X.launch e) := by
  exact (walk_connectedOn (R.row i).path).union (walk_connectedOn (X.spoke e).p)
    (not_disjoint_iff.mpr ⟨_,X.start_mem e,(X.spoke e).x_mem⟩)

theorem launch_disjoint {i j : Fin m} {y z : V} (e : (i,y) ∈ X.E)
    (f : (j,z) ∈ X.E) (ij : i ≠ j) (yz : y ≠ z) :
    Disjoint (X.launch e) (X.launch f) := by
  refine disjoint_union_left.mpr ⟨disjoint_union_right.mpr ⟨R.starts ij,?_⟩,
    disjoint_union_right.mpr ⟨?_,C.disjoint (X.sub e) (X.sub f) yz⟩⟩
  · exact (C.off_other X.clear (X.sub f) (C.row_mem (X.sub e)) ij.symm).symm
  · exact C.off_other X.clear (X.sub e) (C.row_mem (X.sub f)) ij

/-- Any matching of dirty spokes in rows which have touched the block
gives disjoint connections from that block to the missed member. -/
theorem clean_exceptions (cov : X.Cover W U Z P J σ) {S : Finset (Fin m)}
    (hit : ∀ i ∈ S, ¬ Disjoint (R.row i).J J) :
    ∃ Y : Finset (Fin m), ∃ B : Finset V,
      Y.card ≤ dirt P.card (circumference G J) ∧
      B.card ≤ dirt P.card (circumference G J) ∧
      ∀ i ∈ S \ Y, ∀ y ∉ B, (i,y) ∈ X.E → X.Free P i y := by
  classical
  let dirty := X.E.filter (fun e => e.1 ∈ S ∧ ¬ X.Free P e.1 e.2)
  obtain ⟨M,ms,ri,gi,cover⟩ := Table.matching_cover dirty
  have sub : M ⊆ X.E := ms.trans (filter_subset _ _)
  let region (e : ↥M) := X.launch (i := e.val.1) (y := e.val.2) (sub e.property)
  have conn : ∀ e, ConnectedOn G (region e) := fun _ => X.launch_conn _
  have dp : ∀ e, ¬ Disjoint (region e) P := by
    intro e dis
    exact (mem_filter.mp (ms e.property)).2.2
      ⟨sub e.property,dis.mono_left subset_union_right⟩
  have dj : ∀ e, ¬ Disjoint (region e) J := by
    intro e dis
    exact hit _ (mem_filter.mp (ms e.property)).2.1 (dis.mono_left subset_union_left)
  have sep : Pairwise fun e f => Disjoint (region e) (region f) := by
    intro e f ne
    exact X.launch_disjoint _ _
      (fun h => ne (Subtype.ext (ri e.property f.property h)))
      (fun h => ne (Subtype.ext (gi e.property f.property h)))
  have bd := pollution_connected cov.member cov.block cov.long region conn dp dj sep
  rw [Fintype.card_coe] at bd
  have d : M.card ≤ dirt P.card (circumference G J) := by
    apply (Nat.le_div_iff_mul_le (by have := cov.long; omega)).mpr
    rwa [mul_comm]
  refine ⟨Table.rows M,Table.gates M,card_image_le.trans d,card_image_le.trans d,?_⟩
  intro i hi y hy e
  obtain ⟨si,no⟩ := mem_sdiff.mp hi
  by_contra bad
  exact hy ((cover (i,y) (mem_filter.mpr ⟨e,si,bad⟩)).resolve_left no)

end Receivers

end LargeTransversals.Upper.Physical

end

end

section

noncomputable section

namespace LargeTransversals.Upper.Physical
open SimpleGraph Finset

variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : Set (Finset V)} {D H W U Z P J : Finset V} {m s L b T r0 Δ σ : ℕ}
    {R : Search.Field G F D m s L} {A : LineFamily R b T} {C : Class A}

/-! ## Closing a chain through the protected network -/

namespace Receivers
variable {X : Receivers C H r0 Δ}

theorem Free.clean_end {i : Fin m} {y : V} (h : X.Free P i y) : y ∉ P := by
  obtain ⟨e,free⟩ := h
  rw [X.verts_spoke e] at free
  exact Finset.disjoint_left.mp free (mem_insert_self _ _)

theorem Cover.short (cov : X.Cover W U Z P J σ) {y z : V}
    {q : G.Walk y z} (ext : Exterior Z q) (hy : y ∈ U) (hz : z ∈ U)
    (ne : y ≠ z) (good : Disjoint q.support.toFinset P) : q.length ≤ circumference G J := by
  have cj := cov.absorb ext hy hz ne good
  obtain ⟨q',hp,sub⟩ := cov.connected.path (cov.inside_sample hy) (cov.inside_sample hz)
  have yj := cj (List.mem_toFinset.mpr q.start_mem_support)
  have zj := cj (List.mem_toFinset.mpr q.end_mem_support)
  have qj := cov.block.contains_path yj zj hp (cov.away.symm.mono_left sub)
  by_cases small : q.length < 2
  · have := cov.long
    omega
  have cyc := join_cycle ext.1 hp (by omega) (fun w hw hv =>
    ext.2 w hw (sub (List.mem_toFinset.mpr hv)))
  have cap := le_circumference cyc (H := J) (by
    rw [vertices_append,vertices_reverse]
    exact union_subset cj qj)
  rw [Walk.length_append] at cap
  omega

theorem joinSpoke_body (X : Receivers C H r0 Δ) {i : Fin m} {y z : V}
    (e : (i,y) ∈ X.E) (f : (i,z) ∈ X.E) :
    (X.joinSpoke e f).support.toFinset ⊆ insert y (insert z (body R i)) := by
  rw [X.joinSpoke_verts,X.verts_spoke e,X.verts_spoke f]
  intro w hw
  simp only [mem_union,mem_insert] at hw ⊢
  rcases hw with ((h | h) | h) | (h | h)
  · exact Or.inl h
  · exact Or.inr (Or.inr (Or.inl (X.private_sub e h)))
  · exact Or.inr (Or.inr (Or.inr (X.span_subset i y z h)))
  · exact Or.inr (Or.inl h)
  exact Or.inr (Or.inr (Or.inl (X.private_sub f h)))

theorem joinSpoke_safe (X : Receivers C H r0 Δ) {i : Fin m} {y z : V}
    (e : (i,y) ∈ X.E) (f : (i,z) ∈ X.E)
    (hJ : Disjoint (R.row i).J P) (a : X.Free P i y) (b : X.Free P i z) :
    Disjoint (X.joinSpoke e f).support.toFinset P := by
  rw [X.joinSpoke_verts,disjoint_union_left,disjoint_union_left]
  exact ⟨⟨a.clean e,hJ.mono_left (X.span_subset _ _ _)⟩,b.clean f⟩

/-- All internal labels are off the sample, while the two end labels
are on it. Traversing the chain gives a path outside the protected set
except for those two ends. -/
theorem Cover.chain_bound (cov : X.Cover W U Z P J σ) {n : ℕ}
    (x : Fin n → Fin m) (y : Fin (n+1) → V)
    (inj : Function.Injective x) (jny : Function.Injective y)
    (left : y 0 ∈ U) (right : y (Fin.last n) ∈ U) (ne : y 0 ≠ y (Fin.last n))
    (port : ∀ i, y i ∈ Table.gates X.E ∧ y i ∉ P ∧
      (y i ∈ U → i = 0 ∨ i = Fin.last n))
    (clean : ∀ i, Disjoint (R.row (x i)).J P)
    (free : ∀ i : Fin n, X.Free P (x i) (y i.castSucc) ∧ X.Free P (x i) (y i.succ)) :
    (∑ i : Fin n, Nat.dist (X.pos (x i) (y i.castSucc)) (X.pos (x i) (y i.succ))) ≤
      circumference G J := by
  let sets (i : Fin n) := body R (x i) \ P
  have hs : ∀ i, x i ∈ Table.rows X.E := fun i => X.rowOf (free i).1.mem
  have sep : Pairwise (fun i j => Disjoint (sets i) (sets j)) :=
    fun _ _ hij => Disjoint.mono sdiff_subset sdiff_subset (body_disjoint (inj.ne hij))
  have off : ∀ i j, y j ∉ sets i := fun i j a =>
    Finset.disjoint_left.mp (X.gates_off_body (hs i)) (port j).1 (mem_sdiff.mp a).1
  let length (i : Fin n) := Nat.dist (X.pos (x i) (y i.castSucc)) (X.pos (x i) (y i.succ))
  have step : ∀ i : Fin n, ∃ p : G.Walk (y i.castSucc) (y i.succ),
      p.IsPath ∧ length i ≤ p.length ∧
      p.support.toFinset ⊆ insert (y i.castSucc) (insert (y i.succ) (sets i)) := by
    intro i
    have e := (free i).1.mem
    have f := (free i).2.mem
    have ny : y i.castSucc ≠ y i.succ :=
      jny.ne (fun he => by have eq := congrArg Fin.val he; simp at eq)
    refine ⟨X.joinSpoke e f,X.joinSpoke_path e f ny,?_,?_⟩
    · unfold length
      rw [X.joinSpoke_length]
      omega
    intro v hv
    rcases mem_insert.mp (X.joinSpoke_body e f hv) with h | h
    · exact mem_insert.mpr (Or.inl h)
    refine mem_insert.mpr (Or.inr ?_)
    rcases mem_insert.mp h with h | h
    · exact mem_insert.mpr (Or.inl h)
    have safe := X.joinSpoke_safe e f (clean i) (free i).1 (free i).2
    exact mem_insert.mpr (Or.inr (mem_sdiff.mpr ⟨h, Finset.disjoint_left.mp safe hv⟩))
  obtain ⟨q,hq,len,sub⟩ := assemble y jny sets sep off length step
  refine len.trans (cov.short (q := q) ⟨hq,?_⟩ left right ne ?_)
  · intro v hv vz
    rcases mem_union.mp (sub (List.mem_toFinset.mpr hv)) with h | h
    · obtain ⟨j,_,eq⟩ := mem_image.mp h
      subst v
      have ju : y j ∈ U := by
        by_contra b
        exact Finset.disjoint_left.mp cov.gates (mem_sdiff.mpr ⟨(port j).1,b⟩) vz
      exact ((port j).2.2 ju).imp (congrArg y) (congrArg y)
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp h
    exact (Finset.disjoint_left.mp (cov.rows _ (hs i)) (mem_sdiff.mp hi).1 vz).elim
  apply Finset.disjoint_left.mpr
  intro v hv
  rcases mem_union.mp (sub hv) with h | h
  · obtain ⟨j,_,eq⟩ := mem_image.mp h
    exact eq ▸ (port j).2.1
  obtain ⟨i,_,hi⟩ := mem_biUnion.mp h
  exact (mem_sdiff.mp hi).2

end Receivers

end LargeTransversals.Upper.Physical

end

end

section

noncomputable section

namespace LargeTransversals.Upper.Physical
open SimpleGraph Finset

variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : Set (Finset V)} {D H W U Z P J : Finset V} {m s L b T r0 Δ σ : ℕ}
    {R : Search.Field G F D m s L} {A : LineFamily R b T} {C : Class A}

/-! ## Counting marked rows and the full incidence table -/

namespace HighBudget
variable {K M N B c r t len gap : ℕ}

/-- The short rows carrying a test pair remain dense even after paying for
three sets of dirty rows, the protected columns and the dirty columns. -/
theorem enough (h : HighBudget K M N r0 Δ B c r t len gap)
    {rows kept edges : ℕ} (many : K*Δ ≤ 8*r*rows)
    (drop : rows ≤ kept + 3*B) (mass : kept*r0 ≤ edges + (K+B)*(32*Δ)) :
    (8*gap)*rows + (len+2)*N < edges := by
  have posr := h.width
  have loss : 12*B ≤ rows := by
    apply le_of_mul_le_mul_left _ posr
    nlinarith only [h.dirty,many,Nat.zero_le (B*r)]
  have half : rows ≤ 2*kept := by omega
  have each : 256*Δ*(K+B) ≤ rows*r0 := by
    apply le_of_mul_le_mul_left _ (show 0 < 8*r by omega)
    nlinarith only [h.columns,Nat.mul_le_mul_right r0 many]
  have trim : 16*(len+2)*N ≤ rows*r0 := by
    apply le_of_mul_le_mul_left _ (show 0 < 8*r by omega)
    nlinarith only [h.prune,Nat.mul_le_mul_right r0 many]
  have pos : 0 < rows*r0 := by
    have p := h.pos.trans_le many
    have ps : 0 < rows := by
      by_contra! e
      rw [Nat.eq_zero_of_le_zero e,mul_zero] at p
      exact lt_irrefl _ p
    have fit := h.fit
    have room := h.room
    exact Nat.mul_pos ps (by omega)
  nlinarith only [Nat.mul_le_mul_right r0 half,each,trim,
    Nat.mul_le_mul_right rows h.fit,pos,mass]
end HighBudget

namespace Receivers
variable (X : Receivers C H r0 Δ) {r t : ℕ}

theorem many_short (many : X.Many W) (tiny : 4*(Table.rows X.E).card*t ≤ W.card*Δ)
    (bad : 2 * ∑ i ∈ (Table.rows X.E).filter (fun i => 2*r ≤ (X.marks W i).card),
          (X.marks W i).card < W.card * Δ) :
    ∃ S ⊆ Table.rows X.E, W.card * Δ ≤ 8 * r * S.card ∧
      ∀ i ∈ S, t ≤ (X.ordered W i).length := by
  let rows := Table.rows X.E
  let f (i : Fin m) := (X.marks W i).card
  let a (i : Fin m) := 2*r ≤ f i
  let b (i : Fin m) := t ≤ f i
  let short := rows.filter (fun i => ¬ a i)
  let S := short.filter b
  have es : S ⊆ rows := (filter_subset _ _).trans (filter_subset _ _)
  refine ⟨S,es,?_,fun i hi => ?_⟩
  · have h₀ := X.mark_mass many
    have h₁ := sum_filter_add_sum_filter_not rows a f
    have h₂ := sum_filter_add_sum_filter_not short b f
    have small : ∑ i ∈ short.filter (fun i => ¬ b i), f i ≤ rows.card*t := by
      apply (sum_le_sum (g := fun _ => t) (fun i hi =>
        le_of_not_ge (mem_filter.mp hi).2)).trans
      rw [sum_const,smul_eq_mul]
      exact Nat.mul_le_mul_right _ (card_le_card ((filter_subset _ _).trans (filter_subset _ _)))
    have middle : ∑ i ∈ S, f i ≤ 2*r*S.card := by
      apply (sum_le_sum (g := fun _ => 2*r) (fun i hi =>
        le_of_not_ge (mem_filter.mp (mem_filter.mp hi).1).2)).trans
      rw [sum_const,smul_eq_mul,mul_comm]
    change W.card * Δ ≤ ∑ i ∈ rows, f i at h₀
    change 2 * ∑ i ∈ rows.filter a, f i < W.card * Δ at bad
    change 4*rows.card*t ≤ W.card*Δ at tiny
    change (∑ i ∈ rows.filter a, f i) + ∑ i ∈ short, f i = _ at h₁
    change (∑ i ∈ S, f i) + _ = _ at h₂
    nlinarith only [h₀,h₁,h₂,small,middle,bad,tiny]
  · rw [X.ordered_len]
    exact (mem_filter.mp hi).2

/-- Removing a short list of terminals has a cost bounded by their
column degrees, even when the rows are selected after the donor. -/
theorem after_columns {S : Finset (Fin m)} (sub : S ⊆ Table.rows X.E) (Y : Finset V) :
    ∃ E ⊆ X.E, Table.rows E ⊆ S ∧ Disjoint (Table.gates E) Y ∧
      S.card*r0 ≤ E.card + Y.card*(32*Δ) := by
  let all := X.E.filter (fun x => x.1 ∈ S)
  let E := all.filter (fun x => x.2 ∉ Y)
  let lost := all.filter (fun x => x.2 ∈ Y)
  have ce : E ⊆ X.E := (filter_subset _ _).trans (filter_subset _ _)
  have cl : lost ⊆ X.E := (filter_subset _ _).trans (filter_subset _ _)
  refine ⟨E,ce,?_,?_,?_⟩
  · rintro i hi
    obtain ⟨y,hy⟩ := Table.mem_rows.mp hi
    exact (mem_filter.mp (mem_filter.mp hy).1).2
  · apply Finset.disjoint_left.mpr
    intro y hy
    obtain ⟨i,hi⟩ := Table.mem_gates.mp hy
    exact (mem_filter.mp hi).2
  · have tot : S.card * r0 ≤ all.card := by
      calc
        _ = ∑ _i ∈ S, r0 := by rw [sum_const,smul_eq_mul]
        _ ≤ ∑ i ∈ S, (Table.terms X.E i).card := sum_le_sum (fun i hi => X.dense i (sub hi))
        _ = all.card := by
          simp_rw [Table.terms_card]
          exact sum_card_fiberwise_eq_card_filter X.E S Prod.fst
    have cols : Table.gates lost ⊆ Y := by
      intro y hy
      obtain ⟨i,hi⟩ := Table.mem_gates.mp hy
      exact (mem_filter.mp hi).2
    have loss : lost.card ≤ Y.card * (32*Δ) :=
      (Table.columns_le lost _ (fun y hy => (card_le_card (Table.parents_mono cl y)).trans
        (X.max_degree y (Table.gates_mono cl hy)))).trans
        (Nat.mul_le_mul_right _ (card_le_card cols))
    have sum : lost.card + E.card = all.card :=
      card_filter_add_card_filter_not (s := all) (fun x => x.2 ∈ Y)
    omega
end Receivers

end LargeTransversals.Upper.Physical

end

end

section

noncomputable section

namespace LargeTransversals.Upper.Physical
open SimpleGraph Finset

variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : Set (Finset V)} {D H W U Z P J : Finset V} {m s L b T r0 Δ σ : ℕ}
    {R : Search.Field G F D m s L} {A : LineFamily R b T} {C : Class A}

namespace Receivers

variable (X : Receivers C H r0 Δ) {r t len gap : ℕ}

/-- When a test pair has placed many rows in the missed block, reopen
the full rows. Remove columns already in the donor list, so the two
terminal steps back to the donor can be chosen independently. -/
theorem full_table (cov : X.Cover W U Z P J σ)
    (h : HighBudget W.card (Table.rows X.E).card C.gates.card r0 Δ
      (dirt P.card (circumference G J)) (circumference G J) r t len gap)
    {n : ℕ} (mass : W.card * Δ ≤ 8 * r * n)
    {S : Finset (Fin m)} (sub : S ⊆ Table.rows X.E)
    (smaller : S.card ≤ n)
    (size : n ≤ S.card + 2*dirt P.card (circumference G J))
    (hit : ∀ i ∈ S, ¬Disjoint (R.row i).J J)
    (clear : ∀ i ∈ S, Disjoint (R.row i).J P)
    (port : ∀ i ∈ S, X.Ports U P i) :
    ∃ entries : Table V m, entries.Nonempty ∧ X.CleanRows W U P S entries ∧
      (∀ i ∈ Table.rows entries, 8*gap ≤ (Table.terms entries i).card) ∧
      (∀ y ∈ Table.gates entries, len+2 ≤ (Table.parents entries y).card) := by
  obtain ⟨Y,B,hy,hb,nobad⟩ := X.clean_exceptions cov hit
  obtain ⟨E,es,er,eg,em⟩ := X.after_columns
    ((sdiff_subset : S \ Y ⊆ S).trans sub) (W ∪ B)
  have rem : n ≤ (S \ Y).card + 3*dirt P.card (circumference G J) := by
    have le := card_le_card (show S ⊆ (S \ Y) ∪ Y from fun v hv => by
      by_cases a : v ∈ Y
      · exact mem_union_right _ a
      · exact mem_union_left _ (mem_sdiff.mpr ⟨hv,a⟩))
    have cap := le.trans (card_union_le _ _)
    omega
  have cut := h.enough mass rem
    (edges := E.card) (em.trans (Nat.add_le_add_left
      (Nat.mul_le_mul_right _ ((card_union_le W B).trans (Nat.add_le_add_left hb _))) _))
  have cheap : 8*gap*(Table.rows E).card + (len+2)*(Table.gates E).card < E.card := by
    have le := (card_le_card (er.trans (sdiff_subset : S \ Y ⊆ S))).trans smaller
    exact lt_of_le_of_lt (Nat.add_le_add (Nat.mul_le_mul_left _ le)
      (Nat.mul_le_mul_left _ (card_le_card (Table.gates_mono (es.trans X.sub))))) cut
  obtain ⟨T',ts,tn,_,tr,tc⟩ := Table.prune E (8*gap) (len+2) cheap
  have rows : Table.rows T' ⊆ S \ Y := (Table.rows_mono ts).trans er
  have rowS : Table.rows T' ⊆ S := rows.trans sdiff_subset
  have tg := eg.mono_left (Table.gates_mono ts)
  have tm := ts.trans es
  refine ⟨T',tn,⟨tm,rowS,fun i hi => clear i (rowS hi),fun i hi => port i (rowS hi),
    (disjoint_union_right.mp tg).1,?_⟩,tr,tc⟩
  intro i y e
  exact nobad i (rows (Table.mem_rows.mpr ⟨_,e⟩)) y
    (Finset.disjoint_left.mp (disjoint_union_right.mp tg).2 (Table.mem_gates.mpr ⟨_,e⟩)) (tm e)

end Receivers

end LargeTransversals.Upper.Physical

end

end

section

noncomputable section

namespace LargeTransversals.Upper.Physical
open SimpleGraph Finset

variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : Set (Finset V)} {D H W U Z P J : Finset V} {m s L b T r0 Δ σ : ℕ}
    {R : Search.Field G F D m s L} {A : LineFamily R b T} {C : Class A}

/-! ## A long chain across the restored rows -/

namespace Receivers
variable {X : Receivers C H r0 Δ} {S : Finset (Fin m)} {entries : Table V m}
    {len gap : ℕ}

/-- Extend a chain by one sampled label at each end. At an end row we
can use either of two retained spokes, so the two samples are distinct. -/
theorem Cover.stretch (cov : X.Cover W U Z P J σ) (rows : X.CleanRows W U P S entries)
    (x : Fin (len+2) → Fin m) (y : Fin (len+1) → V)
    (xin : Function.Injective x) (yin : Function.Injective y)
    (xmem : ∀ i, x i ∈ Table.rows entries)
    (inc : ∀ j : Fin (len+1), (x j.castSucc,y j) ∈ entries ∧ (x j.succ,y j) ∈ entries)
    (far : ∀ l : Fin len, gap ≤ Nat.dist (X.pos (x l.succ.castSucc) (y l.castSucc))
      (X.pos (x l.succ.castSucc) (y l.succ))) :
    len*gap ≤ circumference G J := by
  obtain ⟨a,ha,_,fa⟩ := (rows.ports _ (xmem 0)).get (y 0)
  obtain ⟨b,hb,ne,fb⟩ := (rows.ports _ (xmem (Fin.last _))).get a
  have noU (i : Fin (len+1)) : y i ∉ U := fun hu =>
    Finset.disjoint_left.mp rows.off (Table.mem_gates.mpr ⟨_,(inc i).1⟩) (cov.sample hu)
  let yb : Fin (len+2) → V := Fin.snoc y b
  let z : Fin (len+3) → V := Fin.cons a yb
  have ze : z 0 = a := by simp [z]
  have ze' : z (Fin.last (len+2)) = b := by
    change z (Fin.last (len+1)).succ = b
    simp [z,yb]
  have zm (i : Fin (len+1)) : z i.castSucc.succ = y i := by simp [z,yb]
  have inj : Function.Injective z := by
    apply Fin.cons_injective_of_injective
    · rintro ⟨i,hi⟩
      induction i using Fin.lastCases with
      | last =>
        rw [show yb (Fin.last _) = b by simp [yb]] at hi
        exact ne hi
      | cast i =>
        rw [show yb i.castSucc = y i by simp [yb]] at hi
        exact noU i (hi.symm ▸ ha)
    apply Fin.snoc_injective_of_injective yin
    rintro ⟨i,hi⟩
    exact noU i (hi.symm ▸ hb)
  have via : ∀ i : Fin (len+2), X.Free P (x i) (z i.castSucc) ∧
      X.Free P (x i) (z i.succ) := by
    intro i
    induction i using Fin.cases with
    | zero =>
      change X.Free P (x 0) (z 0) ∧ X.Free P (x 0) (z (Fin.castSucc (0 : Fin (len+1))).succ)
      rw [ze,zm]
      exact ⟨fa,rows.free _ _ (inc 0).1⟩
    | succ i =>
      constructor
      · rw [← Fin.succ_castSucc,zm]
        exact rows.free _ _ (inc i).2
      induction i using Fin.lastCases with
      | last =>
        change X.Free P (x (Fin.last (len+1))) (z (Fin.last (len+2)))
        rw [ze']
        exact fb
      | cast i =>
        rw [Fin.succ_castSucc,zm]
        exact rows.free _ _ (inc i.succ).1
  have all : ∀ j, z j ∈ Table.gates X.E ∧ z j ∉ P ∧
      (z j ∈ U → j = 0 ∨ j = Fin.last (len+2)) := by
    intro j
    induction j using Fin.cases with
    | zero =>
      rw [ze]
      exact ⟨X.gateOf fa.mem,fa.clean_end,fun _ => Or.inl rfl⟩
    | succ j =>
      induction j using Fin.lastCases with
      | last =>
        change z (Fin.last (len+2)) ∈ _ ∧ z (Fin.last (len+2)) ∉ _ ∧
          (z (Fin.last (len+2)) ∈ _ → _)
        rw [ze']
        exact ⟨X.gateOf fb.mem,fb.clean_end,fun _ => Or.inr rfl⟩
      | cast j =>
        rw [zm]
        have good := rows.free _ _ (inc j).1
        exact ⟨X.gateOf good.mem,good.clean_end,fun h => (noU j h).elim⟩
  have h := cov.chain_bound x z xin inj (ze.symm ▸ ha) (ze'.symm ▸ hb)
      (by rw [ze,ze']; exact ne.symm) all (fun i => rows.away _ (xmem i)) via
  let w (i : Fin (len+2)) := Nat.dist (X.pos (x i) (z i.castSucc)) (X.pos (x i) (z i.succ))
  change (∑ i, w i) ≤ _ at h
  rw [Fin.sum_univ_succ,Fin.sum_univ_castSucc] at h
  have mid : len * gap ≤ ∑ i : Fin len, w i.castSucc.succ := by
    calc
      _ = ∑ _ : Fin len, gap := by rw [sum_const,card_univ,Fintype.card_fin,smul_eq_mul]
      _ ≤ _ := by
        apply sum_le_sum
        intro i _
        dsimp only [w]
        rw [← Fin.succ_castSucc,zm,Fin.succ_castSucc,zm]
        exact far i
  omega

theorem Cover.greedy_bound (cov : X.Cover W U Z P J σ)
    (clean : X.CleanRows W U P S entries) (hn : entries.Nonempty)
    (hrow : ∀ i ∈ Table.rows entries, 8*gap ≤ (Table.terms entries i).card)
    (hcol : ∀ y ∈ Table.gates entries, len+2 ≤ (Table.parents entries y).card)
    (room : len+2 ≤ gap) :
    len*gap ≤ circumference G J := by
  have hi : ∀ i ∈ Table.rows entries, Set.InjOn (X.pos i) (Table.terms entries i) := by
    intro i _ a ha b hb
    exact X.pos_inj (clean.sub (Table.mem_terms.mp ha)) (clean.sub (Table.mem_terms.mp hb))
  have cols : ∀ y ∈ (Table.rows entries).biUnion (Table.terms entries),
      len+2 ≤ #{i ∈ Table.rows entries | y ∈ Table.terms entries i} := by
    intro y hy
    obtain ⟨i,_,hm⟩ := mem_biUnion.mp hy
    have g : y ∈ Table.gates entries := Table.terms_gates _ _ hm
    apply (hcol _ g).trans
    refine card_le_card ?_
    intro j hj
    exact mem_filter.mpr ⟨Table.parents_rows _ _ hj,Table.mem_terms.mpr (Table.mem_parents.mp hj)⟩
  obtain ⟨x,y,xi,yi,xm,both,far⟩ := Greedy.high _ _ _ (hn.image Prod.fst) hi hrow cols room
  exact cov.stretch clean x y xi yi xm (fun j =>
    ⟨Table.mem_terms.mp (both j).1,Table.mem_terms.mp (both j).2⟩) far

end Receivers

end LargeTransversals.Upper.Physical

end

end

section

noncomputable section

namespace LargeTransversals.Upper.Physical
open SimpleGraph Finset

variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : Set (Finset V)} {D H W U Z P J : Finset V} {m s L b T r0 Δ σ : ℕ}
    {R : Search.Field G F D m s L} {A : LineFamily R b T} {C : Class A}

/-! ## Two sampled marks on a full row -/

namespace Receivers

variable {X : Receivers C H r0 Δ}
variable (cov : X.Cover W U Z P J σ)

include cov in
/-- Either two sampled spokes connect through the missed block, or a
single visit to the member can be charged to the interior of this row. -/
theorem Cover.one_test {i : Fin m} (two : 2 ≤ (X.marks U i).card)
    (bad : ¬ (¬Disjoint (R.row i).J J ∧ X.Ports U P i)) :
    ∃ q : Pollution.Job G P Z U, q.p.support.toFinset \ Z ⊆ body R i := by
  obtain ⟨y,hy,z,hz,ne⟩ := one_lt_card.mp two
  obtain ⟨yu,e⟩ := X.mem_marks.mp hy
  obtain ⟨zu,f⟩ := X.mem_marks.mp hz
  have ext := X.joinSpoke_ext cov e f ne
  have hit : ¬Disjoint (X.joinSpoke e f).support.toFinset P := by
    intro good
    have all := cov.absorb ext yu zu ne good
    rw [X.joinSpoke_verts] at all good
    obtain ⟨⟨g₁,_⟩,g₂⟩ := (show
      (Disjoint (X.spoke e).verts P ∧ Disjoint (X.span i y z) P) ∧
      Disjoint (X.spoke f).verts P from by
        simpa only [disjoint_union_left] using good)
    have start := X.start_mem e
    have touch := all (mem_union_left _ (mem_union_left _ (X.spoke e).x_mem))
    exact bad ⟨not_disjoint_iff.mpr ⟨_,start,touch⟩,y,yu,z,zu,ne,⟨e,g₁⟩,⟨f,g₂⟩⟩
  refine ⟨⟨y,z,yu,zu,ne,X.joinSpoke e f,ext,hit⟩,?_⟩
  intro v hv
  obtain ⟨h,out⟩ := mem_sdiff.mp hv
  rcases mem_insert.mp (X.joinSpoke_body e f h) with h | h
  · exact (out (h.symm ▸ cov.inside_sample yu)).elim
  rcases mem_insert.mp h with h | h
  · exact (out (h.symm ▸ cov.inside_sample zu)).elim
  exact h

include cov in
/-- First use the clipping bound on pairs of marks, then use the direct
spacing estimate for any remaining row that meets P elsewhere. -/
theorem Cover.test_rows (S : Finset (Fin m)) (two : ∀ i ∈ S, 2 ≤ (X.marks U i).card) :
    ∃ T ⊆ S, S.card ≤ T.card + 2*dirt P.card (circumference G J) ∧
      (∀ i ∈ T, ¬ Disjoint (R.row i).J J) ∧ (∀ i ∈ T, Disjoint (R.row i).J P) ∧
      ∀ i ∈ T, X.Ports U P i := by
  classical
  let test (i : Fin m) := ¬Disjoint (R.row i).J J ∧ X.Ports U P i
  let good := S.filter test
  let bad := S.filter (fun i => ¬test i)
  let clean (i : Fin m) := Disjoint (R.row i).J P
  let dirty := good.filter (fun i => ¬clean i)
  let T := good.filter clean
  have dim : 0 < circumference G J := by have := cov.long; omega
  have lost : bad.card ≤ dirt P.card (circumference G J) := by
    choose q sub using fun i : ↥bad =>
      cov.one_test (two _ (mem_filter.mp i.property).1) (mem_filter.mp i.property).2
    have apart : Pairwise (fun i j => Disjoint ((q i).p.support.toFinset \ Z)
        ((q j).p.support.toFinset \ Z)) := fun i j ne =>
      Disjoint.mono (sub i) (sub j) (body_disjoint (fun e => ne (Subtype.ext e)))
    have cnt := pollution_clipped cov.member cov.block cov.inside_sample cov.away cov.long
      cov.tail cov.inside cov.separate q apart
    rw [Fintype.card_coe] at cnt
    apply (Nat.le_div_iff_mul_le dim).mpr
    rwa [mul_comm]
  have lost' : dirty.card ≤ dirt P.card (circumference G J) := by
    have cnt := pollution_connected cov.member cov.block cov.long
      (fun i : ↥dirty => (R.row i.val).J)
      (fun _ => walk_connectedOn _)
      (fun i => (mem_filter.mp i.property).2)
      (fun i => (mem_filter.mp (mem_filter.mp i.property).1).2.1)
      (fun _ _ ne => R.starts (fun e => ne (Subtype.ext e)))
    rw [Fintype.card_coe] at cnt
    apply (Nat.le_div_iff_mul_le dim).mpr
    rwa [mul_comm]
  have tested (i) (hi : i ∈ T) : test i :=
    (mem_filter.mp (mem_filter.mp hi).1).2
  refine ⟨T,(filter_subset _ _).trans (filter_subset _ _),?_,
    fun i h => (tested i h).1, fun _ h => (mem_filter.mp h).2, fun i h => (tested i h).2⟩
  have sum : good.card + bad.card = S.card :=
    card_filter_add_card_filter_not (s := S) test
  have sum' : T.card + dirty.card = good.card :=
    card_filter_add_card_filter_not (s := good) clean
  omega

end Receivers

end LargeTransversals.Upper.Physical

end

end

section

noncomputable section

namespace LargeTransversals.Upper.Physical
open SimpleGraph Finset

variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : Set (Finset V)} {D H W U Z P J : Finset V} {m s L b T r0 Δ σ : ℕ}
    {R : Search.Field G F D m s L} {A : LineFamily R b T} {C : Class A}

/-! ## Eliminating the short-row exception

The ordinary sample used for the length comparison already tests every
short row with enough donor marks. If short rows carried half of all
required incidences, restore these full rows and concatenate a chain
longer than the whole missed block's circumference. -/

namespace Receivers

theorem heavy_high (X : Receivers C H r0 Δ) {r t len gap : ℕ}
    (cov : X.Cover W U Z P J σ) (many : X.Many W)
    (h : HighBudget W.card (Table.rows X.E).card C.gates.card r0 Δ
      (dirt P.card (circumference G J)) (circumference G J) r t len gap)
    (ht : ∀ i, t ≤ (X.ordered W i).length → 2 ≤ (X.marks U i).card) :
    W.card * Δ ≤ 2 * ∑ i ∈ (Table.rows X.E).filter
      (fun i => 2*r ≤ (X.marks W i).card), (X.marks W i).card := by
  by_contra! bad
  obtain ⟨S,ss,cnt,big⟩ := X.many_short many h.tiny bad
  obtain ⟨Y,ys,loss,hit,clear,port⟩ := cov.test_rows S (fun i hi => ht i (big i hi))
  obtain ⟨_,full,clean,rows,cols⟩ := X.full_table cov h cnt (ys.trans ss)
    (card_le_card ys) loss hit clear port
  exact h.gain.not_ge (cov.greedy_bound clean full rows cols h.room)

end Receivers

end LargeTransversals.Upper.Physical

end

end
