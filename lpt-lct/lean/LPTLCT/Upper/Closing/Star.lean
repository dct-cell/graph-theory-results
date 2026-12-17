module

public import LPTLCT.Upper.Closing.Blocks

/-! # Three rows through a common exit -/

@[expose] public section
noncomputable section
namespace LargeTransversals.Upper.Physical
open SimpleGraph Finset

variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : Set (Finset V)} {D H W U Y Z P J : Finset V} {m s L b T r0 Δ σ r : ℕ}
    {R : Search.Field G F D m s L} {A : LineFamily R b T} {C : Class A}

namespace Receivers

variable (X : Receivers C H r0 Δ)

/-- Every deleted gate costs at most 32Δ entries, regardless of
how it was chosen in an earlier triple. -/
theorem marks_upper (S : Finset (Fin m)) (Y : Finset V) :
    (∑ i ∈ S, (X.marks Y i).card) ≤ Y.card * (32*Δ) := by
  have mark (i : Fin m) : X.marks Y i = Y.filter (fun y => (i,y) ∈ X.E) := by
    ext y
    simp only [X.mem_marks,mem_filter]
  have lim (y : V) : (Table.parents X.E y).card ≤ 32*Δ := by
    by_cases a : y ∈ Table.gates X.E
    · exact X.max_degree y a
    · have em : Table.parents X.E y = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        exact fun i hi => a (Table.mem_gates.mpr ⟨i,Table.mem_parents.mp hi⟩)
      simp [em]
  calc
    _ ≤ ∑ i, (X.marks Y i).card := sum_le_sum_of_subset (subset_univ _)
    _ = ∑ y ∈ Y, (Table.parents X.E y).card := by
       simp_rw [mark,Table.parents,card_filter]
       rw [sum_comm]
    _ ≤ ∑ _ ∈ Y, 32*Δ := sum_le_sum (fun y _ => lim y)
    _ = _ := by rw [sum_const,smul_eq_mul]

section

variable {X : Receivers C H r0 Δ} (cov : X.Cover W W Z P J σ)
variable {S : Finset (Fin m)} {i : Fin m}

def ThreeFresh (X : Receivers C H r0 Δ) (W P : Finset V) (i : Fin m) : Prop :=
  ∃ v ⊆ X.marks W i, 3 ≤ v.card ∧ ∀ y ∈ v, X.Free P i y

include cov in
/-- A single bad job suffices. If none of the possible pairs is bad,
every one of the surviving sampled marks has a clean spoke. -/
theorem Cover.inspect (sub : U ⊆ W)
    (three : 3 ≤ (X.marks U i).card)
    (bad : ¬ (¬Disjoint (R.row i).J J ∧ X.ThreeFresh U P i)) :
    ∃ q : Pollution.Job G P Z W, q.p.support.toFinset \ Z ⊆ body R i := by
  by_contra! none
  have test (y z : V) (hy : y ∈ X.marks U i) (hz : z ∈ X.marks U i) (ne : y ≠ z) :
      ¬Disjoint (R.row i).J J ∧ X.Free P i y := by
    obtain ⟨yu,e⟩ := X.mem_marks.mp hy
    obtain ⟨zu,f⟩ := X.mem_marks.mp hz
    have ext := X.joinSpoke_ext cov e f ne
    have good : Disjoint (X.joinSpoke e f).support.toFinset P := by
      by_contra hit
      apply none ⟨y,z,sub yu,sub zu,ne,X.joinSpoke e f,ext,hit⟩
      intro v hv
      obtain ⟨h,out⟩ := mem_sdiff.mp hv
      rcases mem_insert.mp (X.joinSpoke_body e f h) with h | h
      · exact (out (h.symm ▸ cov.inside_sample (sub yu))).elim
      rcases mem_insert.mp h with h | h
      · exact (out (h.symm ▸ cov.inside_sample (sub zu))).elim
      exact h
    have all := cov.absorb ext (sub yu) (sub zu) ne good
    rw [X.joinSpoke_verts] at all good
    have start := X.start_mem e
    have touch := all (mem_union_left _ (mem_union_left _ (X.spoke e).x_mem))
    exact ⟨not_disjoint_iff.mpr ⟨_,start,touch⟩,e,good.mono_left
      (subset_union_left.trans subset_union_left)⟩
  have two : 1 < (X.marks U i).card := by omega
  obtain ⟨y,hy,z,hz,ne⟩ := one_lt_card.mp two
  refine bad ⟨(test _ _ hy hz ne).1,_,Subset.refl _,three,?_⟩
  intro v hv
  by_cases e : v = y
  · subst v
    exact (test _ _ hy hz ne).2
  exact (test _ _ hv hy e).2

include cov in
/-- All but twice the dirt allowance supply three fresh marks and a
clean row that meets the large block. -/
theorem Cover.inspect_rows (sub : U ⊆ W)
    (S : Finset (Fin m)) (three : ∀ i ∈ S, 3 ≤ (X.marks U i).card) :
    ∃ T ⊆ S, S.card ≤ T.card + 2*dirt P.card (circumference G J) ∧
      (∀ i ∈ T, ¬ Disjoint (R.row i).J J) ∧ (∀ i ∈ T, Disjoint (R.row i).J P) ∧
      ∀ i ∈ T, X.ThreeFresh U P i := by
  classical
  let test (i : Fin m) := ¬Disjoint (R.row i).J J ∧ X.ThreeFresh U P i
  let good := S.filter test
  let bad := S.filter (fun i => ¬test i)
  let clean (i : Fin m) := Disjoint (R.row i).J P
  let dirty := good.filter (fun i => ¬clean i)
  let T := good.filter clean
  have dim : 0 < circumference G J := by have := cov.long; omega
  have lost : bad.card ≤ dirt P.card (circumference G J) := by
    choose q qsub using fun i : ↥bad =>
      cov.inspect sub (three _ (mem_filter.mp i.property).1) (mem_filter.mp i.property).2
    have apart : Pairwise (fun i j => Disjoint ((q i).p.support.toFinset \ Z)
        ((q j).p.support.toFinset \ Z)) := fun i j ne =>
      Disjoint.mono (qsub i) (qsub j) (body_disjoint (fun e => ne (Subtype.ext e)))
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
end

omit [DecidableEq V] [Fintype V] in
private lemma cost_near (S : Finset V) (p : V → ℕ)
    (inj : Set.InjOn p ↑S) (z : V) (g : ℕ) :
    #{y ∈ S | Nat.dist (p y) (p z) < g} ≤ 2*g := by
  rw [← card_range (2*g)]
  refine card_le_card_of_injOn (fun y => p y + g - p z) ?_ ?_
  · intro y hy
    have inside := (mem_filter.mp hy).2
    rw [Nat.dist] at inside
    apply mem_range.mpr
    change p y + g - p z < 2*g
    omega
  intro y hy w hw eq
  obtain ⟨mem,near⟩ := mem_filter.mp hy
  obtain ⟨mem',near'⟩ := mem_filter.mp hw
  apply inj mem mem'
  rw [Nat.dist] at near near'
  dsimp only at eq
  omega

open scoped Classical

/-- A prospective centre has three possible gates in this row,
each connected by a long arm avoiding P. -/
def options (U P : Finset V) (r : ℕ) (i : Fin m) (x : V) :=
  (X.marks U i).filter fun y => r ≤ Nat.dist (X.pos i y) (X.pos i x) ∧
    X.Free P i y

def centres (U P Y : Finset V) (r : ℕ) (i : Fin m) :=
  (Table.terms X.E i).filter fun x => x ∉ Y ∧ 3 ≤ (X.options U P r i x).card

/-- In one clean row the three reserved marks exclude at most 6r
possible centres, in addition to the forbidden columns Y. -/
lemma row_cost {i : Fin m} (hi : i ∈ Table.rows X.E)
    (fresh : X.ThreeFresh U P i) (Y : Finset V) (r : ℕ) :
    r0 ≤ (X.marks Y i).card + 6*r + (X.centres U P Y r i).card := by
  obtain ⟨a,ma,ha,free⟩ := fresh
  obtain ⟨v,va,sz⟩ := exists_subset_card_eq ha
  let near (y : V) := (Table.terms X.E i).filter fun x => Nat.dist (X.pos i x) (X.pos i y) < r
  have inj : Set.InjOn (X.pos i) ↑(Table.terms X.E i) :=
    fun _ hx _ hy => X.pos_inj (Table.mem_terms.mp hx) (Table.mem_terms.mp hy)
  have budget : (v.biUnion near).card ≤ 6*r := calc
    _ ≤ ∑ y ∈ v, (near y).card := card_biUnion_le
    _ ≤ ∑ _ ∈ v, 2*r := sum_le_sum fun y _ => cost_near _ _ inj y r
    _ = 6*r := by rw [sum_const,smul_eq_mul,sz]; ring
  have cover : Table.terms X.E i ⊆ X.marks Y i ∪ v.biUnion near ∪ X.centres U P Y r i := by
    intro x hx
    by_cases ex : x ∈ Y
    · exact mem_union_left _ (mem_union_left _ (mem_inter.mpr ⟨ex,hx⟩))
    by_cases overlap : x ∈ v.biUnion near
    · exact mem_union_left _ (mem_union_right _ overlap)
    refine mem_union_right _ (mem_filter.mpr ⟨hx,ex,?_⟩)
    rw [← sz]
    apply card_le_card
    intro y hy
    refine mem_filter.mpr ⟨ma (va hy),?_,free y (va hy)⟩
    rw [Nat.dist_comm]
    exact le_of_not_gt fun h => overlap (mem_biUnion.mpr ⟨y,hy,mem_filter.mpr ⟨hx,h⟩⟩)
  exact (X.dense _ hi).trans ((card_le_card cover).trans ((card_union_le ..).trans
    (Nat.add_le_add_right ((card_union_le ..).trans (Nat.add_le_add_left budget _)) _)))


/-- Double counting forces one centre to occur in at least three rows. -/
theorem find_centre {S : Finset (Fin m)} (sub : S ⊆ Table.rows X.E)
    (fresh : ∀ i ∈ S, X.ThreeFresh U P i)
    (room : Y.card * (32*Δ) + S.card*(6*r) + 2*(Table.gates X.E).card < S.card*r0) :
    ∃ x ∈ Table.gates X.E, 3 ≤ #{i ∈ S | x ∈ X.centres U P Y r i} := by
  by_contra! small
  let f := X.centres U P Y r
  have all (i) : f i ∩ Table.gates X.E = f i := by
    apply inter_eq_left.mpr
    intro x hx
    exact X.gateOf (Table.mem_terms.mp (mem_filter.mp hx).1)
  have mass : (∑ i ∈ S, (f i).card) ≤ 2*(Table.gates X.E).card := calc
    _ = ∑ i ∈ S, (f i ∩ Table.gates X.E).card := by simp_rw [all]
    _ = ∑ x ∈ Table.gates X.E, #{i ∈ S | x ∈ f i} := Greedy.incidence_flip ..
    _ ≤ ∑ _ ∈ Table.gates X.E, 2 := sum_le_sum (fun x hx => Nat.le_of_lt_succ (small x hx))
    _ = _ := by rw [sum_const,smul_eq_mul,mul_comm]
  have tot := sum_le_sum fun i hi => X.row_cost (sub hi) (fresh i hi) Y r
  rw [sum_const,smul_eq_mul,sum_add_distrib,sum_add_distrib,sum_const,smul_eq_mul] at tot
  exact room.not_ge (tot.trans (Nat.add_le_add
    (Nat.add_le_add_right (X.marks_upper S Y) _) mass))


omit [Fintype V] in
private lemma injective_choice {n : ℕ} (s : Fin n → Finset V) (many : ∀ i, n ≤ (s i).card) :
    ∃ f : Fin n → V, Function.Injective f ∧ ∀ i, f i ∈ s i := by
  induction n with
  | zero => exact ⟨Fin.elim0,fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩
  | succ n ih =>
    obtain ⟨g,inj,mem⟩ := ih (fun i => s i.succ) (fun i => Nat.le_of_succ_le (many i.succ))
    have few : (univ.image g).card < (s 0).card := by
      refine lt_of_le_of_lt card_image_le ?_
      rw [card_univ,Fintype.card_fin]
      exact many 0
    obtain ⟨a,ha,fresh⟩ := exists_mem_notMem_of_card_lt_card few
    refine ⟨Fin.cons a g, Fin.cons_injective_of_injective ?_ inj,?_⟩
    · rintro ⟨i,eq⟩
      exact fresh (mem_image.mpr ⟨i,mem_univ _,eq⟩)
    intro i
    induction i using Fin.cases with
    | zero => simpa only [Fin.cons_zero] using ha
    | succ i => simpa only [Fin.cons_succ] using mem i

/-- Use three different rows at x. The arms meet precisely at x,
so no compatibility test is needed between different pairs. -/
theorem star (cov : X.Cover W W Z P J σ)
    {S : Finset (Fin m)} (sub : S ⊆ Table.rows X.E) (reserve : U ⊆ W)
    (clean : ∀ i ∈ S, Disjoint (R.row i).J P)
    (fresh : ∀ i ∈ S, X.ThreeFresh U P i)
    (avoid : W ⊆ Y)
    (free : ∀ i ∈ S, ∀ y ∉ Y, (i,y) ∈ X.E → X.Free P i y)
    (room : Y.card * (32*Δ) + S.card*(6*r) + 2*(Table.gates X.E).card < S.card*r0) :
    ∃ a : X.Tripod Z P r, a.Fits S U Y := by
  obtain ⟨x,hx,h⟩ := X.find_centre sub fresh room
  let I := S.filter (fun i => x ∈ X.centres U P Y r i)
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (α := Fin 3) (β := ↥I)
    (by rwa [Fintype.card_coe,Fintype.card_fin])
  let f (a : Fin 3) := (e a).val
  have fi : Function.Injective f := fun _ _ eq => e.injective (Subtype.ext eq)
  have inS (a) : f a ∈ S := (mem_filter.mp (e a).property).1
  have sel (a) : x ∈ X.centres U P Y r (f a) := (mem_filter.mp (e a).property).2
  have col (a) := Table.mem_terms.mp (mem_filter.mp (sel a)).1
  have xy : x ∉ Y := (mem_filter.mp (sel 0)).2.1
  have xz := disjoint_left.mp cov.gates (mem_sdiff.mpr ⟨hx,fun w => xy (avoid w)⟩)
  obtain ⟨g,gi,good⟩ := injective_choice (fun a => X.options U P r (f a) x)
    (fun a => (mem_filter.mp (sel a)).2.2)
  have mark (a) := X.mem_marks.mp (mem_filter.mp (good a)).1
  have arm (a) : g a ≠ x := fun he => xy (he ▸ avoid (reserve (mark a).1))
  have cc (a) := free _ (inS a) x xy (col a)
  let q (a) := X.joinSpoke (mark a).2 (col a)
  have simple (a) : (q a).IsPath := X.joinSpoke_path _ _ (arm a)
  have trace (a) : (q a).support.toFinset ⊆ insert (g a) (insert x (body R (f a))) :=
    X.joinSpoke_body _ _
  let rows := univ.image f
  let core := (({x} : Finset V) ∪ rows.biUnion (body R)) \ (Z ∪ P)
  have used (a) : (q a).support.toFinset ⊆ insert (g a) core := by
    intro v hv
    refine mem_insert.mpr (or_iff_not_imp_left.mpr fun vg => ?_)
    have np := disjoint_left.mp (X.joinSpoke_safe (mark a).2 (col a)
      (clean _ (inS a)) (mem_filter.mp (good a)).2.2 (cc a)) hv
    rcases mem_insert.mp ((mem_insert.mp (trace a hv)).resolve_left vg) with vx|hbody
    · subst v
      exact mem_sdiff.mpr ⟨mem_union_left _ (mem_singleton_self _),
        fun h => (mem_union.mp h).elim xz np⟩
    have nz := disjoint_left.mp (cov.rows _ (sub (inS a))) hbody
    exact mem_sdiff.mpr ⟨mem_union_right _
      (mem_biUnion.mpr ⟨f a,mem_image_of_mem _ (mem_univ _),hbody⟩),
      fun h => (mem_union.mp h).elim nz np⟩
  have rs : rows ⊆ S := by
    intro j hj
    obtain ⟨a,_,rfl⟩ := mem_image.mp hj
    exact inS a
  refine ⟨⟨rows,{x},rs.trans sub,singleton_subset_iff.mpr hx,
    card_image_le.trans (by simp),by simp,g,gi,?_⟩,rs,fun a => (mark a).1,by simpa using xy⟩
  intro a b ne
  refine ⟨(q a).append (q b).reverse,join_path (simple a) (simple b).reverse ?_,?_,?_⟩
  · intro v hv hw
    rw [Walk.support_reverse,List.mem_reverse] at hw
    by_contra vx
    have first := trace a (List.mem_toFinset.mpr hv)
    have second := trace b (List.mem_toFinset.mpr hw)
    simp only [mem_insert,vx,false_or] at first second
    rcases first with rfl|ha
    · apply (disjoint_left.mp (cov.rows _ (sub (inS b))) _ (cov.inside_sample (reserve (mark a).1)))
      exact second.resolve_left (gi.ne ne)
    rcases second with rfl|hb
    · exact disjoint_left.mp (cov.rows _ (sub (inS a))) ha (cov.inside_sample (reserve (mark b).1))
    exact disjoint_left.mp (body_disjoint (fi.ne ne)) ha hb
  · rw [Walk.length_append,show (q a).length = _ from X.joinSpoke_length (mark a).2 (col a)]
    have := (mem_filter.mp (good a)).2.1
    omega
  · rw [vertices_append,vertices_reverse]
    exact union_subset ((used a).trans (insert_subset_insert _ (subset_insert _ _)))
      ((used b).trans (subset_insert _ _))


end Receivers
end LargeTransversals.Upper.Physical
end
