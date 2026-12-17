module

public import LPTLCT.Upper.Physical.ShortRows
public import LPTLCT.Upper.Physical.Collect

@[expose] public section

section

noncomputable section

namespace LargeTransversals.Upper.Physical
open SimpleGraph Finset

variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : Set (Finset V)} {D H W U Z P J : Finset V} {m s L b T r0 Δ σ : ℕ}
    {R : Search.Field G F D m s L} {A : LineFamily R b T} {C : Class A}

/-! ## Several short chains across full rows

The unspent full table is tested afresh before each chain. A chain
uses five rows and four extra columns, and reserves three different
donor labels. Bounds below allow deleting all these resources before
the next test.
-/

structure Repeated (K M N r₀ Δ B R h gap : ℕ) : Prop where
  pos : 0 < K*Δ
  width : 0 < R
  degree : R ≤ Δ
  tiny : 100*M ≤ K*Δ
  dirty : 100*B*R ≤ K*Δ
  columns : 4096*Δ*(K+B)*R ≤ K*Δ*r₀
  prune : 640*N*R ≤ K*Δ*r₀
  fit : 64*gap ≤ r₀
  room : 5 ≤ gap
  fresh : 10000*h ≤ K

namespace Receivers

structure Tripod (X : Receivers C H r0 Δ) (Z P U : Finset V)
    (gap : ℕ) (entries : Table V m) where
  rows : Finset (Fin m)
  cols : Finset V
  row_sub : rows ⊆ Table.rows entries
  col_sub : cols ⊆ Table.gates entries
  few_rows : rows.card ≤ 5
  few_cols : cols.card ≤ 4
  gate : Fin 3 → V
  inj : Function.Injective gate
  chosen : ∀ a, gate a ∈ U
  privateSet : Finset V
  support : privateSet ⊆ cols ∪ rows.biUnion (body R)
  outside : Disjoint privateSet Z
  clean : Disjoint privateSet P
  route : ∀ a b, a ≠ b →
    ∃ q : G.Walk (gate a) (gate b), q.IsPath ∧ gap ≤ q.length ∧
      q.support.toFinset ⊆ insert (gate a) (insert (gate b) privateSet)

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

namespace Repeated
variable {K M N B r ht gap : ℕ}

/-- The full table on the remaining rows still pays for two-sided
pruning. At most K additional columns have been used earlier. -/
theorem enough (h : Repeated K M N r0 Δ B r ht gap)
    {rows kept edges : ℕ} (many : K*Δ ≤ 8*r*rows)
    (drop : rows ≤ kept + 3*B) (mass : kept*r0 ≤ edges + (2*K+B)*(32*Δ)) :
    (8*gap)*rows + 5*N < edges := by
  have posr := h.width
  have loss : 12*B ≤ rows := by
    apply le_of_mul_le_mul_left _ posr
    nlinarith only [h.dirty,many,Nat.zero_le (B*r)]
  have half : rows ≤ 2*kept := by omega
  have each : 256*Δ*(2*K+B) ≤ rows*r0 := by
    apply le_of_mul_le_mul_left _ (show 0 < 8*r by omega)
    nlinarith only [h.columns,Nat.mul_le_mul_right r0 many,Nat.zero_le (Δ*B*r)]
  have trim : 16*5*N ≤ rows*r0 := by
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

/-- The losses from previously used rows and labels leave a quarter
of the initial mass on short lists with three fresh labels. -/
theorem allowance (h : Repeated K M N r0 Δ B r ht gap)
    {mass long old fresh rows : ℕ}
    (total : K*Δ ≤ long + old + fresh + mass)
    (few : 2*long < K*Δ) (used : old ≤ (5*ht)*(2*r))
    (prior : fresh ≤ (3*ht)*(32*Δ)) (left : mass ≤ M*3 + rows*(2*r)) :
    K*Δ ≤ 8*r*rows := by
  have price := Nat.mul_le_mul_right Δ h.fresh
  have width := Nat.mul_le_mul_left ht h.degree
  nlinarith only [price,width,total,few,used,prior,left,h.tiny,Nat.zero_le (ht*Δ),
    Nat.zero_le M]

end Repeated

namespace Receivers
variable (X : Receivers C H r0 Δ) {r ht gap : ℕ}

/-- Every deleted gate costs at most 32Δ entries, regardless of
how it was chosen in an earlier chain. -/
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

theorem fresh_rows {B : ℕ}
    (h : Repeated W.card (Table.rows X.E).card C.gates.card r0 Δ B r ht gap)
    (many : X.Many W)
    (bad : 2 * ∑ i ∈ (Table.rows X.E).filter (fun i => 2*r ≤ (X.marks W i).card),
          (X.marks W i).card < W.card * Δ)
    (usedR : Finset (Fin m)) (usedW : Finset V)
    (uR : usedR.card ≤ 5*ht) (uW : usedW.card ≤ 3*ht) :
    ∃ S ⊆ Table.rows X.E, Disjoint S usedR ∧ W.card * Δ ≤ 8*r*S.card ∧
      ∀ i ∈ S, 3 ≤ (X.marks (W \ usedW) i).card := by
  let rows := Table.rows X.E
  let f (i : Fin m) := (X.marks W i).card
  let g (i : Fin m) := (X.marks (W \ usedW) i).card
  let a (i : Fin m) := 2*r ≤ f i
  let old (i : Fin m) := i ∈ usedR
  let b (i : Fin m) := 3 ≤ g i
  let short := rows.filter (fun i => ¬a i)
  let unused := short.filter (fun i => ¬old i)
  let S := unused.filter b
  have usub : unused ⊆ rows := (filter_subset _ _).trans (filter_subset _ _)
  have es : S ⊆ rows := (filter_subset _ _).trans usub
  have osub : short.filter old ⊆ usedR := fun _ e => (mem_filter.mp e).2
  refine ⟨S,es,Finset.disjoint_left.mpr (fun _ e => (mem_filter.mp (mem_filter.mp e).1).2),
    ?_,fun _ hi => (mem_filter.mp hi).2⟩
  have total := X.mark_mass many
  have h₁ := sum_filter_add_sum_filter_not rows a f
  have h₂ := sum_filter_add_sum_filter_not short old f
  have h₃ := sum_filter_add_sum_filter_not unused b g
  have losses : ∑ i ∈ unused, f i ≤ (∑ i ∈ unused, (X.marks usedW i).card) +
      ∑ i ∈ unused, g i := by
    rw [← sum_add_distrib]
    apply sum_le_sum
    intro i _
    refine (card_le_card ?_).trans (card_union_le (X.marks usedW i) (X.marks (W \ usedW) i))
    intro y hy
    obtain ⟨yw,ye⟩ := X.mem_marks.mp hy
    by_cases m : y ∈ usedW
    · exact mem_union_left _ (X.mem_marks.mpr ⟨m,ye⟩)
    exact mem_union_right _ (X.mem_marks.mpr ⟨mem_sdiff.mpr ⟨yw,m⟩,ye⟩)
  have lost : ∑ i ∈ short.filter old, f i ≤ (5*ht)*(2*r) := by
    apply (sum_le_sum (g := fun _ => 2*r)
      (fun i hi => le_of_not_ge (mem_filter.mp (mem_filter.mp hi).1).2)).trans
    rw [sum_const,smul_eq_mul]
    exact Nat.mul_le_mul_right _ ((card_le_card osub).trans uR)
  have left : ∑ i ∈ unused.filter (fun i => ¬b i), g i ≤ rows.card*3 := by
    apply (sum_le_sum (g := fun _ => 3) (fun i hi => le_of_not_ge (mem_filter.mp hi).2)).trans
    rw [sum_const,smul_eq_mul]
    exact Nat.mul_le_mul_right _ (card_le_card ((filter_subset _ _).trans usub))
  have right : ∑ i ∈ S, g i ≤ S.card*(2*r) := by
    apply (sum_le_sum (g := fun _ => 2*r) (fun i hi => ?_)).trans
    · rw [sum_const,smul_eq_mul]
    have less : f i ≤ 2*r :=
      le_of_not_ge (mem_filter.mp (mem_filter.mp (mem_filter.mp hi).1).1).2
    exact (card_le_card (fun _ hx => mem_inter.mpr ⟨(mem_sdiff.mp (mem_inter.mp hx).1).1,(mem_inter.mp hx).2⟩)).trans less
  change W.card * Δ ≤ ∑ i ∈ rows, f i at total
  change 2 * ∑ i ∈ rows.filter a, f i < W.card * Δ at bad
  change (∑ i ∈ rows.filter a, f i) + ∑ i ∈ short, f i = _ at h₁
  change (∑ i ∈ short.filter old, f i) + ∑ i ∈ unused, f i = _ at h₂
  change (∑ i ∈ S, g i) + _ = _ at h₃
  change (∑ i ∈ unused.filter (fun i => ¬b i), g i) ≤ (Table.rows X.E).card*3 at left
  exact h.allowance (mass := ∑ i ∈ unused, g i) (by omega) bad lost
    ((X.marks_upper unused usedW).trans (Nat.mul_le_mul_right _ uW)) (by omega)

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

/-! ## The full table before the next short chain

Rows and columns removed by earlier chains are the only permanent losses.
We discard the provisional cuts and the pruning choices after each step.
-/

namespace Receivers

structure Usable (X : Receivers C H r0 Δ) (W P : Finset V) (gap : ℕ)
    (seen : Finset (Fin m)) (used extra : Finset V) (entries : Table V m) : Prop where
  nonempty : entries.Nonempty
  sub : entries ⊆ X.E
  rows : Disjoint (Table.rows entries) seen
  cols : Disjoint (Table.gates entries) extra
  clear : ∀ i ∈ Table.rows entries, Disjoint (R.row i).J P
  off : Disjoint (Table.gates entries) W
  free : ∀ i y, (i,y) ∈ entries → X.Free P i y
  ports : ∀ i ∈ Table.rows entries, X.ThreeFresh (W \ used) P i
  hrow : ∀ i ∈ Table.rows entries, 8*gap ≤ (Table.terms entries i).card
  hcol : ∀ y ∈ Table.gates entries, 5 ≤ (Table.parents entries y).card

variable (X : Receivers C H r0 Δ) {r ht gap : ℕ}

theorem new_table (cov : X.Cover W W Z P J σ) (many : X.Many W)
    (h : Repeated W.card (Table.rows X.E).card C.gates.card r0 Δ
      (dirt P.card (circumference G J)) r ht gap)
    (bad : 2 * ∑ i ∈ (Table.rows X.E).filter (fun i => 2*r ≤ (X.marks W i).card),
          (X.marks W i).card < W.card * Δ)
    (seen : Finset (Fin m)) (used extra : Finset V)
    (smallR : seen.card ≤ 5*ht) (smallU : used.card ≤ 3*ht) (smallE : extra.card ≤ 4*ht) :
    ∃ entries : Table V m, X.Usable W P gap seen used extra entries := by
  obtain ⟨S,ss,sf,cnt,big⟩ := X.fresh_rows h many bad seen used smallR smallU
  obtain ⟨Y,ys,loss,hit,clear,ports⟩ := cov.inspect_rows sdiff_subset S big
  obtain ⟨A,B,ha,hb,nobad⟩ := X.clean_exceptions cov hit
  have subY : Y \ A ⊆ S := sdiff_subset.trans ys
  let drop := W ∪ B ∪ extra
  obtain ⟨E,es,er,eg,em⟩ := X.after_columns (subY.trans ss) drop
  have dy : Y.card ≤ (Y \ A).card + A.card := by
    have sy : Y ⊆ (Y \ A) ∪ A := by
      intro v hv
      by_cases a : v ∈ A
      · exact mem_union_right _ a
      · exact mem_union_left _ (mem_sdiff.mpr ⟨hv,a⟩)
    exact (card_le_card sy).trans (card_union_le _ _)
  have lose : S.card ≤ (Y \ A).card + 3*dirt P.card (circumference G J) := by omega
  have few : drop.card ≤ 2*W.card + dirt P.card (circumference G J) := by
    have e := card_union_le (W ∪ B) extra
    have f := card_union_le W B
    have g := h.fresh
    unfold drop
    omega
  have paid := h.enough cnt lose (em.trans
    (Nat.add_le_add_left (Nat.mul_le_mul_right _ few) _))
  have cheap : 8*gap * (Table.rows E).card + 5*(Table.gates E).card < E.card := by
    refine lt_of_le_of_lt (Nat.add_le_add ?_ ?_) paid
    · exact Nat.mul_le_mul_left _ (card_le_card (er.trans subY))
    exact Nat.mul_le_mul_left _ (card_le_card (Table.gates_mono (es.trans X.sub)))
  obtain ⟨E',sub,nemp,_,row,col⟩ := Table.prune E (8*gap) 5 cheap
  have rows := (Table.rows_mono sub).trans er
  have mem : Table.rows E' ⊆ Y := rows.trans sdiff_subset
  have avoid := eg.mono_left (Table.gates_mono sub)
  have dc : Disjoint (Table.gates E') (W ∪ B) ∧ Disjoint (Table.gates E') extra :=
    disjoint_union_right.mp avoid
  have db := disjoint_union_right.mp dc.1
  refine ⟨E',nemp,sub.trans es,sf.mono_left (mem.trans ys),dc.2,
    fun i hi => clear i (mem hi),db.1,?_,fun i hi => ports i (mem hi),row,col⟩
  intro i y e
  exact nobad i (rows (Table.mem_rows.mpr ⟨_,e⟩)) y
    (Finset.disjoint_left.mp db.2 (Table.mem_gates.mpr ⟨_,e⟩)) (es (sub e))

end Receivers

end LargeTransversals.Upper.Physical

end

end
