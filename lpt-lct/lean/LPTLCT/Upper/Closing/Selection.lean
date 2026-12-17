module

public import LPTLCT.Upper.Closing.Star

/-! # Greedy selection of disjoint triples -/

@[expose] public section
noncomputable section
namespace LargeTransversals.Upper.Physical
open SimpleGraph Finset

variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : Set (Finset V)} {D H W U Y Z P J : Finset V} {m s L b T r0 Δ σ r : ℕ}
    {R : Search.Field G F D m s L} {A : LineFamily R b T} {C : Class A}


/-- Numerical bounds for the whole greedy procedure, with B the
clipping allowance, r the required length and h the number of triples. -/
structure Budget (K M N r0 Δ B r h : ℕ) : Prop where
  pos : 0 < K*Δ
  width : 0 < r
  tiny : 100*M ≤ K*Δ
  few : 100*N ≤ K*Δ
  dirty : 100*B*r ≤ K*Δ
  columns : 4096*Δ*(K+B)*r ≤ K*Δ*r0
  fit : 64*r ≤ r0
  fresh : 10000*h ≤ K
  centres : 10000*h ≤ Δ

namespace Budget

variable {K M N B h : ℕ}

/-- Losses from used rows, used labels, rows with at most two marks,
and blocks spoiled by P still leave many rows. -/
lemma mass (d : Budget K M N r0 Δ B r h) {s : ℕ}
    (bound : K*Δ ≤ 3*h*K + 3*h*(32*Δ) + M*2 + ((2*r+1)*B + s*(2*r))) :
    K*Δ ≤ 8*r*s := by
  have dirty : B ≤ B*r := Nat.le_mul_of_pos_right _ d.width
  nlinarith only [bound,dirty,d.dirty,d.tiny,Nat.mul_le_mul_right Δ d.fresh,
    Nat.mul_le_mul_right K d.centres,Nat.zero_le (K*Δ)]

lemma room (d : Budget K M N r0 Δ B r h) {s u y : ℕ}
    (many : K*Δ ≤ 8*r*s) (keep : s ≤ u + 3*B) (price : y ≤ K + h + B) :
    y*(32*Δ) + u*(6*r) + 2*N < u*r0 := by
  have loss : 12*B ≤ s := by
    apply le_of_mul_le_mul_left _ d.width
    nlinarith only [d.dirty,many,Nat.zero_le (B*r)]
  have retained : s ≤ 2*u := by omega
  have pay : y ≤ 2*(K+B) := by have := d.fresh; omega
  have cols : 256*Δ*y ≤ s*r0 := by
    apply le_of_mul_le_mul_left _ (show 0 < 8*r from Nat.mul_pos (by decide) d.width)
    nlinarith only [d.columns,Nat.mul_le_mul_right r0 many,
      Nat.mul_le_mul_right (2048*Δ*r) pay]
  nlinarith only [Nat.mul_le_mul_right r0 retained,cols,
    Nat.mul_le_mul_right u d.fit,d.few,many,Nat.mul_le_mul_left r retained,d.pos]

end Budget

namespace Receivers

variable (X : Receivers C H r0 Δ) {h : ℕ}

private theorem count_blocks {S : Finset (Fin m)} (U : Finset V) (r : ℕ) :
    ∑ i ∈ S, (X.marks U i).card ≤ (2*r+1)*(X.blocks S U r).card + S.card*(2*r) := by
  rw [X.blocks_card,mul_sum,show S.card * (2*r) = ∑ _ ∈ S, 2*r by rw [sum_const,smul_eq_mul],← sum_add_distrib]
  apply sum_le_sum
  intro i _
  have := Nat.mod_add_div (X.marks U i).card (2*r+1)
  have := Nat.mod_lt (X.marks U i).card (show 0 < 2*r+1 by omega)
  omega

/-- Count complete blocks on the rows left for the current choice. -/
private theorem rich (many : X.Many W)
    (cov : X.Cover W W Z P J σ)
    (d : Budget W.card (Table.rows X.E).card C.gates.card r0 Δ
      (dirt P.card (circumference G J)) r h)
    (seen : Finset (Fin m)) (spent : Finset V) (sr : seen.card ≤ 3*h) (sw : spent.card ≤ 3*h)
    (none : ¬ ∃ a : X.Tripod Z P r, a.Fits (Table.rows X.E \ seen) (W \ spent) Y) :
    ∃ S ⊆ Table.rows X.E \ seen, W.card*Δ ≤ 8*r*S.card ∧
      ∀ i ∈ S, 3 ≤ (X.marks (W \ spent) i).card := by
  let R' := Table.rows X.E \ seen
  let U := W \ spent
  let S := R'.filter fun i => 3 ≤ (X.marks U i).card
  let small := R'.filter fun i => ¬3 ≤ (X.marks U i).card
  have sub : S ⊆ R' := filter_subset _ _
  refine ⟨S,sub,?_,fun _ hi => (mem_filter.mp hi).2⟩
  have few := cov.few_blocks (S := S) (Y := Y) (U := U) sdiff_subset d.width
    (fun ⟨a,ha,ga,ca⟩ => none ⟨a,ha.trans sub,ga,ca⟩)
  have right := (X.count_blocks (S := S) U r).trans
    (Nat.add_le_add_right (Nat.mul_le_mul_left _ few) _)
  have left : ∑ i ∈ small, (X.marks U i).card ≤ (Table.rows X.E).card*2 := by
    apply (sum_le_sum (g := fun _ => 2) (fun i hi => Nat.le_of_lt_succ
      (lt_of_not_ge (mem_filter.mp hi).2))).trans
    rw [sum_const,smul_eq_mul]
    exact Nat.mul_le_mul_right _ (card_le_card ((filter_subset _ _).trans sdiff_subset))
  have old : ∑ i ∈ Table.rows X.E ∩ seen, (X.marks W i).card ≤ 3*h*W.card := by
    apply (sum_le_sum (g := fun _ => W.card) (fun _ _ => card_le_card inter_subset_left)).trans
    rw [sum_const,smul_eq_mul]
    exact Nat.mul_le_mul_right _ ((card_le_card inter_subset_right).trans sr)
  have lost : ∑ i ∈ R', (X.marks W i).card ≤ 3*h*(32*Δ) + ∑ i ∈ R', (X.marks U i).card := by
    apply le_trans _ (Nat.add_le_add_right
      ((X.marks_upper R' spent).trans (Nat.mul_le_mul_right (32*Δ) sw)) _)
    rw [← sum_add_distrib]
    apply sum_le_sum
    intro i _
    refine (card_le_card ?_).trans (card_union_le (X.marks spent i) (X.marks U i))
    intro y hy
    obtain ⟨yw,ye⟩ := X.mem_marks.mp hy
    by_cases m : y ∈ spent
    · exact mem_union_left _ (X.mem_marks.mpr ⟨m,ye⟩)
    exact mem_union_right _ (X.mem_marks.mpr ⟨mem_sdiff.mpr ⟨yw,m⟩,ye⟩)
  have total := X.mark_mass many
  have partition := sum_inter_add_sum_sdiff (Table.rows X.E) seen (fun i => (X.marks W i).card)
  have split : (∑ i ∈ S, (X.marks U i).card) + (∑ i ∈ small, (X.marks U i).card) =
      ∑ i ∈ R', (X.marks U i).card := sum_filter_add_sum_filter_not _ _ _
  change _ + (∑ i ∈ R', (X.marks W i).card) = _ at partition
  exact d.mass (by omega)

namespace Tripod

variable {X : Receivers C H r0 Δ} (a b : X.Tripod Z P r)

def core := (a.cols ∪ a.rows.biUnion (body R)) \ (Z ∪ P)
def labels := univ.image a.gate

lemma size : a.labels.card ≤ 3 :=
  card_image_le.trans (by rw [card_univ,Fintype.card_fin])

lemma label (j : Fin 3) : a.gate j ∈ a.labels :=
  mem_image_of_mem _ (mem_univ _)
lemma no_overlap : Disjoint a.cols (b.rows.biUnion (body R)) := by
  apply Finset.disjoint_left.mpr
  intro v hv hw
  obtain ⟨i,hi,u⟩ := mem_biUnion.mp hw
  exact Finset.disjoint_left.mp (X.gates_off_body (b.row_sub hi)) (a.col_sub hv) u

lemma disjoint (rows : Disjoint a.rows b.rows) (cols : Disjoint a.cols b.cols) :
    Disjoint a.core b.core := by
  refine Disjoint.mono sdiff_subset sdiff_subset (disjoint_union_left.mpr
    ⟨disjoint_union_right.mpr ⟨cols,a.no_overlap b⟩,
      disjoint_union_right.mpr ⟨(b.no_overlap a).symm,?_⟩⟩)
  apply Finset.disjoint_left.mpr
  intro v hv hw
  obtain ⟨i,hi,u⟩ := mem_biUnion.mp hv
  obtain ⟨j,hj,w⟩ := mem_biUnion.mp hw
  have ne : i ≠ j := fun e => Finset.disjoint_left.mp rows hi (e.symm ▸ hj)
  exact Finset.disjoint_left.mp (body_disjoint ne) u w


end Tripod

/-- At each step take a long triple in one row, if possible. Otherwise
the residual rows support a three-armed star at a single unused exit. -/
theorem one_more (cov : X.Cover W W Z P J σ) (many : X.Many W)
    (d : Budget W.card (Table.rows X.E).card C.gates.card r0 Δ
      (dirt P.card (circumference G J)) r h)
    (seen : Finset (Fin m)) (spent extra : Finset V)
    (sr : seen.card ≤ 3*h) (sw : spent.card ≤ 3*h) (sy : extra.card ≤ 1*h) :
    ∃ a : X.Tripod Z P r, (∀ j, a.gate j ∈ W) ∧ Disjoint a.rows seen ∧
      Disjoint a.labels spent ∧ Disjoint a.cols extra := by
  suffices step : ∃ a : X.Tripod Z P r, a.Fits (Table.rows X.E \ seen) (W \ spent) extra by
    obtain ⟨a,rs,gates,cols⟩ := step
    refine ⟨a,fun j => (mem_sdiff.mp (gates j)).1,
      disjoint_left.mpr (fun _ hi => (mem_sdiff.mp (rs hi)).2),disjoint_left.mpr ?_,cols⟩
    intro v hv
    obtain ⟨j,_,rfl⟩ := mem_image.mp hv
    exact (mem_sdiff.mp (gates j)).2
  by_contra none
  obtain ⟨S,ss,heavy,three⟩ := X.rich many cov d seen spent sr sw none
  obtain ⟨T,ts,keep,hit,clean,marks⟩ := cov.inspect_rows sdiff_subset S three
  obtain ⟨lost,B,lb,bb,free⟩ := X.clean_exceptions cov hit
  have retain : S.card ≤ (T \ lost).card + 3*dirt P.card (circumference G J) := by
    have : T.card ≤ (T \ lost).card + lost.card := card_le_card_sdiff_add_card
    omega
  have fee : (W ∪ extra ∪ B).card ≤ W.card + h + dirt P.card (circumference G J) := by
    have := card_union_le W extra
    have := card_union_le (W ∪ extra) B
    omega
  have ts' := (sdiff_subset (s := T) (t := lost)).trans (ts.trans ss)
  have room := d.room heavy retain fee
  have fewer : (Table.gates X.E).card ≤ C.gates.card := card_le_card (Table.gates_mono X.sub)
  have spare := lt_of_le_of_lt (Nat.add_le_add_left (Nat.mul_le_mul_left 2 fewer) _) room
  obtain ⟨a,rows,gates,cols⟩ := X.star cov (ts'.trans sdiff_subset)
    (sdiff_subset (s := W) (t := spent))
    (fun i hi => clean i (sdiff_subset hi)) (fun i hi => marks i (sdiff_subset hi))
    (subset_union_left.trans subset_union_left)
    (fun i hi x hx => free i hi x (fun xB => hx (mem_union_right _ xB))) spare
  exact none ⟨a,rows.trans ts',gates,cols.mono_right (subset_union_right.trans subset_union_left)⟩

private theorem union_size {Y : Type*} [DecidableEq Y] {k cap count : ℕ}
    (sets : Fin k → Finset Y) (size : ∀ i, (sets i).card ≤ cap) (le : k ≤ count) :
    (univ.biUnion sets).card ≤ cap*count := by
  refine (card_biUnion_le).trans ?_
  apply (sum_le_sum (g := fun _ => cap) (fun i _ => size i)).trans
  rw [sum_const,smul_eq_mul,card_univ,Fintype.card_fin,mul_comm]
  exact Nat.mul_le_mul_left cap le

theorem several
    (cov : X.Cover W W Z P J σ) (many : X.Many W)
    (d : Budget W.card (Table.rows X.E).card C.gates.card r0 Δ
      (dirt P.card (circumference G J)) r h)
    (k : ℕ) (le : k ≤ h) :
    ∃ a : Fin k → X.Tripod Z P r, (∀ i j, (a i).gate j ∈ W) ∧ Pairwise fun i j =>
      Disjoint (a i).core (a j).core ∧
      Disjoint (a i).labels (a j).labels := by
  induction k with
  | zero => exact ⟨Fin.elim0,fun i => Fin.elim0 i,fun i _ _ => Fin.elim0 i⟩
  | succ k ih =>
    have lt := (Nat.le_succ k).trans le
    obtain ⟨f,gates,sep⟩ := ih lt
    obtain ⟨p,pg,pr,pu,pc⟩ := X.one_more cov many d
      (univ.biUnion fun i => (f i).rows) (univ.biUnion fun i => (f i).labels)
      (univ.biUnion fun i => (f i).cols)
      (union_size _ (fun i => (f i).few_rows) lt)
      (union_size _ (fun i => (f i).size) lt)
      (union_size _ (fun i => (f i).few_cols) lt)
    have apex (i : Fin k) : Disjoint p.core (f i).core ∧
        Disjoint p.labels (f i).labels := by
      refine ⟨p.disjoint _ (pr.mono_right ?_) (pc.mono_right ?_),pu.mono_right ?_⟩
      · exact fun _ hi => mem_biUnion.mpr ⟨i,mem_univ _,hi⟩
      · exact fun _ hi => mem_biUnion.mpr ⟨i,mem_univ _,hi⟩
      · exact fun _ hi => mem_biUnion.mpr ⟨i,mem_univ _,hi⟩
    refine ⟨Fin.cons p f,?_,?_⟩
    · intro i
      induction i using Fin.cases with
      | zero => exact pg
      | succ i => exact gates i
    intro i j ne
    induction i using Fin.cases <;> induction j using Fin.cases
    · exact (ne rfl).elim
    · rename_i j
      rw [Fin.cons_zero,Fin.cons_succ]
      exact apex j
    · rename_i i
      rw [Fin.cons_zero,Fin.cons_succ]
      exact And.intro (apex i).1.symm (apex i).2.symm
    · rename_i i j
      rw [Fin.cons_succ,Fin.cons_succ]
      exact sep (i := i) (j := j) (fun eq => ne (congrArg Fin.succ eq))


theorem cables (cov : X.Cover W W Z P J σ) (many : X.Many W)
    (d : Budget W.card (Table.rows X.E).card C.gates.card r0 Δ
      (dirt P.card (circumference G J)) r h) :
    ∃ gate : Fin h → Fin 3 → V,
      Function.Injective (fun z : Fin h × Fin 3 => gate z.1 z.2) ∧
      (∀ i j, gate i j ∈ W) ∧ Nonempty (Cables G Z P gate r) := by
  obtain ⟨a,gates,sep⟩ := X.several cov many d h le_rfl
  let gate := fun i => (a i).gate
  have inj : Function.Injective (fun z : Fin h × Fin 3 => gate z.1 z.2) := by
    rintro ⟨i,x⟩ ⟨j,y⟩ same
    change gate i x = gate j y at same
    by_cases ij : i = j
    · subst j
      exact Prod.ext rfl ((a i).inj same)
    have member : gate i x ∈ (a j).labels := by rw [same]; exact (a j).label y
    exact (Finset.disjoint_left.mp (sep ij).2 ((a i).label x) member).elim
  refine ⟨gate,inj,gates,⟨?_⟩⟩
  exact {
    body := fun i => (a i).core
    apart := fun _ _ ne => (sep ne).1
    off := fun _ => disjoint_left.mpr fun _ v z => (mem_sdiff.mp v).2 (mem_union_left _ z)
    clean := fun _ => disjoint_left.mpr fun _ v p => (mem_sdiff.mp v).2 (mem_union_right _ p)
    route := fun i => (a i).route
  }


end Receivers
end LargeTransversals.Upper.Physical
end
