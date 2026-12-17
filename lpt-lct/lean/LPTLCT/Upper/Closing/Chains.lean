module

public import LPTLCT.Upper.Closing.RepeatedPart1

@[expose] public section

section

noncomputable section

namespace LargeTransversals.Upper.Physical
open SimpleGraph Finset

variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : Set (Finset V)} {D H W U Z P J : Finset V} {m s L b T r0 Δ σ : ℕ}
    {R : Search.Field G F D m s L} {A : LineFamily R b T} {C : Class A}

namespace Receivers

/-! ## Realizing a prescribed interval of receiving rows

A pair of external terminals uses only the two end rows and the
intervening rows of the chain. Every intervening row contributes its
entire prescribed jump.
-/

namespace Five
variable {X : Receivers C H r0 Δ} {n gap : ℕ} {Y : Finset V}

omit [Fintype V] in
lemma injective_choice (s : Fin n → Finset V) (many : ∀ i, n ≤ (s i).card) :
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

/-- Realize all the prescribed jumps in a sequence of distinct rows.
Only the labels and the clean parts of the row bodies are used. -/
lemma rows_path (pos : 0 < n) (x : Fin n → Fin m) (z : Fin (n+1) → V)
    (xi : Function.Injective x) (zi : Function.Injective z)
    (clear : ∀ i, Disjoint (R.row (x i)).J P)
    (inc : ∀ i : Fin n, X.Free P (x i) (z i.castSucc) ∧ X.Free P (x i) (z i.succ))
    (sub : ∀ i, body R (x i) \ P ⊆ Y) :
    ∃ q : G.Walk (z 0) (z (Fin.last n)), q.IsPath ∧
      (∑ i : Fin n, Nat.dist (X.pos (x i) (z i.castSucc)) (X.pos (x i) (z i.succ))) ≤ q.length ∧
      q.support.toFinset ⊆ univ.image z ∪ Y := by
  let room (i : Fin n) := body R (x i) \ P
  have row : ∀ i, x i ∈ Table.rows X.E := fun i => X.rowOf (inc i).1.mem
  have column : ∀ j, z j ∈ Table.gates X.E := by
    intro j
    induction j using Fin.cases with
      | zero =>
        let i : Fin n := ⟨0,pos⟩
        have eq : i.castSucc = 0 := Fin.ext rfl
        rw [← eq]
        exact X.gateOf (inc i).1.mem
      | succ i => exact X.gateOf (inc i).2.mem
  have ap : Pairwise (fun i j => Disjoint (room i) (room j)) :=
    fun _ _ ne => Disjoint.mono sdiff_subset sdiff_subset (body_disjoint (xi.ne ne))
  have off : ∀ i j, z j ∉ room i := fun i j h =>
    Finset.disjoint_left.mp (X.gates_off_body (row i)) (column j) (mem_sdiff.mp h).1
  let w (i : Fin n) := Nat.dist (X.pos (x i) (z i.castSucc)) (X.pos (x i) (z i.succ))
  have step (i : Fin n) : ∃ p : G.Walk (z i.castSucc) (z i.succ),
      p.IsPath ∧ w i ≤ p.length ∧
        p.support.toFinset ⊆ insert (z i.castSucc) (insert (z i.succ) (room i)) := by
    obtain ⟨a,b⟩ := inc i
    have ne : z i.castSucc ≠ z i.succ := zi.ne (by intro eq; have := congrArg Fin.val eq; simp at this)
    refine ⟨X.joinSpoke a.mem b.mem,X.joinSpoke_path _ _ ne,?_,?_⟩
    · rw [X.joinSpoke_length]
      unfold w
      omega
    intro v hv
    have h := X.joinSpoke_body a.mem b.mem hv
    simp only [mem_insert] at h ⊢
    have dh := X.joinSpoke_safe a.mem b.mem (clear i) a b
    exact h.imp_right (Or.imp_right fun vmem =>
      mem_sdiff.mpr ⟨vmem,Finset.disjoint_left.mp dh hv⟩)
  obtain ⟨q,hq,long,inside⟩ := assemble z zi room ap off w step
  exact ⟨q,hq,long,inside.trans (union_subset_union (Subset.refl _) (biUnion_subset.mpr
    (fun i _ => sub i)))⟩

end Five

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

namespace Five
variable {X : Receivers C H r0 Δ} {n gap : ℕ} {Y : Finset V}

/-- Add the two chosen external terminals to a chain of ordinary columns.
All internal rows contribute to the lower bound, even when one of the
end rows is traversed in the reverse direction. -/
lemma passage (x : Fin (n+2) → Fin m) (y : Fin (n+1) → V)
    (xi : Function.Injective x) (yi : Function.Injective y)
    (clear : ∀ i, Disjoint (R.row (x i)).J P)
    (inc : ∀ i : Fin (n+1), X.Free P (x i.castSucc) (y i) ∧ X.Free P (x i.succ) (y i))
    (far : ∀ l : Fin n, gap ≤ Nat.dist (X.pos (x l.succ.castSucc) (y l.castSucc))
      (X.pos (x l.succ.castSucc) (y l.succ)))
    (sub : ∀ i, body R (x i) \ P ⊆ Y) (labels : ∀ i, y i ∈ Y)
    {a b : V} (ne : a ≠ b) (ao : a ∉ Y) (bo : b ∉ Y)
    (first : X.Free P (x 0) a) (last : X.Free P (x (Fin.last (n+1))) b) :
    ∃ q : G.Walk a b, q.IsPath ∧ n * gap ≤ q.length ∧
      q.support.toFinset ⊆ insert a (insert b Y) := by
  let right : Fin (n+2) → V := Fin.snoc y b
  let z : Fin (n+3) → V := Fin.cons a right
  have leftmost : z 0 = a := by simp [z]
  have rightmost : z (Fin.last (n+2)) = b := by
    change z (Fin.last (n+1)).succ = b
    simp [z,right]
  have internal (i : Fin (n+1)) : z i.castSucc.succ = y i := by simp [z,right]
  have inject : Function.Injective z := by
    apply Fin.cons_injective_of_injective
    · rintro ⟨i,hi⟩
      induction i using Fin.lastCases with
      | last =>
        rw [show right (Fin.last _) = b by simp [right]] at hi
        exact ne hi.symm
      | cast i =>
        rw [show right i.castSucc = y i by simp [right]] at hi
        exact ao (hi ▸ labels i)
    refine Fin.snoc_injective_of_injective yi ?_
    rintro ⟨i,hi⟩
    exact bo (hi ▸ labels i)
  have through : ∀ i : Fin (n+2), X.Free P (x i) (z i.castSucc) ∧
      X.Free P (x i) (z i.succ) := by
    intro i
    induction i using Fin.cases with
    | zero =>
      change X.Free P (x 0) (z 0) ∧ X.Free P (x 0) (z (Fin.castSucc (0 : Fin (n+1))).succ)
      rw [leftmost,internal]
      exact ⟨first,(inc 0).1⟩
    | succ i =>
      constructor
      · rw [← Fin.succ_castSucc,internal]
        exact (inc i).2
      induction i using Fin.lastCases with
      | last =>
        change X.Free P (x (Fin.last (n+1))) (z (Fin.last (n+2)))
        rw [rightmost]
        exact last
      | cast i =>
        rw [Fin.succ_castSucc,internal]
        exact (inc i.succ).1
  obtain ⟨q,hq,long,mem⟩ := rows_path (by omega) x z xi inject clear through sub
  refine ⟨q.copy leftmost rightmost,(Walk.isPath_copy _ _ _).mpr hq,?_,?_⟩
  · rw [Walk.length_copy]
    let w (i : Fin (n+2)) := Nat.dist (X.pos (x i) (z i.castSucc)) (X.pos (x i) (z i.succ))
    change (∑ i, w i) ≤ q.length at long
    rw [Fin.sum_univ_succ,Fin.sum_univ_castSucc] at long
    have gain : n * gap ≤ ∑ i : Fin n, w i.castSucc.succ := by
      calc
        _ = ∑ _ : Fin n, gap := by simp
        _ ≤ _ := by
          refine sum_le_sum fun i _ => ?_
          dsimp only [w]
          rw [← Fin.succ_castSucc,internal,Fin.succ_castSucc,internal]
          exact far i
    omega
  rw [Walk.support_copy]
  refine mem.trans (union_subset ?_ ((subset_insert b Y).trans (subset_insert a _)))
  intro v hv
  obtain ⟨i,_,rfl⟩ := mem_image.mp hv
  induction i using Fin.cases with
  | zero =>
    rw [leftmost]
    exact mem_insert_self _ _
  | succ j =>
    induction j using Fin.lastCases with
    | last =>
      change z (Fin.last (n+2)) ∈ _
      rw [rightmost]
      exact mem_insert_of_mem (mem_insert_self _ _)
    | cast j =>
      rw [internal]
      exact mem_insert_of_mem (mem_insert_of_mem (labels j))

end Five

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

namespace Five
variable {X : Receivers C H r0 Δ} {gap : ℕ} {Y : Finset V}

/-- The three designated rows of the five-row chain. -/
def pick (i : Fin 3) : Fin 5 := ⟨2*i.val,by omega⟩

/-- Restrict a five-row chain to the consecutive rows from the first chosen
gate to the second. At least one full jump survives. -/
lemma forward (x : Fin 5 → Fin m) (y : Fin 4 → V)
    (xi : Function.Injective x) (yi : Function.Injective y)
    (clear : ∀ i, Disjoint (R.row (x i)).J P)
    (inc : ∀ i : Fin 4, X.Free P (x i.castSucc) (y i) ∧ X.Free P (x i.succ) (y i))
    (far : ∀ l : Fin 3, gap ≤ Nat.dist (X.pos (x l.succ.castSucc) (y l.castSucc))
      (X.pos (x l.succ.castSucc) (y l.succ)))
    (sub : ∀ i, body R (x i) \ P ⊆ Y) (labels : ∀ i, y i ∈ Y)
    (gate : Fin 3 → V) (gi : Function.Injective gate)
    (away : ∀ i, gate i ∉ Y) (free : ∀ i, X.Free P (x (pick i)) (gate i))
    {a b : Fin 3} (lt : a < b) :
    ∃ q : G.Walk (gate a) (gate b), q.IsPath ∧ gap ≤ q.length ∧
      q.support.toFinset ⊆ insert (gate a) (insert (gate b) Y) := by
  let n := (pick b).val - ((pick a).val + 1)
  have space : (pick a).val + 2 ≤ (pick b).val := by simp only [pick]; omega
  have hn : 1 ≤ n := by unfold n; omega
  have bound := (pick b).isLt
  have endpos : (pick a).val + (n+1) = (pick b).val := by unfold n; omega
  let row (i : Fin (n+2)) : Fin 5 := ⟨(pick a).val + i.val,by omega⟩
  let col (i : Fin (n+1)) : Fin 4 := ⟨(pick a).val + i.val,by omega⟩
  have sr : Function.Injective row := fun _ _ eq =>
    Fin.ext (Nat.add_left_cancel (congrArg Fin.val eq))
  have sc : Function.Injective col := fun _ _ eq =>
    Fin.ext (Nat.add_left_cancel (congrArg Fin.val eq))
  have endrow : row (Fin.last (n+1)) = pick b := Fin.ext endpos
  have last : X.Free P (x (row (Fin.last (n+1)))) (gate b) := endrow.symm ▸ free b
  have jumps (l : Fin n) :
      gap ≤ Nat.dist (X.pos (x (row l.succ.castSucc)) (y (col l.castSucc)))
        (X.pos (x (row l.succ.castSucc)) (y (col l.succ))) :=
    far ⟨(pick a).val + l.val,by omega⟩
  obtain ⟨q,hq,long,mem⟩ := passage (n := n) (X := X) (Y := Y) (x ∘ row) (y ∘ col)
    (xi.comp sr) (yi.comp sc) (fun _ => clear _) (fun j => inc (col j)) jumps
    (fun _ => sub _) (fun _ => labels _) (gi.ne lt.ne) (away a) (away b) (free a) last
  exact ⟨q,hq,(Nat.le_mul_of_pos_left _ hn).trans long,mem⟩

/-- The same private set works for all six ordered pairs of gates. -/
lemma routes (x : Fin 5 → Fin m) (y : Fin 4 → V)
    (xi : Function.Injective x) (yi : Function.Injective y)
    (clear : ∀ i, Disjoint (R.row (x i)).J P)
    (inc : ∀ i : Fin 4, X.Free P (x i.castSucc) (y i) ∧ X.Free P (x i.succ) (y i))
    (far : ∀ l : Fin 3, gap ≤ Nat.dist (X.pos (x l.succ.castSucc) (y l.castSucc))
      (X.pos (x l.succ.castSucc) (y l.succ)))
    (sub : ∀ i, body R (x i) \ P ⊆ Y) (labels : ∀ i, y i ∈ Y)
    (gate : Fin 3 → V) (gi : Function.Injective gate)
    (away : ∀ i, gate i ∉ Y) (free : ∀ i, X.Free P (x (pick i)) (gate i)) :
    ∀ a b, a ≠ b →
      ∃ q : G.Walk (gate a) (gate b), q.IsPath ∧ gap ≤ q.length ∧
        q.support.toFinset ⊆ insert (gate a) (insert (gate b) Y) := by
  intro a b ne
  rcases lt_or_gt_of_ne ne with ht | ht
  · exact forward x y xi yi clear inc far sub labels gate gi away free ht
  obtain ⟨q,hq,len,mem⟩ := forward x y xi yi clear inc far sub labels gate gi away free ht
  exact ⟨q.reverse,hq.reverse,by rwa [Walk.length_reverse],by
    rw [vertices_reverse,insert_comm]
    exact mem⟩

end Five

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

/-- Choose five fresh rows in sequence, with a distinct column at each
transition. The first, third and last rows provide the three gates.
The private set may contain unused row vertices, except those on the
missed member. -/
theorem five (X : Receivers C H r0 Δ) (cov : X.Cover W W Z P J σ)
    {entries : Table V m} {used : Finset V} {gap : ℕ}
    (hn : entries.Nonempty) (sub : entries ⊆ X.E)
    (clear : ∀ i ∈ Table.rows entries, Disjoint (R.row i).J P)
    (off : Disjoint (Table.gates entries) W)
    (free : ∀ i y, (i,y) ∈ entries → X.Free P i y)
    (ports : ∀ i ∈ Table.rows entries,
      ∃ v ⊆ X.marks (W \ used) i, 3 ≤ v.card ∧ ∀ y ∈ v, X.Free P i y)
    (hrow : ∀ i ∈ Table.rows entries, 8*gap ≤ (Table.terms entries i).card)
    (hcol : ∀ y ∈ Table.gates entries, 5 ≤ (Table.parents entries y).card)
    (room : 5 ≤ gap) : Nonempty (X.Tripod Z P (W \ used) gap entries) := by
  have hi : ∀ i ∈ Table.rows entries, Set.InjOn (X.pos i) (Table.terms entries i) := by
    intro i _ a ha b hb
    exact X.pos_inj (sub (Table.mem_terms.mp ha)) (sub (Table.mem_terms.mp hb))
  have cols : ∀ y ∈ (Table.rows entries).biUnion (Table.terms entries),
      5 ≤ #{i ∈ Table.rows entries | y ∈ Table.terms entries i} := by
    intro y hy
    obtain ⟨i,_,hm⟩ := mem_biUnion.mp hy
    refine (hcol _ (Table.terms_gates _ _ hm)).trans (card_le_card ?_)
    intro j hj
    exact mem_filter.mpr ⟨Table.parents_rows _ _ hj,Table.mem_terms.mpr (Table.mem_parents.mp hj)⟩
  obtain ⟨x,y,xi,yi,xm,both,far⟩ := Greedy.high (L := 3) _ _ _ (hn.image Prod.fst)
    hi hrow cols room
  have inc : ∀ j : Fin 4, X.Free P (x j.castSucc) (y j) ∧ X.Free P (x j.succ) (y j) :=
    fun j => ⟨free _ _ (Table.mem_terms.mp (both j).1),free _ _ (Table.mem_terms.mp (both j).2)⟩
  choose s hs size live using fun i => ports _ (xm (Five.pick i))
  obtain ⟨gate,gi,chosen⟩ := Five.injective_choice s size
  have kept (i) : gate i ∈ W \ used := (X.mem_marks.mp (hs i (chosen i))).1
  let rows := univ.image x
  let names := univ.image y
  let Y := names ∪ (rows.biUnion (body R) \ P)
  have rowsub : rows ⊆ Table.rows entries := by
    intro i hi
    obtain ⟨j,_,rfl⟩ := mem_image.mp hi
    exact xm j
  have namesub : names ⊆ Table.gates entries := by
    intro v hv
    obtain ⟨j,_,rfl⟩ := mem_image.mp hv
    exact Table.terms_gates _ _ (both j).1
  have outside : Disjoint Y Z := by
    apply disjoint_union_left.mpr
    constructor
    · exact Disjoint.mono_left (fun v hv => mem_sdiff.mpr
        ⟨Table.gates_mono sub (namesub hv),Finset.disjoint_left.mp off (namesub hv)⟩) cov.gates
    · apply Finset.disjoint_left.mpr
      intro v hv hz
      obtain ⟨i,hi,h⟩ := mem_biUnion.mp (mem_sdiff.mp hv).1
      exact Finset.disjoint_left.mp (cov.rows _ (Table.rows_mono sub (rowsub hi))) h hz
  have clean : Disjoint Y P := by
    apply Finset.disjoint_left.mpr
    intro v hv
    rcases mem_union.mp hv with h | h
    · obtain ⟨j,_,rfl⟩ := mem_image.mp h
      exact (inc j).1.clean_end
    exact (mem_sdiff.mp h).2
  have inside (i) : body R (x i) \ P ⊆ Y := by
    intro v hv
    exact mem_union_right _ (mem_sdiff.mpr
      ⟨mem_biUnion.mpr ⟨x i,mem_image_of_mem _ (mem_univ _),(mem_sdiff.mp hv).1⟩,
        (mem_sdiff.mp hv).2⟩)
  have label (i) : y i ∈ Y := mem_union_left _ (mem_image_of_mem _ (mem_univ _))
  have away (i) : gate i ∉ Y :=
    Finset.disjoint_left.mp outside.symm (cov.inside_sample (mem_sdiff.mp (kept i)).1)
  refine ⟨⟨rows,names,rowsub,namesub,?_,?_,gate,gi,kept,Y,
    union_subset_union (Subset.refl _) sdiff_subset,outside,clean,?_⟩⟩
  · exact card_image_le.trans (by rw [card_univ,Fintype.card_fin])
  · exact card_image_le.trans (by rw [card_univ,Fintype.card_fin])
  exact Five.routes x y xi yi (fun _ => clear _ (xm _)) inc far inside label
    gate gi away (fun i => live i _ (chosen i))

end Receivers
end LargeTransversals.Upper.Physical

end

end
