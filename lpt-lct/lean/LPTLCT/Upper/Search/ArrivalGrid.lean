module

public import LPTLCT.Upper.Search.TwoReceivers
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fintype.Prod

/-! # From a grid of arrivals to a legal test on two or four labels -/

@[expose] public section

namespace LargeTransversals.Upper.Search.Form

open Finset Pattern

abbrev Board (m n : ℕ) := Fin m → Fin n → ℕ

def incidences (z : Scene) (M : Edges) : Edges :=
  M.image fun e => (e.1,z.block e.2)

structure Actual (z : Scene) (M : Edges) (A B : Finset ℕ) (m n : ℕ) where
  y : Board m n
  t : Board m n
  hit : ∀ i a, (y i a,t i a) ∈ M
  label : ∀ i a, y i a ∈ A
  receiver : ∀ i a, z.block (t i a) ∈ B
  rows : ∀ i j, i < j → ∀ a b, y i a < y j b
  blocks : ∀ a i j, z.block (t i a) = z.block (t j a)
  order : ∀ a b, a < b → ∀ i j, z.block (t i a) < z.block (t j b)

variable {z : Scene} {M F : Edges} {X A B : Finset ℕ} {d μ m n : ℕ}

namespace Actual

theorem lift (sub : F ⊆ incidences z M) (ab : F ⊆ A ×ˢ B) (g : Grid F m n) :
    Nonempty (Actual z M A B m n) := by
  have contact (i : Fin m) (a : Fin n) :
      ∃ x, (g.row i a,x) ∈ M ∧ z.block x = g.col a := by
    obtain ⟨⟨p,x⟩,hm,he⟩ := mem_image.mp (sub (g.edge i a))
    obtain ⟨hp,hb⟩ := Prod.mk.inj he
    change p = g.row i a at hp
    exact ⟨x,hp ▸ hm,hb⟩
  choose t ht using contact
  refine ⟨⟨g.row,t,fun i a => (ht i a).1,
    fun i a => (mem_product.mp (ab (g.edge i a))).1,?_,g.before,?_,?_⟩⟩
  · intro i a
    rw [(ht i a).2]
    exact (mem_product.mp (ab (g.edge i a))).2
  · exact fun a i j => (ht i a).2.trans (ht j a).2.symm
  · intro a b h i j
    rw [(ht i a).2,(ht j b).2]
    exact g.columns h

variable (R : Actual z M A B m n)

def select {u v : ℕ} {ι : Fin u → Fin m} {κ : Fin v → Fin n}
    (hi : StrictMono ι) (hk : StrictMono κ) : Actual z M A B u v where
  y i a := R.y (ι i) (κ a)
  t i a := R.t (ι i) (κ a)
  hit i a := R.hit (ι i) (κ a)
  label i a := R.label (ι i) (κ a)
  receiver i a := R.receiver (ι i) (κ a)
  rows i j h a b := R.rows (ι i) (ι j) (hi h) (κ a) (κ b)
  blocks a i j := R.blocks (κ a) (ι i) (ι j)
  order a b h i j := R.order (κ a) (κ b) (hk h) (ι i) (ι j)

theorem ordered (h : Distinct z X M d μ) :
    ∀ a b, a < b → ∀ i j, R.t i a < R.t j b :=
  fun a b hab i j => lt_of_not_ge fun hle =>
    (R.order a b hab i j).not_ge (h.ordered hle)

theorem distinct (h : Distinct z X M d μ) :
    ∀ i j, i < j → ∀ a, R.t i a ≠ R.t j a := by
  intro i j hij a he
  have eq := h.single (R.hit i a) (R.hit j a) he
  exact (R.rows _ _ hij a a).ne (congrArg Prod.fst eq)

structure Clean : Prop where
  away : ∀ i j a b, R.y j b ∉ z.starts (z.block (R.t i a))
  clear : ∀ i j, i ≠ j → ∀ a b, R.y j b ∉ z.owner (R.t i a)

/-- In a digraph of outdegree at most two, remove a vertex of indegree
at most two with all its neighbors and iterate. -/
private theorem independent {u : ℕ} (out : Fin m → Finset (Fin m))
    (few : ∀ i, (out i).card ≤ 2) (S : Finset (Fin m)) (big : 5*u ≤ S.card+4) :
    ∃ U ⊆ S, u ≤ U.card ∧ ∀ i ∈ U, ∀ j ∈ U, i ≠ j → j ∉ out i := by
  induction u generalizing S with
  | zero => exact ⟨∅,empty_subset _,Nat.zero_le _,by simp⟩
  | succ u ih =>
    let back (i) := S.filter fun j => i ∈ out j
    have sum : ∑ i ∈ S, (back i).card ≤ S.card*2 := by
      simp only [back,card_filter]
      rw [sum_comm]
      have hit (j) : (∑ i ∈ S, if i ∈ out j then 1 else 0) ≤ 2 := by
        rw [← card_filter]
        exact (card_le_card (fun _ h => (mem_filter.mp h).2)).trans (few j)
      simpa only [sum_const,smul_eq_mul] using (sum_le_sum (s := S) fun j _ => hit j)
    have pick : ∃ i ∈ S, (back i).card ≤ 2 := by
      by_contra! many
      have strict := sum_le_sum (s := S) (f := fun _ => 3) (g := fun i => (back i).card)
        (fun i hi => many i hi)
      rw [sum_const,smul_eq_mul] at strict
      omega
    obtain ⟨i,hi,low⟩ := pick
    let used := insert i (out i ∪ back i)
    have cost : used.card ≤ 5 := (card_insert_le ..).trans
      (Nat.succ_le_succ ((card_union_le ..).trans (Nat.add_le_add (few i) low)))
    have left : S.card ≤ (S \ used).card + used.card := card_le_card_sdiff_add_card
    obtain ⟨U,sub,sz,free⟩ := ih (S \ used) (by omega)
    have nowhere : i ∉ U := fun hi => (mem_sdiff.mp (sub hi)).2 (mem_insert_self ..)
    refine ⟨insert i U,insert_subset hi (sub.trans sdiff_subset),?_,?_⟩
    · rw [card_insert_of_notMem nowhere]
      omega
    intro j hj k hk ne
    rcases mem_insert.mp hj with h|jmem
    · subst j
      have kmem := (mem_insert.mp hk).resolve_left ne.symm
      exact fun hit => (mem_sdiff.mp (sub kmem)).2 (mem_insert_of_mem (mem_union_left _ hit))
    rcases mem_insert.mp hk with h|kmem
    · subst k
      exact fun hit => (mem_sdiff.mp (sub jmem)).2
        (mem_insert_of_mem (mem_union_right _ (mem_filter.mpr ⟨(mem_sdiff.mp (sub jmem)).1,hit⟩)))
    exact free _ jmem _ kmem ne

def affected (H : Finset ℕ) := univ.filter fun j => ∃ a, R.y j a ∈ H

lemma affected_le [NeZero n] (H : Finset ℕ) : (R.affected H).card ≤ H.card := by
  choose! a ha using fun j hj => (mem_filter.mp (show j ∈ R.affected H from hj)).2
  refine card_le_card_of_injOn (fun i => R.y i (a i)) (fun i h => ha i h) ?_
  intro i _ j _ eq
  rcases lt_trichotomy i j with lt|rfl|gt
  · exact ((R.rows i j lt _ _).ne eq).elim
  · rfl
  exact ((R.rows j i gt _ _).ne eq.symm).elim

theorem isolate (Q : Actual z M A B 40 2) (h : Distinct z X M d μ) :
    ∃ (f : Fin 8 → Fin 40) (hf : StrictMono f), (Q.select hf strictMono_id).Clean := by
  let banned := univ.biUnion fun a => z.starts (z.block (Q.t 0 a))
  let localAt (i) := univ.biUnion fun a => z.owner (Q.t i a)
  let out (i) := Q.affected (localAt i)
  have few : ∀ i, (out i).card ≤ 2 := by
    intro i
    apply (Q.affected_le _).trans
    simpa using card_biUnion_le_card_mul univ (fun a => z.owner (Q.t i a)) 1
      (fun a _ => h.owner _ (Q.hit i a))
  have blocked : (Q.affected banned).card ≤ 2 := by
    apply (Q.affected_le _).trans
    simpa using card_biUnion_le_card_mul univ (fun a => z.starts (z.block (Q.t 0 a))) 1
      (fun a _ => h.starts _ (Q.hit 0 a))
  have many : 5*8 ≤ (univ \ Q.affected banned).card + 4 := by
    rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin]
    omega
  obtain ⟨U,sub,size,apart⟩ := independent out few _ many
  let e := U.orderEmbOfCardLe size
  have mem (i) : e i ∈ U := U.orderEmbOfCardLe_mem size i
  refine ⟨e,e.strictMono,?_,?_⟩
  · intro i j a b he
    apply (mem_sdiff.mp (sub (mem j))).2
    refine mem_filter.mpr ⟨mem_univ _, b, mem_biUnion.mpr ⟨a,mem_univ _,?_⟩⟩
    exact Q.blocks a (e i) 0 ▸ he
  · intro i j ne a b he
    exact apart _ (mem i) _ (mem j) (e.injective.ne ne)
      (mem_filter.mpr ⟨mem_univ _,b,mem_biUnion.mpr ⟨a,mem_univ _,he⟩⟩)

private def takeFour (a b c e : Fin 8) (i : Fin 4) :=
  if i = 0 then a else if i = 1 then b else if i = 2 then c else e

private lemma four_mono {a b c e : Fin 8} (ab : a < b) (bc : b < c) (ce : c < e) :
    StrictMono (takeFour a b c e) := by
  intro i j lt
  unfold takeFour
  split_ifs <;> omega

private lemma repeat_sign (p : Fin 3 → Prop) :
    ∃ i j, i < j ∧ (p i ↔ p j) := by
  by_cases a : p 0 ↔ p 1
  · exact ⟨0,1,by decide,a⟩
  by_cases b : p 1 ↔ p 2
  · exact ⟨1,2,by decide,b⟩
  exact ⟨0,2,by decide,by tauto⟩

/-- Keep four rows of the eight. Either two land in their own order,
or four alternating landings have equal within-pair rank comparisons. -/
private theorem select_four (Q : Actual z M A B 8 2) (h : Distinct z X M d μ) :
    ∃ f : Fin 4 → Fin 8, StrictMono f ∧
      ((∃ a, Q.t (f 0) a < Q.t (f 1) a) ∨
      (Q.t (f 2) 0 < Q.t (f 0) 0 ∧ Q.t (f 3) 1 < Q.t (f 1) 1 ∧
        (z.detour (Q.y (f 0) 0) < z.detour (Q.y (f 1) 1) ↔
         z.detour (Q.y (f 2) 0) < z.detour (Q.y (f 3) 1)))) := by
  by_cases inc : ∃ i j : Fin 8, i < j ∧ j < 6 ∧ ∃ a, Q.t i a < Q.t j a
  · obtain ⟨i,j,lt,s,a,up⟩ := inc
    exact ⟨takeFour i j 6 7,four_mono lt s (by decide),Or.inl ⟨a,up⟩⟩
  have rev (i j : Fin 8) (lt : i < j) (s : j < 6) (a) : Q.t j a < Q.t i a :=
    lt_of_le_of_ne (le_of_not_gt (fun up => inc ⟨i,j,lt,s,a,up⟩))
      (Q.distinct h _ _ lt a).symm
  let a (j : Fin 3) : Fin 8 := ⟨2*j.val,by omega⟩
  let b (j : Fin 3) : Fin 8 := ⟨2*j.val+1,by omega⟩
  obtain ⟨i,j,lt,agree⟩ := repeat_sign fun i => z.detour (Q.y (a i) 0) < z.detour (Q.y (b i) 1)
  have order (i) : a i < b i := Nat.lt_succ_self _
  have mid : b i < a j := by change 2*i.val+1 < 2*j.val; omega
  exact ⟨takeFour (a i) (b i) (a j) (b j),four_mono (order i) mid (order j),
    Or.inr ⟨rev _ _ ((order i).trans mid) (by change 2*j.val < 6; omega) _,
      rev _ _ (mid.trans (order j)) (by change 2*j.val+1 < 6; omega) _,agree⟩⟩

theorem witness (h : Distinct z X M d μ) (sub : F ⊆ incidences z M)
    (ab : F ⊆ A ×ˢ B) (sep : Split.Apart A B) (g : Grid F 40 2)
    (inj : Set.InjOn z.detour (X : Set ℕ)) : Nonempty (Witness z M true (2^d)) := by
  obtain ⟨Q⟩ := lift sub ab g
  obtain ⟨ι,hi,clean⟩ := isolate Q h
  let U := Q.select hi strictMono_id
  obtain ⟨f,hf,pattern⟩ := select_four U h
  let S := U.select hf strictMono_id
  have rows : RowsOrdered S.y := S.rows
  have near : Split.Apart (Split.coords S.y) ((Split.coords S.t).image z.block) := by
    refine sep.mono (Split.coords_sub S.label) ?_
    intro p hp
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hp
    obtain ⟨i,a,rfl⟩ := Split.mem_coords.mp ht
    exact S.receiver i a
  obtain ⟨turn⟩ := Split.turnInitial h rows (S.ordered h) S.hit near
  refine ⟨{
    l := turn.l
    y := S.y
    p := S.y
    t := S.t
    q := turn.q
    cut := turn.cut
    kind := turn.kind
    hit := S.hit
    rows := rows
    blocks := S.blocks
    order := S.order
    away := fun i j a b => clean.away (f i) (f j) a b
    clean := fun i j ne a b => clean.clear (f i) (f j) (hf.injective.ne ne) a b
    base := fun _ => rfl
    eligible := fun e => by contradiction
    distinct := fun e => by contradiction
    free := fun e => by contradiction
    gateTurn := turn.base
    parentTurn := turn.parent
    contactTurn := turn.contact
    certificate := ?_
  }⟩
  have kind := turn.kind.mpr rfl
  have arr := turn.arranged
  rw [kind] at arr ⊢
  apply Pattern.two_receivers arr
  · intro i j lt a b he
    exact (S.rows i j lt a b).ne (inj (h.send _ (S.hit i a)) (h.send _ (S.hit j b)) he)
  · rcases pattern with ⟨a,inc⟩|⟨l,r,ord⟩
    · exact Or.inl ⟨a,(turn.contact 0 a 1 a).mpr inc⟩
    exact Or.inr ⟨(turn.contact 2 0 0 0).mpr l,(turn.contact 3 1 1 1).mpr r,ord⟩

end Actual
end LargeTransversals.Upper.Search.Form
