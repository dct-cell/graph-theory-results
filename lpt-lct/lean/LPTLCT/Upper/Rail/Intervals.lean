module

public import LPTLCT.Upper.Rail.Separation

@[expose] public section

section

namespace LargeTransversals.Upper.Sparse

open Finset

/-!
## Three contacts and the gaps left by jumps

The permutation at a row orders its two jump contacts first and its
reserved contact last. A batch consists of rows represented in the open
interval of one jump. All their reserved contacts survive every jump.
-/

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- A choice of jumps and full batches of length `t`. -/
structure Gaps (z : I → Fin 3 → ℕ) (t B : ℕ) where
  pick : I → Equiv.Perm (Fin 3)
  J : Finset I
  L : Finset (Finset I)
  strict : ∀ i ∈ J, z i (pick i 0) < z i (pick i 1)
  apart : ∀ i ∈ J, ∀ j ∈ J, i ≠ j →
    z i (pick i 1) < z j (pick j 0) ∨ z j (pick j 1) < z i (pick i 0)
  groups : ∀ g ∈ L, g.card = t ∧ Disjoint g J
  disjoint : (L : Set (Finset I)).PairwiseDisjoint id
  inside : ∀ g ∈ L, ∃ j ∈ J, ∀ i ∈ g,
    z j (pick j 0) < z i (pick i 0) ∧ z i (pick i 0) < z j (pick j 1)
  ordered : ∀ g ∈ L, ∀ e ∈ L, g ≠ e →
    (∀ i ∈ g, ∀ j ∈ e, z i (pick i 0) < z j (pick j 0)) ∨
    (∀ i ∈ g, ∀ j ∈ e, z j (pick j 0) < z i (pick i 0))
  outside : ∀ g ∈ L, ∀ i ∈ g, ∀ j ∈ J,
    z i (pick i 2) < z j (pick j 0) ∨ z j (pick j 1) < z i (pick i 2)
  count : Fintype.card I ≤ (2*B)*t*(J.card + L.card)

namespace Gaps

variable {z : I → Fin 3 → ℕ} {t B : ℕ} (r : Gaps z t B)

abbrev a (i : I) := z i (r.pick i 0)
abbrev b (i : I) := z i (r.pick i 1)
abbrev y (i : I) := z i (r.pick i 2)

end Gaps

end LargeTransversals.Upper.Sparse

end

section

namespace LargeTransversals.Upper.Sparse

open Finset SimpleGraph

/-!
## Ordered families of detours

The first contact of each unused detour is sufficient as its representative.
The selected jumps and the groups are disjoint families of detour indices.
-/

variable {I : Type*} [DecidableEq I]

/-- Jumps along a rail and disjoint, ordered batches of contacts left by
those jumps. The source indices lie in `S`. -/
structure Batches (a b : I → ℕ) (h : ℕ) (S : Finset I) where
  J : Finset I
  L : Finset (Finset I)
  jumps : J ⊆ S
  apart : ∀ i ∈ J, ∀ j ∈ J, i ≠ j → b i < a j ∨ b j < a i
  indices : ∀ g ∈ L, g ⊆ S
  groups : ∀ g ∈ L, g.card = h ∧ Disjoint g J
  disjoint : (L : Set (Finset I)).PairwiseDisjoint id
  inside : ∀ g ∈ L, ∃ j ∈ J, ∀ i ∈ g, a j < a i ∧ a i < b j
  ordered : ∀ g ∈ L, ∀ e ∈ L, g ≠ e →
    (∀ i ∈ g, ∀ j ∈ e, a i < a j) ∨ (∀ i ∈ g, ∀ j ∈ e, a j < a i)
  count : S.card ≤ h * (J.card + L.card)

end LargeTransversals.Upper.Sparse

end

section

namespace LargeTransversals.Upper.Sparse

open Finset

/-!
## Extracting ordered batches with one pass over the starts

Take the leftmost remaining interval as a jump and remove all intervals
starting in its interior. Order their first contacts and pack them in
successive batches of size `h`. Fewer than `h` starts are left over, so the
single jump accounts for these together with its own start. All remaining
intervals start strictly after the jump, and the process continues.
-/

variable {I : Type*} [DecidableEq I]

/-- The first `h` positions in an injectively labelled finite set. -/
theorem first_batch (a : I → ℕ) (ia : Function.Injective a) {h : ℕ}
    (S : Finset I) (hs : h ≤ S.card) :
    ∃ g ⊆ S, g.card = h ∧ ∀ x ∈ g, ∀ y ∈ S \ g, a x < a y := by
  induction h generalizing S with
  | zero => exact ⟨∅,empty_subset _,card_empty,by simp⟩
  | succ h ih =>
    obtain ⟨x,hx,minimal⟩ := exists_min_image S a (card_pos.mp (by omega))
    obtain ⟨g,sub,size,before⟩ := ih (S.erase x) (by rw [card_erase_of_mem hx]; omega)
    have out : x ∉ g := fun h => (mem_erase.mp (sub h)).1 rfl
    refine ⟨insert x g,insert_subset hx (sub.trans (erase_subset _ _)),?_,?_⟩
    · rw [card_insert_of_notMem out,size]
    · intro u hu y hy
      obtain ⟨hyS,ne⟩ := mem_sdiff.mp hy
      have ny : y ≠ x := fun eq => ne (mem_insert.mpr (Or.inl eq))
      rcases mem_insert.mp hu with rfl | hu'
      · exact lt_of_le_of_ne (minimal y hyS) (fun eq => ny (ia eq.symm))
      · exact before _ hu' _ (mem_sdiff.mpr ⟨mem_erase.mpr ⟨ny,hyS⟩,
          fun h => ne (mem_insert_of_mem h)⟩)

/-- All complete batches inside a single vacated interval. -/
structure Groups (a : I → ℕ) (h : ℕ) (A : Finset I) where
  L : Finset (Finset I)
  sub : ∀ g ∈ L, g ⊆ A
  size : ∀ g ∈ L, g.card = h
  disjoint : (L : Set (Finset I)).PairwiseDisjoint id
  ordered : ∀ g ∈ L, ∀ e ∈ L, g ≠ e →
    (∀ i ∈ g, ∀ j ∈ e, a i < a j) ∨ (∀ i ∈ g, ∀ j ∈ e, a j < a i)
  count : A.card < h * (L.card + 1)

/-- Discard a final incomplete batch. -/
theorem groups (a : I → ℕ) (ia : Function.Injective a) {h : ℕ} (hh : 0 < h)
    (A : Finset I) : Nonempty (Groups a h A) := by
  induction A using Finset.strongInductionOn with
  | _ A ih =>
    rcases lt_or_ge A.card h with small | large
    · exact ⟨⟨∅,by simp,by simp,by simp,by simp,by simpa using small⟩⟩
    obtain ⟨g,sub,size,before⟩ := first_batch a ia A large
    have pos : g.Nonempty := card_pos.mp (size.symm ▸ hh)
    obtain ⟨rest⟩ := ih _ (sdiff_ssubset sub pos)
    have away : ∀ e ∈ rest.L, Disjoint g e := fun e he =>
      disjoint_left.mpr fun _ hx hy => (mem_sdiff.mp (rest.sub e he hy)).2 hx
    have out : g ∉ rest.L := by
      obtain ⟨x,hx⟩ := pos
      exact fun he => disjoint_left.mp (away g he) hx hx
    refine ⟨⟨insert g rest.L,?_,?_,?_,?_,?_⟩⟩
    · intro e he
      rcases mem_insert.mp he with rfl | hr
      · exact sub
      · exact (rest.sub _ hr).trans sdiff_subset
    · intro e he
      rcases mem_insert.mp he with rfl | hr
      · exact size
      · exact rest.size e hr
    · intro e he f hf ne
      rcases mem_insert.mp he with rfl | er <;> rcases mem_insert.mp hf with rfl | fr
      · exact (ne rfl).elim
      · exact away _ fr
      · exact (away _ er).symm
      · exact rest.disjoint er fr ne
    · intro e he f hf ne
      rcases mem_insert.mp he with rfl | er <;> rcases mem_insert.mp hf with rfl | fr
      · exact (ne rfl).elim
      · exact Or.inl fun i hi j hj => before _ hi _ (rest.sub _ fr hj)
      · exact Or.inr fun i hi j hj => before _ hj _ (rest.sub _ er hi)
      · exact rest.ordered _ er _ fr ne
    · rw [card_insert_of_notMem out,Nat.mul_succ]
      have count := rest.count
      have eq := card_sdiff_add_card_eq_card sub
      omega

variable {a b : I → ℕ} {h : ℕ} {A R S : Finset I} {j : I}

/-- Combine the first jump and its batches with the data to its right. -/
theorem prepend_batches (hh : 0 < h) (strict : ∀ i, a i < b i)
    (mid : ∀ i ∈ A, a j < a i ∧ a i < b j)
    (after : ∀ i ∈ R, b j < a i) (eq : S = insert j (A ∪ R))
    (row : Groups a h A) (tail : Batches a b h R) :
    Nonempty (Batches a b h S) := by
  have jr : j ∉ R := fun hj => (after j hj).not_ge (strict j).le
  have ar : Disjoint A R := disjoint_left.mpr fun i hi hr =>
    (mid i hi).2.not_ge (after i hr).le
  have gr : ∀ g ∈ row.L, ∀ e ∈ tail.L, Disjoint g e := fun _ hg _ he =>
    ar.mono (row.sub _ hg) (tail.indices _ he)
  have alg : ∀ g ∈ row.L, ∀ e ∈ tail.L, ∀ x ∈ g, ∀ y ∈ e, a x < a y :=
    fun g hg e he x hx y hy => (mid x (row.sub g hg hx)).2.trans
      (after y (tail.indices e he hy))
  have dis : Disjoint row.L tail.L := by
    refine disjoint_left.mpr fun g hg he => ?_
    obtain ⟨i,hi⟩ := card_pos.mp (show 0 < g.card from hh.trans_eq (row.size g hg).symm)
    exact disjoint_left.mp (gr _ hg _ he) hi hi
  have no : j ∉ tail.J := fun hj => jr (tail.jumps hj)
  have lA : A ⊆ S := by rw [eq]; exact subset_union_left.trans (subset_insert _ _)
  have lR : R ⊆ S := by rw [eq]; exact subset_union_right.trans (subset_insert _ _)
  refine ⟨⟨insert j tail.J,row.L ∪ tail.L,?_,?_,?_,?_,?_,?_,?_,?_⟩⟩
  · exact insert_subset (eq ▸ mem_insert_self _ _) (tail.jumps.trans lR)
  · intro x hx y hy ne
    rcases mem_insert.mp hx with rfl | xr <;> rcases mem_insert.mp hy with rfl | yr
    · exact (ne rfl).elim
    · exact Or.inl (after y (tail.jumps yr))
    · exact Or.inr (after x (tail.jumps xr))
    · exact tail.apart _ xr _ yr ne
  · intro g hg
    exact (mem_union.mp hg).elim
      (fun l => (row.sub _ l).trans lA) (fun r => (tail.indices _ r).trans lR)
  · intro g hg
    rcases mem_union.mp hg with l | r
    · refine ⟨row.size _ l,disjoint_left.mpr ?_⟩
      intro x hx hy
      have ha := row.sub g l hx
      rcases mem_insert.mp hy with rfl | hj
      · exact (mid _ ha).1.false
      · exact disjoint_left.mp ar ha (tail.jumps hj)
    · refine ⟨(tail.groups g r).1,disjoint_left.mpr ?_⟩
      intro x hx hy
      rcases mem_insert.mp hy with rfl | hj
      · exact jr (tail.indices g r hx)
      · exact disjoint_left.mp (tail.groups _ r).2 hx hj
  · intro g hg e he ne
    rcases mem_union.mp hg with l | r <;> rcases mem_union.mp he with l' | r'
    · exact row.disjoint l l' ne
    · exact gr _ l _ r'
    · exact (gr _ l' _ r).symm
    · exact tail.disjoint r r' ne
  · intro g hg
    rcases mem_union.mp hg with l | r
    · exact ⟨j,mem_insert_self _ _,fun i hi => mid i (row.sub _ l hi)⟩
    · obtain ⟨x,hx,hg⟩ := tail.inside g r
      exact ⟨x,mem_insert_of_mem hx,hg⟩
  · intro g hg e he ne
    rcases mem_union.mp hg with l | r <;> rcases mem_union.mp he with l' | r'
    · exact row.ordered _ l _ l' ne
    · exact Or.inl (alg _ l _ r')
    · exact Or.inr fun x hx y hy => alg _ l' _ r _ hy _ hx
    · exact tail.ordered _ r _ r' ne
  · rw [card_insert_of_notMem no,card_union_of_disjoint dis,eq]
    have top := card_insert_le j (A ∪ R)
    rw [card_union_of_disjoint ar] at top
    have small := row.count
    have large := tail.count
    linarith

/-- Ordered disjoint jumps giving complete batches of prescribed size.
No hypothesis on the relative order of the right endpoints is needed. -/
theorem batches (a b : I → ℕ) (strict : ∀ i, a i < b i) (ia : Function.Injective a)
    (dis : ∀ i j, a i ≠ b j) {h : ℕ} (hh : 0 < h) (S : Finset I) :
    Nonempty (Batches a b h S) := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with rfl | pos
    · exact ⟨⟨∅,∅,by simp,by simp,by simp,by simp,by simp,by simp,by simp,by simp⟩⟩
    obtain ⟨j,hj,least⟩ := exists_min_image S a pos
    let A := (S.erase j).filter fun i => a i < b j
    let R := (S.erase j).filter fun i => ¬a i < b j
    have small : R ⊂ S := (show R ⊆ S.erase j from filter_subset _ _).trans_ssubset
      (erase_ssubset hj)
    obtain ⟨row⟩ := groups a ia hh A
    obtain ⟨tail⟩ := ih R small
    apply prepend_batches (j := j) hh strict _ _ _ row tail
    · intro i hi
      obtain ⟨mem,hb⟩ := mem_filter.mp hi
      obtain ⟨hne,hs⟩ := mem_erase.mp mem
      exact ⟨lt_of_le_of_ne (least _ hs) (fun eq => hne (ia eq.symm)),hb⟩
    · intro i hi
      exact lt_of_le_of_ne (le_of_not_gt (mem_filter.mp hi).2) (dis i j).symm
    · unfold A R
      rw [filter_union_filter_not_eq,insert_erase hj]

end LargeTransversals.Upper.Sparse

end

section

namespace LargeTransversals.Upper.Sparse

open Finset

/-!
## Global compression of triples

The binary split determines the two contacts used as a possible jump in
each retained group. All the reserved contacts of the group lie on the
other side of its cut. Since the groups occupy disjoint intervals, the
union of the oriented groups can be processed by a single application
of the ordered batching lemma.
-/

variable {I : Type*} {z : I → Fin 3 → ℕ}

/-- When the last two sorted contacts supply the jump, use the first
as the reserved contact. -/
private def rotate : Equiv.Perm (Fin 3) :=
  (Equiv.swap 0 1).trans (Equiv.swap 0 2)

private theorem orientation (z : I → Fin 3 → ℕ) (S : Finset I) (o : I → Equiv.Perm (Fin 3))
    (sorted : ∀ i ∈ S, z i (o i 0) < z i (o i 1) ∧ z i (o i 1) < z i (o i 2))
    (cut : (∀ i ∈ S, ∀ j ∈ S, z i (o i 1) < z j (o j 2)) ∨
      ∀ i ∈ S, ∀ j ∈ S, z i (o i 0) < z j (o j 1)) :
    ∃ pick : I → Equiv.Perm (Fin 3),
      (∀ i ∈ S, z i (pick i 0) < z i (pick i 1)) ∧
      ∀ i ∈ S, ∀ j ∈ S,
        z i (pick i 2) < z j (pick j 0) ∨ z j (pick j 1) < z i (pick i 2) := by
  rcases cut with left | right
  · exact ⟨o,fun i hi => (sorted i hi).1,fun i hi j hj => Or.inr (left j hj i hi)⟩
  · exact ⟨fun i => rotate.trans (o i),fun i hi => (sorted i hi).2,
      fun i hi j hj => Or.inl (right i hi j hj)⟩

variable [Fintype I] [DecidableEq I] {B t : ℕ}

theorem orient_groups (z : I → Fin 3 → ℕ)
    (inj : Function.Injective (fun x : I × Fin 3 => z x.1 x.2))
    (P : Finset (Finset I)) (good : LocalLemma.ThreeGroups z B P) :
    ∃ pick : I → Equiv.Perm (Fin 3),
      (∀ i, z i (pick i 0) < z i (pick i 1)) ∧
      ∀ i ∈ P.biUnion id, ∀ j ∈ P.biUnion id,
        z i (pick i 2) < z j (pick j 0) ∨ z j (pick j 1) < z i (pick i 2) := by
  have localChoice (X : P) : ∃ pick : I → Equiv.Perm (Fin 3),
      (∀ i ∈ X.val, z i (pick i 0) < z i (pick i 1)) ∧
      ∀ i ∈ X.val, ∀ j ∈ X.val,
        z i (pick i 2) < z j (pick j 0) ∨ z j (pick j 1) < z i (pick i 2) := by
    obtain ⟨o,s,c⟩ := good.2.2 X X.property
    exact orientation z X o s c
  have parent (i : I) (hi : i ∈ P.biUnion id) : ∃ X : P, i ∈ X.val := by
    obtain ⟨X,hx,mem⟩ := mem_biUnion.mp hi
    exact ⟨⟨X,hx⟩,mem⟩
  let select := fun X => (localChoice X).choose
  let pick := fun i => if hi : i ∈ P.biUnion id then
      select (parent i hi).choose i else Tuple.sort (z i)
  refine ⟨pick,?_,?_⟩
  · intro i
    by_cases h : i ∈ P.biUnion id
    · simp only [pick,dite_eq_left h]
      exact (localChoice _).choose_spec.1 i (parent i h).choose_spec
    · have zi : Function.Injective (z i) :=
        fun _ _ eq => congrArg Prod.snd (inj (a₁ := (i,_)) (a₂ := (i,_)) eq)
      have ordered := (Tuple.monotone_sort (z i)).strictMono_of_injective
        (zi.comp (Tuple.sort (z i)).injective)
      simp only [pick,dite_eq_right h]
      exact ordered (by decide : (0 : Fin 3) < 1)
  · intro i hi j hj
    let X := (parent i hi).choose
    let Y := (parent j hj).choose
    have hx : i ∈ X.val := (parent i hi).choose_spec
    have hy : j ∈ Y.val := (parent j hj).choose_spec
    by_cases same : X.val = Y.val
    · have eq : (parent j hj).choose = X := Subtype.ext same.symm
      simp only [pick,dite_eq_left hi,dite_eq_left hj,eq]
      exact (localChoice X).choose_spec.2 _ hx _ (same.symm ▸ hy)
    · rcases (good.1.2 X X.property Y Y.property same).2 with l | r
      · exact Or.inl (l i hx j hy _ _)
      · exact Or.inr (r i hx j hy _ _)

/-- Global selection of jumps and ordered batches from triples of
distinct contacts. -/
theorem gaps (z : I → Fin 3 → ℕ)
    (inj : Function.Injective (fun x : I × Fin 3 => z x.1 x.2))
    (ht : 2 ≤ t) (hB : 2 ≤ B) (hs : Fintype.card I * 3 ≤ 2^B) :
    Nonempty (Gaps z t B) := by
  obtain ⟨P,good⟩ := LocalLemma.three_groups z inj hB hs
  obtain ⟨p,strict,reserved⟩ := orient_groups z inj P good
  let a := fun i => z i (p i 0)
  let b := fun i => z i (p i 1)
  have ia : Function.Injective a := fun i j e =>
    congrArg Prod.fst (inj (a₁ := (i,p i 0)) (a₂ := (j,p j 0)) e)
  have dis : ∀ i j, a i ≠ b j := by
    intro i j e
    have eq := inj (a₁ := (i,p i 0)) (a₂ := (j,p j 1)) e
    have same : i = j := congrArg Prod.fst eq
    subst j
    exact (strict i).ne e
  obtain ⟨row⟩ := batches a b strict ia dis (by omega : 0 < t) (P.biUnion id)
  refine ⟨⟨p,row.J,row.L,fun i _ => strict i,row.apart,row.groups,row.disjoint,
    row.inside,row.ordered,?_,?_⟩⟩
  · intro g hg i hi j hj
    exact reserved i (row.indices g hg hi) j (row.jumps hj)
  · have disjoint : (P : Set (Finset I)).PairwiseDisjoint id :=
      fun X hx Y hy ne => (good.1.2 _ hx _ hy ne).1
    have count := row.count
    rw [card_biUnion disjoint] at count
    rw [mul_assoc]
    exact good.2.1.trans (Nat.mul_le_mul_left _ count)

end LargeTransversals.Upper.Sparse

end
