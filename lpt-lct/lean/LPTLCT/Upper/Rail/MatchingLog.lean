module

public import LPTLCT.Upper.Rail.MatchingLogPart1

@[expose] public section

section

noncomputable section

namespace PolyRail.Matching.Schedule

open Finset SimpleGraph LargeTransversals.Upper LargeTransversals.Upper.Rail
open scoped Sym2

variable {V I J : Type} [DecidableEq V] {G : SimpleGraph V}
    {a b d e : V} {P : G.Walk a b} {Q : G.Walk d e} {l r : I → V}

private theorem forward (hq : Q.IsPath) {x y : V} (hx : x ∈ Q.support)
    (hy : y ∈ Q.support) (le : Q.support.idxOf x ≤ Q.support.idxOf y) :
    ∃ p : G.Walk x y, p.IsPath ∧
      p.support.toFinset = walkSpan Q (Q.support.idxOf x) (Q.support.idxOf y) ∧
      p.edges ⊆ Q.edges := by
  have bound := List.idxOf_lt_length_of_mem hy
  rw [Walk.length_support] at bound
  refine ⟨(walkSlice Q le).copy (Q.getVert_support_idxOf hx)
    (Q.getVert_support_idxOf hy),?_,?_,?_⟩
  · rw [Walk.isPath_copy]
    exact walkSlice_path hq le
  · rw [Walk.support_copy,walkSlice_verts Q le (Nat.le_of_lt_succ bound)]
  rw [Walk.edges_copy,walkSlice,Walk.edges_copy,Walk.edges_take,Walk.edges_drop]
  exact fun _ h => List.mem_of_mem_drop (List.mem_of_mem_take h)

private theorem between (hq : Q.IsPath) {x y : V} (hx : x ∈ Q.support) (hy : y ∈ Q.support) :
    ∃ p : G.Walk x y, p.IsPath ∧
      p.support.toFinset = walkSpan Q (min (Q.support.idxOf x) (Q.support.idxOf y))
        (max (Q.support.idxOf x) (Q.support.idxOf y)) ∧ p.edges ⊆ Q.edges := by
  rcases le_total (Q.support.idxOf x) (Q.support.idxOf y) with lo | lo
  · rw [min_eq_left lo,max_eq_right lo]
    exact forward hq hx hy lo
  obtain ⟨p,path,span,edges⟩ := forward hq hy hx lo
  rw [min_eq_right lo,max_eq_left lo]
  refine ⟨p.reverse,path.reverse,?_,?_⟩
  · rw [Walk.support_reverse,List.toFinset_reverse,span]
  intro z hz
  rw [Walk.edges_reverse,List.mem_reverse] at hz
  exact edges hz

variable [Fintype J] (S : Schedule (orderOn P l) (orderOn Q r) J)

private def span (i : J) : Finset V :=
  let p (c : Fin 2) := orderOn Q r (S.idx (i,c))
  walkSpan Q (min (p 0) (p 1)) (max (p 0) (p 1))

private theorem within (i : J) : S.span i ⊆ Q.support.toFinset := walkSpan_subset _ _ _

private theorem separated (hq : Q.IsPath) (hr : ∀ i, r i ∈ Q.support)
    (i j : J) (ne : i ≠ j) : Disjoint (S.span i) (S.span j) := by
  have le (i : I) : orderOn Q r i ≤ Q.length := by
    have h := List.idxOf_lt_length_of_mem (hr i)
    rw [Walk.length_support] at h
    exact Nat.le_of_lt_succ h
  have step (i j : J) (lt : ∀ c c', orderOn Q r (S.idx (i,c)) < orderOn Q r (S.idx (j,c'))) :
      Disjoint (S.span i) (S.span j) := by
    apply walkSpan_disjoint hq
    · exact max_lt (lt_min (lt 0 0) (lt 0 1)) (lt_min (lt 1 0) (lt 1 1))
    · exact max_le (le _) (le _)
  rcases S.apart i j ne with h | h
  · exact step i j h
  exact (step j i h).symm

/-- A detour goes down one matching edge, along the second rail in either
direction, and back up the other matching edge. -/
private theorem bridge (hq : Q.IsPath)
    (dis : Disjoint P.support.toFinset Q.support.toFinset)
    (hl : ∀ i, l i ∈ P.support) (hr : ∀ i, r i ∈ Q.support)
    (il : Function.Injective l) (link : ∀ i, G.Adj (l i) (r i)) (i : J) :
    ∃ p : G.Walk (l (S.idx (i,0))) (l (S.idx (i,1))), p.IsPath ∧
      p.support.toFinset ⊆ insert (l (S.idx (i,0))) (insert (l (S.idx (i,1))) (S.span i)) ∧
      (∀ u v, s(u,v) ∈ p.edges → s(u,v) ∈ Q.edges ∨
        ∃ c, s(l (S.idx (i,c)),r (S.idx (i,c))) = s(u,v)) ∧
      (∀ c, s(l (S.idx (i,c)),r (S.idx (i,c))) ∈ p.edges) := by
  let x := S.idx (i,0)
  let y := S.idx (i,1)
  obtain ⟨q,path,verts,edges⟩ := between hq (hr x) (hr y)
  change q.support.toFinset = S.span i at verts
  have off (t : I) : l t ∉ q.support := fun h => Finset.disjoint_left.mp dis
    (List.mem_toFinset.mpr (hl t)) (S.within i (verts ▸ List.mem_toFinset.mpr h))
  have ne : l x ≠ l y := fun h =>
    (by decide : (0 : Fin 2) ≠ 1) (Prod.mk.inj (S.inj (il h))).2
  refine ⟨Walk.cons (link x) (q.concat (link y).symm),?_,?_,?_,?_⟩
  · apply (Walk.cons_isPath_iff _ _).mpr
    exact ⟨(Walk.isPath_concat _).mpr ⟨path,off y⟩, by simp; exact ⟨off x,ne⟩⟩
  · rw [Walk.support_cons,Walk.support_concat,List.toFinset_cons,List.toFinset_append,
      verts]
    simp
  · intro u v h
    rw [Walk.edges_cons,Walk.edges_concat,List.concat_eq_append,List.mem_cons,
      List.mem_append,List.mem_singleton] at h
    rcases h with e | h | e
    · exact Or.inr ⟨0,e.symm⟩
    · exact Or.inl (edges h)
    · exact Or.inr ⟨1,(Sym2.eq_swap).trans e.symm⟩
  · intro c
    rw [Walk.edges_cons,Walk.edges_concat,List.concat_eq_append,List.mem_cons,
      List.mem_append,List.mem_singleton]
    fin_cases c
    · exact Or.inl rfl
    exact Or.inr (Or.inr Sym2.eq_swap)

variable [Fintype V] [DecidableEq I]

include S in
theorem realize (hp : P.IsPath) (hq : Q.IsPath)
    (dis : Disjoint P.support.toFinset Q.support.toFinset)
    (hl : ∀ i, l i ∈ P.support) (hr : ∀ i, r i ∈ Q.support)
    (il : Function.Injective l) (link : ∀ i, G.Adj (l i) (r i)) :
    ∃ (p : G.Walk a b) (T : Finset I), p.IsPath ∧
      p.support.toFinset ⊆ P.support.toFinset ∪ Q.support.toFinset ∧
      (∀ u v, s(u,v) ∈ p.edges →
        s(u,v) ∈ P.edges ∨ s(u,v) ∈ Q.edges ∨ ∃ i ∈ T, s(l i,r i) = s(u,v)) ∧
      (∀ i ∈ T, s(l i,r i) ∈ p.edges) ∧ T.card = Fintype.card J * 2 := by
  classical
  choose road simple inside allowed crosses using S.bridge hq dis hl hr il link
  let D : Detours P J 2 0 := {
    contact := fun i c => l (S.idx (i,c))
    inj := il.comp S.inj
    onPath := fun _ _ => hl _
    outer := S.span
    off := fun i => Disjoint.mono (S.within i) Subset.rfl dis.symm
    apart := S.separated hq hr
    route := by
      intro i c c' ne
      fin_cases c <;> fin_cases c'
      · exact (ne rfl).elim
      · exact ⟨road i,simple i,Nat.zero_le _,inside i⟩
      · refine ⟨(road i).reverse,(simple i).reverse,Nat.zero_le _,?_⟩
        rw [Walk.support_reverse,List.toFinset_reverse,insert_comm]
        exact inside i
      · exact (ne rfl).elim
  }
  let R : Roads D := ⟨road,simple,inside⟩
  obtain ⟨p,path,sub,uses,all⟩ := R.overlay hp S.woven
  refine ⟨p,univ.image S.idx,path,sub.trans (union_subset_union Subset.rfl ?_),?_,?_,?_⟩
  · intro v hv
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp hv
    exact S.within i hi
  · intro u v h
    rcases uses u v h with e | ⟨i,e⟩
    · exact Or.inl e
    rcases allowed i u v e with e | ⟨c,e⟩
    · exact Or.inr (Or.inl e)
    exact Or.inr (Or.inr ⟨_,mem_image_of_mem _ (mem_univ (i,c)),e⟩)
  · intro t ht
    obtain ⟨⟨i,c⟩,_,rfl⟩ := mem_image.mp ht
    exact all i _ _ (crosses i c)
  rw [card_image_of_injective _ S.inj,card_univ,Fintype.card_prod,Fintype.card_fin]

end PolyRail.Matching.Schedule

end

end

section

noncomputable section

namespace PolyRail

open Finset LargeTransversals.Upper.Rail

/-- Two arbitrary ordered rails connected by a matching contain a path between
both ends of the first rail using a polylogarithmic fraction of the matching. -/
theorem matching_of_many (main : ManyPattern) : MatchingGoal := by
  intro V I _ _ _ _ G a b d e P Q l r L two one limit hp hq dis hl hr il ir link
  obtain ⟨J,inst,⟨S⟩,mass⟩ := Matching.schedule main (orderOn_inj hl il) (orderOn_inj hr ir)
    two one limit
  obtain ⟨p,T,path,sub,uses,hits,size⟩ := S.realize hp hq dis hl hr il link
  exact ⟨p,T,path,sub,uses,hits,mass.trans (Nat.mul_le_mul_left _ (by omega))⟩

end PolyRail

end

end
