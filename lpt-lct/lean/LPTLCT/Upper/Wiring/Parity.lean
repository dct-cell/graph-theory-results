module

public import LPTLCT.Upper.Wiring.ChoicePart1
public import Mathlib.Algebra.BigOperators.Fin

@[expose] public section

section

noncomputable section

/-!
# Three pairs or two pairs

The number of original negative ends of either color is even.
For three witnesses, all but the two exceptional ends contribute an
even number. For two witnesses they contribute an odd number. Thus an
obstruction cannot survive both tests with the same predecessor roles.
-/

namespace LargeTransversals.Upper.Search.Wiring
open Splice Subst List
open scoped Classical
variable {j t : ℕ}

def Obstruction (j t : ℕ) (r : Rank t) (p : Bool → Bool) : Prop :=
  ∃ (f : ℕ → Bool) (c : Bool → Bool), c false ≠ c true ∧
    ∀ (b : Bool) (i : Fin t),
      f (dLetter (base j) (r (b,i))) = if i.val = 0 then c (p b) else c b

private theorem tally (r : Rank t) (p : Bool → Bool) (f : ℕ → Bool) (c : Bool → Bool)
    (read : ∀ (b : Bool) (i : Fin t),
      f (dLetter (base j) (r (b,i))) = if i.val = 0 then c (p b) else c b) :
    (∑ b : Bool, ∑ i : Fin t, (if i.val = 0 then c (p b) else c b).toNat) =
      ∑ x : Fin (2*t), (f (dLetter (base j) x)).toNat := by
  rw [← Fintype.sum_prod_type']
  apply Fintype.sum_equiv r
  rintro ⟨b,i⟩
  exact congrArg Bool.toNat (read b i).symm

private theorem paired_two (j : ℕ) (f : ℕ → Bool) :
    (∑ x : Fin (2*2), (f (dLetter (base j) x)).toNat) % 2 = 0 := by
  simp [show 2*2=4 by rfl,Fin.sum_univ_succ,dLetter]
  omega

private theorem paired_three (j : ℕ) (f : ℕ → Bool) :
    (∑ x : Fin (2*3), (f (dLetter (base j) x)).toNat) % 2 = 0 := by
  simp [show 2*3=6 by rfl,Fin.sum_univ_succ,dLetter]
  omega

theorem two_odd {q : Rank 2} {p : Bool → Bool} (h : Obstruction j 2 q p) : p false ≠ p true := by
  obtain ⟨f,c,diff,read⟩ := h
  have e := paired_two j f
  rw [← tally q p f c read] at e
  intro same
  simp [Fin.sum_univ_succ,same] at e
  cases a : c false <;> cases b : c true <;> simp_all [Bool.toNat] <;> omega

theorem three_even {r : Rank 3} {p : Bool → Bool} (h : Obstruction j 3 r p) : p false = p true := by
  obtain ⟨f,c,diff,read⟩ := h
  have e := paired_three j f
  rw [← tally r p f c read] at e
  simp [Fin.sum_univ_succ] at e
  cases a : c false <;> cases b : c true <;> cases u : p false <;> cases v : p true <;>
    simp_all [Bool.toNat]

theorem failure (anc : AncestorColor) (distinct : DistinctRoles) (root : RootColor)
    (hj : 0 < j) (ht : 2 ≤ t) (O : Order j t) (r : Rank t) {p : Bool → Bool}
    (prior : Prev hj (by omega) O p)
    (paired : ∀ w, PairCount (letters (O.line.map (trial O r w))))
    (mv : Move O.line (trial O r) (Switch O)) (no : ¬ O.Wired r) :
    Obstruction j t r p := by
  have : ¬ Forced O.line (trial O r) (Switch O) := by
    intro forced
    obtain ⟨⟨π,a⟩,single⟩ := exists_circuit O.nodup paired mv forced
    exact no ⟨π,a,single⟩
  unfold Forced at this
  push Not at this
  obtain ⟨w,f,flat,united,split⟩ := this
  obtain ⟨c,bank⟩ := anc hj ht O r w.1 (trial O r w) (fun _ _ _ => rfl)
    f flat (fun _ _ related => united _ _ (Or.inl related))
  exact ⟨f,c,distinct hj ht O r w f c flat united bank split,
    root hj (by omega) O r w f c flat united bank p prior⟩

end LargeTransversals.Upper.Search.Wiring

end

end

section

noncomputable section

/-!
# Restricting a triple trial

An embedding of the two chosen pairs determines which current gates
and optional gaps remain. The older slots always retain their first
two positions in order, independently of the gate embedding.
-/

namespace LargeTransversals.Upper.Search.Wiring.Reduction

open List
open scoped Classical

variable {j : ℕ} (s : Fin 2 ↪ Fin 3)

theorem incl_injective :
    Function.Injective (Index.incl s : Index j 2 → Index j 3) := by
  intro x y
  cases x <;> cases y <;>
    simp [Index.incl, s.injective.eq_iff, Fin.castSucc_inj]

def lower (x : Index j 3) : Option (Index j 2) :=
  if h : ∃ y, Index.incl s y = x then some (Classical.choose h) else none

@[simp] theorem lower_incl (y : Index j 2) :
    lower s (Index.incl s y) = some y := by
  have h : ∃ z, Index.incl s z = Index.incl s y := ⟨_,rfl⟩
  rw [lower, dite_eq_left h]
  exact congrArg some (incl_injective s (Classical.choose_spec h))

theorem lower_eq {x : Index j 3} {y : Index j 2} :
    lower s x = some y ↔ Index.incl s y = x := by
  constructor
  · intro h
    unfold lower at h
    split at h
    · rename_i e
      rw [← Option.some.inj h]
      exact Classical.choose_spec e
    · contradiction
  · rintro rfl
    exact lower_incl s y

@[simp] theorem lower_last (l : Fin j) (b : Bool) :
    lower s (.slot l b 2) = none := by
  have no : ¬ ∃ y, Index.incl s y = Index.slot l b 2 := by
    rintro ⟨_ | ⟨l', b', i⟩ | _,h⟩
    · contradiction
    · exact Fin.castSucc_ne_last i (Index.slot.inj h).2.2
    · contradiction
  exact dite_eq_right no

theorem role_incl (y : Index j 2) : (Index.incl s y).role = y.role := by
  cases y <;> rfl

theorem projection (l : List (Index j 3)) :
    ((l.filterMap (lower s)).map (Index.incl s)).Sublist l := by
  induction l with
  | nil => exact Sublist.slnil
  | cons x l ih =>
    cases h : lower s x with
    | none =>
      rw [filterMap_cons, h]
      exact ih.cons x
    | some y =>
      have e := (lower_eq s).mp h
      simp only [filterMap_cons, h, map_cons, e]
      exact ih.cons_cons x

theorem order_three (l : Fin j) (b : Bool) :
    ofFn (Index.slot l b : Fin 3 → Index j 3) =
      [.slot l b 0,.slot l b 1,.slot l b 2] := by
  simp only [ofFn_succ, ofFn_zero]
  rfl

theorem strip_restrict (l : Fin j) (b : Bool) :
    filterMap (lower s) (ofFn (Index.slot l b : Fin 3 → Index j 3)) =
      ofFn (Index.slot l b : Fin 2 → Index j 2) := by
  have h0 : lower s (.slot l b 0) = some (.slot l b 0) :=
    lower_incl s (.slot l b 0)
  have h1 : lower s (.slot l b 1) = some (.slot l b 1) :=
    lower_incl s (.slot l b 1)
  rw [order_three]
  simp only [filterMap_cons, filterMap_nil, h0, h1, lower_last, ofFn_succ, ofFn_zero]
  rfl

def restrict (O : Order j 3) : Order j 2 where
  has i := O.has (s i)
  line := O.line.filterMap (lower s)
  nodup := Nodup.of_map (Index.incl s) (O.nodup.sublist (projection s O.line))
  mem x := by
    have h : x ∈ O.line.filterMap (lower s) ↔ Index.incl s x ∈ O.line := by
      rw [mem_filterMap]
      constructor
      · rintro ⟨y,hy,e⟩
        exact ((lower_eq s).mp e).symm ▸ hy
      · exact fun hy => ⟨_,hy,lower_incl s x⟩
    rw [h,O.mem]
    cases x <;> rfl
  strip l b := by
    rw [← strip_restrict s]
    exact (O.strip l b).filterMap (lower s)

theorem part (O : Order j 3) : O.Part s (restrict s O) :=
  ⟨fun _ => rfl, projection s O.line⟩

theorem gaps {post : List (Index j 3)} (all : ∀ z ∈ post, z.role = none) :
    ∀ z ∈ post.filterMap (lower s), z.role = none := by
  intro z hz
  obtain ⟨x,hx,eq⟩ := mem_filterMap.mp hz
  rw [← role_incl s, (lower_eq s).mp eq]
  exact all _ hx

end LargeTransversals.Upper.Search.Wiring.Reduction

end

end

section

/-!
# Cyclic predecessors in a list of distinct cuts

Opening the cyclic word at a root cannot separate the second and third
slots of any strip. Hence when the last non-gap before the root is a
third slot, a retained slot of the same role occurs immediately before it.
-/

namespace LargeTransversals.Upper.Search.Wiring.Reduction

open List

variable {α : Type*}

private theorem split_unique {l r p q : List α} {x : α}
    (nd : (l ++ x :: r).Nodup) (e : l ++ x :: r = p ++ x :: q) :
    l = p ∧ r = q := by
  obtain ⟨_, hr, hlr⟩ := nodup_append.mp nd
  have hl : x ∉ l := fun h => hlr _ h _ (mem_cons_self ..) rfl
  have step := (append_cons_inj_of_notMem hl (nodup_cons.mp hr).1).mp e
  exact ⟨step.1,step.2.2⟩

private theorem rotate_pair {l r : List α} {x u y : α}
    (nd : (l ++ x :: r).Nodup) (xu : x ≠ u) (xy : x ≠ y)
    (pair : IsInfix [u,y] (l ++ x :: r)) :
    IsInfix [u,y] (r ++ l) := by
  obtain ⟨a,b,eq⟩ := pair
  have m : x ∈ a ++ [u,y] ++ b := by rw [eq]; simp
  have places : x ∈ a ∨ x ∈ b := by simpa [xu,xy] using m
  rcases places with ha | hb
  · obtain ⟨p,q,rfl⟩ := mem_iff_append.mp ha
    have split : l ++ x :: r = p ++ x :: (q ++ [u,y] ++ b) := by
      simpa only [append_assoc, cons_append] using eq.symm
    obtain ⟨rfl,rfl⟩ := split_unique nd split
    exact ⟨q,b ++ l, by simp⟩
  · obtain ⟨p,q,rfl⟩ := mem_iff_append.mp hb
    have split : l ++ x :: r = (a ++ [u,y] ++ p) ++ x :: q := by
      simpa only [append_assoc] using eq.symm
    obtain ⟨rfl,rfl⟩ := split_unique nd split
    exact ⟨r ++ a,p,by simp⟩

theorem previous {l r pre post : List α} {x u y : α}
    (nd : (l ++ x :: r).Nodup) (xu : x ≠ u) (xy : x ≠ y)
    (pair : IsInfix [u,y] (l ++ x :: r)) (h : r ++ l = pre ++ y :: post) :
    ∃ p, pre = p ++ [u] := by
  obtain ⟨a,b,eq⟩ := rotate_pair nd xu xy pair
  have clean : (r ++ l).Nodup := by
    have h' := nodup_append_comm.mp nd
    rw [cons_append] at h'
    exact (nodup_cons.mp h').2
  rw [h] at clean eq
  have e : pre ++ y :: post = (a ++ [u]) ++ y :: b := by
    simpa only [append_assoc, cons_append, nil_append] using eq.symm
  exact ⟨a, (split_unique clean e).1⟩

variable {j : ℕ}

theorem last_role (line : List (Index j 3))
    (live : ∃ y ∈ line, y.role ≠ none) :
    ∃ (pre post : List (Index j 3)) (y : Index j 3) (b : Bool),
      line = pre ++ y :: post ∧ y.role = some b ∧
      ∀ z ∈ post, z.role = none := by
  induction line using reverseRecOn with
  | nil => simp at live
  | append_singleton l x ih =>
    cases hx : x.role with
    | some b => exact ⟨l,[],x,b,rfl,hx,by simp⟩
    | none =>
      have live' : ∃ y ∈ l, y.role ≠ none := by
        obtain ⟨y,hy,role⟩ := live
        exact ⟨y,(mem_append.mp hy).resolve_right
          (fun e => role ((mem_singleton.mp e).symm ▸ hx)),role⟩
      obtain ⟨pre,post,y,b,e,role,tail⟩ := ih live'
      refine ⟨pre,post ++ [x], y,b,by simp [e],role,?_⟩
      intro z hz
      rcases mem_append.mp hz with h|h
      · exact tail _ h
      · exact (mem_singleton.mp h).symm ▸ hx

/-- There is a last non-gap because the root is a slot and a current
gate remains elsewhere in the list. -/
theorem predecessor (hj : 0 < j) (O : Order j 3) (b : Bool) :
    ∃ (left right pre post : List (Index j 3)) (y : Index j 3) (p : Bool),
      O.line = left ++ rootIndex hj (by decide) b :: right ∧
      right ++ left = pre ++ y :: post ∧ y.role = some p ∧
      ∀ z ∈ post, z.role = none := by
  let x : Index j 3 := rootIndex hj (by decide) b
  obtain ⟨left,right,e⟩ := mem_iff_append.mp ((O.mem x).mpr trivial)
  have m : Index.gate false 0 ∈ O.line := (O.mem _).mpr trivial
  rw [e] at m
  have live : ∃ y ∈ right ++ left, y.role ≠ none := by
    refine ⟨.gate false 0, ?_, by simp [Index.role]⟩
    simp only [mem_append,mem_cons] at m ⊢
    exact m.symm.imp_left (fun h => h.resolve_left (by simp [x,rootIndex]))
  obtain ⟨pre,post,y,p,eq,role,gaps⟩ := last_role _ live
  exact ⟨left,right,pre,post,y,p,e,eq,role,gaps⟩

end LargeTransversals.Upper.Search.Wiring.Reduction

end

section

/-!
# Which pairs must be retained

A current gate preceding a root requires its pair to survive. A slot
predecessor imposes no extra constraint on the pair selection. In either
case, after applying the partial inverse the final surviving role is the
same as in the original order.
-/

namespace LargeTransversals.Upper.Search.Wiring.Reduction

open List
open scoped Classical

variable {j : ℕ}

def request : Index j 3 → Fin 3
  | .gate _ i => i
  | _ => 0

private def endsWith (l : List (Index j 2)) (p : Bool) : Prop :=
  ∃ pre post y, l = pre ++ y :: post ∧ y.role = some p ∧
    ∀ z ∈ post, z.role = none

private theorem kept (s : Fin 2 ↪ Fin 3)
    {l pre post : List (Index j 3)} {y : Index j 3} {p : Bool}
    (split : l = pre ++ y :: post) (role : y.role = some p)
    (tail : ∀ z ∈ post, z.role = none)
    (z : Index j 2) (eq : Index.incl s z = y) :
    endsWith (l.filterMap (lower s)) p := by
  subst y
  refine ⟨pre.filterMap (lower s), post.filterMap (lower s), z, ?_,
    (role_incl s z).symm.trans role, gaps s tail⟩
  rw [split, filterMap_append, filterMap_cons, lower_incl]

private theorem retained (hj : 0 < j) (O : Order j 3) (b : Bool)
    {left right pre post : List (Index j 3)} {y : Index j 3} {p : Bool}
    (order : O.line = left ++ rootIndex hj (by decide) b :: right)
    (split : right ++ left = pre ++ y :: post) (role : y.role = some p)
    (tail : ∀ z ∈ post, z.role = none)
    (s : Fin 2 ↪ Fin 3) (keep : request y ∈ Set.range s) :
    endsWith ((right ++ left).filterMap (lower s)) p := by
  cases y with
  | gap i => contradiction
  | gate c i =>
    obtain ⟨a,ha⟩ := keep
    exact kept s split role tail (.gate c a) (congrArg (Index.gate c) ha)
  | slot l c i =>
    rcases Fin.eq_castSucc_or_eq_last i with ⟨a,rfl⟩ | last
    · exact kept s split role tail (.slot l c a) rfl
    · change i = 2 at last
      subst i
      have pair : IsInfix [Index.slot l c 1, Index.slot l c 2]
          (left ++ rootIndex hj (by decide) b :: right) := by
        rw [← order]
        refine IsInfix.trans ?_ (O.strip l c)
        rw [order_three]
        exact ⟨[.slot l c 0],[],rfl⟩
      obtain ⟨a,rfl⟩ := previous (by rw [← order]; exact O.nodup)
        (by simp [rootIndex]) (by simp [rootIndex]) pair split
      have second : lower s (.slot l c 1) = some (.slot l c 1) :=
        lower_incl s (.slot l c 1)
      refine ⟨a.filterMap (lower s),post.filterMap (lower s),.slot l c 1,
        ?_,role,gaps s tail⟩
      simp only [split,append_assoc,cons_append,nil_append,filterMap_append,
        filterMap_cons,second,lower_last]

/-- The predecessor for a single root needs at most one specified
gate index. A dummy index can be used if the predecessor is a slot. -/
theorem single (hj : 0 < j) (O : Order j 3) (b : Bool) :
    ∃ (p : Bool) (k : Fin 3), Before O (rootIndex hj (by decide) b) p ∧
      ∀ s : Fin 2 ↪ Fin 3, k ∈ Set.range s →
        Before (restrict s O) (rootIndex hj (by decide) b) p := by
  obtain ⟨left,right,pre,post,y,p,order,split,role,tail⟩ := predecessor hj O b
  refine ⟨p,request y,⟨left,right,pre,post,y,order,split,role,tail⟩,?_⟩
  intro s keep
  obtain ⟨u,v,z,eq,hz,rest⟩ := retained hj O b order split role tail s keep
  rw [filterMap_append] at eq
  refine ⟨left.filterMap (lower s),right.filterMap (lower s),u,v,z,?_,eq,hz,rest⟩
  have root : lower s (rootIndex hj (show 0 < 3 by decide) b) =
      some (rootIndex hj (show 0 < 2 by decide) b) := lower_incl s (rootIndex hj _ b)
  change O.line.filterMap (lower s) = _
  rw [order, filterMap_append, filterMap_cons, root]

end LargeTransversals.Upper.Search.Wiring.Reduction

end

section

/-!
# Passing from the triple trial to the double trial

Each root requests at most one current gate pair. Complete the set of
requests to exactly two indices, then read off the same two predecessor
roles in both orders.
-/

namespace LargeTransversals.Upper.Search.Wiring

open Finset

private theorem two_requests (k : Bool → Fin 3) :
    ∃ s : Fin 2 ↪ Fin 3, ∀ b, k b ∈ Set.range s := by
  have small : (univ.image k).card ≤ 2 :=
    card_image_le.trans (by simp)
  obtain ⟨T,sub,_,size⟩ := exists_subsuperset_card_eq
    (subset_univ (univ.image k)) small (by simp)
  let e := (Finset.equivFinOfCardEq size).symm
  let s : Fin 2 ↪ Fin 3 :=
    ⟨fun i => (e i).val, fun _ _ h => e.injective (Subtype.ext h)⟩
  refine ⟨s, fun b => ?_⟩
  let t : T := ⟨k b,sub (mem_image_of_mem _ (mem_univ _))⟩
  exact ⟨e.symm t, congrArg Subtype.val (e.apply_symm_apply t)⟩

/-- One double trial preserves the predecessor roles of the triple trial. -/
theorem reduce : Reduce := by
  intro j hj O
  choose p k saved using Reduction.single hj O
  obtain ⟨s,keep⟩ := two_requests k
  exact ⟨s,Reduction.restrict s O,p,Reduction.part s O,
    fun b => (saved b).1,fun b => (saved b).2 s (keep b)⟩

end LargeTransversals.Upper.Search.Wiring

end
