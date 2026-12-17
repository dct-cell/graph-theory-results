module

public import LPTLCT.Upper.Wiring.ChoicePart1
public import LPTLCT.Upper.Search.SubstMove
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Prod

@[expose] public section

section

noncomputable section

namespace LargeTransversals.Upper.Search.Wiring.Counts

open Splice Finset
open scoped Classical

variable {j t : ℕ}

/-! ## Counting incidences independently of the physical order -/

def hit (x a : ℕ) := if a = x then 1 else 0

def weight (x : ℕ) (e : ℕ × ℕ) := hit x e.1 + hit x e.2

theorem count_sum {α : Type} [DecidableEq α] (s : List α) (hs : s.Nodup)
    (f : α → ℕ) (x : ℕ) : (s.map f).count x = ∑ a ∈ s.toFinset, hit x (f a) := by
  induction s with
  | nil => simp
  | cons a s ih =>
    obtain ⟨ha,nd⟩ := List.nodup_cons.mp hs
    rw [List.map_cons,List.count_cons,List.toFinset_cons,
      sum_insert (by simpa using ha),ih nd,add_comm]
    simp [hit]

theorem total (O : Order j t) (f : Index j t → ℕ × ℕ) (x : ℕ) :
    (letters (O.line.map f)).count x = ∑ e ∈ O.line.toFinset, weight x (f e) := by
  rw [letters,List.count_append,List.map_map,List.map_map,
    count_sum _ O.nodup,count_sum _ O.nodup,← sum_add_distrib]
  rfl

theorem split_sum (O : Order j t) (F : Index j t → ℕ) :
    ∑ e ∈ O.line.toFinset, F e =
    (∑ b : Bool, ∑ i : Fin t, F (.gate b i)) +
    (∑ l : Fin j, ∑ b : Bool, ∑ i : Fin t, F (.slot l b i)) +
    ∑ i ∈ univ.filter (fun i : Fin t => O.has i = true), F (.gap i) := by
  let gate : Bool × Fin t → Index j t := fun p => .gate p.1 p.2
  let slot : Fin j × Bool × Fin t → Index j t := fun p => .slot p.1 p.2.1 p.2.2
  let gap : Fin t → Index j t := Index.gap
  let C := univ.filter (fun i : Fin t => O.has i = true)
  have eg : Function.Injective gate := by rintro ⟨b,i⟩ ⟨c,k⟩;simp [gate]
  have es : Function.Injective slot := by rintro ⟨l,b,i⟩ ⟨m,c,k⟩;simp [slot]
  have ea : Function.Injective gap := fun _ _ h => Index.gap.inj h
  have all : O.line.toFinset = (univ.image gate ∪ univ.image slot) ∪ C.image gap := by
    ext e
    cases e <;> simp [O.mem,Index.active,gate,slot,gap,C]
  have first : Disjoint (univ.image gate) (univ.image slot) := by
    apply Finset.disjoint_left.mpr
    intro e
    cases e <;> simp [gate,slot]
  have last : Disjoint (univ.image gate ∪ univ.image slot) (C.image gap) := by
    apply Finset.disjoint_left.mpr
    intro e
    cases e <;> simp [gate,slot,gap]
  rw [all,sum_union last,sum_union first,sum_image eg.injOn,sum_image es.injOn,
    sum_image ea.injOn]
  simp only [Fintype.sum_prod_type]
  rfl

theorem incidence (O : Order j t) (f : Index j t → ℕ × ℕ) (x : ℕ) :
    (letters (O.line.map f)).count x =
    (∑ b : Bool, ∑ i : Fin t, weight x (f (.gate b i))) +
    (∑ l : Fin j, ∑ b : Bool, ∑ i : Fin t, weight x (f (.slot l b i))) +
    ∑ i ∈ univ.filter (fun i : Fin t => O.has i = true), weight x (f (.gap i)) := by
  rw [total,split_sum O]

theorem ofFn_count {n : ℕ} (f : Fin n → ℕ) (x : ℕ) :
    (List.ofFn f).count x = ∑ i, hit x (f i) := by
  rw [List.ofFn_eq_map,count_sum _ (List.nodup_finRange n)]
  simp

end LargeTransversals.Upper.Search.Wiring.Counts

end

end

section

noncomputable section

namespace LargeTransversals.Upper.Search.Wiring.Counts

open Splice Finset
open scoped Classical

variable {j t : ℕ}

/-! ## Counts through the depth of the wiring -/

def level (t x l : ℕ) :=
  ∑ b : Bool, ∑ i : Fin t, hit x (parentLetter l b i)

def ancestors (j t x : ℕ) := ∑ l : Fin j, level t x l.val

def bottom (j t x : ℕ) := ∑ i : Fin (2*t), hit x (dLetter (base j) i)

theorem ranked (j : ℕ) (r : Rank t) (x : ℕ) :
    (∑ b : Bool, ∑ i : Fin t, hit x (dLetter (base j) (r (b,i)))) = bottom j t x := by
  have h := Equiv.sum_comp r (fun i => hit x (dLetter (base j) i))
  rw [Fintype.sum_prod_type] at h
  exact h

theorem at_slot (r : Rank t) (π : Step j t) (l : Fin j) (x : ℕ) :
    (∑ b : Bool, ∑ i : Fin t, weight x (slotWord r π l b i)) =
    level t x l.val + if l.val+1 < j then level t x (l.val+1) else bottom j t x := by
  have perm (b : Bool) : (∑ i, hit x (parentLetter l.val b ((π l b).symm i))) =
      ∑ i : Fin t, hit x (parentLetter l.val b i) :=
    Equiv.sum_comp (π l b).symm (fun i => hit x (parentLetter l.val b i))
  by_cases small : l.val+1 < j
  · simp only [slotWord,small,ite_true,weight,sum_add_distrib,perm,level]
  simp only [slotWord,small,ite_false,weight,sum_add_distrib,perm]
  rw [ranked,add_comm]
  rfl

theorem telescope (hj : 0 < j) (f : ℕ → ℕ) (d : ℕ) :
    f 0 + (∑ l : Fin j, if l.val+1 < j then f (l.val+1) else d) =
    (∑ l : Fin j, f l.val) + d := by
  cases j with
  | zero => omega
  | succ j =>
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_succ (fun i : Fin (j+1) => f i.val)]
    simp only [Fin.val_castSucc,Fin.val_last,Fin.val_succ,Fin.val_zero,lt_self_iff_false,
      ite_false,Nat.succ_lt_succ_iff]
    simp [add_assoc]

theorem depth (hj : 0 < j) (r : Rank t) (π : Step j t) (x : ℕ) :
    level t x 0 +
      (∑ l : Fin j, ∑ b : Bool, ∑ i : Fin t, weight x (slotWord r π l b i)) =
      2 * ancestors j t x + bottom j t x := by
  simp_rw [at_slot]
  rw [sum_add_distrib,add_left_comm,telescope hj]
  unfold ancestors
  omega

theorem bottom_pair (ht : 0 < t) (bound : t ≤ 3) (j x : ℕ) :
    bottom j t x = 0 ∨ bottom j t x = 2 := by
  rw [bottom,← ofFn_count (fun i : Fin (2*t) => dLetter (base j) i)]
  by_cases h : x ∈ List.ofFn (dLetter (base j) (r := 2*t))
  · exact Or.inr (Subst.dLetter_count (t := 2*t) (by omega) (base j) x h)
  exact Or.inl (List.count_eq_zero_of_not_mem h)

end LargeTransversals.Upper.Search.Wiring.Counts

end

end

section

noncomputable section

namespace LargeTransversals.Upper.Search.Wiring.Counts

open Splice Finset
open scoped Classical

variable {j t : ℕ}

/-! ## Direct joins, optional gaps and the two terminal permutations -/

def share (x : ℕ) (has : Fin t → Bool) (i : Fin t) :=
  hit x (2*i.val) + if has i then hit x (2*i.val+1) else 0

def upper (x : ℕ) (has : Fin t → Bool) := ∑ i, share x has i

theorem share_size (x : ℕ) (has : Fin t → Bool) (i : Fin t) :
    share x has i ≤ 1 ∧ (share x has i ≠ 0 → x / 2 = i.val ∧ x < 2*t) := by
  unfold share hit
  split_ifs <;> omega

theorem upper_size (x : ℕ) (has : Fin t → Bool) :
    upper x has = 0 ∨ (upper x has = 1 ∧ x < 2*t) := by
  by_cases h : ∃ i, share x has i ≠ 0
  · obtain ⟨i,hi⟩ := h
    obtain ⟨le,k⟩ := share_size x has i
    obtain ⟨eq,lt⟩ := k hi
    right
    rw [upper,sum_eq_single_of_mem i (mem_univ _)]
    · exact ⟨by omega,lt⟩
    intro j _ diff
    by_contra nonzero
    exact diff (Fin.ext (((share_size x has j).2 nonzero).1.symm.trans eq))
  push Not at h
  exact Or.inl (sum_eq_zero (fun i _ => h i))

theorem ordinary (x : ℕ) (has f : Fin t → Bool) :
    (∑ b : Bool, ∑ i : Fin t, hit x (free has b i)) +
      (∑ i ∈ univ.filter (fun i : Fin t => has i = true),
        weight x (free has (f i) i,free has (!(f i)) i)) =
      2 * upper x has := by
  rw [Fintype.sum_bool,sum_filter,← sum_add_distrib,← sum_add_distrib,upper,mul_sum]
  apply sum_congr rfl
  intro i _
  cases h : has i <;> cases g : f i <;>
    simp [weight,free,h,share] <;> omega

theorem assignment (x : ℕ) {O : Order j 2} (h : O.Terminals) (a : Assign) :
    (∑ i ∈ univ.filter (fun i : Fin 2 => O.has i = true),
      weight x (2*(a false i).val,2*(a true i).val+1)) =
      upper x (fun _ : Fin 2 => true) := by
  have e := Equiv.sum_comp (a false) (fun i => hit x (2*i.val))
  have f := Equiv.sum_comp (a true) (fun i => hit x (2*i.val+1))
  rw [filter_true_of_mem (fun i _ => h.1 i)]
  simp only [weight,sum_add_distrib,upper,share,ite_true]
  exact congrArg₂ (· + ·) e f

theorem heads (x : ℕ) :
    (∑ b : Bool, ∑ i : Fin 2, hit x (2*i.val+b.toNat)) =
      upper x (fun _ : Fin 2 => true) := by
  rw [Fintype.sum_bool,add_comm]
  simp [upper,share,sum_add_distrib]

end LargeTransversals.Upper.Search.Wiring.Counts

end

end

section

noncomputable section

namespace LargeTransversals.Upper.Search.Wiring.Counts

open Splice Finset
open scoped Classical

variable {j t : ℕ}

/-! ## Separating the three ranges of labels -/

theorem ancestor_size (j x : ℕ) (ht : t ≤ 3) :
    ancestors j t x = 0 ∨
      (ancestors j t x = 1 ∧ 6 ≤ x ∧ x < base j) := by
  let E := Fin j × Bool × Fin t
  let lab : E → ℕ := fun p => parentLetter p.1.val p.2.1 p.2.2
  have exact_sum : ancestors j t x = ∑ e : E, hit x (lab e) := by
    unfold E lab ancestors level
    simp only [Fintype.sum_prod_type]
  rw [exact_sum]
  by_cases ok : ∃ e, lab e = x
  · obtain ⟨e,he⟩ := ok
    have eq : Function.Injective lab := by
      rintro ⟨l,b,i⟩ ⟨l',b',i'⟩ h
      obtain ⟨el,eb,ei⟩ := (parent_eq_iff ht).mp h
      exact Prod.ext (Fin.ext el) (Prod.ext eb ei)
    right
    refine ⟨?_,he ▸ parent_bounds ht e.1.isLt e.2.1 e.2.2⟩
    rw [sum_eq_single_of_mem e (mem_univ _)]
    · simp [hit,he]
    intro y _ ne
    rw [hit,ite_eq_right (fun h => ne (eq (h.trans he.symm)))]
  push Not at ok
  exact Or.inl (sum_eq_zero fun e _ => ite_eq_right (ok e))

theorem bottom_size (j x : ℕ) (ht : 0 < t) (ht' : t ≤ 3) :
    bottom j t x = 0 ∨ (bottom j t x = 2 ∧ base j ≤ x) := by
  rcases bottom_pair ht ht' j x with no|yes
  · exact Or.inl no
  refine Or.inr ⟨yes,?_⟩
  by_contra! low
  have vanish : bottom j t x = 0 := sum_eq_zero fun i _ =>
    ite_eq_right (ne_of_gt (low.trans_le (d_ge j i)))
  omega

theorem paired_of_sum (j : ℕ) (has : Fin t → Bool)
    (ht : 0 < t) (ht' : t ≤ 3) (L : List ℕ)
    (formula : ∀ x, L.count x =
       2 * upper x has + 2 * ancestors j t x + bottom j t x) : PairCount L := by
  intro x hx
  have pos := List.count_pos_iff.mpr hx
  have eq := formula x
  have top := upper_size x has
  have middle := ancestor_size j x ht'
  have tail := bottom_size j x ht ht'
  have := base_ge j
  omega

end LargeTransversals.Upper.Search.Wiring.Counts

end

end

section

noncomputable section

namespace LargeTransversals.Upper.Search.Wiring

open Splice Finset
open scoped Classical

variable {j t : ℕ}

open Counts

/-! ## Each cable or detour has precisely two ends

The gate and gap incidences give the top pairs. Each nonbottom slot
passes one letter to the next level, so there are two copies at every
ancestor level. The last slots carry the ranked detour incidences.
-/

/-- The ordinary experiment, including optional gaps with either order. -/
theorem paired (hj : 0 < j) (ht : 0 < t) (ht' : t ≤ 3)
    (O : Order j t) (r : Rank t) (w : Step j t × Flips t) :
    PairCount (letters (O.line.map (trial O r w))) := by
  apply paired_of_sum j O.has ht ht'
  intro x
  rw [incidence]
  have gates :
      (∑ b, ∑ i, weight x (trial O r w (.gate b i))) =
      (∑ b, ∑ i, hit x (free O.has b i)) + level t x 0 := by
    simp only [trial,word,weight,level,sum_add_distrib]
  rw [gates]
  change (∑ b, ∑ i, hit x (free O.has b i)) + level t x 0 +
      (∑ l, ∑ b, ∑ i, weight x (slotWord r w.1 l b i)) +
      (∑ i ∈ univ.filter (fun i => O.has i = true),
        weight x (free O.has (w.2 i) i,free O.has (!(w.2 i)) i)) = _
  rw [add_assoc _ (level t x 0),depth hj]
  have h := ordinary x O.has w.2
  omega

/-- A terminal assignment independently permutes the two roles. -/
theorem paired_dual (hj : 0 < j) (O : Order j 2) (ho : O.Terminals)
    (r : Rank 2) (w : Step j 2 × Assign) :
    PairCount (letters (O.line.map (dual j r w))) := by
  apply paired_of_sum j (fun _ : Fin 2 => true) (by decide) (by decide)
  intro x
  rw [incidence]
  have gates : (∑ b, ∑ i, weight x (dual j r w (.gate b i))) =
      upper x (fun _ : Fin 2 => true) + level 2 x 0 := by
    rw [← heads]
    simp only [dual,terminalWord,weight,level,sum_add_distrib]
  rw [gates]
  simp only [dual,terminalWord]
  rw [assignment x ho,add_assoc _ (level 2 x 0),depth hj]
  omega

/-- With no earlier level the gate already carries a ranked detour. -/
theorem paired_root (O : Order 0 2) (ho : O.Terminals) (r : Rank 2) (a : Assign) :
    PairCount (letters (O.line.map (rootWord r a))) := by
  apply paired_of_sum 0 (fun _ : Fin 2 => true) (by decide) (by decide)
  intro x
  rw [incidence]
  have gates : (∑ b, ∑ i, weight x (rootWord r a (.gate b i))) =
      bottom 0 2 x + upper x (fun _ : Fin 2 => true) := by
    simp only [rootWord,weight,sum_add_distrib,ranked,heads]
  rw [gates]
  simp only [rootWord,Fintype.sum_empty,ancestors]
  rw [assignment x ho]
  omega

end LargeTransversals.Upper.Search.Wiring

end

end

section

/-! # Color propagation on consecutive and cyclic cuts -/

namespace LargeTransversals.Upper.Search.Wiring
open Splice Subst List
open scoped Classical

variable {ι : Type*} {L : List ι} {w : ι → ℕ × ℕ} {f : ℕ → Bool} {x y : ι}

theorem color_rotate {l r : List ι} (hf : Plain (Rails ((l ++ r).map w)) f) :
    Plain (Rails ((r ++ l).map w)) f := by
  have h : Plain (Rails (((l ++ r).map w).rotate l.length)) f := by
    rw [rails_rotate]
    exact fun _ he => hf _ (List.mem_rotate.mp he)
  rwa [← List.map_rotate,List.rotate_append_length_eq] at h

theorem infix_color (hf : Plain (Rails (L.map w)) f) (pair : List.IsInfix [x,y] L) :
    f (w x).2 = f (w y).1 := by
  obtain ⟨l,r,eq⟩ := pair
  subst L
  simp only [List.append_assoc,List.cons_append,List.nil_append] at hf
  have h := color_rotate hf
  apply h ((w x).2,(w y).1)
  simp only [List.cons_append,List.map_cons,Rails,List.rotate_cons_succ,List.rotate_zero]
  exact List.mem_cons_self

/-- Once all positive ports have one color, the rail bijection transfers it
to every negative port, even if distinct ports carry the same letter. -/
theorem constantOfSnd (hf : Plain (Rails (L.map w)) f) (col : Bool)
    (h : ∀ x ∈ L, f (w x).2 = col) : ∀ z ∈ letters (L.map w), f z = col := by
  have eq := hf.maps
  unfold Rails at eq
  rw [List.map_fst_zip (by simp),List.map_snd_zip (by simp)] at eq
  have all : ∀ z ∈ (L.map w).map Prod.snd, f z = col := by
    intro z hz
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hz
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hp
    exact h a ha
  intro z hz
  rcases List.mem_append.mp hz with hz | hz
  · have m : f z ∈ (((L.map w).map Prod.fst).rotate 1).map f :=
      List.mem_map_of_mem (List.mem_rotate.mpr hz)
    rw [← eq] at m
    obtain ⟨p,hp,hp'⟩ := List.mem_map.mp m
    exact hp'.symm.trans (all p hp)
  · exact all z hz

end LargeTransversals.Upper.Search.Wiring

end
