module

public import LPTLCT.Upper.Search.SubstWord

@[expose] public section

section

namespace LargeTransversals.Upper.Search.Wiring

open Splice Subst List

variable {ι Ω : Type*}

/-- The two occurrences at a cut. False means the preceding (minus)
end, and true means the following (plus) end. -/
def endpoint (word : ι → ℕ × ℕ) (p : ι × Bool) : ℕ :=
  if p.2 then (word p.1).2 else (word p.1).1

/-- An allowed exchange transposes just one occurrence of each of two
letters. The other occurrences stay fixed. The physical list may omit
inactive cut indices, including unused optional gaps. -/
def Move [DecidableEq ι] (L : List ι) (w : Ω → ι → ℕ × ℕ)
    (free : ℕ → ℕ → Prop) : Prop :=
  ∀ o a b, free a b → a ≠ b →
    ∃ (o' : Ω) (p q : ι × Bool), p.1 ∈ L ∧ q.1 ∈ L ∧
      endpoint (w o) p = a ∧ endpoint (w o) q = b ∧
      ∀ r : ι × Bool, r.1 ∈ L →
        endpoint (w o') r = endpoint (w o) (Equiv.swap p q r)

/-- At a suitable choice of all the assignments, an invariant Boolean
coloring of the rails identifies the whole of each freely permutable bank. -/
def Unified (L : List ι) (w : Ω → ι → ℕ × ℕ) (free : ℕ → ℕ → Prop)
    (o : Ω) : Prop :=
  ∀ f, Plain (Rails (L.map (w o))) f → ∀ a b, free a b → f a = f b

/-- A sufficient condition on abstract labels to obtain one circuit.
Unused labels may have arbitrary colors. -/
def Forced (L : List ι) (w : Ω → ι → ℕ × ℕ) (free : ℕ → ℕ → Prop) : Prop :=
  ∀ o f, Plain (Rails (L.map (w o))) f →
    (∀ a b, free a b → f a = f b) →
    ∀ x ∈ letters (L.map (w o)), ∀ y ∈ letters (L.map (w o)), f x = f y

/-- How to close the proof once the assignment lemma has been used.
In the two-group application a contradiction to constancy gives two
role colors and permits the parity comparison of two and three pairs. -/
theorem Unified.circuit {L : List ι} {w : Ω → ι → ℕ × ℕ}
    {free : ℕ → ℕ → Prop} {o : Ω} (h : Unified L w free o)
    (paired : PairCount (letters (L.map (w o)))) (force : Forced L w free) :
    Circuit (L.map (w o)) := by
  refine ⟨paired, (connected_iff _).mpr ?_⟩
  intro f hf x hx y hy
  have e := rails_perm_letters (L.map (w o))
  exact force o f hf (h f hf) x (e.mem_iff.mp hx) y (e.mem_iff.mp hy)

end LargeTransversals.Upper.Search.Wiring

end

section

namespace LargeTransversals.Upper.Search.Wiring

open Splice Subst List

variable {ι Ω : Type*}

/-!
## Simultaneous readings of the same list of cuts

A word of pairs of letters records the old and new names of each
occurrence at once. Its rails project to the rails of either reading.
Consequently any predicate on the two invariant colorings has an even
number of true occurrences.
-/

namespace Merge

/-- The list of individual occurrences in the order used by letters. -/
def ports (L : List ι) : List (ι × Bool) :=
  L.map (fun x => (x,false)) ++ L.map (fun x => (x,true))

theorem mem_ports {L : List ι} {p : ι × Bool} : p ∈ ports L ↔ p.1 ∈ L := by
  rcases p with ⟨x,b⟩
  cases b <;> simp [ports]

theorem ports_nodup {L : List ι} (h : L.Nodup) : (ports L).Nodup := by
  apply nodup_append.mpr
  refine ⟨h.map (fun _ _ he => congrArg Prod.fst he),
    h.map (fun _ _ he => congrArg Prod.fst he),?_⟩
  intro p hp q hq hEq
  obtain ⟨i,_,rfl⟩ := mem_map.mp hp
  obtain ⟨j,_,rfl⟩ := mem_map.mp hq
  cases hEq

theorem ports_letters (L : List ι) (w : ι → ℕ × ℕ) :
    (ports L).map (endpoint w) = letters (L.map w) := by
  simp only [ports, map_append, map_map, letters]
  rfl

theorem ports_member {L : List ι} {w : ι → ℕ × ℕ} {a : ℕ} :
    a ∈ letters (L.map w) ↔ ∃ p : ι × Bool, p.1 ∈ L ∧ endpoint w p = a := by
  rw [← ports_letters]
  simp only [mem_map, mem_ports]

/-- Projecting either coordinate of a paired reading commutes with rails. -/
theorem map_rails {α β : Type*} (w : Word α) (q : α → β) :
    Rails (w.map (Prod.map q q)) = (Rails w).map (Prod.map q q) := by
  unfold Rails
  rw [← zip_map, map_rotate, map_map, map_map, map_map, map_map]
  rfl

/-- The joint word is indexed by positions in the same physical order. -/
def joint (w v : ι → ℕ × ℕ) (x : ι) : (ℕ × ℕ) × (ℕ × ℕ) :=
  (((w x).1,(v x).1), ((w x).2,(v x).2))

theorem joint_letters (L : List ι) (w v : ι → ℕ × ℕ) :
    (ports L).map (fun p => (endpoint w p, endpoint v p)) = letters (L.map (joint w v)) := by
  simp only [ports, map_append, map_map, letters]
  rfl

theorem joint_parity {L : List ι} {w v : ι → ℕ × ℕ} {h f : ℕ → Bool}
    (hw : Plain (Rails (L.map w)) h) (hv : Plain (Rails (L.map v)) f)
    (P : Bool → Bool → Bool) :
    (ports L).countP (fun p => P (h (endpoint w p)) (f (endpoint v p))) % 2 = 0 := by
  let u := L.map (joint w v)
  have one : L.map w = u.map (Prod.map Prod.fst Prod.fst) := by
    rw [show u = L.map (joint w v) from rfl, map_map]
    rfl
  have two : L.map v = u.map (Prod.map Prod.snd Prod.snd) := by
    rw [show u = L.map (joint w v) from rfl, map_map]
    rfl
  rw [one,map_rails] at hw
  rw [two,map_rails] at hv
  have agree : Plain (Rails u) (fun x => P (h x.1) (f x.2)) := by
    intro e he
    exact congrArg₂ P (hw _ (mem_map_of_mem he)) (hv _ (mem_map_of_mem he))
  have even := agree.parity
  rw [(rails_perm_letters u).countP_eq] at even
  unfold u at even
  rw [← joint_letters, countP_map] at even
  exact even

theorem old_parity {L : List ι} {w : ι → ℕ × ℕ}
    (old : PairCount (letters (L.map w))) (P : ℕ → Bool) :
    (ports L).countP (P ∘ endpoint w) % 2 = 0 := by
  have even := (evenList_of_paired old).countP P
  rw [← ports_letters, countP_map] at even
  exact even

end Merge

end LargeTransversals.Upper.Search.Wiring

end

section

namespace LargeTransversals.Upper.Search.Wiring

open Splice Subst List

variable {ι Ω : Type*}

/-!
## One exchange

If a permissible switch exchanges two occurrences of different colors
in a previous invariant coloring, every new invariant coloring agrees
on those letters. It is then also invariant on the previous rails.
-/

namespace Merge

variable [DecidableEq ι] {L : List ι} {w v : ι → ℕ × ℕ}
  {p q : ι × Bool} {h f : ℕ → Bool}

private theorem odd_change {I : Type*} [DecidableEq I] {l : List I}
    {a b : I} (ha : a ∈ l) (hb : b ∈ l) (ab : a ≠ b)
    (nodup : l.Nodup) (P Q : I → Bool)
    (old : l.countP P % 2 = 0) (new : l.countP Q % 2 = 0)
    (keep : ∀ x ∈ l, x ≠ a → x ≠ b → P x = Q x)
    (same : P b = Q b) : P a = Q a := by
  have pe := perm_cons_erase ha
  have hb' := (mem_cons.mp (pe.mem_iff.mp hb)).resolve_left ab.symm
  have perm := pe.trans ((perm_cons_erase hb').cons a)
  let tail := (l.erase a).erase b
  have nod : (a :: b :: tail).Nodup := nodup.perm perm
  have free := nodup_cons.mp nod
  have eq : tail.countP P = tail.countP Q := by
    apply countP_congr
    intro x hx
    have xa : x ≠ a := fun h => free.1 (mem_cons.mpr (Or.inr (h ▸ hx)))
    have xb : x ≠ b := fun h => (nodup_cons.mp free.2).1 (h ▸ hx)
    rw [keep x (perm.mem_iff.mpr (mem_cons.mpr (Or.inr (mem_cons.mpr (Or.inr hx))))) xa xb]
  rw [perm.countP_eq, countP_cons, countP_cons] at old new
  rw [show ((l.erase a).erase b).countP P = _ from eq,same] at old
  cases u : P a <;> cases v : Q a <;> simp [u,v,tail] at old new ⊢ <;> omega

theorem switch_equal (nodup : L.Nodup)
    (paired : PairCount (letters (L.map w)))
    (hp : p.1 ∈ L) (hq : q.1 ∈ L)
    (moved : ∀ r : ι × Bool, r.1 ∈ L →
      endpoint v r = endpoint w (Equiv.swap p q r))
    (old : Plain (Rails (L.map w)) h)
    (diff : h (endpoint w p) ≠ h (endpoint w q))
    (new : Plain (Rails (L.map v)) f) :
    f (endpoint w p) = f (endpoint w q) := by
  let mask (a b : Bool) := (a == h (endpoint w p)) && b
  have parity := joint_parity old new mask
  have prior := old_parity paired (fun z => mask (h z) (f z))
  have pq : p ≠ q := fun e => diff (by rw [e])
  have eq : mask (h (endpoint w p)) (f (endpoint w p)) =
      mask (h (endpoint w p)) (f (endpoint v p)) := by
    apply odd_change (mem_ports.mpr hp) (mem_ports.mpr hq) pq (ports_nodup nodup)
      _ _ prior parity
    · intro x hx xp xq
      simp only [Function.comp_apply,moved x (mem_ports.mp hx),Equiv.swap_apply_of_ne_of_ne xp xq]
    · have no : (h (endpoint w q) == h (endpoint w p)) = false := by
        exact Bool.eq_false_iff.mpr (fun he => diff (beq_iff_eq.mp he).symm)
      simp [mask,no]
  simpa [mask,moved p hp] using eq

theorem switch_same (moved : ∀ r : ι × Bool, r.1 ∈ L →
      endpoint v r = endpoint w (Equiv.swap p q r))
    (agree : f (endpoint w p) = f (endpoint w q)) :
    (L.map w).map (Prod.map f f) = (L.map v).map (Prod.map f f) := by
  have eq (r : ι × Bool) (hr : r.1 ∈ L) : f (endpoint w r) = f (endpoint v r) := by
    rw [moved r hr]
    by_cases left : r = p
    · rw [left,Equiv.swap_apply_left,agree]
    by_cases right : r = q
    · rw [right,Equiv.swap_apply_right,agree]
    rw [Equiv.swap_apply_of_ne_of_ne left right]
  rw [map_map,map_map]
  apply map_congr_left
  intro i hi
  apply Prod.ext
  · exact eq (i,false) hi
  · exact eq (i,true) hi

theorem switch_plain (moved : ∀ r : ι × Bool, r.1 ∈ L →
      endpoint v r = endpoint w (Equiv.swap p q r))
    (agree : f (endpoint w p) = f (endpoint w q))
    (new : Plain (Rails (L.map v)) f) : Plain (Rails (L.map w)) f := by
  have eq := congrArg Rails (switch_same moved agree)
  rw [map_rails,map_rails] at eq
  intro z hz
  have on : Prod.map f f z ∈ (Rails (L.map v)).map (Prod.map f f) :=
    eq ▸ mem_map_of_mem hz
  obtain ⟨x,hx,he⟩ := mem_map.mp on
  exact (congrArg Prod.fst he).symm.trans ((new x hx).trans (congrArg Prod.snd he))

theorem switch_letters (hp : p.1 ∈ L) (hq : q.1 ∈ L)
    (moved : ∀ r : ι × Bool, r.1 ∈ L →
      endpoint v r = endpoint w (Equiv.swap p q r)) :
    ∀ x ∈ letters (L.map v), x ∈ letters (L.map w) := by
  intro x hx
  obtain ⟨r,hr,eq⟩ := ports_member.mp hx
  refine ports_member.mpr ⟨Equiv.swap p q r,?_,(moved r hr).symm.trans eq⟩
  by_cases left : r = p
  · rwa [left, Equiv.swap_apply_left]
  by_cases right : r = q
  · rwa [right, Equiv.swap_apply_right]
  rwa [Equiv.swap_apply_of_ne_of_ne left right]

end Merge

end LargeTransversals.Upper.Search.Wiring

end

section

namespace LargeTransversals.Upper.Search.Wiring

open Splice Subst List

variable {ι Ω : Type*}

/-!
## Merging freely assigned connections

A single assignment suffices for all invariant colorings at once.
Minimize the number of pairs of used letters that can be separated by
such a coloring. Any switch between differently colored occurrences
strictly decreases this number.
-/

namespace Merge

open Finset

/-- Pairs distinguished by some invariant Boolean coloring. -/
noncomputable def separate (u : Word ℕ) : Finset (ℕ × ℕ) := by
  classical
  exact ((letters u).toFinset ×ˢ (letters u).toFinset).filter fun a =>
    ∃ h, Plain (Rails u) h ∧ h a.1 ≠ h a.2

theorem separate_iff {u : Word ℕ} {x y : ℕ} :
    (x,y) ∈ separate u ↔
      x ∈ letters u ∧ y ∈ letters u ∧ ∃ h, Plain (Rails u) h ∧ h x ≠ h y := by
  classical
  simp [separate,and_assoc]

theorem decrease [DecidableEq ι] {L : List ι} {w v : ι → ℕ × ℕ}
    {p q : ι × Bool} {h : ℕ → Bool}
    (nodup : L.Nodup) (paired : PairCount (letters (L.map w)))
    (hp : p.1 ∈ L) (hq : q.1 ∈ L)
    (moved : ∀ r : ι × Bool, r.1 ∈ L →
      endpoint v r = endpoint w (Equiv.swap p q r))
    (old : Plain (Rails (L.map w)) h)
    (diff : h (endpoint w p) ≠ h (endpoint w q)) :
    (separate (L.map v)).card < (separate (L.map w)).card := by
  apply card_lt_card
  have sub := switch_letters hp hq moved
  have agree : ∀ f, Plain (Rails (L.map v)) f →
      f (endpoint w p) = f (endpoint w q) :=
    fun _ => switch_equal nodup paired hp hq moved old diff
  constructor
  · rintro ⟨x,y⟩ hx
    obtain ⟨a,b,f,n,ne⟩ := separate_iff.mp hx
    exact separate_iff.mpr ⟨sub _ a,sub _ b,f,switch_plain moved (agree f n) n,ne⟩
  · intro rev
    have mem : (endpoint w p,endpoint w q) ∈ separate (L.map w) :=
      separate_iff.mpr ⟨ports_member.mpr ⟨p,hp,rfl⟩,
        ports_member.mpr ⟨q,hq,rfl⟩,h,old,diff⟩
    obtain ⟨_,_,f,n,ne⟩ := separate_iff.mp (rev mem)
    exact ne (agree f n)

end Merge

variable [DecidableEq ι] [Nonempty Ω] {L : List ι} {w : Ω → ι → ℕ × ℕ}
    {free : ℕ → ℕ → Prop}

/-- Choose the slot assignments so that every invariant Boolean coloring
on the resulting rails is constant on each free family. -/
theorem exists_unified (nodup : L.Nodup)
    (paired : ∀ o, PairCount (letters (L.map (w o)))) (move : Move L w free) :
    ∃ o, Unified L w free o := by
  classical
  let score (o : Ω) := (Merge.separate (L.map (w o))).card
  have witness : ∃ n, ∃ o, score o = n := by
    obtain ⟨o⟩ := ‹Nonempty Ω›
    exact ⟨_,o,rfl⟩
  obtain ⟨o,eq⟩ := Nat.find_spec witness
  have least (o' : Ω) : score o ≤ score o' := by
    rw [eq]
    exact Nat.find_min' witness ⟨o',rfl⟩
  refine ⟨o,?_⟩
  intro h old a b ab
  by_contra diff
  obtain ⟨o',p,q,hp,hq,ea,eb,moved⟩ :=
    move o a b ab (fun he => diff (congrArg h he))
  exact (least o').not_gt (Merge.decrease nodup (paired o) hp hq moved old
    (by rw [ea,eb]; exact diff))

/-- In particular, if the forced equalities determine every letter, some
assignment yields a single circuit. -/
theorem exists_circuit (nodup : L.Nodup)
    (paired : ∀ o, PairCount (letters (L.map (w o)))) (move : Move L w free)
    (force : Forced L w free) : ∃ o, Circuit (L.map (w o)) := by
  obtain ⟨o,one⟩ := exists_unified nodup paired move
  exact ⟨o,one.circuit (paired o) force⟩

end LargeTransversals.Upper.Search.Wiring

end

section

namespace LargeTransversals.Upper.Search.Wiring

open Splice Subst List

variable {ι Ω : Type*}

/-!
## Helpers for verifying the actual slot permutations
-/

variable [DecidableEq ι]

/-- An exchange is determined by its two new endpoint values and
agreement at all other occurrences. -/
theorem endpoints_swap {L : List ι} {u v : ι → ℕ × ℕ} {p q : ι × Bool}
    (left : endpoint v p = endpoint u q)
    (right : endpoint v q = endpoint u p)
    (outside : ∀ r : ι × Bool, r.1 ∈ L → r ≠ p → r ≠ q →
      endpoint v r = endpoint u r) :
    ∀ r : ι × Bool, r.1 ∈ L →
      endpoint v r = endpoint u (Equiv.swap p q r) := by
  intro r hr
  by_cases rp : r = p
  · rwa [rp,Equiv.swap_apply_left]
  by_cases rq : r = q
  · rwa [rq,Equiv.swap_apply_right]
  rw [Equiv.swap_apply_of_ne_of_ne rp rq]
  exact outside r hr rp rq

theorem Move.of_exchange {L : List ι} {w : Ω → ι → ℕ × ℕ}
    {free : ℕ → ℕ → Prop}
    (exchange : ∀ o a b, free a b → a ≠ b →
      ∃ (o' : Ω) (p q : ι × Bool), p.1 ∈ L ∧ q.1 ∈ L ∧
        endpoint (w o) p = a ∧ endpoint (w o) q = b ∧
        endpoint (w o') p = b ∧ endpoint (w o') q = a ∧
        ∀ r : ι × Bool, r.1 ∈ L → r ≠ p → r ≠ q →
          endpoint (w o') r = endpoint (w o) r) :
    Move L w free := by
  intro o a b ab ne
  obtain ⟨o',p,q,hp,hq,left,right,newLeft,newRight,unchanged⟩ := exchange o a b ab ne
  exact ⟨o',p,q,hp,hq,left,right,endpoints_swap
    (newLeft.trans right.symm) (newRight.trans left.symm) unchanged⟩

/-- Check a bank with a fixed injection of its slots into the endpoints.
Only the designated end of each cut is part of the bank. -/
theorem swap_on_bank {u v : ι → ℕ × ℕ} {β : Type*} [DecidableEq β]
    {a b : β} (slot : β → ι × Bool) (inj : Function.Injective slot)
    (moved : ∀ i, endpoint v (slot i) = endpoint u (slot (Equiv.swap a b i)))
    (other : ∀ r : ι × Bool, (∀ i, r ≠ slot i) → endpoint v r = endpoint u r)
    (r : ι × Bool) : endpoint v r = endpoint u (Equiv.swap (slot a) (slot b) r) := by
  by_cases hx : ∃ i, r = slot i
  · obtain ⟨i,rfl⟩ := hx
    rw [moved]
    by_cases left : i = a
    · rw [left, Equiv.swap_apply_left, Equiv.swap_apply_left]
    by_cases right : i = b
    · rw [right, Equiv.swap_apply_right, Equiv.swap_apply_right]
    rw [Equiv.swap_apply_of_ne_of_ne left right,
      Equiv.swap_apply_of_ne_of_ne (inj.ne left) (inj.ne right)]
  · have none : ∀ i, r ≠ slot i := fun i e => hx ⟨i,e⟩
    rw [Equiv.swap_apply_of_ne_of_ne (none a) (none b)]
    exact other r none

end LargeTransversals.Upper.Search.Wiring

end
