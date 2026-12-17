module

public import LPTLCT.Upper.Search.SubstWord
public import Mathlib.Logic.Equiv.Fin.Rotate

@[expose] public section

section

noncomputable section

/-!
# Cuts for two roles and their ancestors

The top gates have left windows. At every older level a block of slots
belongs to each role. The last level consists of the original contacts.
The physical order of cuts is fixed before assigning children to slots.
-/

namespace LargeTransversals.Upper.Search.Wiring
open Splice
open scoped Classical

variable {j t : ℕ}

inductive Index (j t : ℕ) where
  | gate (b : Bool) (i : Fin t)
  | slot (l : Fin j) (b : Bool) (i : Fin t)
  | gap (i : Fin t)
deriving DecidableEq

def Index.active (has : Fin t → Bool) : Index j t → Prop
  | .gap i => has i = true
  | _ => True

structure Order (j t : ℕ) where
  has : Fin t → Bool
  line : List (Index j t)
  nodup : line.Nodup
  mem : ∀ x, x ∈ line ↔ Index.active has x
  strip : ∀ l b, List.IsInfix (List.ofFn (Index.slot l b)) line

abbrev Rank (t : ℕ) := (Bool × Fin t) ≃ Fin (2*t)
abbrev Step (j t : ℕ) := Fin j → Bool → Equiv.Perm (Fin t)
abbrev Flips (t : ℕ) := Fin t → Bool
abbrev Assign := Bool → Equiv.Perm (Fin 2)

def base (j : ℕ) := 6+6*j

def free (has : Fin t → Bool) (b : Bool) (i : Fin t) :=
  2*i.val + if has i then b.toNat else 0

def parentLetter (l : ℕ) (b : Bool) (i : Fin t) := 6+6*l+2*i.val+b.toNat

def slotWord (r : Rank t) (π : Step j t) (l : Fin j) (b : Bool) (i : Fin t) : ℕ × ℕ :=
  let e := parentLetter l.val b ((π l b).symm i)
  if l.val+1 < j then (e, parentLetter (l.val+1) b i)
  else (dLetter (base j) (r (b,i)),e)

def word (O : Order j t) (r : Rank t) (π : Step j t) (f : Flips t) :
    Index j t → ℕ × ℕ
  | .gate b i => (free O.has b i, parentLetter 0 b i)
  | .slot l b i => slotWord r π l b i
  | .gap i => (free O.has (f i) i, free O.has (!(f i)) i)

def terminalWord (j : ℕ) (r : Rank 2) (π : Step j 2) (a : Assign) :
    Index j 2 → ℕ × ℕ
  | .gate b i => (2*i.val+b.toNat, parentLetter 0 b i)
  | .slot l b i => slotWord r π l b i
  | .gap i => (2*(a false i).val, 2*(a true i).val+1)

/-- At depth zero the contacts themselves carry the free positive ends. -/
def rootWord (r : Rank 2) (a : Assign) : Index 0 2 → ℕ × ℕ
  | .gate b i => (dLetter (base 0) (r (b,i)), 2*i.val+b.toNat)
  | .slot l _ _ => Fin.elim0 l
  | .gap i => (2*(a false i).val, 2*(a true i).val+1)

def Order.Terminals (O : Order j 2) : Prop :=
  (∀ i, O.has i = true) ∧
  List.IsInfix [.gap 0,.gap 1] O.line ∧
  ∀ b, ∃ i h : Fin 2, i ≠ h ∧ List.IsInfix [.gate b i,.gate b h] O.line

def Index.incl (s : Fin 2 ↪ Fin 3) : Index j 2 → Index j 3
  | .gate b i => .gate b (s i)
  | .slot l b i => .slot l b (Fin.castSucc i)
  | .gap i => .gap (s i)

def Order.Part (O : Order j 3) (s : Fin 2 ↪ Fin 3) (U : Order j 2) : Prop :=
  (∀ i, U.has i = O.has (s i)) ∧ (U.line.map (Index.incl s)).Sublist O.line

def Order.Wired (O : Order j t) (r : Rank t) : Prop :=
  ∃ π : Step j t, ∃ f : Flips t, Circuit (O.line.map (word O r π f))

def Parity : Prop :=
  ∀ {j : ℕ}, 0 < j → ∀ (O : Order j 3) (r : Rank 3) (q : Rank 2),
    O.Wired r ∨ ∃ (s : Fin 2 ↪ Fin 3) (U : Order j 2), O.Part s U ∧ U.Wired q

def Terminals : Prop :=
  ∀ {j : ℕ}, 0 < j → ∀ (O : Order j 2), O.Terminals → ∀ r : Rank 2,
    ∃ π : Step j 2, ∃ a : Assign, Circuit (O.line.map (terminalWord j r π a))

def Roots : Prop :=
  ∀ (O : Order 0 2), O.Terminals → ∀ r : Rank 2,
    ∃ a : Assign, Circuit (O.line.map (rootWord r a))

end LargeTransversals.Upper.Search.Wiring

end

end

section

/-! # Separation of gate, slot, and detour letters -/

namespace LargeTransversals.Upper.Search.Wiring
open Splice

variable {j t l l' r : ℕ} {b b' : Bool} {i i' : Fin t}

theorem base_ge (j : ℕ) : 6 ≤ base j := Nat.le_add_right _ _

theorem base_lt {j j' : ℕ} (h : j < j') : base j < base j' := by
  unfold base
  omega

theorem bit_lt (ht : t ≤ 3) (b : Bool) (i : Fin t) : 2*i.val + b.toNat < 6 := by
  cases b <;> simp <;> omega

theorem bit_eq_iff :
    2*i.val + b.toNat = 2*i'.val + b'.toNat ↔ b = b' ∧ i = i' := by
  cases b <;> cases b' <;> simp [Fin.ext_iff] <;> omega

theorem free_lt (ht : t ≤ 3) (has : Fin t → Bool) (b : Bool) (i : Fin t) :
    free has b i < 6 := by
  unfold free
  split
  · exact bit_lt ht b i
  · omega

theorem parent_ge (l : ℕ) (b : Bool) (i : Fin t) : 6 ≤ parentLetter l b i := by
  unfold parentLetter
  omega

theorem base_le_parent (l : ℕ) (b : Bool) (i : Fin t) :
    base l ≤ parentLetter l b i := by
  unfold base parentLetter
  omega

theorem parent_lt (ht : t ≤ 3) (hl : l < j) (b : Bool) (i : Fin t) :
    parentLetter l b i < base j := by
  have := bit_lt ht b i
  unfold base parentLetter
  omega

theorem parent_bounds (ht : t ≤ 3) (hl : l < j) (b : Bool) (i : Fin t) :
    6 ≤ parentLetter l b i ∧ parentLetter l b i < base j :=
  ⟨parent_ge _ _ _,parent_lt ht hl _ _⟩

theorem d_ge (j : ℕ) (i : Fin r) : base j ≤ dLetter (base j) i := Nat.le_add_right _ _

theorem d_lt (j : ℕ) (i : Fin (2*t)) : dLetter (base j) i < base j + t := by
  have ht : 0 < t := by have := i.isLt; omega
  unfold dLetter
  rw [show 2*t/2 = t by omega]
  exact Nat.add_lt_add_left (Nat.mod_lt _ ht) _

theorem free_lt_parent (ht : t ≤ 3) (has : Fin t → Bool) (b : Bool)
    (i : Fin t) (l : ℕ) (b' : Bool) (i' : Fin t) :
    free has b i < parentLetter l b' i' :=
  (free_lt ht has b i).trans_le (parent_ge l b' i')

theorem parent_lt_d (ht : t ≤ 3) (hl : l < j) (b : Bool) (i : Fin t) (z : Fin r) :
    parentLetter l b i < dLetter (base j) z :=
  (parent_lt ht hl _ _).trans_le (d_ge _ _)

theorem free_lt_d (ht : t ≤ 3) (has : Fin t → Bool) (b : Bool)
    (i : Fin t) (j : ℕ) (z : Fin r) : free has b i < dLetter (base j) z :=
  (free_lt ht has b i).trans_le ((base_ge _).trans (d_ge _ _))

theorem free_ne_parent (ht : t ≤ 3) (has : Fin t → Bool) (b : Bool)
    (i : Fin t) (l : ℕ) (b' : Bool) (i' : Fin t) :
    free has b i ≠ parentLetter l b' i' :=
  (free_lt_parent ht has b i l b' i').ne

theorem parent_ne_d (ht : t ≤ 3) (hl : l < j) (b : Bool) (i : Fin t) (z : Fin r) :
    parentLetter l b i ≠ dLetter (base j) z :=
  (parent_lt_d ht hl b i z).ne

theorem free_ne_d (ht : t ≤ 3) (has : Fin t → Bool) (b : Bool)
    (i : Fin t) (j : ℕ) (z : Fin r) : free has b i ≠ dLetter (base j) z :=
  (free_lt_d ht has b i j z).ne

theorem parent_lt_parent (ht : t ≤ 3) (hl : l < l') (b : Bool) (i : Fin t)
    (b' : Bool) (i' : Fin t) : parentLetter l b i < parentLetter l' b' i' :=
  (parent_lt ht hl _ _).trans_le (base_le_parent _ _ _)

theorem parent_eq_iff (ht : t ≤ 3) :
    parentLetter l b i = parentLetter l' b' i' ↔ l = l' ∧ b = b' ∧ i = i' := by
  constructor
  · intro e
    have lev : l = l' := by
      rcases lt_trichotomy l l' with lt|eq|gt
      · exact ((parent_lt_parent ht lt b i b' i').ne e).elim
      · exact eq
      · exact ((parent_lt_parent ht gt b' i' b i).ne e.symm).elim
    refine ⟨lev,bit_eq_iff.mp ?_⟩
    unfold parentLetter at e
    omega
  · rintro ⟨rfl,rfl,rfl⟩
    rfl

theorem parent_injective (l : ℕ) (b : Bool) :
    Function.Injective (parentLetter (t := t) l b) := by
  intro i i' e
  unfold parentLetter at e
  exact Fin.ext (by omega)

theorem parent_sign_ne (h : b ≠ b') (l l' : ℕ) (i i' : Fin t) :
    parentLetter l b i ≠ parentLetter l' b' i' := by
  cases b <;> cases b' <;> simp_all [parentLetter] <;> omega

theorem free_index (has : Fin t → Bool) {b b' : Bool} {i i' : Fin t}
    (e : free has b i = free has b' i') : i = i' := by
  unfold free at e
  apply Fin.ext
  split_ifs at e <;> cases b <;> cases b' <;> simp at e <;> omega

theorem free_eq_iff (has : Fin t → Bool) :
    free has b i = free has b' i' ↔ i = i' ∧ (has i = false ∨ b = b') := by
  constructor
  · intro e
    have eq := free_index has e
    subst i'
    refine ⟨rfl,?_⟩
    cases h : has i
    · exact .inl rfl
    · right
      exact ((bit_eq_iff (i := i) (i' := i) (b := b) (b' := b')).mp
        (by simpa only [free,h,ite_true] using e)).1
  · rintro ⟨rfl,h|rfl⟩
    · simp [free,h]
    · rfl

theorem free_sign_ne {has : Fin t → Bool} (active : has i = true) (h : b ≠ b') :
    free has b i ≠ free has b' i' := by
  intro e
  simpa [active,h] using (free_eq_iff has).mp e

theorem free_injective (has : Fin t → Bool) (b : Bool) :
    Function.Injective (free has b) :=
  fun _ _ => free_index has

theorem Order.line_ne_nil (O : Order j t) (ht : 0 < t) : O.line ≠ [] := by
  have g : Index.gate false ⟨0,ht⟩ ∈ O.line := (O.mem _).mpr trivial
  exact List.ne_nil_of_mem g

/-- There are two possible gate endpoints and one optional gap for each
index, as well as two slots per older level. -/
theorem Order.line_length (O : Order j t) : O.line.length ≤ (2*j+3)*t := by
  let code : Index j t → (Bool × Fin t) ⊕ (Fin j × Bool × Fin t) ⊕ Fin t
    | .gate b i => .inl (b,i)
    | .slot l b i => .inr (.inl (l,b,i))
    | .gap i => .inr (.inr i)
  have inj : Function.Injective code := by
    intro u v eq
    cases u <;> cases v <;> simp_all only [code, Sum.inl.injEq, Sum.inr.injEq,
      Prod.mk.injEq, reduceCtorEq]
  have h := Finset.card_le_univ (O.line.toFinset.image code)
  rw [Finset.card_image_of_injective _ inj,List.toFinset_card_of_nodup O.nodup] at h
  simp only [Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool] at h
  exact h.trans_eq (by ring)

theorem Order.line_length_le (O : Order j t) (ht : t ≤ 3) : O.line.length ≤ 6*j+9 :=
  O.line_length.trans ((Nat.mul_le_mul_left _ ht).trans_eq (by ring))

theorem Order.line_length_pos (O : Order j t) (ht : 0 < t) : 0 < O.line.length :=
  List.length_pos_iff.mpr (O.line_ne_nil ht)

end LargeTransversals.Upper.Search.Wiring

end
