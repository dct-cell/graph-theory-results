module

public import LPTLCT.Upper.Rail.Detours

@[expose] public section

section

namespace LargeTransversals.Upper.Rail

open Finset SimpleGraph
open scoped Classical

/-! ## Counting contacts of one colour -/

noncomputable def bit (q : Prop) : ℕ := if q then 1 else 0

@[simp] theorem bit_pos {q : Prop} (h : q) : bit q = 1 := ite_eq_left h
@[simp] theorem bit_neg {q : Prop} (h : ¬q) : bit q = 0 := ite_eq_right h

noncomputable def count {A : Type} (s : Finset A) (c : A → Prop) : ℕ :=
  ∑ x ∈ s, bit (c x)

variable {A : Type} {S : Finset A} {c : A → Prop}

theorem count_filter (s : Finset A) (p : A → Prop) [DecidablePred p] :
    count s p = (s.filter p).card := by
  calc
    _ = ∑ _x ∈ s.filter p, (1 : ℕ) := by
      rw [sum_filter]
      exact sum_congr rfl fun x _ => by by_cases h : p x <;> simp [h,bit]
    _ = _ := by simp

@[simp] theorem count_empty (p : A → Prop) : count ∅ p = 0 := by simp [count]

theorem count_insert [DecidableEq A] {x : A} (h : x ∉ S) (p : A → Prop) :
    count (insert x S) p = bit (p x) + count S p := by rw [count,sum_insert h]; rfl

theorem count_congr {d : A → Prop} (h : ∀ x ∈ S, c x ↔ d x) : count S c = count S d :=
  sum_congr rfl fun x hx => congrArg bit (propext (h x hx))

end LargeTransversals.Upper.Rail

end

section

namespace LargeTransversals.Upper.Rail

open Finset SimpleGraph
open scoped Classical

variable {I : Type}

/-- Prefix of a family of contact positions. -/
def before (S : Finset I) (z : I → ℕ) (k : ℕ) : Finset I :=
  S.filter fun i => z i < k

end LargeTransversals.Upper.Rail

end

section

namespace LargeTransversals.Upper.Rail

open Finset SimpleGraph
open scoped Classical

/-! ## Tracking the colour of an active cut

While scanning the rail, its state toggles at every used matching
position. The colour state toggles only at positions of its colour.
An inactive cut carries no colour. These rules give exactly the local
connections between consecutive positions and active ports.
-/

variable {A : Type}

@[simp] theorem bit_mod (p : Prop) : bit p % 2 = bit p := by
  by_cases h : p <;> simp [bit,h]

theorem bit_sum_even {p q : Prop} : (bit p + bit q) % 2 = 0 ↔ (p ↔ q) := by
  by_cases a : p <;> by_cases b : q <;> simp [bit,a,b]

theorem bit_equal {p q : Prop} : bit p = bit q ↔ (p ↔ q) := by
  by_cases a : p <;> by_cases b : q <;> simp [bit,a,b]

@[simp] theorem mem_before {s : Finset A} {z : A → ℕ} {k : ℕ} {a : A} :
    a ∈ before s z k ↔ a ∈ s ∧ z a < k := mem_filter

theorem before_all (s : Finset A) (z : A → ℕ) (k : ℕ) (h : ∀ i ∈ s, z i < k) :
    before s z k = s := filter_true_of_mem h

end LargeTransversals.Upper.Rail

end
