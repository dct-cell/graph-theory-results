module

public import LPTLCT.Upper.Rail.PrefixParity

@[expose] public section

section

namespace LargeTransversals.Upper.Rail

open Finset SimpleGraph
open scoped Classical

def Constant {A : Type} (S : Finset A) (c : A → Prop) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, c x ↔ c y

theorem tally_zero {X : Type} {T : Finset X} {p : X → Prop}
    (hp : ∀ x ∈ T, ¬ p x) : count T p = 0 :=
  sum_eq_zero (fun x hx => bit_neg (hp x hx))

theorem even_sum {A : Type} {z : A → ℕ} (S : Finset A)
    (h : ∀ x ∈ S, z x % 2 = 0) : (∑ x ∈ S, z x) % 2 = 0 := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert x S fresh ih =>
    have a := h x (mem_insert_self _ _)
    have b := ih (fun i hi => h i (mem_insert_of_mem hi))
    rw [sum_insert fresh]
    omega

theorem constant_even {A : Type} {S : Finset A} {z : A → Prop}
    (even : S.card % 2 = 0) (h : Constant S z) : count S z % 2 = 0 := by
  by_cases hit : ∃ a ∈ S, z a
  · obtain ⟨x,hx,hz⟩ := hit
    rw [count_filter, filter_true_of_mem (fun y hy => (h x hx y hy).mp hz)]
    exact even
  rw [tally_zero (fun x hx he => hit ⟨x,hx,he⟩)]

end LargeTransversals.Upper.Rail

end

section

namespace LargeTransversals.Upper.Rail

open Finset SimpleGraph
open scoped Classical

/-! ## A connectivity test for replacing intervals of the rail

At an odd prefix there is no surviving rail edge across the cut. The
parity of the number of selected ends of a colour must therefore agree
with the colour of the start. If those conditions force every detour to
have the same colour, there is just one connected piece.
-/

variable {V I : Type} [DecidableEq V] {G : SimpleGraph V}
    {x y : V} {P : G.Walk x y} {r w : ℕ}

def Detours.pos (D : Detours P I r w) (a : I × Fin r) : ℕ :=
  P.support.idxOf (D.contact a.1 a.2)

/-- Odd-prefix test. -/
def Woven [Fintype I] (z : I × Fin 2 → ℕ) : Prop :=
  ∀ (c : I → Prop) (b : Prop),
    (∀ k, (before univ z k).card % 2 = 1 →
      count (before univ z k) (fun a => c a.1) % 2 = bit b) →
    ∀ i, c i ↔ b

/-- Realising a switching pattern in a graph. The last clause specifies
exactly which vertices of the original path remain. -/
def Overlay : Prop :=
  ∀ {V I : Type} [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]
    {G : SimpleGraph V} {x y : V} {w : ℕ} {P : G.Walk x y},
    P.IsPath → ∀ D : Detours P I 2 w, Woven D.pos →
    ∃ Q : G.Walk x y, Q.IsPath ∧ Q.support.toFinset ⊆ D.allowed ∧
      w * Fintype.card I ≤ Q.length ∧
      ∀ v ∈ P.support, (v ∈ Q.support ↔
        (before univ D.pos (P.support.idxOf v)).card % 2 = 0 ∨
        ∃ i a, D.contact i a = v)

end LargeTransversals.Upper.Rail

end
