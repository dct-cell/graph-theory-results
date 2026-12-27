module

public import Six.MarkerDefs
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith

/-! Local operations for the deterministic high-girth marker construction. -/

@[expose] public section
namespace Six.MarkerGreedy
open Finset
open scoped Classical
noncomputable section

variable {C V : Type}

/-- The graph during the construction, before the covering argument. -/
structure Graph (C V : Type) where
  rel : V → V → C → Prop
  symm {x y : V} {c : C} : rel x y c → rel y x c
  loopless {x : V} {c : C} : ¬ rel x x c
  unique {x y : V} {c d : C} : rel x y c → rel x y d → c = d
  triangle {x y z : V} {a b c : C} : rel x y a → rel y z b → rel z x c → False
  square {x y z w : V} {a b c d : C} :
    rel x y a → rel y z b → rel z w c → rel w x d → x = z ∨ y = w

namespace Graph

def empty (C V : Type) : Graph C V where
  rel _ _ _ := False
  symm h := h
  loopless h := h
  unique h := h.elim
  triangle h := h.elim
  square h := h.elim

variable (G : Graph C V)

def Adj (a b : V) : Prop := ∃ c, G.rel a b c

theorem adj_symm {a b : V} (h : G.Adj a b) : G.Adj b a := by
  obtain ⟨c,hc⟩ := h
  exact ⟨c,G.symm hc⟩

def Joined (x y a b : V) : Prop := (a = x ∧ b = y) ∨ (a = y ∧ b = x)

theorem Joined.flip {x y a b : V} (h : Joined x y a b) : Joined x y b a :=
  h.elim (fun h => .inr h.symm) (fun h => .inl h.symm)

/-- There is no walk of length zero, one, two or three from x to y. -/
structure Apart (x y : V) : Prop where
  ne : x ≠ y
  one : ¬ G.Adj x y
  two : ∀ z, G.Adj x z → G.Adj z y → False
  three : ∀ z w, G.Adj x z → G.Adj z w → G.Adj w y → False

def plus (x y : V) (e : C) (a b : V) (c : C) : Prop :=
  G.rel a b c ∨ (Joined x y a b ∧ c = e)

section
variable {G} {x y : V} {e : C} {i j k l : V} {a b c d : C}

theorem plus_symm (h : G.plus x y e i j a) : G.plus x y e j i a :=
  h.elim (fun h => .inl (G.symm h)) (fun h => .inr ⟨h.1.flip,h.2⟩)

theorem plus_ne (hxy : G.Apart x y) (h : G.plus x y e i j a) : i ≠ j := by
  rintro rfl
  rcases h with ho | ⟨hij,_⟩
  · exact G.loopless ho
  exact hxy.ne (hij.elim (fun f => f.1.symm.trans f.2) (fun f => f.2.symm.trans f.1))

theorem excl (hxy : G.Apart x y) (h : Joined x y i j) (old : G.rel i j a) : False := by
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact hxy.one ⟨a,old⟩
  · exact hxy.one ⟨a,G.symm old⟩

theorem clears (hij : Joined x y i j) (hjk : G.plus x y e j k a)
    (hki : k ≠ i) (hkj : k ≠ j) : G.Adj j k := by
  rcases hjk with ho | ⟨hn,_⟩
  · exact ⟨_,ho⟩
  unfold Joined at hij hn
  grind

theorem plus_tri (hxy : G.Apart x y) (hij : Joined x y i j)
    (hjk : G.plus x y e j k b) (hki : G.plus x y e k i c) : False := by
  have ne1 := plus_ne hxy hjk
  have ne2 := plus_ne hxy hki
  have hj := clears hij hjk ne2 ne1.symm
  have hi := clears hij.flip (plus_symm hki) ne1.symm ne2
  rcases hij with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact hxy.two _ hi (G.adj_symm hj)
  · exact hxy.two _ hj (G.adj_symm hi)

theorem plus_quad (hxy : G.Apart x y) (hij : Joined x y i j)
    (hjk : G.plus x y e j k b) (hkl : G.plus x y e k l c) (hli : G.plus x y e l i d)
    (hik : i ≠ k) (hjl : j ≠ l) : False := by
  have ne1 := plus_ne hxy hjk
  have ne2 := plus_ne hxy hli
  have hj := clears hij hjk hik.symm ne1.symm
  have hi := clears hij.flip (plus_symm hli) hjl.symm ne2
  have hm : G.Adj k l := by
    rcases hkl with ho | ⟨hn,_⟩
    · exact ⟨_,ho⟩
    unfold Joined at hij hn
    grind
  rcases hij with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact hxy.three _ _ hi (G.adj_symm hm) (G.adj_symm hj)
  · exact hxy.three _ _ hj hm (G.adj_symm hi)

end

def add (x y : V) (e : C) (hxy : G.Apart x y) : Graph C V where
  rel := G.plus x y e
  symm := plus_symm
  loopless h := plus_ne hxy h rfl
  unique h h' := by
    rcases h with ho | ⟨hn,he⟩ <;> rcases h' with hp | ⟨hm,hf⟩
    · exact G.unique ho hp
    · exact (excl hxy hm ho).elim
    · exact (excl hxy hn hp).elim
    · exact he.trans hf.symm
  triangle h h' h'' := by
    rcases h with ho | ⟨hn,_⟩
    · rcases h' with hp | ⟨hm,_⟩
      · rcases h'' with hq | ⟨hk,_⟩
        · exact G.triangle ho hp hq
        · exact plus_tri (e := e) hxy hk (.inl ho) (.inl hp)
      · exact plus_tri hxy hm h'' (.inl ho)
    · exact plus_tri hxy hn h' h''
  square h h' h'' h''' := by
    by_contra! hne
    rcases h with ho | ⟨hn,_⟩
    · rcases h' with hp | ⟨hm,_⟩
      · rcases h'' with hq | ⟨hk,_⟩
        · rcases h''' with hr | ⟨hj,_⟩
          · exact (G.square ho hp hq hr).elim hne.1 hne.2
          · exact plus_quad (e := e) hxy hj (.inl ho) (.inl hp) (.inl hq) hne.2.symm hne.1
        · exact plus_quad hxy hk h''' (.inl ho) (.inl hp) hne.1.symm hne.2.symm
      · exact plus_quad hxy hm h'' h''' (.inl ho) hne.2 hne.1.symm
    · exact plus_quad hxy hn h' h'' h''' hne.1 hne.2

variable [Fintype V]

def nbr (x : V) : Finset V := univ.filter (fun y => G.Adj x y)

@[simp] theorem mem_nbr {x y : V} : y ∈ G.nbr x ↔ G.Adj x y := by simp [nbr]

def ball (x : V) : ℕ → Finset V
  | 0 => {x}
  | n+1 => (insert x (G.nbr x)).biUnion fun y => ball y n

theorem mem_self (x : V) (n : ℕ) : x ∈ G.ball x n := by
  induction n with
  | zero => simp [ball]
  | succ n ih => exact mem_biUnion.mpr ⟨x,mem_insert_self ..,ih⟩

theorem mem_step {x y z : V} {n : ℕ} (h : G.Adj x y) (hz : z ∈ G.ball y n) :
    z ∈ G.ball x (n+1) :=
  mem_biUnion.mpr ⟨y,mem_insert_of_mem ((G.mem_nbr).mpr h),hz⟩

theorem apart_of_notMem {x y : V} (hf : y ∉ G.ball x 3) : G.Apart x y where
  ne h := hf (h ▸ G.mem_self x 3)
  one h := hf (G.mem_step h (G.mem_self y 2))
  two _z h₁ h₂ := hf (G.mem_step h₁ (G.mem_step h₂ (G.mem_self y 1)))
  three _z _w h₁ h₂ h₃ := hf (G.mem_step h₁ (G.mem_step h₂ (G.mem_step h₃ (G.mem_self y 0))))

theorem ball_le {Δ : ℕ} (bound : ∀ x, (G.nbr x).card ≤ Δ) (x : V) (n : ℕ) :
    (G.ball x n).card ≤ (Δ+1)^n := by
  induction n generalizing x with
  | zero => simp [ball]
  | succ n ih =>
    rw [ball]
    calc
      _ ≤ ∑ y ∈ insert x (G.nbr x), (G.ball y n).card := card_biUnion_le
      _ ≤ ∑ _y ∈ insert x (G.nbr x), (Δ+1)^n := sum_le_sum (fun y _ => ih y)
      _ = (insert x (G.nbr x)).card * (Δ+1)^n := sum_const_nat (fun _ _ => rfl)
      _ ≤ (Δ+1) * (Δ+1)^n :=
        Nat.mul_le_mul_right _ ((card_insert_le x _).trans (Nat.succ_le_succ (bound x)))
      _ = _ := (pow_succ' _ _).symm

def budget (Δ count : ℕ) : Prop :=
  (∀ x, (G.nbr x).card ≤ Δ) ∧ (∑ x : V, (G.nbr x).card) ≤ 2 * count

theorem budget_empty (C V : Type) [Fintype V] (Δ : ℕ) : (empty C V).budget Δ 0 := by
  simp [budget, nbr, Adj, empty]

theorem budget_mono {Δ i j : ℕ} (h : G.budget Δ i) (hij : i ≤ j) : G.budget Δ j :=
  ⟨h.1, h.2.trans (Nat.mul_le_mul_left _ hij)⟩

theorem add_nbr_le (x y : V) (e : C) (hxy : G.Apart x y) (z : V) :
    ((G.add x y e hxy).nbr z).card ≤
      (G.nbr z).card + (if x = z then 1 else 0) + (if y = z then 1 else 0) := by
  have hn : ∀ w ∈ (G.add x y e hxy).nbr z, w ∈ G.nbr z ∨ Joined x y z w := by
    intro w hw
    obtain ⟨c, hc⟩ := ((G.add x y e hxy).mem_nbr).mp hw
    rcases hc with ho | ⟨hj,_⟩
    · exact Or.inl ((G.mem_nbr).mpr ⟨c,ho⟩)
    · exact Or.inr hj
  by_cases hx : x = z
  · subst z
    have hy := hxy.ne.symm
    simp only [↓reduceIte, hy, add_zero]
    refine (card_le_card ?_).trans (card_insert_le y (G.nbr x))
    intro w hw
    have h := hn w hw
    rw [mem_insert]
    unfold Joined at h
    grind
  by_cases hy : y = z
  · subst z
    simp only [hx, ↓reduceIte, add_zero]
    refine (card_le_card ?_).trans (card_insert_le x (G.nbr y))
    intro w hw
    have h := hn w hw
    rw [mem_insert]
    unfold Joined at h
    grind
  simp only [hx,hy,↓reduceIte,add_zero]
  apply card_le_card
  intro w hw
  have h := hn w hw
  unfold Joined at h
  grind

theorem add_budget {Δ count : ℕ} (hg : G.budget Δ count)
    (x y : V) (e : C) (hxy : G.Apart x y)
    (hx : (G.nbr x).card < Δ) (hy : (G.nbr y).card < Δ) :
    (G.add x y e hxy).budget Δ (count + 1) := by
  constructor
  · intro z
    have hb := G.add_nbr_le x y e hxy z
    have ne := hxy.ne
    have hg' := hg.1 z
    split_ifs at hb <;> grind
  · have h := sum_le_sum (s := (univ : Finset V))
      (fun z _ => G.add_nbr_le x y e hxy z)
    rw [sum_add_distrib, sum_add_distrib] at h
    simp only [sum_ite_eq, mem_univ, ↓reduceIte] at h
    have htot := hg.2
    omega

end Graph
end
end Six.MarkerGreedy
