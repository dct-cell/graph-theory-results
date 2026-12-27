module

public import Six.DecoderDefs
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Tactic.Ring

/-!
Finite counting tools for simultaneous decoding. We count all functions rather
than introducing a probability measure. Disjointness of the entries queried by
two tests gives an exact product formula by swapping those entries in two tables.
-/

@[expose] public section
open Finset
open scoped Classical
noncomputable section
namespace Six.Decoder

variable {I P : Type}

def bit (a : Prop) : ℕ := if a then 1 else 0

theorem bit_and (a b : Prop) : bit (a ∧ b) = bit a * bit b := by
  by_cases ha : a <;> by_cases hb : b <;> simp [bit, ha, hb]

/-- A test reads only entries with keys in the indicated set. -/
def Reads (A : Finset I) (f : (I → P) → Prop) : Prop :=
  ∀ x y, (∀ i ∈ A, x i = y i) → (f x ↔ f y)

private def switched (A : Finset I) (d : (I → P) × (I → P)) :
    (I → P) × (I → P) :=
  (fun i => if i ∈ A then d.2 i else d.1 i,
   fun i => if i ∈ A then d.1 i else d.2 i)

private theorem switched_twice (A : Finset I) (d : (I → P) × (I → P)) :
    switched A (switched A d) = d := by
  apply Prod.ext <;> funext i <;> by_cases h : i ∈ A <;> simp [switched, h]

variable [Fintype I] [DecidableEq I] [Fintype P]

def mass (f : (I → P) → Prop) : ℕ := ∑ d : I → P, bit (f d)

theorem mass_congr {f g : (I → P) → Prop} (h : ∀ d, f d ↔ g d) : mass f = mass g := by
  exact congrArg mass (funext fun d => propext (h d))

theorem mass_add_not (f : (I → P) → Prop) :
    mass f + mass (fun d => ¬ f d) = Fintype.card (I → P) := by
  unfold mass
  rw [← sum_add_distrib]
  have h : ∀ d, bit (f d) + bit (¬ f d) = 1 := by
    intro d
    by_cases hd : f d <;> simp [bit, hd]
  simp [h]

theorem mass_and {A B : Finset I} {f g : (I → P) → Prop}
    (hf : Reads A f) (hg : Reads B g) (hab : Disjoint A B) :
    mass (fun d => f d ∧ g d) * Fintype.card (I → P) = mass f * mass g := by
  let e : ((I → P) × (I → P)) ≃ ((I → P) × (I → P)) :=
    ⟨switched B, switched B, switched_twice B, switched_twice B⟩
  let a (z : (I → P) × (I → P)) := bit (f z.1 ∧ g z.1)
  let b (z : (I → P) × (I → P)) := bit (f z.1) * bit (g z.2)
  have hh : ∀ z, a z = b (e z) := by
    intro z
    have h₁ : f z.1 ↔ f (e z).1 := by
      refine hf _ _ fun i hi => ?_
      have : i ∉ B := fun h => disjoint_left.mp hab hi h
      simp [e, switched, this]
    have h₂ : g z.1 ↔ g (e z).2 := by
      refine hg _ _ fun i hi => ?_
      simp [e, switched, hi]
    unfold a b
    rw [bit_and, h₁, h₂]
  have h := Fintype.sum_equiv e a b hh
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type] at h
  simpa only [a, b, sum_const, card_univ, Nat.nsmul_eq_mul, ← mul_sum, ← sum_mul,
    mass, mul_comm (Fintype.card (I → P))] using h

/-- Prescribing one output at all entries in A costs exactly one factor of the
alphabet size for each prescribed entry. -/
theorem mass_at (A : Finset I) (p : P) :
    mass (fun d : I → P => ∀ i ∈ A, d i = p) * Fintype.card P ^ A.card =
    Fintype.card (I → P) := by
  let g (i : I) (z : P) := bit (i ∈ A → z = p)
  have ht (d : I → P) : bit (∀ i ∈ A, d i = p) = ∏ i, g i (d i) := by
    by_cases h : ∀ i ∈ A, d i = p
    · have hv : ∀ i, g i (d i) = 1 := fun i => ite_eq_left (h i)
      exact (show bit (∀ i ∈ A, d i = p) = 1 from ite_eq_left h).trans
        (prod_eq_one (fun i _ => hv i)).symm
    · have hz : (∏ i, g i (d i)) = 0 := by
        obtain ⟨i,hi,hd⟩ := not_forall.mp h |>.imp fun i hi => (not_imp.mp hi)
        exact prod_eq_zero (mem_univ i) (by simp [g, bit, hi, hd])
      simp [hz, bit, h]
  have hs (i : I) : ∑ z, g i z = if i ∈ A then 1 else Fintype.card P := by
    by_cases hi : i ∈ A <;> simp [g, bit, hi]
  unfold mass
  simp_rw [ht]
  rw [← Fintype.prod_sum g, Fintype.card_fun]
  simp_rw [hs]
  rw [prod_ite, prod_const, prod_const, one_pow, one_mul, ← pow_add]
  have hcard := card_filter_add_card_filter_not (s := (univ : Finset I)) (· ∈ A)
  simp only [filter_mem_eq_inter, univ_inter, card_univ] at hcard
  rw [Nat.add_comm, hcard]

/-- Simultaneous failure in disjoint batches. -/
theorem many_misses [Nonempty P] {B : Type} (t : Finset B)
    (bad : B → (I → P) → Prop) (keys : B → Finset I)
    (hr : ∀ b, Reads (keys b) (bad b)) (hd : ∀ i j, i ≠ j → Disjoint (keys i) (keys j))
    (hb : ∀ b, 2 * mass (bad b) ≤ Fintype.card (I → P)) :
    2 ^ t.card * mass (fun d => ∀ b ∈ t, bad b d) ≤ Fintype.card (I → P) := by
  induction t using Finset.induction_on with
  | empty => simp [mass, bit]
  | @insert b t hbt ih =>
    let H (d : I → P) := ∀ i ∈ t, bad i d
    have hh : Reads (t.biUnion keys) H := by
      intro x y h
      exact forall_congr' fun i => forall_congr' fun hi =>
        hr i x y fun j hj => h j (mem_biUnion.mpr ⟨i, hi, hj⟩)
    have hd' : Disjoint (keys b) (t.biUnion keys) := by
      refine disjoint_left.mpr fun i hi hi' => ?_
      obtain ⟨j, hj, hij⟩ := mem_biUnion.mp hi'
      exact disjoint_left.mp (hd b j (fun e => hbt (e ▸ hj))) hi hij
    have he : mass (fun d => ∀ i ∈ insert b t, bad i d) * Fintype.card (I → P) =
        mass (bad b) * mass H := by
      simpa only [forall_mem_insert, H] using mass_and (hr b) hh hd'
    apply Nat.le_of_mul_le_mul_right _ (Fintype.card_pos (α := I → P))
    rw [card_insert_of_notMem hbt, pow_succ, mul_assoc, he]
    change 2 ^ t.card * mass H ≤ _ at ih
    calc
      _ = 2 * mass (bad b) * (2 ^ t.card * mass H) := by ring
      _ ≤ _ := Nat.mul_le_mul (hb b) ih

/-- A small diagonal contribution does not multiply the second moment by more
than two over any of the available numbers of parents. -/
theorem pow_le_double {c p n : ℕ} (hc : 4 * p * (n + 1) < c) :
    (c + p) ^ n ≤ 2 * c ^ n := by
  have hp : 2 * p * n ≤ c := by
    rw [Nat.mul_add, Nat.mul_one] at hc
    have : 4 * p * n = 2 * (2 * p * n) := by ring
    omega
  have main (t : ℕ) (ht : t ≤ n) : c * (c + p) ^ t ≤ (c + 2 * p * t) * c ^ t := by
    induction t with
    | zero => simp
    | succ t ih =>
      have htn : t ≤ n := Nat.le_trans (Nat.le_succ _) ht
      have ht' : 2 * p * t ≤ c := (Nat.mul_le_mul_left _ htn).trans hp
      rw [pow_succ, pow_succ, ← mul_assoc]
      calc
        _ ≤ (c + 2 * p * t) * c ^ t * (c + p) := Nat.mul_le_mul_right _ (ih htn)
        _ = (c * c + 2 * p * t * c + c * p + p * (2 * p * t)) * c ^ t := by ring
        _ ≤ (c * c + 2 * p * t * c + c * p + p * c) * c ^ t :=
          Nat.mul_le_mul_right _ (Nat.add_le_add_left (Nat.mul_le_mul_left p ht') _)
        _ = _ := by ring
  have hc0 : 0 < c := Nat.zero_lt_of_lt hc
  apply Nat.le_of_mul_le_mul_left _ hc0
  calc
    _ ≤ _ := main n le_rfl
    _ ≤ (c + c) * c ^ n := Nat.mul_le_mul_right _ (Nat.add_le_add_left hp _)
    _ = _ := by ring

end Six.Decoder
