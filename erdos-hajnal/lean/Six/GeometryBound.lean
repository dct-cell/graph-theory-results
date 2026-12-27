module

public import Six.GeometryProjection
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset

/-! Quantitative bounds for the active values, including one whole-word marker. -/

@[expose] public section
namespace Six.Geo

open Finset

variable {ι β : Type} {D E r b u K v l e : ℕ}

/-- A power loss of u in the exponent absorbs all constants in the projection. -/
theorem projection_bound (hD : 0 < D) (hr : 0 < r) (hb : b ≤ D)
    (hu : (3 * D) ^ (E * D) ≤ r ^ u) :
    (2 * D * r + 1) ^ (E * (b - 1)) ≤ r ^ (E * (b - 1) + u) := by
  have hbase : 2 * D * r + 1 ≤ r * (3 * D) := by
    have : 0 < D * r := Nat.mul_pos hD hr
    rw [Nat.mul_assoc, Nat.mul_comm r, Nat.mul_assoc]
    omega
  have hle : E * (b - 1) ≤ E * D := Nat.mul_le_mul_left _ (by omega)
  calc
    _ ≤ (r * (3 * D)) ^ (E * (b - 1)) := Nat.pow_le_pow_left hbase _
    _ = r ^ (E * (b - 1)) * (3 * D) ^ (E * (b - 1)) := mul_pow _ _ _
    _ ≤ r ^ (E * (b - 1)) * r ^ u := Nat.mul_le_mul_left _
      ((Nat.pow_le_pow_right (by omega : 0 < 3 * D) hle).trans hu)
    _ = _ := (pow_add _ _ _).symm

theorem projection_card_lt [Fintype ι] [DecidableEq ι] (p : ι)
    (hr : 1 < r) (hb : Fintype.card ι ≤ D)
    (hu : (3 * D) ^ (E * D) ≤ r ^ u) (hk : K ≤ r ^ v)
    (he : E * (Fintype.card ι - 1) + u + v < l * (Fintype.card ι + 1)) :
    Fintype.card (Projection D E r p) * K < (r ^ l) ^ (Fintype.card ι + 1) := by
  have hD : 0 < D := (Fintype.card_pos_iff.mpr ⟨p⟩).trans_le hb
  rw [projection_card]
  apply lt_of_le_of_lt
    (Nat.mul_le_mul (projection_bound hD (by omega : 0 < r) hb hu) hk)
  rw [← pow_add, ← pow_mul]
  exact Nat.pow_lt_pow_right hr he

/-- A bound for two exceptional parts of a class, by pivot and by marker. -/
theorem projection_small [Fintype ι] [DecidableEq ι] (p : ι)
    (hr : 1 < r) (hb : Fintype.card ι ≤ D) (he : 0 < e)
    (hE : E = 1000 * D * e)
    (hu : (3 * D) ^ (E * D) ≤ r) (hk : K ≤ r ^ (950 * D * e)) :
    Fintype.card (Projection D E r p) * (2 * r ^ E * K) <
      (r ^ (E - e)) ^ (Fintype.card ι + 1) := by
  have hp : 1 ≤ Fintype.card ι := Fintype.card_pos_iff.mpr ⟨p⟩
  have hd : 1 ≤ D := hp.trans hb
  apply projection_card_lt (u := 1) (v := 1 + E + 950 * D * e) p hr hb
  · rwa [pow_one]
  · rw [pow_add, pow_add, pow_one]
    exact Nat.mul_le_mul (Nat.mul_le_mul_right _ hr) hk
  · have hde : 0 < D * e := Nat.mul_pos hd he
    have he' : e ≤ D * e := by simpa using Nat.mul_le_mul_right e hd
    have he'' : e * Fintype.card ι ≤ D * e := by
      rw [Nat.mul_comm D e]
      exact Nat.mul_le_mul_left _ hb
    rw [Nat.mul_sub, Nat.mul_one, Nat.sub_mul, Nat.mul_add, Nat.mul_add,
      Nat.mul_one, Nat.mul_one]
    have hEb : E ≤ E * Fintype.card ι := by simpa using Nat.mul_le_mul_left E hp
    rw [Nat.mul_assoc 950 D e]
    rw [Nat.mul_assoc 1000 D e] at hE
    omega

/-- Sum the bound on the retained tuples in each translation class. -/
theorem group_bound [Fintype ι] [DecidableEq ι]
    (c : ι → Fin D) (p : ι) (s : Finset ((ι → Grid E r) × β))
    (h : ∀ a : Projection D E r p, (s.filter (fun z => project c p z.1 = a)).card ≤ K) :
    s.card ≤ Fintype.card (Projection D E r p) * K := by
  rw [card_eq_sum_card_fiberwise (f := fun z => project c p z.1) (t := univ)
    (fun _ _ => mem_univ _)]
  exact sum_le_card_nsmul _ _ K (fun a _ => h a)

end Six.Geo
