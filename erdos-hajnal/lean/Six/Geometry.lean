module

public import Six.GeometryDistance
public import Six.GeometryClass
public import Mathlib.Data.Nat.Basic

/-! Euclidean intersections, projection counting and marker bounds. -/

@[expose] public section

namespace Six.Geo

variable {D E r b t k e : ℕ}

/-- The marker threshold and the direction threshold fit in the same class. -/
theorem projection_budget
    (hr : 1 < r) (hb : 0 < b) (hD : b ≤ D)
    (he : 0 < e) (hE : E = 1000 * D * e)
    (hu : (3 * D) ^ (E * D) ≤ r) (ht : t ^ 20 = r ^ E) (hk : k ≤ t) :
    (2 * D * r + 1) ^ (E * (b - 1)) * (k * r ^ E + r ^ E * t ^ 19) <
    (r ^ E / r ^ e) ^ (b + 1) := by
  have hd : 0 < D := hb.trans_le hD
  have he' : e ≤ E := by
    rw [hE]
    simpa using Nat.mul_le_mul_right e (by omega : 1 ≤ 1000 * D)
  have hte : t = r ^ (50 * D * e) := by
    apply Nat.pow_left_injective (show 20 ≠ 0 by decide)
    change t ^ 20 = (r ^ (50 * D * e)) ^ 20
    rw [ht, ← pow_mul, hE]
    congr 1
    ring
  have hk' : k ≤ t ^ 19 := hk.trans (Nat.le_self_pow (by decide) _)
  have h19 : t ^ 19 ≤ r ^ (950 * D * e) := by
    apply le_of_eq
    rw [hte, ← pow_mul]
    congr 1
    ring
  have hc : k * r ^ E + r ^ E * t ^ 19 ≤ 2 * r ^ E * t ^ 19 := by
    apply le_trans (Nat.add_le_add_right (Nat.mul_le_mul_right (r ^ E) hk') _)
    exact le_of_eq (by ring)
  let p : Fin b := ⟨0, hb⟩
  have hs := projection_small p hr (by simpa only [Fintype.card_fin] using hD)
    he hE hu h19
  rw [projection_card, Fintype.card_fin] at hs
  rw [Nat.pow_div he' (by omega : 0 < r)]
  exact lt_of_le_of_lt (Nat.mul_le_mul_left _ hc) hs

/-- The directly usable form for the list argument. -/
theorem independent_lt [Fintype ι] [DecidableEq ι]
    {P T I J C : Type}
    (c : ι → Fin D) (p : ι)
    (π : DirectionPolicy P T I J (Dir E) (Grid E r) (pivots D E r) k)
    (μ : Marker C (Grid E r) (t ^ 19))
    (lab : P) (tag : T) (payload : I → Grid E r) (col : C)
    (eval : (ι → Grid E r) → J → Grid E r)
    (s : Finset ((ι → Grid E r) × Grid E r))
    (hind : ∀ x ∈ s, ∀ y ∈ s, ∀ w : Dir E, w ≠ 0 → Along c x.1 y.1 w →
      π.ok lab w tag payload (eval x.1) (eval y.1) → μ.rel x.2 y.2 col → False)
    (hr : 1 < r) (hD : Fintype.card ι ≤ D)
    (he : 0 < e) (hE : E = 1000 * D * e)
    (hu : (3 * D) ^ (E * D) ≤ r) (ht : t ^ 20 = r ^ E) (hk : k ≤ t) :
    s.card < (r ^ E / r ^ e) ^ (Fintype.card ι + 1) :=
  lt_of_le_of_lt (classes_bound c p π μ lab tag payload col eval s hind)
    (projection_budget hr (Fintype.card_pos_iff.mpr ⟨p⟩) hD he hE hu ht hk)

end Six.Geo
