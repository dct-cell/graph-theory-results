module

public import Six.MarkerDefs
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Data.Fintype.Card
import Six.MarkerRun
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A coloured graph without short cycles

The proof is deterministic. A move inserts a coloured edge between two vertices
below the degree cap and at graph distance greater than three. Double counting
finds one that covers a positive fraction of the remaining requirements.
-/

public section
namespace Six

open Filter

/-- An explicit parameter bound for the marker alphabet. -/
theorem marker_at (C : Type) [Fintype C] [Nonempty C] (t : ℕ)
    (ht : 20 + 12*Fintype.card C ≤ t) :
    Nonempty (Marker C (Fin (t^20)) (t^19)) := by
  have hp : 0 < t := by omega
  have hc : 0 < Fintype.card C := Fintype.card_pos
  refine MarkerGreedy.marker_of_bounds C (Fin (t^20))
    (Δ := t^5) (s := 2*t^18) (step := 4*Fintype.card C*t^2)
    (by positivity) ?_ ?_ (by positivity) (by positivity) ?_
  · rw [Fintype.card_fin]
    have hc' : Fintype.card C ≤ t^20 := by
      calc
        _ ≤ t := by omega
        _ = t^1 := (pow_one t).symm
        _ ≤ _ := Nat.pow_le_pow_right hp (by decide)
    calc
      _ ≤ 2*(4*Fintype.card C*t^2*(3*t^20)) :=
        Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left _ (by omega))
      _ = (12 * Fintype.card C) * (2*t^22) := by ring
      _ ≤ t * (2*t^22) := Nat.mul_le_mul_right _ (by omega)
      _ = _ := by ring
  · have hn : (t^5+1)^3 ≤ 8*t^18 := by
      calc
        _ ≤ (2*t^5)^3 := Nat.pow_le_pow_left (by have : 0 < t^5 := pow_pos hp _; omega) 3
        _ = 8*t^15 := by ring
        _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hp (by decide))
    calc
      _ ≤ 20*t^18 := by omega
      _ ≤ t*t^18 := Nat.mul_le_mul_right _ (by omega)
      _ = _ := by ring
  · rw [Fintype.card_fin]
    exact le_of_eq (by ring)

/-- An arbitrary fixed finite palette can be used for all sufficiently
large integral parameters. -/
theorem marker_exists (C : Type) [Fintype C] [Nonempty C] :
    ∀ᶠ t : ℕ in atTop, Nonempty (Marker C (Fin (t^20)) (t^19)) :=
  (eventually_ge_atTop (20 + 12*Fintype.card C)).mono (marker_at C)

end Six
