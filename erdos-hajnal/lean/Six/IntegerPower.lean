module

public import Six.Main

/-! The same counterexamples with integer powers and a uniform constant. -/
@[expose] public section
namespace Six
open SimpleGraph Filter

/-- No real powers or filter notation occur in this formulation. -/
theorem integer_power (t : ℕ) (ht : 0 < t) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∃ G : SimpleGraph (Fin n),
      (∀ ℓ : ℕ, 6 ≤ ℓ → IsEmpty (cycleGraph ℓ ↪g G)) ∧
      IsEmpty (S222 ↪g G) ∧
      G.indepNum ≤ 2^(5 * max 200 (7*t)) ∧
      G.indepNum ^ t < n ∧ G.cliqueNum ^ t < n := by
  have ht' : (0 : ℝ) < t := Nat.cast_pos.mpr ht
  let H := max 200 (7*t)
  have hH : 7 ≤ (t:ℝ)⁻¹ * (H:ℝ) := by
    rw [← div_eq_inv_mul, le_div_iff₀ ht']
    exact_mod_cast (le_max_right 200 (7*t))
  obtain ⟨p,_,hr⟩ := outer_with_height H 0 (le_max_left _ _) hH
  obtain ⟨N,hN⟩ := eventually_atTop.mp (p.allOrders (inv_pos.mpr ht'))
  refine ⟨N,fun n hn => ?_⟩
  obtain ⟨G,hf,hk,hi,hc⟩ := hN n hn
  have lt {b : ℕ} (hl : (b:ℝ) < (n:ℝ) ^ (t:ℝ)⁻¹) : b^t < n := by
    have h := (Real.lt_rpow_inv_iff_of_pos (Nat.cast_nonneg b)
      (Nat.cast_nonneg n) ht').mp hl
    rw [Real.rpow_natCast] at h
    exact_mod_cast h
  rw [hr] at hk
  exact ⟨G,fun ℓ hl => hf _ (.hole ℓ hl),hf _ .subdiv,hk,lt hi,lt hc⟩

end Six
