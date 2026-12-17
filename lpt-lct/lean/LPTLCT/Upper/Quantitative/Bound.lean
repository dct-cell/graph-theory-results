module

public import LPTLCT.Upper.Quantitative.Transfer

@[expose] public section

/-! # From the finite search to the polylogarithmic transversal bounds -/
namespace LargeTransversals.Upper.Poly

theorem exclusion : NoArms.{0} := noArms endgame

theorem explicit_cubic : Cubic (10^14) :=
  fixed_cubic exclusion

/-- The same numerical power works for intersecting and arbitrary families. -/
theorem explicit_upper : Estimate (10^14) ∧ PackingEstimate (10^14) := by
  have intersect := to_curve_of_le (a := 10^14 - 1) explicit_cubic (by decide)
  have pack : PackingEstimate (10^14) := packing_of_estimate intersect
  exact ⟨estimate_of_packing pack,pack⟩

theorem integer_bound : ∃ b : ℕ, Cubic b := cube_of_iteration exclusion

theorem upper : ∃ b : ℕ, 0 < b ∧ Estimate b ∧ PackingEstimate b :=
  ⟨10^14,by decide,explicit_upper⟩

theorem both_bounds : ∃ b : ℕ, Estimate b ∧ PackingEstimate (b+1) := by
  obtain ⟨b,c⟩ := integer_bound
  have e := to_curve c
  exact ⟨b,e,packing_of_estimate e⟩

theorem exponent_of_log (ε : ℝ) (pos : 0 < ε) : Exponent (1/3+ε) := by
  obtain ⟨_,e,_⟩ := both_bounds
  exact to_power e ε pos

end LargeTransversals.Upper.Poly
