module

public import LPTLCT.Upper.Quantitative.Transfer

@[expose] public section

/-! # From the finite search to the polylogarithmic transversal bounds -/
namespace LargeTransversals.Upper.Poly

theorem exclusion : NoArms.{0} := noArms endgame

theorem integer_bound : ∃ b : ℕ, Cubic b := cube_of_iteration exclusion

theorem upper : ∃ b : ℕ, 0 < b ∧ Estimate b ∧ PackingEstimate b :=
  general_of_iteration exclusion

theorem both_bounds : ∃ b : ℕ, Estimate b ∧ PackingEstimate (b+1) := by
  obtain ⟨b,c⟩ := integer_bound
  have e := to_curve c
  exact ⟨b,e,packing_of_estimate e⟩

theorem exponent_of_log (ε : ℝ) (pos : 0 < ε) : Exponent (1/3+ε) := by
  obtain ⟨_,e,_⟩ := both_bounds
  exact to_power e ε pos

end LargeTransversals.Upper.Poly
