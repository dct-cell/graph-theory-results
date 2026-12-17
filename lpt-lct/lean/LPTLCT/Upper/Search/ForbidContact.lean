module

public import LPTLCT.Upper.Search.InheritSupply

@[expose] public section

namespace LargeTransversals.Upper.Search.Forbid.Arena

open Inherit

theorem endpoints (b : Band) : b.lo ∈ b.cuts ∧ b.hi ∈ b.cuts := by
  unfold Band.lo Band.hi
  rcases le_total b.root b.last with h | h
  · simp [Band.cuts,min_eq_left h,max_eq_right h]
  simp [Band.cuts,min_eq_right h,max_eq_left h]

end LargeTransversals.Upper.Search.Forbid.Arena
