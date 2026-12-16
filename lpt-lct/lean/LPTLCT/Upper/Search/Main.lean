module

public import LPTLCT.Upper.Search.Iteration
public import LPTLCT.Upper.Search.Forbid

@[expose] public section

/-!
# Excluding the initial configuration

The structural search and all of its numerical thresholds are internal.
The only input is the physical argument on a family of rows.
-/

namespace LargeTransversals.Upper.Search
universe u

theorem noArms (physical : Endgame.{u}) : NoArms.{u} :=
  iterate Forbid.prohibition physical

end LargeTransversals.Upper.Search
