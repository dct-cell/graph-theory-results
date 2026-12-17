module

public import LPTLCT.Upper.Wiring.Parity
public import LPTLCT.Upper.Wiring.Order
public import LPTLCT.Upper.Wiring.Moves
public import LPTLCT.Upper.Wiring.Choice

@[expose] public section

/-!
# Three wiring statements

For arbitrary connections we can use three witnesses or some two of
them. For two ordered gaps, two positions of each role suffice.
-/

namespace LargeTransversals.Upper.Search.Wiring

theorem parity : Parity := by
  intro j hj O r q
  by_cases first : O.Wired r
  · exact Or.inl first
  obtain ⟨s,U,p,part,prev3,prev2⟩ := reduce hj O
  refine Or.inr ⟨s,U,part,?_⟩
  by_contra second
  have h3 := failure ancestorColor distinctRoles rootColor hj (by decide) O r prev3
    (paired hj (by decide) (by decide) O r) (moves O r) first
  have h2 := failure ancestorColor distinctRoles rootColor hj (by decide) U q prev2
    (paired hj (by decide) (by decide) U q) (moves U q) second
  exact two_odd h2 (three_even h3)

theorem terminals : Terminals := by
  intro j hj O ho r
  obtain ⟨⟨π,a⟩,one⟩ := exists_circuit O.nodup
    (paired_dual hj O ho r) (moves_dual O ho r)
    (force_dual ancestorColor hj O ho r)
  exact ⟨π,a,one⟩

theorem roots : Roots := by
  intro O ho r
  exact exists_circuit O.nodup (paired_root O ho r) (moves_root O ho r) (force_root O ho r)

end LargeTransversals.Upper.Search.Wiring
