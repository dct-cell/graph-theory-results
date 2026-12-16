module

public import LPTLCT.Upper.Rail.Matching
public import LPTLCT.Upper.Rail.ThreeContacts

@[expose] public section

namespace LargeTransversals.Upper.Rail

open Finset SimpleGraph
open scoped Classical

/-!
# Matched paths and end-to-end detours

* `bcps` is the matching theorem for two disjoint paths.
* `three` is its three-contact consequence with a uniform ambient bound.
* `three_contacts` uses the actual number of detours in the exponent.
-/

/-- The power form of the end-to-end detour lemma. -/
theorem three_contacts (ε : ℝ) (hε : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧ ∀ {V I : Type} [Fintype V] [DecidableEq V]
      [Fintype I] [DecidableEq I] [Nonempty I] {G : SimpleGraph V}
      {x y : V} {P : G.Walk x y} {w : ℕ}, P.IsPath →
      ∀ D : Detours P I 3 w, ∃ Q : G.Walk x y, Q.IsPath ∧ Q.support.toFinset ⊆ D.allowed ∧
        c * w * (Fintype.card I : ℝ)^(1-ε) ≤ Q.length := by
  obtain ⟨c,hc,route⟩ := three ε hε
  refine ⟨c,hc,?_⟩
  intro V I _ _ _ _ _ G x y P w hp D
  obtain ⟨Q,hq,sub,bound⟩ := route hp le_rfl D
  refine ⟨Q,hq,sub,?_⟩
  have pos : 0 < (Fintype.card I : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  apply le_of_mul_le_mul_left _ (Real.rpow_pos_of_pos pos ε)
  rw [mul_left_comm,← Real.rpow_add pos,show ε+(1-ε)=1 by ring,Real.rpow_one]
  exact bound

end LargeTransversals.Upper.Rail
