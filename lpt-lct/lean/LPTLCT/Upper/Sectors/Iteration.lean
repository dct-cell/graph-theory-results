module

public import LPTLCT.Upper.Sectors.Return
public import LPTLCT.Upper.Sectors.Landing

@[expose] public section

noncomputable section

/-!
# The iterated search at the cubic threshold

The exit lemma is applied to exactly the field built at each step.
The order of the original track and the missed cycle never change.
-/

namespace LargeTransversals.Upper.Cube

open Finset SimpleGraph Filter Search Search.Schedule

universe u

variable {V : Type u} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : Set (Finset V)} {X : Finset V} {b : ArmParams} {z : Arms G F X 0 b}
    {ξ : ℝ} {k M j : ℕ}

theorem SearchScale.step (sc : SearchScale ξ k M) (c : First.Context z ξ k M)
    (depth : j+1 ≤ M) (u : Generation z ξ k M j) (advance : Cube.Advance ξ k u.rows) :
    ∃ w : Generation z ξ k M (j+1), (u.m:ℝ)*(k:ℝ)^(gain ξ/2) ≤ w.m := by
  obtain ⟨v⟩ := sc.slots.ready u c.standard c.global c.fit c.order
    (Nat.le_of_succ_le depth) advance
  obtain ⟨a,paid⟩ := v.screen c sc.number sc.privateCost depth
  obtain ⟨_,_,code⟩ := sc.pair
  obtain ⟨p⟩ := a.pick_terminals c sc.number sc.joint paid depth code (a.land_direct c depth)
  exact ⟨p.next c depth, v.tenth.growth⟩

/-- A uniform bound for all sufficiently large transversal numbers. -/
theorem noArms (physical : Cube.Endgame.{u}) : Cube.NoArms.{u} := by
  intro ξ pos small
  let M := ⌈1000/ξ⌉₊
  have deep : 1000 ≤ (M:ℝ)*ξ := (div_le_iff₀ pos).mp (Nat.le_ceil _)
  refine ⟨scale M, (by decide : 8 ≤ 10000).trans (large_scale _), ?_⟩
  filter_upwards [eventually_searchScale pos small M, physical ξ pos small] with k sc spread
  intro V _ _ G F X b size order inter best minimum fit std z paid
  have c := sc.context pos small z size order inter best minimum fit std paid
  apply iteration c deep
  intro j depth u
  exact sc.step c depth u (spread G F _ X c.global u.m b.s u.rows u.level)

end LargeTransversals.Upper.Cube

end
