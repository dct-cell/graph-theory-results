module

public import LPTLCT.Upper.Physical.Compare
public import LPTLCT.Upper.Physical.SampleDonor
public import LPTLCT.Upper.Physical.Pruning

@[expose] public section

namespace LargeTransversals.Upper.Physical
open Finset SimpleGraph
open scoped Sym2

open Real Filter Search
noncomputable section

/-!
# Excluding a concentrated class

The order of choices matters. First keep a sample of the full lines.
An arbitrary missed member respecting that sample gives the numerical
room for grouping. We then choose a second member that avoids both
protections. The first test still applies to this second member, whose
circumference is used for the final test.
-/

open Rate

variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {Fm : Set (Finset V)} {D X : Finset V} {m s k : ℕ} {ξ x p c₀ : ℝ}
    {R : Search.Field G Fm D m s (logK k)}
    {A : LineFamily R (s/10) (maxLine ξ p k)} {C : Class A}

theorem exclude_concentration (large : Large ξ k) (choices : Samples ξ k)
    (plans : Network.Plans ξ k) (rail : Rail.Three (η ξ) c₀)
    (loss : (k:ℝ)^(-η ξ) ≤ c₀) (gl : Global G Fm D X ξ x k)
    (lev : Level ξ x p k m s R) (con : Concentrated ξ p k C) : False := by
  obtain ⟨d,F,q⟩ := measureClass large gl lev con
  obtain ⟨U,sample⟩ := d.sample₁ gl q con.pruned choices
  have sub : D ⊆ d.Z U ∪ d.W := subset_union_left.trans ((d.H_sub_Z U).trans subset_union_left)
  obtain ⟨P,hP,free⟩ := Protect.ordinary gl lev con d q sample
  obtain ⟨J,v,block,dj,long,obs⟩ := gl.measureBlock large hP (free.mono_right sub)
  have ok := ordinary_comparison gl con d q rail loss sample hP free block dj long obs
  obtain ⟨a,lo,hi,limit,cost,⟨pack⟩⟩ := d.plan gl lev q obs ok plans
  obtain ⟨U',sam⟩ := d.sample₂ gl q con.pruned pack lo choices
  obtain ⟨P',hp,first,all⟩ := Protect.grouped gl lev con d q sample pack hi cost limit
  obtain ⟨J',v',miss,inside,more,next⟩ := gl.measureBlock large hp (first.mono_right sub)
  have ready := ordinary_comparison gl con d q rail loss sample hp first miss inside more next
  exact grouped_comparison gl con d q rail loss pack lo limit sam hp (all _ sam.sub)
    miss inside more next ready

/-- The conclusion is uniform over the current exponent and the level.
It may therefore be called every time the search changes its family of rows. -/
theorem endgame_of_three
    (detours : ∀ ε : ℝ, 0 < ε → ∃ c : ℝ, 0 < c ∧ Rail.Three ε c) :
    Search.Endgame.{0} := by
  intro ξ pos small
  have hp : 0 < η ξ := by unfold η; positivity
  obtain ⟨c₀,hc,rail⟩ := detours _ hp
  filter_upwards [eventually_large pos small,evtSamples ξ pos,
    Network.evtPlans ξ pos small,concentration ξ pos small,
    Search.Parents.eventually_power hp (c₀⁻¹)] with k large choices plans classOf bound
  have loss : (k:ℝ)^(-η ξ) ≤ c₀ := by
    rw [rpow_neg large.kpos.le]
    exact (inv_le_comm₀ (rpow_pos_of_pos large.kpos _) hc).mpr bound
  intro V dec fin G F D X x gl p m s R lev
  rcases classOf G F D X x gl p m s R lev with yes | ⟨a,c,con⟩
  · exact yes
  exact False.elim (exclude_concentration large choices plans rail loss gl lev con)

end
end LargeTransversals.Upper.Physical
