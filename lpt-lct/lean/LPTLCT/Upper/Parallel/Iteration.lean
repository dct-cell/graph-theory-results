module

public import LPTLCT.Upper.Parallel.Return
public import LPTLCT.Upper.Sampling.Choice

@[expose] public section

noncomputable section

/-!
# The polylogarithmic iteration

At every stage only the size of the field changes. In particular the
same cycle, track and family remain available for every application
of the exit lemma.
-/

namespace LargeTransversals.Upper.Poly
open Finset SimpleGraph Filter Search Search.Schedule
universe u

variable {V : Type u} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : Set (Finset V)} {X : Finset V} {b : ArmParams} {z : Arms G F X 0 b}
    {k j : ℕ}

theorem BackScale.step (h : BackScale k) (book : Assembler k) (digits : 10 ≤ logK k)
    (c : Cube.First.Context z (slack k) k (rounds k)) (depth : j+1 ≤ rounds k)
    (u : Generation z (slack k) k (rounds k) j)
    (advance : Cube.Advance (slack k) k u.rows) :
    ∃ w : Generation z (slack k) k (rounds k) (j+1),
      (u.m:ℝ) * (k:ℝ)^(Cube.gain (slack k)/3) ≤ w.m := by
  obtain ⟨Δ,B,growth,mass,degree,limit,_⟩ := advance
  obtain ⟨raw⟩ := c.thresholds.ret.raw z c.standard c.global u.level B growth u.sparse
  have deep : j ≤ logK k :=
    (Nat.le_of_succ_le depth).trans (Nat.div_le_self _ _)
  obtain ⟨sel⟩ := Selection.build c h.reg h.reg.sampling_scale digits book deep raw mass degree
  obtain ⟨v⟩ := Renew.ready h.reg h.reg.sampling_scale digits c u
    (Nat.le_of_succ_le depth) raw growth limit sel
  exact v.finish c h depth

theorem terminate (c : Cube.First.Context z (slack k) k (rounds k))
    (reg : Regular k)
    (step : ∀ j, j+1 ≤ rounds k → ∀ u : Generation z (slack k) k (rounds k) j,
      ∃ w : Generation z (slack k) k (rounds k) (j+1),
        (u.m:ℝ)*(k:ℝ)^(Cube.gain (slack k)/3) ≤ w.m) : False := by
  have base : (1:ℝ) < k := by exact_mod_cast (show 1 < k from reg.big)
  have pos := zero_lt_one.trans base
  have reach (j : ℕ) (hj : j ≤ rounds k) :
      ∃ u : Generation z (slack k) k (rounds k) j,
        (k:ℝ)^(1-η (slack k)+(j:ℝ)*(Cube.gain (slack k)/3)) ≤ u.m := by
    induction j with
    | zero =>
      obtain ⟨u⟩ := initial c reg
      exact ⟨u,by simpa only [Nat.cast_zero,zero_mul,add_zero] using u.level.mlo⟩
    | succ j ih =>
      obtain ⟨u,hu⟩ := ih (Nat.le_of_succ_le hj)
      obtain ⟨w,hw⟩ := step j hj u
      refine ⟨w,?_⟩
      rw [Nat.cast_succ,add_mul,one_mul,←add_assoc,Real.rpow_add pos]
      exact (mul_le_mul_of_nonneg_right hu (Real.rpow_pos_of_pos pos _).le).trans hw
  obtain ⟨w,hw⟩ := reach (rounds k) le_rfl
  have lt : 2-slack k+η (slack k) <
      1-η (slack k)+(rounds k:ℝ)*(Cube.gain (slack k)/3) := by
    unfold Cube.gain η
    linarith only [reg.deep,reg.pos]
  exact (Real.rpow_lt_rpow_of_exponent_lt base lt).not_ge (hw.trans w.level.mhi)

/-- No sufficiently large counterexample can contain the initial arms. -/
theorem noArms (physical : Poly.Endgame.{u}) : Poly.NoArms.{u} := by
  filter_upwards [eventually_back,eventually_assembler,
    tendsto_logK.eventually (eventually_ge_atTop 10),physical] with k h book digits exit
  intro V _ _ G F X b size order inter best minimum fit std z paid
  have reg := h.reg
  have gl : Cube.Global G F z.d.support.toFinset X (slack k) k :=
    ⟨reg.pos,reg.small,reg.big,order,inter,best,size,minimum,
      ⟨z.base,z.d,z.cycle,rfl⟩,std.r ▸ z.toAnchored.marked,z.cheap.trans_eq size⟩
  have c : Cube.First.Context z (slack k) k (rounds k) :=
    ⟨h.first,gl,std,fit,paid⟩
  apply terminate c reg
  intro j depth u
  exact h.step book digits c depth u (exit G F _ X gl u.m b.s u.rows u.level)

end LargeTransversals.Upper.Poly

end
