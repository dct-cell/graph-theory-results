module

public import LPTLCT.Upper.Closing.Spread
public import LPTLCT.Upper.Closing.Ear
public import LPTLCT.Upper.Closing.Redirect
public import LPTLCT.Upper.Closing.Avoid

@[expose] public section

noncomputable section

/-!
# The exit lemma

If the first table does not give the necessary growth, many rows share
each of its terminals. For each row select a cycle and a member avoiding
it. A large set of clean spokes would yield a cycle longer than the
circumference of a missed block. We can therefore redirect many spokes
through the avoided member. A separator for each such row makes the
resulting second table dispersed.
-/

namespace LargeTransversals.Upper.Cube
open SimpleGraph Finset Physical Search Physical.Rate Filter
open scoped Classical

variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : Set (Finset V)} {D X P : Finset V} {m s k j : ℕ}
    {ξ : ℝ} {R : Field G F D m s (logK k)}
    {A : LineFamily R (s/10) (width ξ k)} {C : Class A}

def Quota (ξ : ℝ) (k : ℕ) := ∀ n q d : ℕ, (n:ℝ) ≤ (k:ℝ)^(3-ξ) → q ≤ k →
  k ≤ 1000000*d → (CubeSeparate.limit n q d : ℝ) ≤ (k:ℝ)^(2-ξ/2)

theorem rounded (g : Large ξ k) (heavy : LB k C.degree (1-6*gain ξ)) :
    12 < C.degree ∧ LB k ((C.degree+15)/16) (1-7*gain ξ) := by
  constructor
  · apply (g.constant 12 (by decide)).lt heavy g
    unfold gain sl η
    linarith only [g.small]
  · apply LB.enlarge (m := C.degree/16) _ (Nat.div_le_div_right (by omega))
    apply heavy.remove g (g.constant 16 (by decide)) (by decide)
    · unfold gain sl η
      linarith only [g.pos]
    · unfold gain
      linarith only [g.small]

theorem size_D {v : V} {p : G.Walk v v} (gl : Global G F D X ξ k)
    (set : p.support.toFinset = D) (cy : p.IsCycle) :
    k/5000 ≤ p.length := by
  rw [← cycle_card cy,set]
  exact gl.marked D fun _ _ hv _ q => ⟨_,hv,q.start_mem_support⟩

theorem large_columns (g : Large ξ k) (gl : Global G F D X ξ k)
    (lev : Level ξ k m s R) (pr : C.Pruned m (classLoss k))
    (clean : C.ClearStarts) (heavy : LB k C.degree (1-6*gain ξ))
    (close : CubeGain.Closing ξ k) (quota : Quota ξ k)
    (large : 10^10 ≤ k) (i : Fin m) (hi : i ∈ C.rows) :
    ∃ f : Fan R i (width ξ k), LB k f.ends.card (1-η ξ/8) ∧ f.ends.card ≤ k ∧
      ∃ B, UB k B (2-ξ/2) ∧ Nonempty (Shield R C.rows i f.ends B) := by
  have big : 32 ≤ logK k := (by decide : 32 ≤ 10^6).trans g.lower
  have dense := ClassCounts.dense g (s:=s) lev.supply
  have wide : ∀ u ∈ C.rows, 4 ≤ (C.terms u).card := by
    intro u hu
    have d := pr.dense u hu
    by_contra! few
    have := Nat.mul_le_mul_left (4*classLoss k) (show (C.terms u).card ≤ 3 by omega)
    omega
  obtain ⟨thick,rounded'⟩ := rounded g heavy
  have degree : ∀ y ∈ C.gates, 4 ≤ (C.parents y).card := by
    intro y hy
    have := (pr.columns y hy).1
    omega
  obtain ⟨d,rfl,ear⟩ := donor_at C clean big wide degree i hi
  obtain ⟨P,_,hp,count⟩ := many_touched g gl lev pr close rounded' d
  obtain ⟨x,p,cycle,set⟩ := gl.cycle
  obtain ⟨o,c,cy,longer,sub,inside⟩ := donor_cycle d set cycle
  have high := size_D gl set cycle
  have long : k ≤ 1000000*c.length := by omega
  have size : 10000 ≤ c.length := by omega
  obtain ⟨t⟩ := hp.best.track
  obtain ⟨f,shield,upper,bill⟩ := redirect d ear hp t c cy sub inside size
  have mass := fan_lower g (vol := lev.volume d.i) long count bill
  have small : f.ends.card ≤ k :=
    upper.trans ((card_le_card (show touched d P ⊆ d.W from sdiff_subset)).trans
      (d.candidate_bound.trans ((Nat.div_le_self _ _).trans (s_le lev))))
  exact ⟨f,mass,small,_,quota _ _ _ gl.order small long,shield⟩

theorem exit_lemma (g : Large ξ k) (gl : Global G F D X ξ k)
    (lev : Level ξ k m s R) (close : CubeGain.Closing ξ k) (quota : Quota ξ k)
    (large : 10^10 ≤ k) : Advance ξ k R := by
  rcases first_choice g lev with step | ⟨A,C,clear,pr,heavy⟩
  · exact step
  have choices (i : ↥C.rows) := large_columns g gl lev pr clear heavy close quota large i.val i.property
  choose f many hi wall using choices
  exact redirected g lev pr f many hi wall

/-- No auxiliary existence assumption is needed for the passage from
a system of rows to a larger collection of exits. -/
theorem endgame : Endgame.{0} := by
  intro ξ pos small
  filter_upwards [Rate.eventually_large pos small,CubeGain.eventually_closing pos small,
    CubeSeparate.eventually_limit pos small,eventually_ge_atTop (10^10 : ℕ)]
    with k g close quota big
  intro V _ _ G F D X gl m s R lev
  exact exit_lemma g gl lev close quota big

end LargeTransversals.Upper.Cube

end
