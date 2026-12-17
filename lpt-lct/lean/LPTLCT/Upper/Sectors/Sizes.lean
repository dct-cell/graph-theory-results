module

public import LPTLCT.Upper.Sectors.TerminalPart2

@[expose] public section

noncomputable section

/-!
# The terminal selection on the actual fresh search

Private cuts and the common frontier have already been accounted for
in the number of stopped vertices. All label counts in the conclusion
refer to the original population, before either family of losses.
-/

namespace LargeTransversals.Upper.Cube.Number.Scale

open Real Finset Search SimpleGraph

variable {ξ : ℝ} {k m s d b h u : ℕ}
  {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V} {P front : Finset V}
  {σ : ℕ} {t : Track G P σ} {q : Joint.Data t}
  (a : Scale ξ k)
include a

theorem terminal_large : Terminal.Large ξ k :=
  ⟨a.pos,a.base,a.constant (by norm_num),a.log_le⟩

theorem bill (l : Layer ξ k m s) (height : h ≤ 3*logK k)
    (first : (b:ℝ) ≤ (k:ℝ)^(2-ξ+500*η ξ))
    (sites : (u:ℝ) ≤ (m:ℝ)*(k:ℝ)^(1-ξ/10)) :
    Terminal.Bill ξ k m s 12 h b u :=
  ⟨a.terminal_large,l.mhi,l.groups,by simpa using a.terminal_large.twelve,height,first,sites⟩

theorem target_bound (l : Layer ξ k m s)
    (mesh : Mesh ξ k (Fintype.card V) d q.g m)
    (pins : q.fixed.card ≤ 10*m) (r : Fresh.Run q front) :
    ((Terminal.targets r.E (Fresh.target q)).card:ℝ) ≤ (k:ℝ)^(2-ξ+5*η ξ) := by
  have track : t.p.length ≤ Fintype.card V := by
    have h := card_le_univ P
    rw [t.card] at h
    omega
  exact (Nat.cast_le.mpr r.E_targets).trans (a.receivers l mesh track pins)

/-- The receivers are indexed by the physical coordinates, while the
stationary grid itself is measured on the opposite track. -/
theorem select {c w H B : ℕ} {X : ℕ → Fin c → ℕ} {T : ℕ → ℕ → Fin w → ℕ}
    (l : Layer ξ k m s) (mesh : Mesh ξ k (Fintype.card V) d q.g m)
    (r : Fresh.Run q front) (few : q.groups.card ≤ s) (count : q.labels.card ≤ m)
    (pins : q.fixed.card ≤ 10*m)
    (stop : ((Fresh.stop q front).card:ℝ) ≤ (m:ℝ)*(k:ℝ)^(1-ξ/10))
    (direct : Terminal.Direct r.E (Fresh.group q) (Fresh.target q))
    (no : ∀ j < 3*logK k, Bisect.NoMatching (Bisect.Cross r.E (Fresh.target q) j)
      (Fresh.group q) 12)
    (first : Terminal.FirstBound r.E (Fresh.group q) (Fresh.target q) b)
    (bound : (b:ℝ) ≤ (k:ℝ)^(2-ξ+500*η ξ))
    (scale : Slot.ScalePair c w k H B (η ξ))
    (coords : ∀ i ∈ Terminal.labels r.E, i ≤ k^3 ∧ ∀ p, X i p ≤ k^3)
    (exclude : Slot.Twin r.E (Fresh.group q) (Fresh.target q) X T → False) :
    ∃ sel : Terminal.Selection r.E (Fresh.target q) ξ k m,
      sel.del.card ≤ 2*12*q.groups.card^2*(3*logK k) := by
  have track : t.p.length ≤ Fintype.card V := by
    have ht := card_le_univ P
    rw [t.card] at ht
    omega
  have small : ∀ e ∈ r.E, e.2 < 2^(3*logK k) :=
    fun e he => (r.bound e he).trans_lt
      (Form.depth (track.trans (a.order_cube mesh.order)))
  have terms := (Nat.cast_le.mpr r.E_points).trans stop
  exact Terminal.select_twin_exact q.groups r.E_hit small (Fresh.target_mono q)
    direct no first scale coords exclude (r.E_labels_card.trans count)
    (a.target_bound l mesh pins r) (a.bill (l.restrict few) le_rfl bound terms)

theorem exterior (l : Layer ξ k m s)
    (r : Fresh.Run q front) (few : q.groups.card ≤ s)
    (stop : ((Fresh.stop q front).card:ℝ) ≤ (m:ℝ)*(k:ℝ)^(1-ξ/10))
    (ctrl : Bisect.Controlled (fun x i => (i,x) ∈ r.O) (Fresh.group q) 3) :
    ∃ ext : Terminal.Exterior r.O ξ k m, ext.del.card ≤ 2*3*q.groups.card^2 := by
  have terms := (Nat.cast_le.mpr (card_le_card r.O_points)).trans stop
  have first : ((0:ℕ):ℝ) ≤ (k:ℝ)^(2-ξ+500*η ξ) := by simp; positivity
  exact Terminal.outside_exact (a.bill (l.restrict few) le_rfl first terms)
    (by decide : 3 ≤ 12) q.groups le_rfl r.O_hit ctrl terms

end LargeTransversals.Upper.Cube.Number.Scale

end
