module

public import LPTLCT.Upper.Sectors.Opening

@[expose] public section

noncomputable section

/-! # From the replay of the current tests to the final contradiction -/

namespace LargeTransversals.Upper.Cube.Replay.Data

open SimpleGraph Finset Search Search.Splice Search.Inherit Search.Wiring

variable {j t M cap : ℕ} {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : Set (Finset V)} {X : Finset V} {a : ArmParams}
    {z : Arms G F X 0 a} {O : Order j t} {lo hi : Index j t → ℕ}
    {w : Index j t → ℕ × ℕ} {π : Wiring.Step j t}
    {r : Rank t} {fr : Frame z.t} {E : Finset V}
    (h : Data z lo hi π r fr E cap)

/-- The uniform gain assumption covers the top allowance and all
initial cuts and parental jobs. The extra four edges allow the current
replay to start even if there are no earlier layers. -/
theorem surplus (wired : WiredSites O lo hi z.t.p.length w r)
    (depth : j ≤ M) (charge : 4*((z.hi-z.lo)+12*M*cap+12*cap) < z.d.length)
    (pos : 0 < cap) (short : ∀ x, Index.active O.has x → hi x - lo x ≤ cap) :
    (z.hi-z.lo) + loss (cuts O lo hi w) + 18*cap + 6*j*cap + 4 < z.d.length := by
  have lower := wired.loss_le short
  have order := Nat.mul_le_mul_right cap (Nat.mul_le_mul_left 6 depth)
  rw [Nat.add_mul] at lower
  rw [show 12*M*cap = 2*(6*M*cap) by ring] at charge
  omega

theorem exclude_top (ht : 0 < t) (ht' : t ≤ 3) (fit : Fit z.t fr E O lo hi)
    (wired : WiredSites O lo hi z.t.p.length w r)
    (parents : ParentPorts (cuts O lo hi w) lo hi π)
    (markers : MarkerTypes (cuts O lo hi w) j O.has)
    (depth : j ≤ M) (charge : 4*((z.hi-z.lo)+12*M*cap+12*cap) < z.d.length)
    (pos : 0 < cap) (short : ∀ x, Index.active O.has x → hi x - lo x ≤ cap)
    (result : ∀ {u : V ⊕ ℕ} {p : (Over G).Walk u u},
      Opening.Circuit h O w p → Opening.Replayed h p) :
    False := by
  have room := surplus wired depth charge pos short
  apply h.exclude_of_top (spent := 18*cap) ht ht' fit wired parents markers _ (by omega)
  intro u p real
  have length := real.gain
  exact result ⟨wired,markers,real,by omega⟩

end LargeTransversals.Upper.Cube.Replay.Data

end
