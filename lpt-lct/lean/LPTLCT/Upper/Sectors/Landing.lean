module

public import LPTLCT.Upper.Sectors.LandingPart2

@[expose] public section

noncomputable section

/-!
# Replaying the two histories in the same-group test

Every endpoint of the receiver cut lies outside both selected supports.
Consequently all current work can be resolved by the two-job instance
of the one-class replay lemma.
-/

namespace LargeTransversals.Upper.Cube.Land.Choice
open SimpleGraph Finset Search Search.Splice Search.Inherit Terminal

variable {E : Table} {target left role : ℕ → ℕ} {i j g a x : ℕ} (c : Choice E target i j)

local notation "src" => gate (i := i) (j := j)

theorem ports (b : Bool) :
    port c.cuts b.toNat (src b-1) ∧ port c.cuts b.toNat (c.stop b) := by
  cases b
  · exact ⟨c.s.ports.mpr (Or.inl ⟨rfl,Or.inl rfl⟩),
      c.s.ports.mpr (Or.inl ⟨rfl,Or.inr rfl⟩)⟩
  · exact ⟨c.s.ports.mpr (Or.inr (Or.inl ⟨rfl,Or.inl rfl⟩)),
      c.s.ports.mpr (Or.inr (Or.inl ⟨rfl,Or.inr rfl⟩))⟩

theorem slot (b : Bool) :
    ∃ cut ∈ c.cuts, cut.lo = src b-1 ∧ cut.hi = src b := by
  cases b
  · exact ⟨_,(c.s.gates _ _ _ _).1,rfl,rfl⟩
  · exact ⟨_,(c.s.gates _ _ _ _).2,rfl,rfl⟩

theorem complete (lt : a < 12) (p : port c.cuts a x) : ∃ b : Bool, a = b.toNat := by
  rcases c.s.ports.mp p with ⟨h,_⟩|⟨h,_⟩|⟨h,_⟩
  · exact ⟨false,h⟩
  · exact ⟨true,h⟩
  · omega

theorem ends_at (p : port c.cuts a x) :
    ∃ b : Bool, x = src b ∨ x = src b-1 ∨ x = c.stop b := by
  rcases c.s.ports.mp p with ⟨_,h⟩|⟨_,h⟩|⟨_,h|h⟩
  · exact ⟨false,Or.inr h⟩
  · exact ⟨true,Or.inr h⟩
  · exact ⟨false,Or.inl h⟩
  · exact ⟨true,Or.inl h⟩

variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : Set (Finset V)} {X : Finset V} {b : ArmParams}
    {z : Arms G F X 0 b} {depth cap : ℕ} {fr : Frame z.t}

theorem jobs (r : Rows E target left z.t.p.length g) (R : Resources z depth cap fr E)
    (hj : 0 < depth)
    (eq : ∀ y ∈ labels E, (R.band y).points = Icc (left y) y)
    (v : ℕ) (role : ℕ → ℕ) {pos : Fin 2 → ℕ} (h : Pattern.Direct.Pos pos i j) :
    Nonempty (Form.Bundle z.t (groupFrame fr role v) z.d.support.toFinset cap pos c.cuts Bool) := by
  choose w ok using fun d => R.link (c.incident d)
  have stopAt (d : Bool) : (w d).stop = c.stop d := (ok d).stop
  have portAt (d : Bool) : (R.band (src d)).port = src d - 1 :=
    (R.port _ (c.valid d)).trans (ite_eq_right hj.ne')
  have rootAt (d : Bool) : (R.band (src d)).root = src d := R.root _ (c.valid d)
  have exposed (l : Fin 2) : pos l ∈ labels E := by
    rcases h.either l with e|e
    · exact e.symm ▸ label c.first
    · exact e.symm ▸ label c.second
  refine ⟨{ letter := Bool.toNat
            band := fun d => R.band (src d)
            area := fun d => R.area (src d)
            work := w
            unique := ?_
            small := ?_
            registered := ?_
            directed := fun d => ⟨_,R.aligned _ (c.valid d)⟩
            held := fun d => R.held _ (c.valid d)
            separate := fun d e ne => R.separate _ (c.valid d) _ (c.valid e) (c.distinct.ne ne)
            safe := ?_
            links := ?_
            stops := ?_
            incident := ?_
            gaps := ?_
            complete := fun _ lt _ p => c.complete lt p
            ends := ?_ }⟩
  · intro p q
    cases p <;> cases q <;> decide
  · intro p
    cases p <;> decide
  · intro d
    rw [stopAt]
    exact ok d
  · intro d
    rw [union_comm]
    exact R.away _ (c.valid d)
  · intro d l x hx hw
    obtain ⟨v',hv,np,e⟩ := (ok d).exterior _ hw
    obtain rfl := Sum.inl.inj e
    exact R.tails _ (c.valid d) _ (exposed l) _ hv np hx
  · intro d e m
    rw [stopAt] at m
    exact R.free (point (c.incident d)) (c.valid e)
      (by rw [eq _ (c.valid e)]; exact c.apart r d e) ((ok e).rail _ m).2
  · intro d
    rw [(ok d).port, portAt,stopAt]
    exact c.ports d
  · intro d
    obtain ⟨u,hu,l,k⟩ := c.slot d
    refine ⟨u,hu,Or.inr ?_⟩
    rw [portAt,rootAt]
    exact ⟨l,k⟩
  · intro a x p
    obtain ⟨d,m⟩ := c.ends_at p
    refine ⟨d,?_⟩
    rw [rootAt,portAt,stopAt]
    exact m

end LargeTransversals.Upper.Cube.Land.Choice

end
