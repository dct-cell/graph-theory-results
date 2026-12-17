module

public import LPTLCT.Upper.Sectors.LandingPart2

@[expose] public section

section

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

end

section

noncomputable section

/-! # Two labels of a group cannot realize opposite receiver orders -/

namespace LargeTransversals.Upper.Cube.Land
open SimpleGraph Finset Search Search.Inherit Terminal

variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : Set (Finset V)} {X : Finset V} {a : ArmParams}
    {z : Arms G F X 0 a} {M j cap : ℕ} {fr : Frame z.t}
    {E : Table} {group role target left : ℕ → ℕ} {g i k : ℕ}

theorem Choice.impossible (c : Choice E target i k)
    (r : Rows E target left z.t.p.length g)
    (R : Resources z j cap fr E) (hj : 0 < j)
    (eq : ∀ y ∈ labels E, (R.band y).points = Icc (left y) y)
    (L : Ladder z M cap j fr role) (depth : j ≤ M)
    (charge : 4*((z.hi-z.lo)+12*M*cap+12*cap) < z.d.length)
    (hg : 0 < g) (short : 50*g ≤ z.d.length) (same : role i = role k) : False := by
  have hi : i ∈ (groupFrame fr role (role k)).roots :=
    mem_groupFrame.mpr ⟨R.roots (label c.first),same⟩
  have hk : k ∈ (groupFrame fr role (role k)).roots :=
    mem_groupFrame.mpr ⟨R.roots (label c.second),rfl⟩
  obtain ⟨pos,order,test⟩ := c.test r hi hk hg short
  obtain ⟨_,_,give⟩ := L.realization depth (role k)
  obtain ⟨_,_,_,trial⟩ := give test
  obtain ⟨bundle⟩ := c.jobs r R hj eq (role k) role order
  exact bundle.impossible test trial (by simpa only [Nat.add_zero] using charge)

theorem direct (r : Rows E target left z.t.p.length g)
    (R : Resources z j cap fr E) (L : Ladder z M cap j fr role) (hj : 0 < j)
    (depth : j ≤ M) (charge : 4*((z.hi-z.lo)+12*M*cap+12*cap) < z.d.length)
    (hg : 0 < g) (short : 50*g ≤ z.d.length)
    (agree : ∀ y ∈ labels E, group y = role y)
    (eq : ∀ y ∈ labels E, (R.band y).points = Icc (left y) y) :
    Direct E group target := by
  intro i k ne gr x y u v xy uv sy su sv ix ky ku iv
  have same := ((agree _ (label ix)).symm.trans gr).trans (agree _ (label ky))
  rcases lt_or_gt_of_ne ne with lt|lt
  · obtain ⟨c⟩ := choose r lt xy uv sy su sv ix ky ku iv
    exact c.impossible r R hj eq L depth charge hg short same
  · obtain ⟨c⟩ := choose r lt uv xy (su.symm.trans sv) su.symm (su.symm.trans sy) ku iv ix ky
    exact c.impossible r R hj eq L depth charge hg short same.symm

end LargeTransversals.Upper.Cube.Land

end

end

section

noncomputable section

/-!
# Physical terminal tests at a positive generation

The two-contact test excludes both orders in one group. At any fixed
binary depth a matching of twelve crossings in distinct groups supplies
three disjoint pairs of flexible contacts. The parity test excludes
them before any terminal pruning.
-/

namespace LargeTransversals.Upper.Cube.Screen
open Finset SimpleGraph Search

variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : Set (Finset V)} {X : Finset V} {b : ArmParams} {z : Arms G F X 0 b}
    {ξ : ℝ} {k M j : ℕ} {u : Generation z ξ k M j}
    {v : Slot.Ready u} (a : Screen v)

theorem land_direct (c : First.Context z ξ k M) (depth : j+1 ≤ M) :
    Terminal.Direct a.r.E (Fresh.group a.q) (Fresh.target a.q) := by
  have lim := c.limit_ok
  have short : 50 * mesh M z.d.length ≤ z.d.length := by omega
  exact Land.direct a.land_rows (a.resources c) v.ladder (Nat.succ_pos j) depth
    (c.thresholds.ret.charge_cap z c.standard) c.positive short
    a.land_group (a.land_points c)

theorem land_controlled (c : First.Context z ξ k M) (depth : j+1 ≤ M) (d : ℕ) :
    Bisect.Controlled (Bisect.Cross a.r.E (Fresh.target a.q) d) (Fresh.group a.q) 12 :=
  Land.controlled a.land_rows (a.land_direct c depth) (a.land_noThree c depth) d

end LargeTransversals.Upper.Cube.Screen

end

end
