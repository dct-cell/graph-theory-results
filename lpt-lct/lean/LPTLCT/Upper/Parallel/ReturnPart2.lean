module

public import LPTLCT.Upper.Parallel.ConflictPart1
public import LPTLCT.Upper.Parallel.TargetsPart1

@[expose] public section

section

noncomputable section

/-! # Geometry of the common fresh search

Permanent frame coordinates use the original track. The primary
partition in the fresh search is used solely as a bookkeeping index.
Panel memberships are still available on every surviving subset.
-/

namespace LargeTransversals.Upper.Poly

open Finset SimpleGraph Search Search.Schedule

variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : Set (Finset V)} {X : Finset V} {b : ArmParams} {z : Arms G F X 0 b}
    {ξ : ℝ} {k M j : ℕ} {u : Generation z ξ k M j}

namespace Ready

variable (v : Ready u) {cut : Index k → ℕ → Finset V}

theorem aligned (cut : Index k → ℕ → Finset V) :
    Conflict.Aligned v.atlas (v.sim cut) :=
  ⟨fun w i _ => by rw [Reserve.reverse_length]; rfl,
    fun w _ hi => (v.mem_active w hi).mpr⟩

theorem charge {C : ℕ} (bound : ∀ w g, (cut w g).card ≤ C) :
    (v.sim cut).X ≤ v.S * C := by
  refine le_trans ?_ (Nat.mul_le_mul_right _ (v.sim_count cut))
  rw [Sim.Data.X,Sim.Data.S,sum_mul]
  refine sum_le_sum fun w _ => ?_
  change (∑ g ∈ v.active w, (cut w g).card) ≤ (v.active w).card * C
  simpa only [sum_const,smul_eq_mul] using sum_le_sum
    (s := v.active w) (fun g _ => bound w g)

theorem Cuts.raw_total {v : Ready u} (h : v.Cuts cut) : (v.sim cut).X ≤ v.S * v.amount :=
  v.charge h.raw

theorem Cuts.power_total {v : Ready u} (h : v.Cuts cut) :
    ((v.sim cut).X : ℝ) ≤ v.S*(k:ℝ)^(2-ξ+100*η ξ) := by
  have n := Nat.cast_le (α := ℝ) |>.mpr (v.charge h.power)
  rw [Nat.cast_mul] at n
  exact n.trans (mul_le_mul_of_nonneg_left (Nat.floor_le (by positivity)) (Nat.cast_nonneg _))

end Ready

namespace Screen

variable {v : Ready u} (a : Screen v)

theorem valid : a.sim.Valid := a.cuts.valid.restrict a.sub

theorem aligned : Conflict.Aligned v.atlas a.sim := (v.aligned a.cut).restrict a.sub

theorem raw_total : a.sim.X ≤ v.S * v.amount := a.cuts.raw_total

theorem power_total : (a.sim.X:ℝ) ≤ v.S*(k:ℝ)^(2-ξ+100*η ξ) :=
  a.cuts.power_total

theorem active_roots (i : ℕ) (hi : i ∈ a.sim.labels) :
    z.t.reverse.p.length-i ∈ v.fr.roots := by
  rw [Reserve.reverse_length]
  exact a.roots i hi

theorem access : Conflict.Access v.atlas a.sim :=
  a.aligned.access a.valid v.plenty a.active_roots

theorem fresh_roots : Cube.Fresh.labels a.q ⊆ v.fr.roots := by
  intro y hy
  obtain ⟨bound,member⟩ := (Cube.Fresh.mem_labels a.r.valid).mp hy
  have ok := a.active_roots _ (Cube.Fresh.kept_sub _ member)
  rwa [Nat.sub_sub_self bound] at ok

theorem fresh_plenty : Atlas.Plenty v.atlas (Cube.Fresh.labels a.q) :=
  ⟨fun _ hi => v.plenty.many _ (a.fresh_roots hi),
    fun _ hi _ hj => v.plenty.pairs _ (a.fresh_roots hi) _ (a.fresh_roots hj)⟩

theorem input (c : Cube.First.Context z ξ k M) :
    Cube.Land.Input z v.fr a.q (allowance M z.d.length) where
  cycle := rfl
  roots := a.roots
  reserved := Subset.rfl
  free := by
    intro i hi
    apply (v.windows.free i (a.sub hi)).mono_left
    intro w hw
    obtain ⟨x,l,h,rfl⟩ := z.t.reverse.mem_span.mp hw
    exact z.t.reverse.mem_span.mpr ⟨x,(Nat.le_succ _).trans l,h,rfl⟩
  narrow _ hi := (v.windows.window c.standard (a.sub hi)).2.2.1
  time _ hi := (v.windows.window c.standard (a.sub hi)).2.2.2

theorem land_rows :
    Cube.Land.Rows a.r.E (Cube.Fresh.target a.q) (Cube.Land.left a.q) z.t.p.length a.q.g := by
  rw [← Cube.Land.reverse_length z]
  exact Cube.Land.rows a.r

theorem land_anchors :
    ∀ B ∈ v.fr.anchors, ∀ y ∈ B.cuts, ∀ x ∈ Cube.Terminal.points a.r.E,
      Cube.Fresh.target a.q x ≠ Cube.Fresh.target a.q y :=
  Cube.Land.Input.anchors a.r v.pinned subset_union_right

def resources (c : Cube.First.Context z ξ k M) :
    Cube.Land.Resources z (j+1) (allowance M z.d.length) v.fr a.r.E :=
  Land.resources a.r (a.input c) (v.ladder (Sim.Data.firstPanel k)) (Nat.succ_pos j)

theorem land_points (c : Cube.First.Context z ξ k M)
    (y : ℕ) (hy : y ∈ Cube.Terminal.labels a.r.E) :
    ((a.resources c).band y).points = Icc (Cube.Land.left a.q y) y :=
  Cube.Land.band_points a.r.valid (a.r.E_labels hy)

end Screen
end LargeTransversals.Upper.Poly

end

end

section

noncomputable section

/-! # Applying the one-role theorem in every active group

For every panel the private exploration uses all members of every active
group. Only later do we choose any subset of labels or charge labels to
a primary group.
-/

namespace LargeTransversals.Upper.Poly.Ready

open Finset SimpleGraph Search Search.Schedule
open scoped Classical

variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : Set (Finset V)} {X : Finset V} {b : ArmParams} {z : Arms G F X 0 b}
    {ξ : ℝ} {k M j : ℕ} {u : Generation z ξ k M j}
    (v : Ready u) (c : Cube.First.Context z ξ k M)

theorem one (depth : j+1 ≤ M) (w : Index k) (g : ℕ) (hg : g ∈ v.active w) :
    Inherit.Realization z M (allowance M z.d.length) (j+1)
      (groupFrame v.fr (v.atlas w).group g) :=
  solo _ (v.ladder w) (v.zoned w) g (mem_filter.mp hg).2 depth

/-- Validation only tests membership in the specified panel. -/
theorem panel_valid (cut : Index k → ℕ → Finset V)
    (h : ∀ w, ∀ g ∈ v.active w,
      (v.starts c).Cut (v.atlas w) g ξ (100*η ξ) (cut w g)) (w : Index k) :
    ((v.sim cut).atPanel w).Valid := by
  refine ⟨c.positive,z.miss.symm,?_,?_,?_,?_,?_,?_⟩
  · intro i hi
    rw [Reserve.reverse_length]
    exact v.fixed_range _ hi
  · intro x y hx hy eq
    change Grid.refined z.t.reverse.p.length (mesh M z.d.length) v.fixed x =
      Grid.refined z.t.reverse.p.length (mesh M z.d.length) v.fixed y at eq
    rw [Reserve.reverse_length] at hx hy eq
    exact Cube.ReturnWindows.target (v.sealed c) x y hx hy eq
  · intro i hi
    rw [Reserve.reverse_length]
    obtain ⟨a,b,_⟩ := v.windows.bounds i (mem_filter.mp hi).1
    exact ⟨a,b⟩
  · intro i hi l hl
    exact v.windows.disjoint (mem_filter.mp hi).1 (mem_filter.mp hl).1
  · intro i hi
    exact (v.windows.pins_mem (mem_filter.mp hi).1).trans v.pins
  · intro i hi l hl eq
    obtain ⟨h₁,h₂⟩ := mem_filter.mp hi
    exact (h w _ h₂).apart i h₁ rfl l (mem_filter.mp hl).1 eq.symm

include c in
theorem private_size : (v.fixed.card:ℝ) ≤ (k:ℝ)^(2-ξ+100*η ξ/2) := by
  have n := Nat.cast_le (α := ℝ) |>.mpr v.fixed_card
  rw [Nat.cast_mul,Nat.cast_ofNat] at n
  refine n.trans ((mul_le_mul_of_nonneg_left v.mhi (by norm_num : (0:ℝ) ≤ 4)).trans ?_)
  exact c.thresholds.clock.large.jump (by norm_num)
    (by unfold ClockBill.margin; linarith only [c.thresholds.clock.large.eta_pos])

include c in
theorem private_cuts (depth : j+1 ≤ M)
    (lim : Cube.Private.Scale ξ (100*η ξ) (Cube.Private.multiplier M) k) :
    ∃ cut, v.Cuts cut := by
  obtain ⟨cut,h,void⟩ := (v.starts c).cuts c lim (v.private_size c) v.atlas v.active
    (v.one depth)
  refine ⟨cut,⟨v.panel_valid c cut h,v.cover,fun _ hi _ hl => v.windows.disjoint hi hl⟩,
    ?_,?_,?_,?_⟩
  · intro w g
    by_cases a : g ∈ v.active w
    · exact (h w g a).small
    · rw [void w g a,card_empty]
      exact Nat.zero_le _
  · intro w g
    by_cases a : g ∈ v.active w
    · have r := (h w g a).exact_bound
      rw [v.label_count] at r
      exact r
    · rw [void w g a,card_empty]
      exact Nat.zero_le _
  · intro w g
    by_cases a : g ∈ v.active w
    · exact (h w g a).fresh
    · rw [void w g a]
      exact disjoint_empty_left _
  · intro w i hi
    obtain ⟨h₁,h₂⟩ := mem_filter.mp hi
    exact (h w _ h₂).keeps i h₁ rfl

include c in
theorem stage (cut : Index k → ℕ → Finset V) (cuts : v.Cuts cut) (w : Index k) :
    Cube.Conflict.Stage z v.fr (v.atlas w).group ((v.sim cut).atPanel w)
      (allowance M z.d.length) := by
  refine ⟨cuts.valid.panels w,rfl,fun _ hi => v.label_root (mem_filter.mp hi).1,
    fun _ _ => rfl,?_,?_,?_,Subset.rfl⟩
  · intro i hi
    have m := (mem_filter.mp hi).1
    exact (v.windows.free i m).mono_left (walkSpan_mono _ (Nat.le_succ i) le_rfl)
  · intro i hi
    have h := (v.windows.window c.standard (mem_filter.mp hi).1).2.2.2
    change v.windows.last i - (i+1) ≤ _
    omega
  · change 2*mesh M z.d.length + 10 ≤ _
    have := Regime.compare M z.d.length
    have := c.positive
    unfold allowance
    omega

include c in
theorem same (depth : j+1 ≤ M) (cut : Index k → ℕ → Finset V) (_cuts : v.Cuts cut)
    (w : Index k) :
    Cube.Conflict.Same z M (allowance M z.d.length) (j+1) ((v.sim cut).atPanel w) := by
  intro i hi l hl eq
  obtain ⟨hi',on⟩ := mem_filter.mp hi
  let r := (v.starts c).input c (v.atlas w) (v.group w i) (v.one depth w _ on)
  have left : i ∈ r.labels := mem_filter.mpr ⟨hi',rfl⟩
  have right : l ∈ r.labels := mem_filter.mpr ⟨(mem_filter.mp hl).1,eq.symm⟩
  exact ⟨r,left,right,rfl,le_rfl,le_rfl,rfl,rfl,v.tails _,v.tails _⟩

end LargeTransversals.Upper.Poly.Ready

end

end
