module

public import LPTLCT.Upper.Parallel.Panels
public import LPTLCT.Upper.Sectors.SizesPart1
public import LPTLCT.Upper.Sectors.ReturnPart1

@[expose] public section

noncomputable section

/-!
# The data carried between two searches

Rows use indices in Fin m. The map pos identifies them with physical
positions on the original track, even when the search ran in reverse.
Only the retained positions need to carry records of their exits.
-/

namespace LargeTransversals.Upper.Poly

open Finset SimpleGraph Search Search.Inherit
open Cube (Routes PoolBound ReturnSupport)
open Cube.Sampling (WallBudget)

variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : Set (Finset V)} {X : Finset V} {b : ArmParams}

structure Generation (z : Arms G F X 0 b) (ξ : ℝ) (k M j : ℕ) where
  fr : Frame z.t
  atlas : Atlas k j
  ladder : ∀ w, Ladder z M (Search.allowance M z.d.length) j fr (atlas w).group
  zoned : ∀ w, Zoned (atlas w) (ladder w)
  reliable : Atlas.Regular atlas fr.roots z.t.p.length
  rankCap : ∀ p ∈ fr.roots, fr.rank p ≤ k^3
  cap : ∀ w g, (groupFrame fr (atlas w).group g).roots.card ≤ k
  m : ℕ
  rows : Field G F z.d.support.toFinset m b.s (logK k)
  pos : Fin m ↪ ℕ
  band : ℕ → Band
  territory : ℕ → Finset V
  roots : ∀ i, pos i ∈ fr.roots
  base_eq : ∀ i, (rows.row i).base = z.t.p.getVert (pos i)
  cost : ∀ i, h F z.d.support.toFinset (rows.row i).J ≤ Schedule.unitCost k
  within : ∀ i, (rows.row i).C ∪ (rows.row i).J ⊆ territory (pos i)
  tail : ∀ i l, Disjoint (fr.tail (pos l)) ((rows.row i).C ∪ (rows.row i).J)
  apart : ∀ i l, i ≠ l → z.d.length ≤ 2 * Nat.dist (pos i) (pos l)
  root : ∀ i, (band (pos i)).root = pos i
  aligned : ∀ i, (band (pos i)).Directed (decide (j=0))
  length : ∀ i, (band (pos i)).hi ≤ z.t.p.length
  narrow : ∀ i, 50 * ((band (pos i)).hi - (band (pos i)).lo) ≤ z.d.length
  short : ∀ i, (band (pos i)).hi - (band (pos i)).lo ≤ Search.allowance M z.d.length
  held : ∀ i, (band (pos i)).span z.t ⊆ territory (pos i)
  links : ∀ i, fr.tail (pos i) ⊆ territory (pos i)
  away : ∀ i, Disjoint (territory (pos i)) (fr.reserve ∪ z.d.support.toFinset)
  separate : ∀ i l, i ≠ l → Disjoint (territory (pos i)) (territory (pos l))
  actual : ∀ i y, y ≤ z.t.p.length → z.t.p.getVert y ∈ (rows.row i).exits →
    z.t.p.getVert y ∉ territory (pos i) →
    ∃ W, Registered z.t (band (pos i)) (territory (pos i) \ fr.tail (pos i))
      y (Search.allowance M z.d.length) W
  level : Cube.Level ξ k m b.s rows
  sparse : PoolBound z rows (z.d.length/(100*b.scale)) ξ
  routes : Routes z fr k j
  closed : Reserve.Sealed z.t (z.d.length/(100*b.scale)) fr.reserve
  pinned : Reserve.Anchored fr
  miss : Disjoint fr.reserve z.d.support.toFinset
  budget : Cube.Sampling.WallBudget ξ k m z.t (z.d.length/(100*b.scale)) fr.reserve
  few : (Atlas.size atlas fr.roots : ℝ) * (k : ℝ)^(1 - 100*η ξ) ≤ m
  blocks : ∀ i, let g := z.d.length/(100*b.scale)
    (Reserve.blocks z.t g (territory (pos i))).card ≤
      Cube.Number.cap ξ k g + 1 + (2*((z.d.length/b.scale)/g)+3)
  anchors : 3 * fr.anchors.card ≤ m

namespace Generation

variable {z : Arms G F X 0 b} {ξ : ℝ} {k M j : ℕ} (u : Generation z ξ k M j)

def area (i : Fin u.m) : Finset V := u.territory (u.pos i)

def wall (s : Finset (Fin u.m)) : Finset V :=
  Cube.Sampling.nextWall z.t (z.d.length/(100*b.scale)) u.fr.reserve u.area s

theorem ranked : Function.Injective (u.fr.rank ∘ u.pos) := by
  intro i l e
  exact u.pos.injective (u.fr.distinct (u.roots i) (u.roots l) e)

theorem cover {s : Finset (Fin u.m)} {i : Fin u.m} (hi : i ∈ s) :
    u.territory (u.pos i) ⊆ u.wall s := Cube.Sampling.nextWall_cover hi u.area

theorem old (s : Finset (Fin u.m)) : u.fr.reserve ⊆ u.wall s :=
  Cube.Sampling.nextWall_extend _ _

theorem sealed (s : Finset (Fin u.m)) :
    Reserve.Sealed z.t (z.d.length/(100*b.scale)) (u.wall s) :=
  Cube.Sampling.nextWall_sealed u.closed _ _

theorem wall_miss (s : Finset (Fin u.m)) : Disjoint (u.wall s) z.d.support.toFinset :=
  Cube.Sampling.nextWall_away z.miss.symm u.miss (fun i _ => (disjoint_union_right.mp (u.away i)).2)

def support (s : Finset (Fin u.m)) : ReturnSupport z u.rows j s (u.wall s) :=
  u.routes.support u.rows s u.pos u.pos.injective u.roots u.base_eq
    (fun i _ => ((disjoint_union_right.mp (u.away i)).1.mono_left (u.within i)).symm)
    (fun i _ l _ => u.tail i l) (u.old s) (fun i hi => (u.links i).trans (u.cover hi))
    (fun i hi => (u.within i).trans (u.cover hi)) (fun i _ => u.cost i)

end Generation

end LargeTransversals.Upper.Poly

end
