module

public import LPTLCT.Upper.Basic
public import Mathlib.Data.Nat.Dist

@[expose] public section

/-!
# Parameters and output for the initial system of intervals

The only numerical inputs are integers. The parameter scale is the reciprocal
of the upper bound on the relative length of a following interval.
-/

namespace LargeTransversals.Upper

open Finset SimpleGraph Pairs

variable {V : Type*}

structure ArmParams where
  r : ℕ
  p : ℕ
  f : ℕ
  q : ℕ
  s : ℕ
  w : ℕ
  bad : ℕ
  scale : ℕ
  loss : ℕ
  rounds : ℕ

structure ArmParams.Fits (a : ArmParams) (k n σ : ℕ) : Prop where
  marks : 2 ≤ a.r
  scale : 8 ≤ a.scale
  large : 40*a.scale ≤ a.r
  deficit : 8*σ ≤ a.r
  loss : 1 ≤ a.loss
  retained : a.rounds*a.loss ≤ a.r
  budget : 5*(14*a.r+a.rounds*(4*a.w)) ≤ k
  seed : n < (2*a.r) * (3*a.r).choose 2
  growth : (3*a.scale)^a.rounds*n < (3*a.scale+1)^a.rounds*(2*a.r)
  count : (20*a.scale+1)*(2*a.r/a.loss+1)*(a.q+a.bad+2) ≤ a.p
  positive : 1 ≤ a.s
  cheap : a.f+a.s < a.w
  balls : n < a.bad*a.w.choose 2

variable [DecidableEq V] [Fintype V]
variable {G : SimpleGraph V} {F : Set (Finset V)} {X : Finset V} {σ : ℕ} {a : ArmParams}

/-- A marked cycle that cannot be lengthened at the admissible price. -/
structure Anchored (G : SimpleGraph V) (F : Set (Finset V)) (X : Finset V)
    (a : ArmParams) where
  base : V
  d : G.Walk base base
  cycle : d.IsCycle
  marks : Finset V
  marks_sub : marks ⊆ d.support.toFinset
  marks_lo : a.r ≤ marks.card
  marks_hi : marks.card ≤ 2*a.r
  certificate : Marked G marks X marks.card
  cheap : 5*h F ∅ d.support.toFinset ≤ τ F
  stable : ∀ (y : V) (e : G.Walk y y), e.IsCycle →
    (3*a.scale+1)*d.length ≤ 3*a.scale*e.length →
    (marks \ e.support.toFinset).card ≤ a.loss →
    h F ∅ e.support.toFinset ≤ h F ∅ d.support.toFinset + 4*a.w → False

namespace Anchored

variable (z : Anchored G F X a)

theorem marked : Marked G z.d.support.toFinset X a.r :=
  (z.certificate.weaken z.marks_lo).mono z.marks_sub

theorem length : a.r ≤ z.d.length :=
  z.marks_lo.trans ((card_le_card z.marks_sub).trans (cycle_card z.cycle).le)

end Anchored

/-- Independent cheap links with widely separated ends and short following
intervals of prescribed cost. Coordinates lie on the open track. -/
structure Arms (G : SimpleGraph V) (F : Set (Finset V)) (X : Finset V)
    (σ : ℕ) (a : ArmParams) extends Anchored G F X a where
  P : Finset V
  mem : P ∈ F
  miss : Disjoint d.support.toFinset P
  t : Track G P σ
  links : Linkage G d.support.toFinset P a.q
  linkCost : ∀ i, h F ∅ (links.link i).verts ≤ a.f
  lo : ℕ
  hi : ℕ
  ordered : lo ≤ hi
  inRange : hi ≤ d.tail.length
  pieceWidth : 10*a.scale*(hi-lo) ≤ d.length
  pieceMarks : (walkSpan d.tail lo hi ∩ marks).card ≤ a.loss
  locate : ∀ i, (links.link i).x ∈ walkSpan d.tail lo hi
  rootPos : Fin a.q → ℕ
  last : Fin a.q → ℕ
  root_eq : ∀ i, t.p.getVert (rootPos i) = (links.link i).y
  left : ∀ i, d.length ≤ 2*rootPos i
  right : ∀ i, d.length ≤ 2*(t.p.length-rootPos i)
  spaced : ∀ i j, i ≠ j → d.length ≤ 2 * Nat.dist (rootPos i) (rootPos j)
  bounds : ∀ i, rootPos i < last i ∧ last i < t.p.length ∧
    a.scale*(last i-rootPos i) ≤ d.length
  costs : ∀ i, h F d.support.toFinset (t.span (rootPos i+1) (last i)) = a.s

namespace Arms

variable (z : Arms G F X σ a)

def interval (i : Fin a.q) : Finset V := z.t.span (z.rootPos i+1) (z.last i)

def piece : Finset V := walkSpan z.d.tail z.lo z.hi

theorem root_bound (i : Fin a.q) : z.rootPos i < z.t.p.length :=
  (z.bounds i).1.trans (z.bounds i).2.1

theorem interval_subset (i : Fin a.q) : z.interval i ⊆ z.P := z.t.span_subset _ _

theorem interval_cost (i : Fin a.q) : h F z.d.support.toFinset (z.interval i) = a.s :=
  z.costs i

theorem interval_conn (i : Fin a.q) : ConnectedOn G (z.interval i) :=
  z.t.span_conn (z.bounds i).1 (z.bounds i).2.1.le

theorem interval_card (i : Fin a.q) : (z.interval i).card = z.last i-z.rootPos i := by
  unfold interval
  rw [z.t.span_card _ (z.bounds i).2.1.le,Nat.add_sub_add_right]

theorem interval_short (i : Fin a.q) : a.scale*(z.interval i).card ≤ z.d.length := by
  rw [z.interval_card]
  exact (z.bounds i).2.2

theorem piece_subset : z.piece ⊆ z.d.support.toFinset := by
  rw [← cycle_open z.cycle]
  exact walkSpan_subset _ _ _

end Arms

end LargeTransversals.Upper
