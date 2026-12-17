module

public import LPTLCT.Upper.ContactCounts
public import LPTLCT.Upper.Quantitative.Main

@[expose] public section

namespace LargeTransversals
open Finset SimpleGraph
open scoped Sym2

/-!
# Transversals of longest paths and cycles

The order functions are Extremal.P and Extremal.C. The lemma
Extremal.order_spec proves the exact-cardinality formulation for paths.

## Main entry points

* OriginalQuestion.explicit_answer: the two least positive sizes, with
  10^14 as a common power of the logarithm.
* OriginalQuestion.answer: the version with an existential exponent.

* polylog_bounds: the logarithmic lower bound and the cube-root upper
  bound up to a fixed power of the logarithm.
* polylog_common: one set for longest paths and longest cycles.
* polylog_every_pair_and_edge: all choices of ends and prescribed edges.
* polylog_packing: families with a variable packing number.
* polylog_intersecting: the general intersecting family theorem.
* no_uniform_bound: the original question, using simple walks and their lengths.
* unbounded: prescribed connectivity and avoidance of any vertex set within budget.
* bounds: both extremal functions on every sufficiently large order.
* common_upper: an ordinary finite set, shared by the two families
  in a two-connected graph. See also walk_upper for Mathlib walk supports.
* prescribed_lower: the numerical order thresholds using minimum degree
  and girth in Mathlib.
* lower_bounds_full: the same constructions with the additional exact
  transversal properties and extremal structures.
* fixed_connectivity and Lower.simultaneous: the logarithmic consequences.
* four_connected and no_connectivity_threshold: direct counterexamples.
* every_pair_and_edge: a single transversal for all choices of ends and edges.
* packing_bounds: upper and lower bounds depending on the packing number.
* PolyRail.two_rails and PolyRail.three_contacts: finite ordered path estimates.
-/

open Filter Real Upper
open scoped Classical
noncomputable section

/-- The extremal order functions. P takes the maximum over connected
graphs and C over two-connected graphs. The lower bound on both is
witnessed by graphs of connectivity exactly four. -/
theorem bounds :
    ∃ c : ℝ, 0 < c ∧ ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
      c*Real.log n ≤ min (Extremal.P n : ℝ) (Extremal.C n : ℝ) ∧
      max (Extremal.P n : ℝ) (Extremal.C n : ℝ) ≤ (n:ℝ)^(1/3 + ε) := by
  obtain ⟨c,hc,low⟩ := Extremal.lower
  refine ⟨c,hc,?_⟩
  intro ε pos
  exact low.and (Extremal.of_exponent (intersecting_upper ε pos) (by positivity))

/-- Joint upper bound, with the witnesses written out. -/
theorem common_upper (ε : ℝ) (pos : 0 < ε) :
    ∃ N : ℕ, ∀ {V : Type} [DecidableEq V] [Fintype V],
      N ≤ Fintype.card V → ∀ G : SimpleGraph V, G.Connected →
      ∃ S : Finset V, (S.card:ℝ) ≤ (Fintype.card V:ℝ)^(1/3+ε) ∧
        (∀ p, Route.Best (Route.Path G) p → ∃ v ∈ S, v ∈ p.verts) ∧
        (TwoConnected G → ∀ q, Route.Best (Route.Cycle G) q → ∃ v ∈ S, v ∈ q.verts) :=
  Upper.common_upper ε pos

/-- Simultaneous logarithmic lower bounds for all large n, with either
a high minimum degree or a prescribed logarithmic girth. The two
witnesses need not be the same graph. -/
theorem fixed_connectivity (r : ℕ) (hr : 1 ≤ r) (ε : ℝ) (he : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, ∃ k : ℕ, c*Real.log n ≤ k ∧
      (∃ G : SimpleGraph (Fin n), Achieves G r k G.minDegree 0 ∧
        (n:ℝ)^(1-ε) ≤ G.minDegree) ∧
      (∃ G : SimpleGraph (Fin n), Achieves G r k (max 3 r) G.girth ∧
        (1-ε)*Real.logb (↑(max 3 r - 1 : ℕ)) n ≤ G.girth) := by
  obtain ⟨c,hc,lo⟩ := Lower.fixed_r (C₀:=10^12) le_rfl hr ε he
  refine ⟨c,hc,?_⟩
  filter_upwards [lo] with n good
  obtain ⟨k,d,g,_,bound,degree,girth,first,second⟩ := good
  obtain ⟨G,bip,conn,cut,deg,rem⟩ := first.achieves hr
  obtain ⟨H,bp,co,ct,minimum,gh,more⟩ := second.achieves hr
  exact ⟨k,bound,
    ⟨G,⟨bip,conn,cut,le_rfl,rem⟩,degree.trans (Nat.cast_le.mpr deg)⟩,
    H,⟨bp,co,ct,minimum,le_rfl,more⟩,girth.trans (Nat.cast_le.mpr gh)⟩

/-- A minimum transversal of the union satisfies the strict estimate. -/
theorem joint_upper_strict (ε : ℝ) (he : 0 < ε) :
    ∃ N : ℕ, ∀ {V : Type} [DecidableEq V] [Fintype V],
      N ≤ Fintype.card V → ∀ G : SimpleGraph V, TwoConnected G →
        (joint G : ℝ) < (Fintype.card V : ℝ)^(1/3+ε) ∧
        ∃ S, Pairs.Minimum 1 (joint G) (LongPaths G ∪ LongCycles G) S := by
  obtain ⟨N,h⟩ := Upper.intersecting_upper ε he
  refine ⟨N, ?_⟩
  intro V dec fin large G hg
  have i := longestBoth_intersecting (G:=G) hg
  exact ⟨h large G _ i (fun _ => longestBoth_deficit), τ_minimum i.empty_notMem⟩

/-!
## Statements in terms of walks

These corollaries can be read without the auxiliary description of
paths and cycles by their vertex and edge sets. A longest walk here
is required to be a simple path or a simple cycle, respectively.
-/

section WalkStatements
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {x y : V}

/-- Length is maximized over all pairs of ends in the graph. -/
def LongestPath (p : G.Walk x y) : Prop :=
  p.IsPath ∧ ∀ (a b : V) (q : G.Walk a b), q.IsPath → q.length ≤ p.length

def LongestCycle (p : G.Walk x x) : Prop :=
  p.IsCycle ∧ ∀ (a : V) (q : G.Walk a a), q.IsCycle → q.length ≤ p.length

theorem longestPath_iff {p : G.Walk x y} (hp : p.IsPath) :
    LongestPath p ↔ Route.Best (Route.Path G) (Route.read p) := by
  constructor
  · rintro ⟨_, h⟩
    refine ⟨⟨x,y,p,hp,rfl⟩, ?_⟩
    rintro _ ⟨a,b,q,hq,rfl⟩
    rw [path_read_order hq, path_read_order hp]
    exact Nat.add_le_add_right (h a b q hq) 1
  · intro h
    refine ⟨hp, fun a b q hq => ?_⟩
    have le := h.2 (Route.read q) ⟨a,b,q,hq,rfl⟩
    rwa [path_read_order hq, path_read_order hp, Nat.add_le_add_iff_right] at le

theorem longestCycle_iff {p : G.Walk x x} (hp : p.IsCycle) :
    LongestCycle p ↔ Route.Best (Route.Cycle G) (Route.read p) := by
  constructor
  · rintro ⟨_, h⟩
    refine ⟨⟨x,p,hp,rfl⟩, ?_⟩
    rintro _ ⟨a,q,hq,rfl⟩
    rw [cycle_read_order hq, cycle_read_order hp]
    exact h a q hq
  · intro h
    refine ⟨hp, fun a q hq => ?_⟩
    have le := h.2 (Route.read q) ⟨a,q,hq,rfl⟩
    rwa [cycle_read_order hq, cycle_read_order hp] at le

private theorem missed [Fintype V] {S : Finset V} {F : Route V → Prop} {k : ℕ}
    (large : k < τ (Route.family Route.verts F)) (small : S.card ≤ k) :
    ∃ R, Route.Best F R ∧ ∀ z ∈ S, z ∉ R.verts := by
  by_contra! no
  have hit : Pairs.Hits 1 (Route.family Route.verts F) S := by
    rintro _ ⟨R,best,rfl⟩
    obtain ⟨z,hz,hr⟩ := no R best
    exact card_pos.mpr ⟨z,mem_inter.mpr ⟨hz,hr⟩⟩
  exact (not_le_of_gt large) ((τ_le hit).trans small)

end WalkStatements

/-- For every prescribed positive connectivity and every nonnegative
budget, all sufficiently large orders have a single graph defeating
every set within budget, for paths and for cycles simultaneously. -/
theorem unbounded (r : ℕ) (hr : 1 ≤ r) (b : ℕ) :
    ∃ N : ℕ, ∀ n ≥ N, ∃ G : SimpleGraph (Fin n),
      G.Connected ∧ G.IsBipartite ∧ Connectivity.Exactly G r ∧
      ∀ S : Finset (Fin n), S.card ≤ b →
        (∃ (x y : Fin n) (p : G.Walk x y), LongestPath p ∧
          ∀ v ∈ S, v ∉ p.support) ∧
        (∃ (x : Fin n) (p : G.Walk x x), LongestCycle p ∧
          ∀ v ∈ S, v ∉ p.support) := by
  obtain ⟨C,_,lo⟩ := prescribed_lower
  let k := max 1 b
  refine ⟨(r+1)^(C*r^2*k), ?_⟩
  intro n hn
  obtain ⟨G,_,bip,conn,cut,_,_,paths,cycles,_⟩ := (lo r k n hr (le_max_left _ _)).1 hn
  refine ⟨G,conn,bip,cut,?_⟩
  intro S small
  have high : b < k+1 := Nat.lt_succ_of_le (le_max_right 1 b)
  obtain ⟨R,hR,miss⟩ := missed (F:=Route.Path G) (high.trans_eq paths.symm) small
  obtain ⟨T,hT,avoid⟩ := missed (F:=Route.Cycle G) (high.trans_eq cycles.symm) small
  obtain ⟨x,y,p,hp,rfl⟩ := hR.1
  obtain ⟨a,q,hq,rfl⟩ := hT.1
  exact ⟨⟨x,y,p,(longestPath_iff hp).2 hR, fun v hv mem => miss v hv (List.mem_toFinset.mpr mem)⟩,
    ⟨a,q,(longestCycle_iff hq).2 hT, fun v hv mem => avoid v hv (List.mem_toFinset.mpr mem)⟩⟩

/-- There is no universal constant hitting all longest paths in
connected graphs. This version uses only standard graph terminology. -/
theorem no_uniform_bound :
    ¬ ∃ b : ℕ, ∀ n : ℕ, ∀ G : SimpleGraph (Fin n), G.Connected →
      ∃ S : Finset (Fin n), S.card ≤ b ∧
        ∀ (x y : Fin n) (p : G.Walk x y), LongestPath p → ∃ v ∈ S, v ∈ p.support := by
  rintro ⟨b,bound⟩
  obtain ⟨N,examples⟩ := unbounded 4 (by decide) b
  obtain ⟨G,connected,_,_,avoid⟩ := examples N le_rfl
  obtain ⟨S,small,hit⟩ := bound N G connected
  obtain ⟨x,y,p,best,miss⟩ := (avoid S small).1
  obtain ⟨v,hv,inside⟩ := hit x y p best
  exact miss v hv inside

/-- A common hitting set, expressed with ordinary walk supports. -/
theorem walk_upper (ε : ℝ) (pos : 0 < ε) :
    ∃ N : ℕ, ∀ {V : Type} [DecidableEq V] [Fintype V],
      N ≤ Fintype.card V → ∀ G : SimpleGraph V, G.Connected →
      ∃ S : Finset V, (S.card:ℝ) ≤ (Fintype.card V:ℝ)^(1/3+ε) ∧
        (∀ (x y : V) (p : G.Walk x y), LongestPath p → ∃ v ∈ S, v ∈ p.support) ∧
        (TwoConnected G → ∀ (x : V) (p : G.Walk x x),
          LongestCycle p → ∃ v ∈ S, v ∈ p.support) := by
  obtain ⟨N,hu⟩ := common_upper ε pos
  refine ⟨N, ?_⟩
  intro V _ _ large G conn
  obtain ⟨S,bound,hp,hc⟩ := hu large G conn
  refine ⟨S,bound,?_,?_⟩
  · intro x y p h
    obtain ⟨v,hv,inside⟩ := hp (Route.read p) ((longestPath_iff h.1).1 h)
    exact ⟨v,hv,List.mem_toFinset.mp inside⟩
  · intro two x p h
    obtain ⟨v,hv,inside⟩ := hc two (Route.read p) ((longestCycle_iff h.1).1 h)
    exact ⟨v,hv,List.mem_toFinset.mp inside⟩

end
end LargeTransversals

/-!
# The original least-positive-integer formulation

Both definitions below use only ordinary
walks, cardinalities and vertex deletion. In particular the size must be
exact in every graph, and maximality ranges over all choices of ends.
-/

open SimpleGraph Filter Finset

namespace LargeTransversals.OriginalQuestion

def ForPaths (n t : ℕ) : Prop :=
  ∀ G : SimpleGraph (Fin n), G.Connected → ∃ S : Finset (Fin n), S.card = t ∧
    ∀ (x y : Fin n) (p : G.Walk x y), p.IsPath →
      (∀ (a b : Fin n) (q : G.Walk a b), q.IsPath → q.length ≤ p.length) →
      ∃ v ∈ S, v ∈ p.support

def ForCycles (n t : ℕ) : Prop :=
  ∀ G : SimpleGraph (Fin n), G.Connected → 3 ≤ n →
    (∀ D : Finset (Fin n), D.card < 2 → (G.induce {v | v ∉ D}).Connected) →
    ∃ S : Finset (Fin n), S.card = t ∧
      ∀ (x : Fin n) (p : G.Walk x x), p.IsCycle →
        (∀ (a : Fin n) (q : G.Walk a a), q.IsCycle → q.length ≤ p.length) →
        ∃ v ∈ S, v ∈ p.support

def LeastPositive (A : ℕ → Prop) (k : ℕ) : Prop :=
  1 ≤ k ∧ A k ∧ ∀ t, 1 ≤ t → A t → k ≤ t

open LargeTransversals LargeTransversals.Upper

theorem paths_iff {n t : ℕ} : ForPaths n t ↔ Extremal.Uniform n t := by
  constructor
  · intro h G con
    obtain ⟨S,hs,hit⟩ := h G con
    refine ⟨S,hs,?_⟩
    intro r hr
    obtain ⟨x,y,p,hp,rfl⟩ := hr.1
    obtain ⟨v,hv,mem⟩ := hit x y p hp ((longestPath_iff hp).2 hr).2
    exact ⟨v,hv,List.mem_toFinset.mpr mem⟩
  · intro h G con
    obtain ⟨S,hs,hit⟩ := h G con
    refine ⟨S,hs,?_⟩
    intro x y p hp best
    obtain ⟨v,hv,mem⟩ := hit (Route.read p) ((longestPath_iff hp).1 ⟨hp,best⟩)
    exact ⟨v,hv,List.mem_toFinset.mp mem⟩

theorem path_size {n : ℕ} (hn : 1 ≤ n) :
    LeastPositive (ForPaths n) (Extremal.P n) := by
  obtain ⟨hp,_,h,hmin⟩ := Extremal.order_spec hn
  exact ⟨hp,paths_iff.mpr h,fun t ht good => hmin t ht (paths_iff.mp good)⟩

theorem cycle_size {n : ℕ} (pos : 1 ≤ Extremal.C n) :
    LeastPositive (ForCycles n) (Extremal.C n) := by
  have nonempty {G : SimpleGraph (Fin n)} (two : TwoConnected G) : ∅ ∉ LongCycles G :=
    fun empty => (longestBoth_intersecting two).empty_notMem (Or.inr empty)
  have small : Extremal.C n ≤ n := by
    apply Extremal.c_le
    intro G h
    exact (τ_le_univ (nonempty h)).trans_eq (Fintype.card_fin n)
  refine ⟨pos,?_,?_⟩
  · intro G con hn delete
    have two : TwoConnected G := ⟨con,by simpa using hn,delete⟩
    obtain ⟨X,hit,card,_⟩ := τ_minimum (nonempty two)
    have sub : X.card ≤ Extremal.C n := card.trans_le (Extremal.cycles_le two)
    obtain ⟨S,xs,_,size⟩ := exists_subsuperset_card_eq (subset_univ X) sub
      (by simpa using small)
    refine ⟨S,size,?_⟩
    intro x p hp best
    have h := hit _ ⟨Route.read p,(longestCycle_iff hp).1 ⟨hp,best⟩,rfl⟩
    obtain ⟨v,hv⟩ := card_pos.mp h
    exact ⟨v,xs (mem_inter.mp hv).1,List.mem_toFinset.mp (mem_inter.mp hv).2⟩
  · intro t _ ht
    apply Extremal.c_le
    intro G two
    obtain ⟨S,hs,hit⟩ := ht G two.1 (by simpa using two.2.1) two.2.2
    refine (τ_le (F:=LongCycles G) (X:=S) ?_).trans_eq hs
    rintro _ ⟨r,hr,rfl⟩
    obtain ⟨x,p,hp,rfl⟩ := hr.1
    obtain ⟨v,hv,mem⟩ := hit x p hp ((longestCycle_iff hp).2 hr).2
    exact card_pos.mpr ⟨v,mem_inter.mpr ⟨hv,List.mem_toFinset.mpr mem⟩⟩

/-- The two least positive sizes in the original question, with a
logarithmic lower bound and the polynomial upper bound up to logarithms. -/
theorem explicit_answer :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop,
      ∃ t s : ℕ, LeastPositive (ForPaths n) t ∧ LeastPositive (ForCycles n) s ∧
      c * Real.log n ≤ min (t:ℝ) (s:ℝ) ∧
      max (t:ℝ) (s:ℝ) ≤ (n:ℝ)^(1/3:ℝ) * (Real.log n)^(10^14 : ℕ) := by
  obtain ⟨c,hc,lower⟩ := Extremal.lower
  have up := lower.and Poly.explicit_upper.1.orders
  refine ⟨c,hc,?_⟩
  filter_upwards [up,eventually_ge_atTop 2] with n both hn
  have hlog : 0 < Real.log (n:ℝ) := Real.log_pos (by exact_mod_cast hn)
  have realpos : 0 < (Extremal.C n:ℝ) :=
    lt_of_lt_of_le (mul_pos hc hlog) (both.1.trans (min_le_right _ _))
  have pos : 0 < Extremal.C n := by exact_mod_cast realpos
  exact ⟨_,_,path_size (by omega),cycle_size pos,both⟩

theorem answer :
    ∃ c : ℝ, 0 < c ∧ ∃ b : ℕ, 0 < b ∧ ∀ᶠ n : ℕ in atTop,
      ∃ t s : ℕ, LeastPositive (ForPaths n) t ∧ LeastPositive (ForCycles n) s ∧
      c * Real.log n ≤ min (t:ℝ) (s:ℝ) ∧
      max (t:ℝ) (s:ℝ) ≤ (n:ℝ)^(1/3:ℝ) * (Real.log n)^b := by
  obtain ⟨c,hc,h⟩ := explicit_answer
  exact ⟨c,hc,10^14,by decide,h⟩

end LargeTransversals.OriginalQuestion

#print axioms LargeTransversals.OriginalQuestion.explicit_answer
#print axioms LargeTransversals.OriginalQuestion.answer
#print axioms LargeTransversals.bounds
#print axioms LargeTransversals.common_upper
#print axioms LargeTransversals.fixed_connectivity
#print axioms LargeTransversals.prescribed_lower
#print axioms LargeTransversals.lower_bounds_full
#print axioms LargeTransversals.four_connected
#print axioms LargeTransversals.no_connectivity_threshold
#print axioms LargeTransversals.Lower.simultaneous
#print axioms LargeTransversals.Upper.intersecting_upper
#print axioms LargeTransversals.Upper.elementary_bound
#print axioms LargeTransversals.joint_upper_strict
#print axioms LargeTransversals.no_uniform_bound
#print axioms LargeTransversals.unbounded
#print axioms LargeTransversals.walk_upper
#print axioms LargeTransversals.every_pair_and_edge
#print axioms LargeTransversals.packing_bounds
#print axioms PolyRail.two_rails
#print axioms PolyRail.three_contacts
#print axioms LargeTransversals.polylog_bounds
#print axioms LargeTransversals.polylog_common
#print axioms LargeTransversals.polylog_every_pair_and_edge
#print axioms LargeTransversals.polylog_packing
#print axioms LargeTransversals.polylog_intersecting
#print axioms LargeTransversals.Upper.Poly.upper
