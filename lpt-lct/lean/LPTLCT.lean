module

public import LPTLCT.Extremal
public import LPTLCT.Upper.ContactCounts
public import LPTLCT.Packing.Main

@[expose] public section

namespace LargeTransversals
open Finset SimpleGraph
open scoped Sym2

/-!
# Transversals of longest paths and cycles

The order functions are Extremal.P and Extremal.C. The lemma
Extremal.order_spec proves the exact-cardinality formulation for paths.

## Main entry points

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
