module

public import LPTLCT.Upper.ArmParameters
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

@[expose] public section

section

noncomputable section

/-!
# Row regions, the interface between the search and the physical argument

Every row comes with an oriented extended start J, read from its base.
Only the suffix I issues records. A is the portion in the transmitting
region C. An exit is a vertex, with an actual last edge out of C.
The backward certificates are kept on the search side of this interface.
-/

namespace LargeTransversals.Upper.Search
open SimpleGraph Finset
variable {V : Type*} [DecidableEq V] [Fintype V]

structure Row (G : SimpleGraph V) (F : Set (Finset V)) (D : Finset V) (s L : ℕ) where
  base : V
  last : V
  path : G.Walk base last
  simple : path.IsPath
  I : Finset V
  C : Finset V
  cut : Finset V
  exits : Finset V
  inside : I ⊆ path.support.toFinset
  own : C ∩ path.support.toFinset ⊆ I
  issue : I \ cut ⊆ C
  cost : h F D I = s
  short : L^5 * h F D path.support.toFinset ≤ τ F
  small : L * h F D cut ≤ τ F
  tiny : 10 * h F D cut ≤ s
  contact : ∀ y ∈ exits, ∃ x ∈ C, G.Adj x y
  away : Disjoint path.support.toFinset D
  free : Disjoint C (D ∪ cut)
  off : Disjoint exits (path.support.toFinset ∪ cut)
  border : ∀ x ∈ C, ∀ y, G.Adj x y → y ∈ C ∪ D ∪ cut ∪ exits
  leave : ∀ A ∈ F, Disjoint A (D ∪ cut) → ¬ A ⊆ C
  paths : ∃ a : Linkage G (I ∩ C) exits (s / 2),
    ∀ i, (a.link i).verts ⊆ C ∪ {(a.link i).y}

variable {G : SimpleGraph V} {F : Set (Finset V)} {D : Finset V} {m s L : ℕ}

abbrev Row.J (r : Row G F D s L) := r.path.support.toFinset
abbrev Row.A (r : Row G F D s L) := r.I ∩ r.C

/-- One route from a row base to D, touching the row system only at
the base. It can use a terminal shared by several rows. -/
structure Back (row : Fin m → Row G F D s L) (i : Fin m) where
  path : Link G {(row i).base} D
  cheap : L^5 * h F D path.verts ≤ τ F
  clean : ∀ j, Disjoint (path.verts.erase (row i).base) ((row j).C ∪ (row j).J)

/-- Rows need only supply one pair of return paths in any application.
For the initial search we repeat the same two paths: no terminal other
than their starting points can be on them. -/
structure Field (G : SimpleGraph V) (F : Set (Finset V)) (D : Finset V)
    (m s L : ℕ) where
  row : Fin m → Row G F D s L
  pool : Finset V
  miss : Disjoint pool D
  external : ∀ i, Disjoint pool (row i).C
  sites : ∀ i, (row i).exits ⊆ pool
  starts : Pairwise fun i j => Disjoint (row i).J (row j).J
  cells : Pairwise fun i j => Disjoint (row i).C ((row j).C ∪ (row j).J)
  returns : ∀ i j, i ≠ j →
    ∃ (u : Fin L → Back row i) (v : Fin L → Back row j),
      (∀ a b, Disjoint (u a).path.verts (v b).path.verts) ∧
      (∀ y ∈ pool, y ≠ (row i).base →
        ∀ a b, y ∈ (u a).path.verts → y ∈ (u b).path.verts → a = b) ∧
      (∀ y ∈ pool, y ≠ (row j).base →
        ∀ a b, y ∈ (v a).path.verts → y ∈ (v b).path.verts → a = b)

/-- A large set of terminals with many physical spokes. Each terminal
is used at most once by any one row. -/
structure Bucket (R : Field G F D m s L) (Δ T : ℕ) where
  gates : Finset V
  sub : gates ⊆ R.pool
  parents : V → Finset (Fin m)
  degree : ∀ y ∈ gates, Δ ≤ (parents y).card
  path : ∀ y ∈ gates, ∀ i ∈ parents y, Link G (R.row i).A (R.row i).exits
  endpoint : ∀ y hy i hi, (path y hy i hi).y = y
  via : ∀ y hy i hi, (path y hy i hi).verts ⊆ (R.row i).C ∪ {y}
  short : ∀ y hy i hi, (path y hy i hi).verts.card ≤ T

end LargeTransversals.Upper.Search

end

end

section

noncomputable section

/-!
# The numerical interface between the row search and the endgame

All real powers below have base k, the transversal number.  The exponent p
belongs to the current search.  The next search uses the exponent β
supplied by the set of dispersed exits.
-/
namespace LargeTransversals.Upper.Search
open SimpleGraph Finset Filter
universe u

def a (ξ : ℝ) : ℝ := 4/7 - ξ
def κ (ξ : ℝ) : ℝ := a ξ / 4 - ξ
def α₀ (ξ : ℝ) : ℝ := ξ / 100
def η (ξ : ℝ) : ℝ := ξ / 10^8
def logK (k : ℕ) : ℕ := Nat.log 2 k + 1
def Q (ξ : ℝ) (k : ℕ) : ℕ := ⌊(k : ℝ) ^ (1 - 2 * η ξ)⌋₊
def jump (ξ p : ℝ) : ℝ := if p = 0 then κ ξ + 4 * α₀ ξ else 2 * α₀ ξ

variable {V : Type u} [DecidableEq V] [Fintype V]
  {G : SimpleGraph V} {F : Set (Finset V)} {D X : Finset V}
  {ξ x p β : ℝ} {k m s : ℕ}

structure Global (G : SimpleGraph V) (F : Set (Finset V)) (D X : Finset V)
    (ξ x : ℝ) (k : ℕ) : Prop where
  pos : 0 < ξ
  small : ξ ≤ 1 / 1000
  xlo : 0 ≤ x
  xhi : x ≤ a ξ
  big : 2 ≤ k
  order : (Fintype.card V : ℝ) ≤ (k:ℝ)^(2 + a ξ)
  intersect : Intersecting F
  best : ∀ A ∈ F, Deficit G A 0
  tau : τ F = k
  minimum : Pairs.Minimum 1 k F X
  cycle : ∃ (y : V) (c : G.Walk y y), c.IsCycle ∧ c.support.toFinset = D
  marked : Marked G D X (k/5000)
  cheap : 5 * h F ∅ D ≤ k
  low : (k:ℝ)^(1 + x - η ξ / 5000) ≤ D.card
  high : (D.card:ℝ) ≤ (k:ℝ)^(1 + x + η ξ / 5000)

structure Level (ξ x p : ℝ) (k m s : ℕ)
    (R : Field G F D m s (logK k)) : Prop where
  phase : p = 0 ∨ κ ξ + 3*α₀ ξ ≤ p
  hi : p ≤ a ξ - x
  rowsSmall : p < a ξ / 2 → m = Q ξ k
  rowsLarge : a ξ / 2 ≤ p →
    (k:ℝ)^(1 + p - 2*η ξ) ≤ m ∧ (m:ℝ) ≤ (k:ℝ)^(1 + p + η ξ)
  supply : (k:ℝ)^(1 - η ξ / 1000) ≤ s
  small : logK k * s ≤ k
  volume : ∀ i, ((R.row i).C.card:ℝ) ≤ (k:ℝ)^(1 + a ξ - p + 4*η ξ)
  terminals : (R.pool.card : ℝ) ≤ (k:ℝ)^(1 + a ξ - x + η ξ / 1000)

def Delta (ξ β : ℝ) (k : ℕ) : ℕ :=
  ⌊(k:ℝ)^(1 - 2*η ξ - β - η ξ/8)⌋₊

def maxLine (ξ p : ℝ) (k : ℕ) : ℕ :=
  ⌈(k:ℝ)^(a ξ - p + 10*η ξ)⌉₊

/-- High phases are impossible. In lower phases, enough distinct gates
remain with enough possible parents in a common class. -/
def Advance (ξ x p : ℝ) (k : ℕ) (R : Field G F D m s (logK k)) : Prop :=
  p < a ξ / 2 ∧ ∃ β : ℝ,
    p + jump ξ p - 6*η ξ ≤ β ∧ β ≤ a ξ - x ∧
    ∃ B : Bucket R (Delta ξ β k) (maxLine ξ p k),
      (k:ℝ)^(1 + β - η ξ/16) ≤ B.gates.card ∧
      (B.gates.card:ℝ) ≤ (k:ℝ)^(1 + β + η ξ/16)

/-- This is the only input from the local pricing and closing argument
of Sections 15 and 16. -/
def Endgame : Prop :=
  ∀ ξ : ℝ, 0 < ξ → ξ ≤ 1/1000 → ∀ᶠ k : ℕ in atTop,
    ∀ {V : Type u} [DecidableEq V] [Fintype V]
      (G : SimpleGraph V) (F : Set (Finset V)) (D X : Finset V) (x : ℝ),
    Global G F D X ξ x k → ∀ (p : ℝ) (m s : ℕ) (R : Field G F D m s (logK k)),
      Level ξ x p k m s R → Advance ξ x p k R

end LargeTransversals.Upper.Search

end

end

section

noncomputable section

/-!
# Inputs of the iterated search

The first connection and stability arguments produce Arms. The endgame
receives a family of physical rows and either rules it out or returns
a bucket of dispersed terminals. These are the interfaces used here.
-/
namespace LargeTransversals.Upper.Search
open SimpleGraph Finset Filter
universe u

structure Standard (k scale : ℕ) (b : ArmParams) : Prop where
  r : b.r = k / 5000
  q : b.q = k / logK k ^ 28
  s : b.s = k / logK k ^ 8
  f : b.f ≤ k / logK k ^ 12
  w : b.w = k / logK k ^ 3
  bad : b.bad = k / logK k ^ 30
  depth : b.scale = scale

def NoArms : Prop :=
  ∀ ξ : ℝ, 0 < ξ → ξ ≤ 1/1000 → ∃ scale : ℕ, 8 ≤ scale ∧
    ∀ᶠ k : ℕ in atTop, ∀ {V : Type u} [DecidableEq V] [Fintype V]
    (G : SimpleGraph V) (F : Set (Finset V)) (X : Finset V) (b : ArmParams),
    τ F = k → (Fintype.card V:ℝ) ≤ (k:ℝ)^(2+a ξ) →
    Intersecting F → (∀ A ∈ F, Deficit G A 0) → Pairs.Minimum 1 k F X →
    b.Fits k (Fintype.card V) 0 → Standard k scale b →
    ∀ z : Arms G F X 0 b, k*z.d.length ≤ 10^7*Fintype.card V → False

end LargeTransversals.Upper.Search

end

end
