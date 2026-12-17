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

/-! # Uniform logarithmic scale and exponent margin -/

namespace LargeTransversals.Upper.Search

def η (ξ : ℝ) : ℝ := ξ / 10^8
def logK (k : ℕ) : ℕ := Nat.log 2 k + 1

end LargeTransversals.Upper.Search

end

end

section

noncomputable section

/-! # Parameters of the initial marked cycle -/

namespace LargeTransversals.Upper.Search

structure Standard (k scale : ℕ) (b : ArmParams) : Prop where
  r : b.r = k / 5000
  q : b.q = k / logK k ^ 28
  s : b.s = k / logK k ^ 8
  f : b.f ≤ k / logK k ^ 12
  w : b.w = k / logK k ^ 3
  bad : b.bad = k / logK k ^ 30
  depth : b.scale = scale

end LargeTransversals.Upper.Search

end

end
