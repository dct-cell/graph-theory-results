module

public import LPTLCT.Upper.Physical.Protect
public import LPTLCT.Upper.Closing.Separation

@[expose] public section

section

noncomputable section

namespace LargeTransversals.Upper.Cube
open SimpleGraph Finset Filter Search
universe u

variable {V : Type u} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : Set (Finset V)} {D X : Finset V} {k m s : ℕ} {ξ : ℝ}

def gain (ξ : ℝ) := ξ / 100

def width (ξ : ℝ) (k : ℕ) := ⌈(k : ℝ) ^ (1-ξ+2*gain ξ)⌉₊

/-- The cycle and the intersecting family stay fixed during the search. -/
structure Global (G : SimpleGraph V) (F : Set (Finset V)) (D X : Finset V)
    (ξ : ℝ) (k : ℕ) : Prop where
  pos : 0 < ξ
  small : ξ ≤ 1/1000
  big : 2 ≤ k
  order : (Fintype.card V : ℝ) ≤ (k:ℝ)^(3-ξ)
  intersect : Intersecting F
  best : ∀ A ∈ F, Deficit G A 0
  tau : τ F = k
  minimum : Pairs.Minimum 1 k F X
  cycle : ∃ (y : V) (c : G.Walk y y), c.IsCycle ∧ c.support.toFinset = D
  marked : Marked G D X (k/5000)
  cheap : 5 * h F ∅ D ≤ k

structure Level (ξ : ℝ) (k m s : ℕ)
    (R : Field G F D m s (logK k)) : Prop where
  mlo : (k:ℝ)^(1 - η ξ) ≤ m
  mhi : (m:ℝ) ≤ (k:ℝ)^(2-ξ+η ξ)
  supply : (k:ℝ)^(1-η ξ/1000) ≤ s
  small : logK k * s ≤ k
  volume : ∀ i, ((R.row i).C.card:ℝ) ≤ (k:ℝ)^(2-ξ+gain ξ)
  terminals : (R.pool.card:ℝ) ≤ (k:ℝ)^(2-ξ+η ξ)

/-- Each new terminal has the same number of old rows as parents.
The actual links of one parent are disjoint. -/
def Advance (ξ : ℝ) (k : ℕ) (R : Field G F D m s (logK k)) : Prop :=
  ∃ (Δ : ℕ) (B : Bucket R Δ (width ξ k)),
    (m:ℝ)*(k:ℝ)^(gain ξ) ≤ B.gates.card ∧
    (m:ℝ)*(k:ℝ)^(1-η ξ/4) ≤ (Δ:ℝ)*B.gates.card ∧
    (∀ y ∈ B.gates, (B.parents y).card = Δ) ∧
    (∀ i, (B.gates.filter (fun y => i ∈ B.parents y)).card ≤ k) ∧
    ∀ i y hy hi z hz hj, y ≠ z → Disjoint (B.path y hy i hi).verts (B.path z hz i hj).verts

def Endgame : Prop :=
  ∀ ξ : ℝ, 0 < ξ → ξ ≤ 1/1000 → ∀ᶠ k : ℕ in atTop,
    ∀ {V : Type u} [DecidableEq V] [Fintype V]
      (G : SimpleGraph V) (F : Set (Finset V)) (D X : Finset V),
    Global G F D X ξ k → ∀ (m s : ℕ) (R : Field G F D m s (logK k)),
      Level ξ k m s R → Advance ξ k R

end LargeTransversals.Upper.Cube

end

end

section

namespace LargeTransversals.Upper.Cube
open SimpleGraph Finset Filter Search
universe u

def NoArms : Prop :=
  ∀ ξ : ℝ, 0 < ξ → ξ ≤ 1/1000 → ∃ scale : ℕ, 8 ≤ scale ∧
    ∀ᶠ k : ℕ in atTop, ∀ {V : Type u} [DecidableEq V] [Fintype V]
    (G : SimpleGraph V) (F : Set (Finset V)) (X : Finset V) (b : ArmParams),
    τ F = k → (Fintype.card V:ℝ) ≤ (k:ℝ)^(3-ξ) →
    Intersecting F → (∀ A ∈ F, Deficit G A 0) → Pairs.Minimum 1 k F X →
    b.Fits k (Fintype.card V) 0 → Standard k scale b →
    ∀ z : Arms G F X 0 b, k*z.d.length ≤ 10^7*Fintype.card V → False

end LargeTransversals.Upper.Cube

end

section

noncomputable section

namespace LargeTransversals.Upper.Cube
open SimpleGraph Finset Physical Search
open scoped Classical

variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : Set (Finset V)} {D X P : Finset V} {m s L b T k j : ℕ}
    {R : Field G F D m s L} {A : LineFamily R b T} {C : Class A}
    {ξ : ℝ}

/-- Lines reaching a common pool, with a disjoint linkage inside each row. -/
structure Fan (R : Field G F D m s L) (i : Fin m) (T : ℕ) where
  ends : Finset V
  sub : ends ⊆ (R.row i).exits
  ray : ∀ y ∈ ends, Link G (R.row i).A (R.row i).exits
  target : ∀ y hy, (ray y hy).y = y
  via : ∀ y hy, (ray y hy).verts ⊆ (R.row i).C ∪ {y}
  apart : ∀ y hy z hz, y ≠ z → Disjoint (ray y hy).verts (ray z hz).verts
  short : ∀ y hy, (ray y hy).verts.card ≤ T

/-- After redirecting some lines through the avoided member, the new
terminals of this row can be separated outside its protected vertices.
The vertices forbidden to other paths are disjoint from the other
row bodies, with one auxiliary row as the only possible exception. -/
structure Shield (R : Field G F D m s L) (rows : Finset (Fin m))
    (i : Fin m) (ends : Finset V) (B : ℕ) where
  aux : Fin m
  wall : Finset V
  cut : Finset V
  small : cut.card ≤ B
  free : Disjoint ends (wall ∪ cut)
  others : ∀ l ∈ rows, l ≠ i → l ≠ aux → Disjoint ((R.row l).C ∪ (R.row l).J) wall
  split : ∀ y ∈ ends, ∀ z ∈ ends, y ≠ z → ∀ p : G.Walk y z,
    ¬Disjoint p.support.toFinset (wall ∪ cut)

/-- A donor chosen at a prescribed row. -/
def CleanEar (d : Donor C) : Prop :=
  ∀ l ∈ C.rows, l ≠ d.i → l ≠ d.j → Disjoint ((R.row l).C ∪ (R.row l).J) d.H

/-- The member missed by the original cycle, ear and all new terminals.
The two local exceptions are also avoided, so a first exit is usable. -/
structure Avoids (d : Donor C) (P : Finset V) : Prop where
  best : Deficit G P 0
  clear : Disjoint P d.H
  terminals : Disjoint P d.W
  starts : Disjoint P (R.row d.i).J
  privateCut : Disjoint P (R.row d.i).cut

def untouched (d : Donor C) (P : Finset V) :=
  d.W.filter (fun y => Disjoint P (d.spoke y))

def touched (d : Donor C) (P : Finset V) :=
  d.W \ untouched d P

end LargeTransversals.Upper.Cube

end

end
