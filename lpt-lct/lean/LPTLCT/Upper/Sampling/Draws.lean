module

public import LPTLCT.Upper.Sampling.Averages

@[expose] public section

noncomputable section

/-! # The finite tests for sampling an older group -/

namespace LargeTransversals.Upper.Poly
open Finset Search Cube.Hull
open scoped Classical

/-- One candidate for a single new gate. Its interval contains its
anchor row, and no endpoint of an interval of that row's older chain. -/
structure Draw where
  anchor : ℕ
  box : Interval

variable {k j N : ℕ}

def Draw.Valid (d : Draw) (A : Panel j) (N : ℕ) :=
  d.box.Has d.anchor ∧ d.box.hi ≤ N ∧
  ∀ l, ¬d.box.Has (A.zone (A.group d.anchor) l).lo ∧
       ¬d.box.Has (A.zone (A.group d.anchor) l).hi

def Draw.chain (d : Draw) (A : Panel j) : Fin (j+1) → Interval :=
  Fin.cases d.box (A.zone (A.group d.anchor))

abbrev Chain (j : ℕ) := Fin j → Interval
def Chain.Active (c : Chain j) := ∀ l r, l ≠ r → (c l).Apart (c r)
def Chain.Good (c d : Chain j) :=
  Chain.Active c ∧ Chain.Active d ∧ ∀ l r, (c l).Apart (d r)
def Chain.Covers (c : Chain j) (z : ℕ) := ∃ i, (c i).Has z

/-- A list of tests with a fixed number of entries per point or row. -/
def queries (A : Panel j) (U : Finset ℕ) (N : ℕ) : Finset (Finset ℕ) :=
  {U.filter (fun i => ¬A.Active (A.group i)), U.filter (fun i => A.Covers i i)} ∪
    ((Iic N).image fun x => U.filter fun i => A.Covers i x) ∪
    (U.image fun x => U.filter fun i => ¬ A.Good i x) ∪
    (U.image fun x => U.filter fun i => ¬ A.Good x i) ∪
    (U.image fun x => U.filter fun i => A.Covers x i)

/-- Event frequency under a uniform ticket. -/
def freq (k : ℕ) (f : Index k → Prop) : ℝ :=
  (∑ s, ind (f s)) / (panels k : ℝ)

def share (S : Finset ℕ) (f : ℕ → Prop) : ℝ :=
  (∑ i ∈ S, ind (f i)) / (S.card : ℝ)

/-- Every gate has the same number of tickets. Only one ticket at
that gate is ultimately used in any one of the new partitions. -/
structure Bank (A : Panel j) (U Y : Finset ℕ) (N : ℕ)
    (P : ℕ → Finset ℕ) (d : ℕ → Index k → Draw) : Prop where
  sub : ∀ y ∈ Y, P y ⊆ U
  positive : ∀ y ∈ Y, 0 < (P y).card
  diagonal : ∀ y ∈ Y, 1 / ((P y).card : ℝ) ≤ Atlas.tol k
  inside : ∀ i ∈ U, i ≤ N
  support : ∀ y ∈ Y, ∀ s, (d y s).anchor ∈ P y
  valid : ∀ y ∈ Y, ∀ s, (d y s).Valid A N
  test : ∀ y ∈ Y, ∀ Q ∈ queries A U N,
    freq k (fun s => (d y s).anchor ∈ Q) ≤
      share (P y) (fun i => i ∈ Q) + 2 * Atlas.tol k
  load : ∀ y ∈ Y, ∀ x : ℕ,
    freq k (fun s => (d y s).box.Has x) ≤ 2 * Atlas.tol k

end LargeTransversals.Upper.Poly

end
