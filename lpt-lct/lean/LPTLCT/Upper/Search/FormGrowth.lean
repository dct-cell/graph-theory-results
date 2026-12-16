module

public import LPTLCT.Upper.Search.PatternPorts
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Finset.Prod

@[expose] public section

section

/-!
# Ordered groups of lists

The first coordinate of an incidence is the label's position and the second
is the name of a receiver. A row of a grid uses labels in one consecutive
group of lists. Its entries need not use the same label. The required
separation is between whole rows. The condition on the column names makes
the zero-row case work without a positivity condition on the dimensions.
-/

namespace LargeTransversals.Upper.Search.Form

open Finset

abbrev Edges := Finset (ℕ × ℕ)

structure Grid (E : Edges) (u r : ℕ) where
  col : Fin r → ℕ
  row : Fin u → Fin r → ℕ
  columns : StrictMono col
  active : ∀ a, col a ∈ E.image Prod.snd
  edge : ∀ i a, (row i a, col a) ∈ E
  before : ∀ i j, i < j → ∀ a b, row i a < row j b

namespace Grid

variable {E F : Edges} {u r v s : ℕ}

def transfer (g : Grid E u r) (sub : E ⊆ F) : Grid F u r :=
  ⟨g.col, g.row, g.columns, fun a => image_subset_image sub (g.active a),
    fun i a => sub (g.edge i a), g.before⟩

def thin (g : Grid E u r) (ι : Fin v → Fin u) (κ : Fin s → Fin r)
    (hi : StrictMono ι) (hk : StrictMono κ) : Grid E v s where
  col a := g.col (κ a)
  row i a := g.row (ι i) (κ a)
  columns := g.columns.comp hk
  active a := g.active (κ a)
  edge i a := g.edge (ι i) (κ a)
  before i j hij a b := g.before (ι i) (ι j) (hi hij) (κ a) (κ b)

theorem empty_rows (h : r ≤ (E.image Prod.snd).card) : Nonempty (Grid E 0 r) :=
  ⟨⟨_, fun i => Fin.elim0 i, ((E.image Prod.snd).orderEmbOfCardLe h).strictMono,
      (E.image Prod.snd).orderEmbOfCardLe_mem h, fun i => Fin.elim0 i,
      fun i => Fin.elim0 i⟩⟩

theorem extend_right (g : Grid E u r) (other : E.image Prod.snd ⊆ F.image Prod.snd)
    (sep : ∀ e ∈ E, ∀ f ∈ F, e.1 < f.1) : Nonempty (Grid (E ∪ F) (u+1) r) := by
  have avail : ∀ a, ∃ x, (x, g.col a) ∈ F := by
    intro a
    obtain ⟨⟨x,b⟩,hm,hb⟩ := mem_image.mp (other (g.active a))
    change b = _ at hb
    exact ⟨x, hb ▸ hm⟩
  choose x hx using avail
  let z : Fin (u+1) → Fin r → ℕ := fun i =>
    if h : i.val < u then g.row ⟨i.val,h⟩ else x
  refine ⟨⟨g.col,z,g.columns,fun a =>
    image_subset_image subset_union_left (g.active a), ?_, ?_⟩⟩
  · intro i a
    unfold z
    split
    · exact mem_union_left _ (g.edge _ _)
    · exact mem_union_right _ (hx a)
  · intro i j hij a b
    have hi : i.val < u := by omega
    dsimp [z]
    rw [dite_eq_left hi]
    split
    · exact g.before _ _ (show i.val < j.val from hij) a b
    · exact sep _ (g.edge _ a) _ (hx b)

theorem extend_left (g : Grid E u r) (other : E.image Prod.snd ⊆ F.image Prod.snd)
    (sep : ∀ e ∈ E, ∀ f ∈ F, f.1 < e.1) : Nonempty (Grid (E ∪ F) (u+1) r) := by
  have avail : ∀ a, ∃ x, (x, g.col a) ∈ F := by
    intro a
    obtain ⟨⟨x,b⟩,hm,hb⟩ := mem_image.mp (other (g.active a))
    change b = _ at hb
    exact ⟨x, hb ▸ hm⟩
  choose x hx using avail
  let z : Fin (u+1) → Fin r → ℕ := fun i =>
    if h : 0 < i.val then g.row ⟨i.val-1,by omega⟩ else x
  refine ⟨⟨g.col,z,g.columns,fun a =>
    image_subset_image subset_union_left (g.active a), ?_, ?_⟩⟩
  · intro i a
    unfold z
    split
    · exact mem_union_left _ (g.edge _ _)
    · exact mem_union_right _ (hx a)
  · intro i j hij a b
    have hj : 0 < j.val := by omega
    dsimp [z]
    rw [dite_eq_left hj]
    split
    · apply g.before
      exact show i.val - 1 < j.val - 1 by omega
    · exact sep _ (g.edge _ b) _ (hx a)

end Grid
end LargeTransversals.Upper.Search.Form

end

section

noncomputable section

/-!
# Parameters and boundary of the first-arrival estimate

All positions are read in the orientation of the search. The contact set M
consists of pairs (label position, actual contact position). Its image E
under (x,z) ↦ (x,block z) is the incidence set of the word count.
-/

namespace LargeTransversals.Upper.Search.Form

open Finset Pattern

abbrev Triple := Bool × Bool × Bool
abbrev ColColor := Triple × Triple × Triple
abbrev RowColor (n : ℕ) := Fin n → Fin n → Triple

/-- Sizes before the successive restrictions. Their existence uses no graph parameters. -/
structure Widths where
  cols : ℕ
  rows : ℕ
  free : ℕ
  groups : ℕ
  colsMany : Ramsey.R ColColor 4 ≤ cols
  rowsMany : Ramsey.R (RowColor cols) 6 ≤ rows
  freeMany : Ramsey.R (Bool × Bool) (rows + 2*cols + 2) ≤ free
  groupsMany : Ramsey.R Bool (3*free + 2) ≤ groups

theorem widths_exist : Nonempty Widths := by
  let c := Ramsey.R ColColor 4
  let r := Ramsey.R (RowColor c) 6
  let f := Ramsey.R (Bool × Bool) (r + 2*c + 2)
  exact ⟨⟨c, r, f, Ramsey.R Bool (3*f + 2), le_rfl, le_rfl, le_rfl, le_rfl⟩⟩

def widths : Widths := Classical.choice widths_exist

def localFactor (d : ℕ) : ℕ := (widths.cols+1)*(2*d+1)^widths.groups

/-- Number of eligible parents required in a separated subproblem. -/
def reserve (μ : ℕ) : ℕ := (widths.rows*widths.cols)*(μ+1)+1

def demand (d μ : ℕ) : ℕ := reserve μ * d + 1

/-- Uniform loss for both versions of the estimate. -/
def factor (d μ : ℕ) : ℕ :=
  1 + 2*d*localFactor d + 4*d^2*demand d μ*localFactor d

/-- The order of the rail when it is opened at q. -/
def turn (N q x : ℕ) : ℕ := if x < q then N+x else x

def rotate (N q : ℕ) (m : Matrix) : Matrix := fun i a => turn N q (m i a)

/-- A block is named by its first position. The exclusion sets refer to
the start of a current label meeting the block, the current owner at the
contact, and earlier parents unavailable at the contact, respectively. -/
structure Scene where
  block : ℕ → ℕ
  starts : ℕ → Finset ℕ
  owner : ℕ → Finset ℕ
  prior : ℕ → Finset ℕ
  parents : ℕ → Finset ℕ
  detour : ℕ → ℕ

/-- Data common to a first-tag count and a count of matched contacts. -/
structure Distinct (z : Scene) (X : Finset ℕ) (M : Edges) (d μ : ℕ) : Prop where
  send : ∀ e ∈ M, e.1 ∈ X
  range : ∀ x ∈ X, x < 2^d
  reach : ∀ e ∈ M, e.2 < 2^d
  left : ∀ e ∈ M, z.block e.2 ≤ e.2
  fixed : ∀ x ∈ X, z.block x = x
  ordered : Monotone z.block
  single : Set.InjOn Prod.snd (M : Set (ℕ × ℕ))
  names : Set.InjOn (fun e : ℕ × ℕ => (e.1,z.block e.2)) (M : Set (ℕ × ℕ))
  starts : ∀ e ∈ M, (z.starts (z.block e.2)).card ≤ 1
  owner : ∀ e ∈ M, (z.owner e.2).card ≤ 1
  prior : ∀ e ∈ M, (z.prior e.2).card ≤ μ

/-- The orientation of each pair of sectors is constant. -/
structure Sectors (X : Finset ℕ) (parents : ℕ → Finset ℕ) where
  idx : ℕ → ℕ
  forward : Bool
  mono : MonotoneOn idx (X : Set ℕ)
  same : ∀ x ∈ X, ∀ y ∈ X, idx x = idx y → ∀ p ∈ parents y,
    (forward = true → x < p) ∧ (forward = false → p < x)
  across : ∀ x ∈ X, ∀ y ∈ X, idx x < idx y → ∀ p ∈ parents x, ∀ q ∈ parents y,
    x < q ∧ p < y ∧ p < q

/-- Initial labels already have their detour ranks. Later labels have
options of distinct ranks in the ordered sectors. -/
def Ready (z : Scene) (X : Finset ℕ) (d μ : ℕ) (initial : Bool) : Prop :=
  if initial then Set.InjOn z.detour (X : Set ℕ)
  else Nonempty (Sectors X z.parents) ∧
    (∀ x ∈ X, demand d μ ≤ (z.parents x).card) ∧
    (∀ p ∈ X.biUnion z.parents, p < 2^d ∧ z.block p = p) ∧
    Set.InjOn z.detour ((X.biUnion z.parents : Finset ℕ) : Set ℕ)

/-- A forbidden matrix. Only one entry is needed from each selected row.
The separation and the six comparisons refer to the rotated rail. -/
structure Witness (z : Scene) (M : Edges) (initial : Bool) (N : ℕ) where
  l : Pattern.Layout
  y : Matrix
  p : Matrix
  t : Matrix
  q : ℕ
  cut : q ≤ N
  kind : l = .initial ↔ initial = true
  hit : ∀ i a, (y i a,t i a) ∈ M
  rows : RowsOrdered y
  blocks : ∀ a i j, z.block (t i a) = z.block (t j a)
  order : ∀ a b, a < b → ∀ i j, z.block (t i a) < z.block (t j b)
  away : ∀ i j a b, y j b ∉ z.starts (z.block (t i a))
  clean : ∀ i j, i ≠ j → ∀ a b, y j b ∉ z.owner (t i a)
  base : initial = true → p = y
  eligible : initial = false → ∀ i a, p i a ∈ z.parents (y i a)
  distinct : initial = false → Function.Injective (fun e : Fin 6 × Fin 3 => p e.1 e.2)
  free : initial = false → ∀ i a j b, p i a ∉ z.prior (t j b)
  gateTurn : rotate N q y = y
  parentTurn : ∀ i a j b, rotate N q p i a < rotate N q p j b ↔ p i a < p j b
  contactTurn : ∀ i a j b, rotate N q t i a < rotate N q t j b ↔ t i a < t j b
  shapes : ∃ sp sd inc, ArrayFits l sp sd inc
    (rotate N q y) (rotate N q p) (fun i a => z.detour (p i a)) (rotate N q t)

def Estimate (z : Scene) (X : Finset ℕ) (M : Edges) (d μ : ℕ) (initial : Bool) : Prop :=
  Distinct z X M d μ → Ready z X d μ initial →
    (Witness z M initial (2^d) → False) →
    M.card ≤ (X.card + (M.image fun e => z.block e.2).card) * factor d μ

end LargeTransversals.Upper.Search.Form

end

end

section

noncomputable section

/-!
# Uniform logarithmic cost of the first-arrival estimate

All Ramsey sizes are fixed natural numbers. Once the binary logarithm
exceeds those constants, a quadratic number of parent options suffices,
uniformly in every subproblem and generation.
-/

namespace LargeTransversals.Upper.Search.Form

open Filter

def exponent : ℕ := 3*widths.groups + 10

theorem depth {n k : ℕ} (h : n ≤ k^3) : n < 2^(3*logK k) := by
  have hk : k < 2^logK k := Nat.lt_pow_succ_log_self (by decide) k
  rw [Nat.mul_comm,pow_mul]
  exact h.trans_lt (Nat.pow_lt_pow_left hk (by decide))

theorem scale {L d μ : ℕ} (big : 4 ≤ L) (col : widths.cols+1 ≤ L)
    (supply : 4*reserve μ+1 ≤ L) (h : d ≤ 4*L) :
    factor d μ ≤ L^exponent ∧ demand d μ ≤ L^2 := by
  have pos : 0 < L := by omega
  have hd : d ≤ L^2 := by
    rw [pow_two]
    exact h.trans (Nat.mul_le_mul_right _ big)
  have option : demand d μ ≤ L^2 := by
    unfold demand
    rw [pow_two]
    calc
      _ ≤ reserve μ * (4*L) + L :=
        Nat.add_le_add (Nat.mul_le_mul_left _ h) pos
      _ = (4*reserve μ+1)*L := by
        rw [Nat.add_mul, Nat.one_mul, ← Nat.mul_assoc, Nat.mul_comm (reserve μ)]
      _ ≤ _ := Nat.mul_le_mul_right _ supply
  have base : 2*d+1 ≤ L^3 := by
    rw [pow_succ']
    have nz := Nat.pow_pos (n := 2) pos
    exact le_trans (show 2*d+1 ≤ 3*L^2 by omega) (Nat.mul_le_mul_right _ (by omega))
  let g := 3*widths.groups
  have local_le : localFactor d ≤ L^(g+1) := by
    unfold localFactor g
    rw [pow_succ' L, pow_mul]
    exact Nat.mul_le_mul col (Nat.pow_le_pow_left base _)
  have low : 2*d*localFactor d ≤ L^(g+8) := by
    calc
      _ ≤ L*L^2*L^(g+1) :=
        Nat.mul_le_mul (Nat.mul_le_mul (by omega) hd) local_le
      _ = L^(3+(g+1)) := by rw [pow_add L 3, pow_succ' L 2]
      _ ≤ _ := Nat.pow_le_pow_right pos (by omega)
  have high : 4*d^2*demand d μ*localFactor d ≤ L^(g+8) := by
    calc
      _ ≤ L*(L^2)^2*L^2*L^(g+1) :=
        Nat.mul_le_mul (Nat.mul_le_mul
          (Nat.mul_le_mul big (Nat.pow_le_pow_left hd _)) option) local_le
      _ = L^(g+8) := by
        rw [← pow_mul, ← pow_succ', ← pow_add, ← pow_add]
        congr 1
        omega
  refine ⟨?_,option⟩
  unfold factor
  have one : 1 ≤ L^(g+8) := Nat.pow_pos pos
  calc
    _ ≤ 3*L^(g+8) := by omega
    _ ≤ L*L^(g+8) := Nat.mul_le_mul_right _ (by omega)
    _ = L^(g+9) := (pow_succ' L (g+8)).symm
    _ ≤ L^exponent := Nat.pow_le_pow_right pos (Nat.le_succ _)

theorem eventually (μ : ℕ) : ∀ᶠ k : ℕ in atTop, ∀ d ≤ 4*logK k,
    factor d μ ≤ logK k^exponent ∧ demand d μ ≤ logK k^2 := by
  let C := 4 + (widths.cols+1) + (4*reserve μ+1)
  filter_upwards [eventually_ge_atTop (2^C)] with k hk d hd
  have big : C ≤ logK k :=
    (Nat.le_log_of_pow_le (by decide : 1 < 2) hk).trans (Nat.le_succ _)
  unfold C at big
  exact scale (by omega) (by omega) (by omega) hd

end LargeTransversals.Upper.Search.Form

end

end
