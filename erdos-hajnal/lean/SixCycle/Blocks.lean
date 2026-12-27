module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Union
public import Mathlib.Data.Fintype.Card
public import SixCycle.Labels
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Order.Interval.Finset.Nat

/-!
# Rows, blocks and labels

The vertices of the graph are words `x : Ω → α`, with one letter in each position. The set `Ω` of
positions is divided into rows, and each row is divided further into smaller and smaller blocks.
These partitions are given by the structure `Partitions`; the blocks of level `0` are the rows. They
exist by `exists_partitions`.

The label of two words consists of the set `P` of rows on which they agree and of the union of some
smaller blocks on which they agree. The size of these blocks depends on `|P|`: the more rows the
words agree on, the smaller are the blocks. The edges of the graph only use *admissible* labels. For
these one can read off `P` from the smaller blocks in any other row (`Partitions.Admissible`).

The file also contains the definitions of an entropy function on the sets of positions (`Rank`) and
of closed sets (`Closed`).
-/

@[expose] public section

open Finset

namespace SixCycle

/-- A family of sets of positions. -/
abbrev Family (Ω : Type) := Finset (Finset Ω)

/-- The maps `π_u`. For a block `u` of level `j`, `dec j u` assigns a set of rows to every set of
blocks of level `j + 1` contained in `u`. -/
abbrev Decoder (Ω : Type) := ℕ → Finset Ω → Family Ω → Family Ω

/-! ### Partitions into equal blocks -/

section EqualParts

variable {Ω : Type} [DecidableEq Ω]

/-- The members of the family `level` that are contained in `u`. -/
def inside (level : Finset (Finset Ω)) (u : Finset Ω) := level.filter fun v => v ⊆ u

/-- The union of the sets in a family. -/
def cover (T : Family Ω) : Finset Ω := T.biUnion id

/-- Every member of a family is contained in the union of the family. -/
theorem subset_cover_of_mem {A : Family Ω} {u : Finset Ω} (hu : u ∈ A) : u ⊆ cover A :=
  subset_biUnion_of_mem id hu

/-- The family `level` is a partition of the positions into `n` nonempty blocks of size `w`. -/
structure EqualParts [Fintype Ω] (level : Finset (Finset Ω)) (n w : ℕ) : Prop where
  count : level.card = n
  width : ∀ u ∈ level, u.card = w
  pos : 0 < w
  disj : ∀ u ∈ level, ∀ v ∈ level, u ≠ v → Disjoint u v
  cover : level.biUnion id = univ

/-- Every block of `P` is the union of the blocks of `C` contained in it, and there are exactly `b`
of them. -/
structure Refines (P C : Finset (Finset Ω)) (b : ℕ) : Prop where
  part : ∀ u ∈ P, (inside C u).biUnion id = u
  count : ∀ u ∈ P, (inside C u).card = b

end EqualParts

/-- The number `n_j` of blocks of level `j`. We have `n_0 = d` and `n_{j+1} = n_j ^ 20`. -/
def numBlocks (d j : ℕ) := d ^ (20 ^ j)

/-- The number of positions in a block of level `j`. A block of level `R` is a single position. -/
def blockSize (d R j : ℕ) := d ^ (20 ^ R - 20 ^ j)

/-- The partitions of the positions into blocks, one for each level `j ≤ R`. Level `j` has
`numBlocks d j` blocks of equal size, and for `j < R` each of them is the union of
`numBlocks d j ^ 19` blocks of level `j + 1`. The `d` blocks of level `0` are the *rows*. -/
structure Partitions (Ω : Type) [DecidableEq Ω] [Fintype Ω] (d R : ℕ) where
  /-- The blocks of level `j`. There is no condition for `j > R`. -/
  blocks : ℕ → Family Ω
  equal : ∀ j, j ≤ R → EqualParts (blocks j) (numBlocks d j) (blockSize d R j)
  refines : ∀ j, j < R → Refines (blocks j) (blocks (j + 1)) ((numBlocks d j) ^ 19)

/-! ### Sets of rows and admissible sets -/

/-- The level `t(P) = |P| / h` of a set `P` of rows. The number `h` will divide `|P|`. -/
def levelOf {Ω : Type} (h : ℕ) (P : Family Ω) := P.card / h

/-- A larger set of rows has at least the same level. -/
theorem levelOf_mono {Ω : Type} {h : ℕ} {P Q : Family Ω} (hp : P ⊆ Q) :
    levelOf h P ≤ levelOf h Q :=
  Nat.div_le_div_right (card_le_card hp)

namespace Partitions

section Definitions

variable {Ω : Type} [DecidableEq Ω] [Fintype Ω] {d R : ℕ} (T : Partitions Ω d R)

/-- `P` is a set of `t * h` rows with `1 ≤ t ≤ R`. The number `t` is the level of `P`. -/
def IsRowSet (h : ℕ) (P : Family Ω) : Prop :=
  P ⊆ T.blocks 0 ∧ 1 ≤ levelOf h P ∧ levelOf h P ≤ R ∧ P.card = levelOf h P * h

open scoped Classical in
/-- All sets of `t * h` rows with `1 ≤ t ≤ R`. -/
noncomputable def rowSets (h : ℕ) : Finset (Family Ω) :=
  (T.blocks 0).powerset.filter (T.IsRowSet h)

/-- The sets `u` for which the maps `f_{P,u}` are used: the blocks of the level of `P`, and the set
of all positions. -/
def indices (h : ℕ) (P : Family Ω) : Family Ω :=
  insert univ (T.blocks (levelOf h P))

/-- One can read off `P` in every block `v` of level less than `j` that is not contained in `Z`:
the map `π_v` assigns `P` to the set of all blocks of the next level contained in `v` and in `Z`. -/
def Reads (dec : Decoder Ω) (P : Family Ω) (j : ℕ) (Z : Finset Ω) : Prop :=
  ∀ l < j, ∀ v ∈ T.blocks l, ¬v ⊆ Z →
    dec l v (inside (inside (T.blocks (l + 1)) v) Z) = P

/-- The union `cover L` of the blocks in `L` is an *admissible* set, and `P` is the set of rows
contained in it. That is, `P` is a set of `t * h` rows with `1 ≤ t ≤ R`, the family `L` consists of
blocks of level `t`, and one can read off `P` in every block of smaller level that is not contained
in `cover L`. -/
structure Admissible (h : ℕ) (dec : Decoder Ω) (P L : Family Ω) : Prop where
  isRowSet : T.IsRowSet h P
  sub : L ⊆ T.blocks (levelOf h P)
  rows : inside (T.blocks 0) (cover L) = P
  reads : T.Reads dec P (levelOf h P) (cover L)

/-! ### The label of two words -/

variable {α : Type} [DecidableEq α]

/-- The blocks of level `j` on which the words `x` and `y` agree. -/
def agree (j : ℕ) (x y : Ω → α) : Family Ω :=
  (T.blocks j).filter fun i => ∀ u ∈ i, x u = y u

/-- The set of rows on which `x` and `y` agree. -/
def rows (x y : Ω → α) := T.agree 0 x y

/-- The blocks on which `x` and `y` agree, in the level of the set of rows on which they agree. -/
def labelBlocks (h : ℕ) (x y : Ω → α) := T.agree (levelOf h (T.rows x y)) x y

/-- The labels of the words `f v`. The label of two words consists of the set of rows on which they
agree and of the union of the blocks in `labelBlocks`. It is defined for all pairs of words. -/
def labels {V : Type} (h : ℕ) (f : V → Ω → α) : Labels Ω V where
  rows x y := T.rows (f x) (f y)
  blocks x y := T.labelBlocks h (f x) (f y)
  set x y := cover (T.labelBlocks h (f x) (f y))

end Definitions

section Agreement

variable {Ω α : Type} [DecidableEq Ω] {d R : ℕ} [Fintype Ω] [DecidableEq α]
variable (T : Partitions Ω d R) {i j : ℕ} {u : Finset Ω} {x y z : Ω → α}

theorem mem_agree : u ∈ T.agree j x y ↔ u ∈ T.blocks j ∧ ∀ a ∈ u, x a = y a :=
  mem_filter

theorem agree_symm (j : ℕ) (x y : Ω → α) : T.agree j x y = T.agree j y x :=
  filter_congr fun _ _ => forall₂_congr fun _ _ => eq_comm

/-- If `x` agrees with `y` and with `z` on a block, then `y` and `z` agree on it. -/
theorem agree_trans (h₁ : u ∈ T.agree j x y) (h₂ : u ∈ T.agree j x z) :
    u ∈ T.agree j y z :=
  T.mem_agree.2 ⟨(T.mem_agree.1 h₁).1, fun a ha =>
    ((T.mem_agree.1 h₁).2 a ha).symm.trans ((T.mem_agree.1 h₂).2 a ha)⟩

/-- Two words agree on the union of the blocks of level `j` on which they agree. -/
theorem agree_on_cover {a : Ω} (ha : a ∈ cover (T.agree j x y)) : x a = y a := by
  obtain ⟨v, hv, hav⟩ := mem_biUnion.1 ha
  exact (T.mem_agree.1 hv).2 a hav

end Agreement

end Partitions

/-! ### Entropy functions and closed sets -/

/-- A normalized entropy function on the sets of positions: it is monotone and submodular, and its
value at a set is at most the size of the set. An example is the entropy of the restrictions of a
random word, with logarithms to base `|α|`. -/
structure Rank (Ω : Type) [DecidableEq Ω] where
  toFun : Finset Ω → ℝ
  empty : toFun ∅ = 0
  mono : ∀ {A B}, A ⊆ B → toFun A ≤ toFun B
  submod : ∀ A B, toFun (A ∪ B) + toFun (A ∩ B) ≤ toFun A + toFun B
  le_card : ∀ A, toFun A ≤ (A.card : ℝ)

instance {Ω : Type} [DecidableEq Ω] : CoeFun (Rank Ω) (fun _ => Finset Ω → ℝ) :=
  ⟨Rank.toFun⟩

variable {Ω : Type} [DecidableEq Ω]

/-- The entropy of `U` when `Z` is given. -/
def Rank.cond (f : Rank Ω) (U Z : Finset Ω) := f (Z ∪ U) - f Z

/-- The set `Z` is *closed* for the partition `level`. If the letters in `Z` are given, then every
set `U` of other positions still has entropy at least `η * |U|`. Moreover, every block that is not
contained in `Z` has at least a proportion `η` of its positions outside `Z`. -/
structure Closed (f : Rank Ω) (level : Finset (Finset Ω)) (η : ℝ) (Z : Finset Ω) : Prop where
  ent : ∀ U : Finset Ω, Disjoint U Z → η * U.card ≤ f.cond U Z
  gap : ∀ u ∈ level, ¬u ⊆ Z → η * u.card ≤ ((u \ Z).card : ℝ)

/-! ### Existence of the partitions

We divide an interval into consecutive intervals of equal length. -/

section Intervals

variable {N n w i b W n' : ℕ}

/-- The set of all `x < N` with `⌊x / w⌋ = i`, an interval of length `w`. -/
private def interval (N w i : ℕ) : Finset (Fin N) := univ.filter fun x => x.val / w = i

/-- The first `n` of these intervals. -/
private def intervals (N n w : ℕ) : Family (Fin N) := (range n).image (interval N w)

private theorem mem_interval {x : Fin N} : x ∈ interval N w i ↔ x.val / w = i := by
  simp [interval]

private theorem card_interval (hN : N = n * w) (hw : 0 < w) (hi : i < n) :
    (interval N w i).card = w := by
  have h : (interval N w i).map Fin.valEmbedding = Ico (i * w) (i * w + w) := by
    ext x
    have hle : i * w + w ≤ N := by rw [hN, ← Nat.succ_mul]; exact Nat.mul_le_mul_right w hi
    simp only [mem_map, mem_interval, Nat.div_eq_iff hw, mem_Ico, Fin.valEmbedding_apply]
    refine ⟨?_, fun hx => ⟨⟨x, by omega⟩, by dsimp only; omega, rfl⟩⟩
    rintro ⟨x, hx, rfl⟩
    omega
  rw [← card_map Fin.valEmbedding, h, Nat.card_Ico, Nat.add_sub_cancel_left]

private theorem intervals_equal (hN : N = n * w) (hw : 0 < w) :
    EqualParts (intervals N n w) n w where
  count := by
    refine (card_image_of_injOn fun i hi j _ hij => ?_).trans (card_range n)
    obtain ⟨x, hx⟩ := card_pos.1 (hw.trans_eq (card_interval hN hw (mem_range.1 hi)).symm)
    exact (mem_interval.1 hx).symm.trans (mem_interval.1 (hij ▸ hx))
  width u hu := by
    obtain ⟨i, hi, rfl⟩ := mem_image.1 hu
    exact card_interval hN hw (mem_range.1 hi)
  pos := hw
  disj u hu v hv huv := by
    obtain ⟨i, _, rfl⟩ := mem_image.1 hu
    obtain ⟨j, _, rfl⟩ := mem_image.1 hv
    refine disjoint_left.2 fun x hx hy => huv ?_
    rw [← mem_interval.1 hx, ← mem_interval.1 hy]
  cover := eq_univ_of_forall fun x => mem_biUnion.2
    ⟨_, mem_image_of_mem _ (mem_range.2 ((Nat.div_lt_iff_lt_mul hw).2 (hN ▸ x.isLt))),
      mem_interval.2 rfl⟩

private theorem exists_interval_superset (hW : W = w * b) (hn : n' = n * b) (hb : 0 < b) :
    ∀ v ∈ intervals N n' w, ∃ u ∈ intervals N n W, v ⊆ u := by
  intro v hv
  obtain ⟨i, hi, rfl⟩ := mem_image.1 hv
  refine ⟨_, mem_image_of_mem _ (mem_range.2 (?_ : i / b < n)), fun x hx => ?_⟩
  · rw [Nat.div_lt_iff_lt_mul hb, ← hn]
    exact mem_range.1 hi
  · rw [mem_interval, hW, ← Nat.div_div_eq_div_mul, mem_interval.1 hx]

end Intervals

/-- If every block of a partition `C` into equal blocks is contained in a block of `P`, then every
block of `P` is the union of `b` blocks of `C`, where `b` is the ratio of the sizes. -/
private theorem refines_of_subset [Fintype Ω] {P C : Family Ω} {m n w b W : ℕ}
    (hP : EqualParts P m W) (hC : EqualParts C n w) (hW : W = w * b)
    (h : ∀ v ∈ C, ∃ u ∈ P, v ⊆ u) : Refines P C b := by
  have part (u) (hu : u ∈ P) : (inside C u).biUnion id = u := by
    refine Subset.antisymm (biUnion_subset.2 fun v hv => (mem_filter.1 hv).2) fun x hx => ?_
    obtain ⟨v, hv, hxv⟩ := mem_biUnion.1 (hC.cover ▸ mem_univ x)
    obtain ⟨t, ht, hvt⟩ := h v hv
    have hut : u = t := by
      by_contra hne
      exact disjoint_left.1 (hP.disj u hu t ht hne) hx (hvt hxv)
    exact mem_biUnion.2 ⟨v, mem_filter.2 ⟨hv, hut ▸ hvt⟩, hxv⟩
  refine ⟨part, fun u hu => Nat.eq_of_mul_eq_mul_right hC.pos ?_⟩
  have hd : (inside C u : Set (Finset Ω)).PairwiseDisjoint id := fun x hx y hy hne =>
    hC.disj x (mem_filter.1 hx).1 y (mem_filter.1 hy).1 hne
  have hc : ((inside C u).biUnion id).card = (inside C u).card * w :=
    (card_biUnion hd).trans (sum_const_nat fun x hx => hC.width x (mem_filter.1 hx).1)
  rw [← hc, part u hu, hP.width u hu, hW, Nat.mul_comm]

private theorem numBlocks_eq_mul (d : ℕ) {j R : ℕ} (hj : j ≤ R) :
    numBlocks d R = numBlocks d j * blockSize d R j :=
  (pow_mul_pow_sub d (Nat.pow_le_pow_right (by decide) hj)).symm

private theorem numBlocks_succ (d j : ℕ) :
    numBlocks d (j + 1) = numBlocks d j * numBlocks d j ^ 19 := by
  rw [← pow_succ', numBlocks, numBlocks, ← pow_mul, pow_succ]

private theorem blockSize_eq_mul (d : ℕ) {j R : ℕ} (hj : j < R) :
    blockSize d R j = blockSize d R (j + 1) * numBlocks d j ^ 19 := by
  have h : 20 ^ (j + 1) ≤ 20 ^ R := Nat.pow_le_pow_right (by decide) hj
  rw [pow_succ] at h
  rw [blockSize, blockSize, numBlocks, ← pow_mul, ← pow_add, pow_succ]
  congr 1
  omega

/-- For every `d ≥ 1` the set of all numbers less than `numBlocks d R` has partitions as required in
`Partitions`. -/
theorem exists_partitions (d R : ℕ) (hd : 1 ≤ d) :
    Nonempty (Partitions (Fin (numBlocks d R)) d R) := by
  have h (j : ℕ) (hj : j ≤ R) :
      EqualParts (intervals (numBlocks d R) (numBlocks d j) (blockSize d R j)) (numBlocks d j)
        (blockSize d R j) :=
    intervals_equal (numBlocks_eq_mul d hj) (Nat.pow_pos hd)
  refine ⟨⟨_, h, fun j hj => ?_⟩⟩
  exact refines_of_subset (h j hj.le) (h _ hj) (blockSize_eq_mul d hj)
    (exists_interval_superset (blockSize_eq_mul d hj) (numBlocks_succ d j)
      (Nat.pow_pos (Nat.pow_pos hd)))

end SixCycle
