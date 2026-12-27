module

public import Mathlib.Algebra.Group.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Data.Nat.Dist
public import SixCycle.Blocks
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# The definition of the graph

The vertices are words `x : Ω → α`, and the edges are defined by means of maps `f_{P,u}`. Here `P`
is a set of rows, `u` is a block or the set `Ω` of all positions, and the value `f_{P,u}(x)` lies in
the grid `[r]^E` and only depends on the letters of `x` in `u`. Suppose that `x` and `y` have an
admissible label with the set of rows `P`. They are adjacent (`GraphData.Edge`) if

* `f_{P',u}(x) = f_{P',u}(y)` for all proper subsets `P'` of `P`,
* `f_{P,Ω}(x)` and `f_{P,Ω}(y)` are joined in an auxiliary graph `J` by an edge whose colour is the
  label,
* the differences `f_{P,u}(y) - f_{P,u}(x)`, for the blocks `u` on which `x` and `y` differ, are
  multiples of one vector, the *direction* of the edge,
* the pair is *allowed*.

The graph `J` and the allowed pairs have the properties in the structures `ColouredGraph` and
`AllowedPairs`. The file only contains the definitions and first consequences.
-/

@[expose] public section

open Finset

namespace SixCycle

/-! ### The maps `f_{P,u}` -/

section Maps

variable {Ω α Q : Type}

/-- The maps `f_{P,u}` for all sets `P` of rows and all sets `u` of positions: `f P u x` is the
value at the word `x`. By `IsLocal` it only depends on the letters of `x` in `u`. -/
abbrev Maps (Ω α Q : Type) :=
  Finset (Finset Ω) → Finset Ω → (Ω → α) → Q

/-- The value `f_{P,i}(x)` only depends on the letters of `x` in `i`. -/
def IsLocal (f : Maps Ω α Q) : Prop :=
  ∀ (P : Finset (Finset Ω)) (i : Finset Ω) (x y : Ω → α),
    (∀ u ∈ i, x u = y u) → f P i x = f P i y

end Maps

/-! ### Collinear tuples in the grid

Two tuples `x` and `y` of elements of the grid are *collinear* if the differences `y j - x j` are
multiples `i(j) w` of one vector `w`, where `i(j)` is the number of the index `j`. -/

namespace Geo

/-- The grid `[r]^E`, which contains the values of the maps `f_{P,u}`. -/
abbrev Grid (E r : ℕ) := Fin E → Fin r

/-- The vectors in `ℝ^E`, which occur as directions. -/
abbrev Dir (E : ℕ) := Fin E → ℝ

variable {D E r : ℕ} {ι : Type}

theorem card_grid (E r : ℕ) : Fintype.card (Grid E r) = r ^ E := by
  simp [Grid]

/-- The squared distance of two elements of the grid. -/
def distSq (x y : Grid E r) : ℕ :=
  ∑ i, Nat.dist (x i).val (y i).val ^ 2

/-- For all `P` in `rowSets` and all `j`, `l` in `indices P`, the distance of `f_{P,j}(x)` and
`f_{P,l}(x)` is the same for all words `x` in `V`. -/
def FixedDistance {Ω α : Type}
    (rowSets : Finset (Finset (Finset Ω)))
    (indices : Finset (Finset Ω) → Finset (Finset Ω))
    (f : Maps Ω α (Grid E r)) (V : Finset (Ω → α)) : Prop :=
  ∀ P ∈ rowSets, ∀ j ∈ indices P, ∀ l ∈ indices P, ∀ x ∈ V, ∀ y ∈ V,
    distSq (f P j x) (f P l x) = distSq (f P j y) (f P l y)

/-- The differences `y j - x j` are the multiples `(c j + 1) w` of one vector `w`, which is called
the *direction*. Since `c j` is in `{0, …, D - 1}`, the number `c j + 1` is in `{1, …, D}`. -/
def Along (c : ι → Fin D) (x y : ι → Grid E r) (w : Dir E) : Prop :=
  ∀ j i, ((y j i).val : ℝ) - (x j i).val = ((c j).val + (1 : ℝ)) * w i

variable {c : ι → Fin D} {x y : ι → Grid E r} {w : Dir E}

/-- If the direction is not zero, then all entries of the two tuples are different. -/
theorem Along.ne (h : Along c x y w) (hw : w ≠ 0) (j : ι) : x j ≠ y j := by
  intro hxy
  apply hw
  funext i
  have hi := h j i
  rw [hxy, sub_self] at hi
  exact (mul_eq_zero.1 hi.symm).resolve_left (Nat.cast_add_one_ne_zero _)

theorem Along.eq_of_zero (h : Along c x y 0) : x = y := by
  funext j i
  have hi := h j i
  rw [Pi.zero_apply, mul_zero] at hi
  exact Fin.ext (Nat.cast_injective (sub_eq_zero.1 hi).symm)

/-- If we exchange the two tuples, then the direction is multiplied by `-1`. -/
theorem Along.symm (h : Along c x y w) : Along c y x (-w) := by
  intro j i
  rw [Pi.neg_apply, mul_neg, ← h j i, neg_sub]

/-- The possible values of `project c p`: for every index `j ≠ p` a vector with `E` entries between
`0` and `2 * D * r`. -/
abbrev Projection (D E r : ℕ) {ι : Type} (p : ι) :=
  {j : ι // j ≠ p} → Fin E → Fin (2 * D * r + 1)

/-- The number of possible values of `project c p`. -/
theorem card_projection [Fintype ι] [DecidableEq ι] (D E r : ℕ) (p : ι) :
    Fintype.card (Projection D E r p) =
      (2 * D * r + 1) ^ (E * (Fintype.card ι - 1)) := by
  have hn : Fintype.card {j : ι // j ≠ p} = Fintype.card ι - 1 := by
    simpa only [Fintype.card_subtype_eq] using Fintype.card_subtype_compl (fun j => j = p)
  unfold Projection
  rw [Fintype.card_fun, Fintype.card_fun, hn, Fintype.card_fin, Fintype.card_fin, pow_mul]

theorem entry_le (a : Fin D) (x : Fin r) : (a.val + 1) * x.val ≤ D * r :=
  Nat.mul_le_mul a.isLt x.isLt.le

/-- The number `(a + 1) * x - (b + 1) * y + D * r`, which is between `0` and `2 * D * r`. -/
def entry (a b : Fin D) (x y : Fin r) : Fin (2 * D * r + 1) :=
  ⟨(a.val + 1) * x.val + D * r - (b.val + 1) * y.val, by
    have := entry_le a x
    rw [Nat.mul_assoc]
    omega⟩

theorem cast_entry (a b : Fin D) (x y : Fin r) :
    ((entry a b x y).val : ℝ) =
      (a.val + (1 : ℝ)) * x.val + (D : ℝ) * r - (b.val + (1 : ℝ)) * y.val := by
  have h : (b.val + 1) * y.val ≤ (a.val + 1) * x.val + D * r :=
    (entry_le b y).trans (Nat.le_add_left _ _)
  simp only [entry, Nat.cast_sub h, Nat.cast_add, Nat.cast_mul, Nat.cast_one]

/-- The vectors `(c p + 1) x_j - (c j + 1) x_p` for `j ≠ p`, where `D * r` is added to each entry to
make it nonnegative. By `project_eq_iff` they determine the class of all tuples collinear to `x`. -/
def project (c : ι → Fin D) (p : ι) (x : ι → Grid E r) : Projection D E r p :=
  fun j i => entry (c p) (c j) (x j i) (x p i)

/-- Two tuples are collinear if and only if they have the same image under `project c p`. -/
theorem project_eq_iff (c : ι → Fin D) (p : ι) (x y : ι → Grid E r) :
    project c p x = project c p y ↔ ∃ w : Dir E, Along c x y w := by
  constructor
  · intro h
    refine ⟨fun i => (((y p i).val : ℝ) - (x p i).val) / ((c p).val + (1 : ℝ)), fun j i => ?_⟩
    rw [← mul_div_assoc, eq_div_iff (Nat.cast_add_one_ne_zero _)]
    by_cases hj : j = p
    · subst j; ring
    have he := congrArg (fun z : Fin (2 * D * r + 1) => (z.val : ℝ))
      (congrFun (congrFun h ⟨j, hj⟩) i)
    simp only [project, cast_entry] at he
    linear_combination -he
  · rintro ⟨w, hw⟩
    funext j i
    apply Fin.ext
    apply Nat.cast_injective (R := ℝ)
    simp only [project, cast_entry]
    rw [sub_eq_iff_eq_add.1 (hw j i), sub_eq_iff_eq_add.1 (hw p i)]
    ring

/-- Two different collinear tuples have a nonzero direction. -/
theorem direction_of_collision (c : ι → Fin D) (p : ι) {x y : ι → Grid E r}
    (h : project c p x = project c p y) (hne : x ≠ y) :
    ∃ w : Dir E, w ≠ 0 ∧ Along c x y w := by
  obtain ⟨w, hw⟩ := (project_eq_iff c p x y).1 h
  exact ⟨w, fun hzero => hne (Along.eq_of_zero (hzero ▸ hw)), hw⟩

/-- Two collinear tuples with one common entry are equal. -/
theorem eq_of_project_eq_of_entry_eq (p : ι) (h : project c p x = project c p y)
    {j : ι} (hj : x j = y j) : x = y := by
  by_contra hne
  obtain ⟨_, hw, he⟩ := direction_of_collision _ _ h hne
  exact he.ne hw j hj

/-- There are at most `r ^ E` pairwise collinear tuples, since each of them is determined by its
entry at `p`. -/
theorem card_le_of_project_eq [Fintype ι] (c : ι → Fin D) (p : ι)
    (s : Finset (ι → Grid E r)) (h : ∀ x ∈ s, ∀ y ∈ s, project c p x = project c p y) :
    s.card ≤ r ^ E := by
  rw [← card_grid, ← card_univ]
  exact card_le_card_of_injOn (fun x => x p) (fun _ _ => mem_univ _) fun x hx y hy hxy =>
    eq_of_project_eq_of_entry_eq p (h x hx y hy) hxy

/-- The vector `v / (a + 1)`. The direction of two collinear tuples is a difference of two such
vectors by `Along.scaled_sub`. -/
noncomputable def scaled (a : Fin D) (v : Grid E r) : Dir E :=
  fun i => ((v i).val : ℝ) / ((a.val : ℝ) + 1)

theorem scaled_injective (a : Fin D) : Function.Injective (scaled (E := E) (r := r) a) := by
  intro x y h
  funext i
  have hi := congrFun h i
  simp only [scaled] at hi
  exact Fin.ext (Nat.cast_injective
    ((div_left_inj' (Nat.cast_add_one_ne_zero a.val)).1 hi))

/-- The direction is the difference of the scaled entries, for every index `j`. -/
theorem Along.scaled_sub (h : Along c x y w) (j : ι) :
    scaled (c j) (y j) - scaled (c j) (x j) = w := by
  funext i
  simp only [Pi.sub_apply, scaled, ← sub_div, h j i]
  exact mul_div_cancel_left₀ _ (Nat.cast_add_one_ne_zero _)

/-- The set of all vectors `v / i`, where `v` is in the grid and `1 ≤ i ≤ D`. -/
noncomputable def pivots (D E r : ℕ) : Finset (Dir E) := by
  classical
  exact Finset.univ.image (fun t : Fin D × Grid E r => scaled t.1 t.2)

theorem scaled_mem_pivots (a : Fin D) (x : Grid E r) : scaled a x ∈ pivots D E r := by
  classical
  exact mem_image.2 ⟨(a, x), mem_univ _, rfl⟩

theorem card_pivots_le (D E r : ℕ) : (pivots D E r).card ≤ D * r ^ E := by
  classical
  refine card_image_le.trans_eq ?_
  rw [card_univ, Fintype.card_prod, Fintype.card_fin, card_grid]

/-- Among collinear tuples, a tuple is determined by its scaled entry at `p`. -/
theorem eq_of_scaled_eq (c : ι → Fin D) (p : ι)
    {x y : ι → Grid E r} (h : project c p x = project c p y)
    (he : scaled (c p) (x p) = scaled (c p) (y p)) : x = y :=
  eq_of_project_eq_of_entry_eq p h (scaled_injective (c p) he)

end Geo

/-! ### The graph `J` and the allowed pairs -/

/-- A graph on `V` without triangles and four-cycles whose edges are coloured by `C`, such that any
two sets of at least `k` vertices are joined by an edge of every colour. -/
structure ColouredGraph (C V : Type) (k : ℕ) where
  /-- `x` and `y` are joined by an edge of colour `c`. -/
  rel : V → V → C → Prop
  symm {x y : V} {c : C} : rel x y c → rel y x c
  loopless {x : V} {c : C} : ¬ rel x x c
  /-- An edge has only one colour. -/
  unique {x y : V} {c d : C} : rel x y c → rel x y d → c = d
  /-- There are no triangles. -/
  triangle {x y z : V} {a b c : C} : rel x y a → rel y z b → rel z x c → False
  /-- There are no four-cycles. -/
  square {x y z w : V} {a b c d : C} :
    rel x y a → rel y z b → rel z w c → rel w x d → x = z ∨ y = w
  /-- Any two sets of at least `k` vertices, which may intersect, are joined by an edge of every
  colour. -/
  rich (A B : Finset V) (c : C) : k ≤ A.card → k ≤ B.card →
    ∃ x ∈ A, ∃ y ∈ B, rel x y c

/-- The graph induced by `J` on a set `A` that is embedded in the vertex set of `J`. -/
def ColouredGraph.comap {A C V : Type} {k : ℕ} (J : ColouredGraph C V k) (e : A ↪ V) :
    ColouredGraph C A k where
  rel x y c := J.rel (e x) (e y) c
  symm := J.symm
  loopless := J.loopless
  unique := J.unique
  triangle := J.triangle
  square h₁ h₂ h₃ h₄ := (J.square h₁ h₂ h₃ h₄).imp (fun h => e.injective h) fun h => e.injective h
  rich S T c hS hT := by
    obtain ⟨x, hx, y, hy, h⟩ := J.rich (S.map e) (T.map e) c (by rwa [card_map]) (by rwa [card_map])
    obtain ⟨u, hu, rfl⟩ := mem_map.mp hx
    obtain ⟨v, hv, rfl⟩ := mem_map.mp hy
    exact ⟨u, hu, v, hv, h⟩

/-- The records `s` and `t` contain the two ends of a changed value: for some `i` and `j` we have
`s i = x j` and `t i = y j`, and these two values are different. -/
def Meet {I J Q : Type} (s t : I → Q) (x y : J → Q) : Prop :=
  ∃ i j, s i = x j ∧ t i = y j ∧ x j ≠ y j

/-- The restriction of the edges to allowed pairs. Whether two words form an allowed pair depends on
the set of rows `p` and the direction `w` of the edge, on the *record* `s`, and on the vectors `x`
and `y`. Here `s` contains the values that only depend on letters on which the two words agree,
while `x` and `y` contain the other values of the two words. The set `U` contains the vectors whose
differences can be directions. -/
structure AllowedPairs (P I J V Q : Type) [AddCommGroup V] (U : Finset V) (k : ℕ) where
  /-- The pair with the data `p, w, s, x, y` is allowed. -/
  ok : P → V → (I → Q) → (J → Q) → (J → Q) → Prop
  symm {p w s x y} : ok p w s x y → ok p (-w) s y x
  /-- Consider two edges with the set of rows `p` and the direction `w`, and two edges with the set
  of rows `q` and the direction `z`. It is impossible that the records of the first two edges
  contain the two ends of a changed value of the third edge and, at the same time, the records of
  the last two edges contain the two ends of a changed value of the first edge. -/
  cross {p q w z s s' r r' x y x' y' a b a' b'} :
    ok p w s x y → ok p w s' x' y' → ok q z r a b → ok q z r' a' b' →
    Meet s s' a b → Meet r r' x y → False
  /-- Fix `p` and `s`, and assign a vector of values `f x` to every `x` in a set `X` of at least `k`
  elements of `U`. Then two different elements `x` and `y` of `X` give an allowed pair with the
  direction `y - x`. -/
  rich (p : P) (s : I → Q) (X : Finset V) (f : V → J → Q) :
    X ⊆ U → k ≤ X.card → ∃ x ∈ X, ∃ y ∈ X, x ≠ y ∧ ok p (y - x) s (f x) (f y)

/-! ### The edges -/

open Geo

/-- All choices on which the graph depends. There are `d` rows, the levels of the blocks are
`0, …, R`, and there are at most `D` positions. The values of the maps are in the grid `[r]^E`. The
numbers `kJ` and `k` are the sizes of the sets in the last properties of `ColouredGraph` and
`AllowedPairs`. -/
structure GraphData (Ω α : Type) [DecidableEq Ω] [Fintype Ω]
    (d R D E r k kJ : ℕ) where
  /-- The rows and the blocks. -/
  parts : Partitions Ω d R
  /-- The number of rows on which two adjacent words agree is a multiple of `h`. -/
  h : ℕ
  /-- The maps `π_u`. -/
  dec : Decoder Ω
  /-- The maps `f_{P,u}`. -/
  f : Maps Ω α (Grid E r)
  isLocal : IsLocal f
  card_le : Fintype.card Ω ≤ D
  /-- An arbitrary element of the grid, which is used to extend vectors to larger index sets. -/
  q0 : Grid E r
  /-- The numbers of the blocks of the level of `P`. The number of the block `u` in the definition
  of the edges is `index P u + 1`. -/
  index : Family Ω → Finset Ω → Fin D
  index_inj (P : Family Ω) : parts.IsRowSet h P →
    Set.InjOn (index P) (↑(parts.blocks (levelOf h P)) : Set (Finset Ω))
  /-- The auxiliary graph on the grid. The colours are families of blocks. -/
  J : ColouredGraph (Family Ω) (Grid E r) kJ
  /-- The allowed pairs. A record has an entry for each pair of a set of rows and a set of
  positions, and the vectors of the other values are indexed by all sets of positions. -/
  allowed : AllowedPairs (Family Ω) (Family Ω × Finset Ω) (Finset Ω) (Dir E) (Grid E r)
    (pivots D E r) k

namespace GraphData

variable {Ω α : Type} [DecidableEq Ω] [Fintype Ω] {d R D E r k kJ : ℕ}
variable (G : GraphData Ω α d R D E r k kJ)

/-- The blocks of the level of `P` that are not in `L`. If `L` is the label of two words, these are
the blocks on which the words differ. -/
def outside (P L : Family Ω) : Family Ω := G.parts.blocks (levelOf G.h P) \ L

/-- The number of a block in `outside P L`, minus one. -/
def coeff (P L : Family Ω) (i : ↥(G.outside P L)) : Fin D := G.index P i.val

/-- The values `f_{P,u}(x)` for the blocks `u` in `outside P L`. -/
def values (P L : Family Ω) (x : Ω → α) (i : ↥(G.outside P L)) : Grid E r :=
  G.f P i.val x

/-- The value `f_{P,Ω}(x)`, which is a vertex of `J`. -/
def vertex (P : Family Ω) (x : Ω → α) : Grid E r := G.f P univ x

/-- The record of `x` for the label `L`. It contains all values `f_{P,u}(x)` with `u ⊆ cover L`, so
it only depends on the letters in `cover L`. The other entries are `q0`. -/
def record (L : Family Ω) (x : Ω → α) (i : Family Ω × Finset Ω) : Grid E r :=
  if i.2 ⊆ cover L then G.f i.1 i.2 x else G.q0

/-- The vector `values P L x`, extended by `q0` to all sets of positions. -/
def extValues (P L : Family Ω) (x : Ω → α) (j : Finset Ω) : Grid E r :=
  if j ∈ G.outside P L then G.f P j x else G.q0

/-- For all proper subsets `Q` of `P` and all `u` in `indices Q`, the values `f_{Q,u}(x)` and
`f_{Q,u}(y)` are equal. -/
def SameLower (P : Family Ω) (x y : Ω → α) : Prop :=
  ∀ Q ⊂ P, ∀ i ∈ G.parts.indices G.h Q, G.f Q i x = G.f Q i y

/-- The words `x` and `y` are joined by an edge whose label consists of the set of rows `P` and of
the union of the blocks in `L`. -/
structure Edge (P L : Family Ω) (x y : Ω → α) : Prop where
  /-- The label is admissible. -/
  admissible : G.parts.Admissible G.h G.dec P L
  /-- The words agree on the blocks in `L`. By the last condition they differ on the others. -/
  agrees : ∀ i ∈ cover L, x i = y i
  /-- The values for all smaller sets of rows are equal. -/
  lower : G.SameLower P x y
  /-- The vertices of `J` that belong to the two words are joined by an edge of colour `L`. -/
  joined : G.J.rel (G.vertex P x) (G.vertex P y) L
  /-- On the other blocks the values of the two words differ by multiples of a nonzero vector `w`,
  the direction of the edge, and the pair is allowed. -/
  direction : ∃ w : Dir E, w ≠ 0 ∧ Along (G.coeff P L) (G.values P L x) (G.values P L y) w ∧
    G.allowed.ok P w (G.record L x) (G.extValues P L x) (G.extValues P L y)

variable {G} {P L : Family Ω} {x y : Ω → α}

/-- The record only depends on the letters in `cover L`. -/
theorem record_eq (G : GraphData Ω α d R D E r k kJ)
    (he : ∀ i ∈ cover L, x i = y i) : G.record L x = G.record L y := by
  funext i
  unfold record
  split
  · rename_i h
    exact G.isLocal _ _ _ _ fun a ha => he _ (h ha)
  · rfl

theorem Edge.symm (e : G.Edge P L x y) : G.Edge P L y x := by
  obtain ⟨w, hw, ha, hd⟩ := e.direction
  refine ⟨e.admissible, fun a h => (e.agrees a h).symm,
    fun Q hQ i hi => (e.lower Q hQ i hi).symm, G.J.symm e.joined,
    -w, neg_ne_zero.2 hw, ha.symm, ?_⟩
  rw [← G.record_eq e.agrees]
  exact G.allowed.symm hd

theorem Edge.ne (e : G.Edge P L x y) : x ≠ y := by
  rintro rfl
  exact G.J.loopless e.joined

variable (G) in
/-- The graph on the set of all words: two words are adjacent if they are joined by an edge with
some label. -/
def graph : SimpleGraph (Ω → α) where
  Adj x y := ∃ P L, G.Edge P L x y
  symm := ⟨fun _ _ ⟨P, L, e⟩ => ⟨P, L, e.symm⟩⟩
  loopless := ⟨fun _ ⟨_, _, e⟩ => e.ne rfl⟩

variable (G) in
/-- The subgraph induced by a set `V` of words. -/
def induced (V : Finset (Ω → α)) : SimpleGraph ↥V :=
  G.graph.induce (↑V : Set (Ω → α))

theorem Edge.adj (e : G.Edge P L x y) : G.graph.Adj x y := ⟨P, L, e⟩

/-- Different blocks have different numbers. -/
theorem coeff_injective (G : GraphData Ω α d R D E r k kJ)
    (hp : G.parts.IsRowSet G.h P) :
    Function.Injective (G.coeff P L) := by
  intro i j he
  exact Subtype.ext (G.index_inj P hp (mem_sdiff.1 i.property).1
    (mem_sdiff.1 j.property).1 he)

end GraphData

end SixCycle
